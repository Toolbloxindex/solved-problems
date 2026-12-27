module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial Multiplicity, Generic Determinants, and Macaulay Resultants

This module establishes the algebraic foundations for polynomial multiplicity at a point,
determinant corank lower bounds, affine-line restriction bounds, and the universal
Macaulay resultant characterization (including unconditional constructions for `n = 1`
and `d = 1` and uniqueness up to a nonzero complex scalar).
-/

@[expose] public section

noncomputable section

open MvPolynomial Ideal Matrix

namespace Galuppi

/-! ## 1. Homogeneous forms and universal coefficient rings -/

/-- Exponent vectors of degree `d` in `n` variables. -/
abbrev MonoIdx (n d : ℕ) := { α : Fin n → ℕ // ∑ i, α i = d }

instance instFintypeMonoIdx (n d : ℕ) : Fintype (MonoIdx n d) := by
  let emb : MonoIdx n d ↪ (Fin n → Fin (d + 1)) :=
    { toFun := fun α i => ⟨α.1 i, Nat.lt_succ_of_le <| by
        calc α.1 i ≤ ∑ j, α.1 j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = d := α.2⟩
      inj' := by
        intro a b h
        ext i
        exact congr_arg Fin.val (congr_fun h i) }
  exact Fintype.ofInjective emb emb.injective

/-- Universal coefficient index for an `n`-tuple of degree-`d` homogeneous forms in `n` variables. -/
abbrev CoeffIdx (n d : ℕ) := Fin n × MonoIdx n d

/-- The polynomial ring `ℂ[x_0, ..., x_{n-1}]`. -/
abbrev FormRing (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- The universal coefficient polynomial ring `A = ℂ[u_{i, α}]`. -/
abbrev UnivRing (n d : ℕ) := MvPolynomial (CoeffIdx n d) ℂ

/-- Convert a degree-`d` exponent vector to its `Finsupp` representation. -/
def monoToFinsupp {n d : ℕ} (α : MonoIdx n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α.1

lemma finsupp_degree_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    m.degree = ∑ i : Fin n, m i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

lemma monoToFinsupp_degree {n d : ℕ} (α : MonoIdx n d) :
    (monoToFinsupp α).degree = d := by
  rw [finsupp_degree_eq_sum]
  exact α.2

lemma monoToFinsupp_injective {n d : ℕ} : Function.Injective (@monoToFinsupp n d) := by
  intro a b h
  ext i
  exact DFunLike.congr_fun h i

/-- The monomial `x^α` in `ℂ[x_0, ..., x_{n-1}]`. -/
def monoPoly {n d : ℕ} (α : MonoIdx n d) : FormRing n :=
  MvPolynomial.monomial (monoToFinsupp α) 1

lemma monoPoly_isHomogeneous {n d : ℕ} (α : MonoIdx n d) :
    (monoPoly α).IsHomogeneous d :=
  MvPolynomial.isHomogeneous_monomial 1 (monoToFinsupp_degree α)

lemma coeff_monoPoly {n d : ℕ} (α β : MonoIdx n d) :
    (monoPoly α).coeff (monoToFinsupp β) = if α = β then 1 else 0 := by
  simp only [monoPoly, MvPolynomial.coeff_monomial]
  by_cases h : α = β
  · subst h; simp
  · have h' : monoToFinsupp α ≠ monoToFinsupp β := fun he => h (monoToFinsupp_injective he)
    simp [h, h']

/-- Convert universal coefficient values `f : CoeffIdx n d → ℂ` to an `n`-tuple of degree-`d` forms. -/
def coeffsToForms {n d : ℕ} (f : CoeffIdx n d → ℂ) : Fin n → FormRing n :=
  fun i => ∑ α : MonoIdx n d, MvPolynomial.C (f (i, α)) * monoPoly α

/-- Extract degree-`d` coefficients from an `n`-tuple of polynomials. -/
def formsToCoeffs {n : ℕ} (d : ℕ) (F : Fin n → FormRing n) : CoeffIdx n d → ℂ :=
  fun ⟨i, α⟩ => (F i).coeff (monoToFinsupp α)

lemma coeffsToForms_isHomogeneous {n d : ℕ} (f : CoeffIdx n d → ℂ) (i : Fin n) :
    (coeffsToForms f i).IsHomogeneous d := by
  classical
  refine (MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).sum_mem fun α _ => ?_
  rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.C_mul']
  exact (MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).smul_mem (f (i, α))
    (monoPoly_isHomogeneous α)

lemma formsToCoeffs_coeffsToForms {n d : ℕ} (f : CoeffIdx n d → ℂ) :
    formsToCoeffs d (coeffsToForms f) = f := by
  ext ⟨i, β⟩
  change (∑ α : MonoIdx n d, MvPolynomial.C (f (i, α)) * monoPoly α).coeff (monoToFinsupp β) = f (i, β)
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single β]
  · rw [MvPolynomial.coeff_C_mul, coeff_monoPoly, ite_eq_left rfl, mul_one]
  · intro α _ hα
    rw [MvPolynomial.coeff_C_mul, coeff_monoPoly, ite_eq_right hα, mul_zero]
  · intro h; exact absurd (Finset.mem_univ β) h

lemma coeffsToForms_formsToCoeffs {n d : ℕ} (F : Fin n → FormRing n)
    (hF : ∀ i, (F i).IsHomogeneous d) :
    coeffsToForms (formsToCoeffs d F) = F := by
  ext i m
  change (∑ α : MonoIdx n d, MvPolynomial.C ((F i).coeff (monoToFinsupp α)) *
        monoPoly α).coeff m = (F i).coeff m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m.degree = d
  · let β : MonoIdx n d := ⟨fun j => m j, (finsupp_degree_eq_sum m).symm.trans hm⟩
    have hβ : monoToFinsupp β = m := by ext j; rfl
    rw [Finset.sum_eq_single β]
    · rw [MvPolynomial.coeff_C_mul, monoPoly, MvPolynomial.coeff_monomial, ite_eq_left hβ, mul_one, hβ]
    · intro α _ hα
      have hne : monoToFinsupp α ≠ m := fun he => hα (monoToFinsupp_injective (he.trans hβ.symm))
      rw [MvPolynomial.coeff_C_mul, monoPoly, MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ β) h
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      have hw := hF i hne
      rw [Finsupp.degree_eq_weight_one] at hm
      exact hm hw
    · intro α _
      have hne : monoToFinsupp α ≠ m := fun he => hm (he ▸ monoToFinsupp_degree α)
      rw [MvPolynomial.coeff_C_mul, monoPoly, MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]

lemma formsToCoeffs_add {n : ℕ} (d : ℕ) (F G : Fin n → FormRing n) :
    formsToCoeffs d (F + G) = formsToCoeffs d F + formsToCoeffs d G := by
  ext ⟨i, α⟩; simp [formsToCoeffs]

lemma formsToCoeffs_sub {n : ℕ} (d : ℕ) (F G : Fin n → FormRing n) :
    formsToCoeffs d (F - G) = formsToCoeffs d F - formsToCoeffs d G := by
  ext ⟨i, α⟩; simp [formsToCoeffs]

lemma formsToCoeffs_smul {n : ℕ} (d : ℕ) (c : ℂ) (F : Fin n → FormRing n) :
    formsToCoeffs d (c • F) = c • formsToCoeffs d F := by
  ext ⟨i, α⟩; simp [formsToCoeffs]

lemma coeffsToForms_linear_eval {n d : ℕ} (f : CoeffIdx n d → ℂ) (i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (coeffsToForms f i) =
      ∑ α : MonoIdx n d, f (i, α) * ∏ j : Fin n, x j ^ α.1 j := by
  simp only [coeffsToForms, map_sum, map_mul, MvPolynomial.eval_C, monoPoly,
    MvPolynomial.eval_monomial, one_mul, monoToFinsupp]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Ideal generated by an `n`-tuple of forms in `ℂ[x_0, ..., x_{n-1}]`. -/
def formIdeal {n : ℕ} (F : Fin n → FormRing n) : Ideal (FormRing n) :=
  Ideal.span (Set.range F)

/-- Irrelevant homogeneous maximal ideal `𝔪 = (x_0, ..., x_{n-1})`. -/
def irrelIdeal (n : ℕ) : Ideal (FormRing n) :=
  Ideal.span (Set.range MvPolynomial.X)

/-- Predicate stating that `F = (F_0, ..., F_{n-1})` has a common nontrivial zero in `ℂ^n \ {0}`. -/
def HasNontrivialZero {n : ℕ} (F : Fin n → FormRing n) : Prop :=
  ∃ x : Fin n → ℂ, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (F i) = 0

/-- By Hilbert's Nullstellensatz over `ℂ`, if `F` has no nontrivial common zero, then every
variable `X i` has a power in `formIdeal F`. -/
lemma exists_X_pow_mem_formIdeal_of_no_zero {n : ℕ} {F : Fin n → FormRing n}
    (h : ¬ HasNontrivialZero F) (i : Fin n) :
    ∃ N : ℕ, (MvPolynomial.X i : FormRing n) ^ N ∈ formIdeal F := by
  have hmem : (MvPolynomial.X i : FormRing n) ∈ (formIdeal F).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [formIdeal, MvPolynomial.zeroLocus_span] at hx
    have hx0 : x = 0 := by
      by_contra hne
      apply h
      refine ⟨x, hne, fun j => ?_⟩
      simpa using hx (F j) ⟨j, rfl⟩
    simp [hx0]
  exact hmem

/-! ## 2. Polynomial multiplicity at a point -/

/-- Translation algebra endomorphism `u ↦ u + f` on `MvPolynomial σ ℂ`. -/
def translatePoly {σ : Type*} (f : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (f i))

lemma translatePoly_comp {σ : Type*} (f g : σ → ℂ) :
    (translatePoly f).comp (translatePoly g) = translatePoly (f + g) := by
  ext i
  simp [translatePoly, add_comm, add_left_comm]

lemma translatePoly_zero {σ : Type*} :
    translatePoly (0 : σ → ℂ) = AlgHom.id ℂ (MvPolynomial σ ℂ) := by
  ext i
  simp [translatePoly]

lemma translatePoly_injective {σ : Type*} (f : σ → ℂ) :
    Function.Injective (translatePoly f) := by
  intro p q h
  have h1 := congr_arg (translatePoly (-f)) h
  have hcomp : ∀ r, translatePoly (-f) (translatePoly f r) = r := by
    intro r
    change ((translatePoly (-f)).comp (translatePoly f)) r = r
    rw [translatePoly_comp, neg_add_cancel, translatePoly_zero]
    rfl
  simpa [hcomp] using h1

lemma translatePoly_eq_zero_iff {σ : Type*} (f : σ → ℂ) (P : MvPolynomial σ ℂ) :
    translatePoly f P = 0 ↔ P = 0 := by
  constructor
  · intro h; exact translatePoly_injective f (h.trans (map_zero _).symm)
  · intro h; rw [h, map_zero]

lemma eval_zero_translatePoly {σ : Type*} (f : σ → ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval 0 (translatePoly f P) = MvPolynomial.eval f P := by
  have hcomp : (MvPolynomial.aeval (R := ℂ) (0 : σ → ℂ)).comp (translatePoly f) =
      MvPolynomial.aeval (R := ℂ) f := by
    ext i
    simp [translatePoly]
  exact AlgHom.congr_fun hcomp P

/-- Order-of-vanishing predicate: every monomial in `P(u + f)` has total degree `≥ k`.
Holds vacuously for `P = 0`. -/
def HasOrderAtLeast {σ : Type*} (f : σ → ℂ) (k : ℕ) (P : MvPolynomial σ ℂ) : Prop :=
  ∀ m ∈ (translatePoly f P).support, k ≤ m.degree

lemma hasOrderAtLeast_zero_order {σ : Type*} (f : σ → ℂ) (P : MvPolynomial σ ℂ) :
    HasOrderAtLeast f 0 P := fun _ _ => Nat.zero_le _

lemma hasOrderAtLeast_zero_poly {σ : Type*} (f : σ → ℂ) (k : ℕ) :
    HasOrderAtLeast f k (0 : MvPolynomial σ ℂ) := by
  intro m hm; simp at hm

lemma HasOrderAtLeast.mono {σ : Type*} {f : σ → ℂ} {k₁ k₂ : ℕ} {P : MvPolynomial σ ℂ}
    (h : HasOrderAtLeast f k₂ P) (hle : k₁ ≤ k₂) : HasOrderAtLeast f k₁ P :=
  fun m hm => le_trans hle (h m hm)

lemma HasOrderAtLeast.add {σ : Type*} {f : σ → ℂ} {k : ℕ} {P Q : MvPolynomial σ ℂ}
    (hP : HasOrderAtLeast f k P) (hQ : HasOrderAtLeast f k Q) :
    HasOrderAtLeast f k (P + Q) := by
  classical
  intro m hm
  rw [map_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
  · exact hP m hmP
  · exact hQ m hmQ

lemma HasOrderAtLeast.neg {σ : Type*} {f : σ → ℂ} {k : ℕ} {P : MvPolynomial σ ℂ}
    (hP : HasOrderAtLeast f k P) : HasOrderAtLeast f k (-P) := by
  intro m hm
  rw [map_neg, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hm
  exact hP m (MvPolynomial.mem_support_iff.mpr hm)

lemma HasOrderAtLeast.C_mul {σ : Type*} {f : σ → ℂ} {k : ℕ} {P : MvPolynomial σ ℂ}
    (c : ℂ) (hP : HasOrderAtLeast f k P) : HasOrderAtLeast f k (MvPolynomial.C c * P) := by
  intro m hm
  have htr : translatePoly f (MvPolynomial.C c * P) = MvPolynomial.C c * translatePoly f P := by
    rw [map_mul]
    simp [translatePoly]
  rw [htr, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact hP m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))

lemma HasOrderAtLeast.zsmul {σ : Type*} {f : σ → ℂ} {k : ℕ} {P : MvPolynomial σ ℂ}
    (c : ℤ) (hP : HasOrderAtLeast f k P) : HasOrderAtLeast f k (c • P) := by
  have h : c • P = MvPolynomial.C (c : ℂ) * P := by
    simp [zsmul_eq_mul]
  rw [h]
  exact hP.C_mul (c : ℂ)

lemma HasOrderAtLeast.sum {σ ι : Type*} {f : σ → ℂ} {k : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial σ ℂ) (hg : ∀ i ∈ s, HasOrderAtLeast f k (g i)) :
    HasOrderAtLeast f k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasOrderAtLeast_zero_poly f k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma HasOrderAtLeast.mul {σ : Type*} {f : σ → ℂ} {k₁ k₂ : ℕ} {P Q : MvPolynomial σ ℂ}
    (hP : HasOrderAtLeast f k₁ P) (hQ : HasOrderAtLeast f k₂ Q) :
    HasOrderAtLeast f (k₁ + k₂) (P * Q) := by
  classical
  intro m hm
  rw [map_mul] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  rw [map_add]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

lemma HasOrderAtLeast.prod {σ ι : Type*} {f : σ → ℂ} (s : Finset ι)
    (k : ι → ℕ) (g : ι → MvPolynomial σ ℂ) (hg : ∀ i ∈ s, HasOrderAtLeast f (k i) (g i)) :
    HasOrderAtLeast f (∑ i ∈ s, k i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasOrderAtLeast_zero_order f 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma hasOrderAtLeast_one_iff {σ : Type*} (f : σ → ℂ) (P : MvPolynomial σ ℂ) :
    HasOrderAtLeast f 1 P ↔ MvPolynomial.eval f P = 0 := by
  rw [← eval_zero_translatePoly, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    by_contra hne
    have h1 := h 0 (MvPolynomial.mem_support_iff.mpr hne)
    simp at h1
  · intro h0 m hm
    have hm0 : m ≠ 0 := by
      intro rfl
      exact MvPolynomial.mem_support_iff.mp hm h0
    rcases Finsupp.support_nonempty_iff.mpr hm0 with ⟨i, hi⟩
    calc 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    _ ≤ ∑ j ∈ m.support, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    _ = m.degree := rfl

/-- Multiplicity `mult_f P` of a multivariate polynomial `P` at `f : σ → ℂ`, defined as the
minimum total degree of monomials in the translated polynomial `P(u + f)` (and `0` for `P = 0`). -/
def polyMult {σ : Type*} (f : σ → ℂ) (P : MvPolynomial σ ℂ) : ℕ :=
  if h : (translatePoly f P).support.Nonempty then
    ((translatePoly f P).support.image Finsupp.degree).min' (h.image _)
  else 0

lemma le_polyMult_iff {σ : Type*} {f : σ → ℂ} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) (k : ℕ) :
    k ≤ polyMult f P ↔ HasOrderAtLeast f k P := by
  have hne : (translatePoly f P).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr ((translatePoly_eq_zero_iff f P).not.mpr hP)
  simp only [polyMult, dite_eq_left hne, Finset.le_min'_iff, Finset.mem_image]
  constructor
  · intro h m hm
    exact h m.degree ⟨m, hm, rfl⟩
  · rintro h _ ⟨m, hm, rfl⟩
    exact h m hm

lemma hasOrderAtLeast_polyMult {σ : Type*} {f : σ → ℂ} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) : HasOrderAtLeast f (polyMult f P) P :=
  (le_polyMult_iff hP (polyMult f P)).mp le_rfl

lemma exists_mem_support_degree_eq_polyMult {σ : Type*} {f : σ → ℂ} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) : ∃ m ∈ (translatePoly f P).support, m.degree = polyMult f P := by
  have hne : (translatePoly f P).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr ((translatePoly_eq_zero_iff f P).not.mpr hP)
  have hmem := Finset.min'_mem ((translatePoly f P).support.image Finsupp.degree) (hne.image _)
  simp only [polyMult, dite_eq_left hne]
  exact Finset.mem_image.mp hmem

lemma polyMult_eq_zero_iff {σ : Type*} {f : σ → ℂ} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) : polyMult f P = 0 ↔ MvPolynomial.eval f P ≠ 0 := by
  constructor
  · intro h0 hev
    have h1 : 1 ≤ polyMult f P :=
      (le_polyMult_iff hP 1).mpr ((hasOrderAtLeast_one_iff f P).mpr hev)
    omega
  · intro hev
    by_contra hpos
    have h1 : 1 ≤ polyMult f P := Nat.pos_of_ne_zero hpos
    exact hev ((hasOrderAtLeast_one_iff f P).mp ((le_polyMult_iff hP 1).mp h1))

lemma homogeneousComponent_mul_of_hasOrder {σ : Type*} {f : σ → ℂ} {k₁ k₂ : ℕ}
    {P Q : MvPolynomial σ ℂ}
    (hP : HasOrderAtLeast f k₁ P) (hQ : HasOrderAtLeast f k₂ Q) :
    MvPolynomial.homogeneousComponent (k₁ + k₂) (translatePoly f (P * Q)) =
      MvPolynomial.homogeneousComponent k₁ (translatePoly f P) *
        MvPolynomial.homogeneousComponent k₂ (translatePoly f Q) := by
  classical
  ext m
  rw [map_mul, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun ab hab => ?_
    rcases ab with ⟨a, b⟩
    have hab' : a + b = m := Finset.mem_antidiagonal.mp hab
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases ha : a ∈ (translatePoly f P).support
    · by_cases hb : b ∈ (translatePoly f Q).support
      · have hda : k₁ ≤ a.degree := hP a ha
        have hdb : k₂ ≤ b.degree := hQ b hb
        have hsum : a.degree + b.degree = k₁ + k₂ := by
          rw [← map_add, hab', hm]
        have haeq : a.degree = k₁ := by omega
        have hbeq : b.degree = k₂ := by omega
        simp [haeq, hbeq]
      · have hb0 : (translatePoly f Q).coeff b = 0 :=
          MvPolynomial.notMem_support_iff.mp hb
        split_ifs <;> simp [hb0]
    · have ha0 : (translatePoly f P).coeff a = 0 :=
        MvPolynomial.notMem_support_iff.mp ha
      split_ifs <;> simp [ha0]
  · symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    rcases ab with ⟨a, b⟩
    have hab' : a + b = m := Finset.mem_antidiagonal.mp hab
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with ha hb
    · exfalso
      apply hm
      rw [← hab', map_add, ha, hb]
    · simp
    · simp
    · simp

/-- Exact multiplicativity (valuation property) of polynomial multiplicity at `f`. -/
theorem polyMult_mul {σ : Type*} {f : σ → ℂ} {P Q : MvPolynomial σ ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    polyMult f (P * Q) = polyMult f P + polyMult f Q := by
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  have hge : polyMult f P + polyMult f Q ≤ polyMult f (P * Q) :=
    (le_polyMult_iff hPQ _).mpr ((hasOrderAtLeast_polyMult hP).mul (hasOrderAtLeast_polyMult hQ))
  have hle : polyMult f (P * Q) ≤ polyMult f P + polyMult f Q := by
    have hPne : MvPolynomial.homogeneousComponent (polyMult f P) (translatePoly f P) ≠ 0 := by
      obtain ⟨m, hm, hdeg⟩ := exists_mem_support_degree_eq_polyMult hP
      intro hzero
      have := congr_arg (fun p => p.coeff m) hzero
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact MvPolynomial.mem_support_iff.mp hm this
    have hQne : MvPolynomial.homogeneousComponent (polyMult f Q) (translatePoly f Q) ≠ 0 := by
      obtain ⟨m, hm, hdeg⟩ := exists_mem_support_degree_eq_polyMult hQ
      intro hzero
      have := congr_arg (fun p => p.coeff m) hzero
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact MvPolynomial.mem_support_iff.mp hm this
    have hprod_ne : MvPolynomial.homogeneousComponent (polyMult f P + polyMult f Q)
        (translatePoly f (P * Q)) ≠ 0 := by
      rw [homogeneousComponent_mul_of_hasOrder (hasOrderAtLeast_polyMult hP)
        (hasOrderAtLeast_polyMult hQ)]
      exact mul_ne_zero hPne hQne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm
    split_ifs at hm with hdeg
    · have hmPQ : m ∈ (translatePoly f (P * Q)).support := MvPolynomial.mem_support_iff.mpr hm
      have hle' := hasOrderAtLeast_polyMult hPQ m hmPQ
      omega
    · exact absurd rfl hm
  exact le_antisymm hle hge

theorem polyMult_C {σ : Type*} (f : σ → ℂ) {c : ℂ} (hc : c ≠ 0) :
    polyMult f (MvPolynomial.C c) = 0 :=
  (polyMult_eq_zero_iff (MvPolynomial.C_ne_zero.mpr hc)).mpr (by simpa using hc)

theorem polyMult_C_mul {σ : Type*} (f : σ → ℂ) {c : ℂ} (hc : c ≠ 0)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    polyMult f (MvPolynomial.C c * P) = polyMult f P := by
  rw [polyMult_mul (MvPolynomial.C_ne_zero.mpr hc) hP, polyMult_C f hc, zero_add]

theorem polyMult_pow {σ : Type*} (f : σ → ℂ) {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (r : ℕ) :
    polyMult f (P ^ r) = r * polyMult f P := by
  induction r with
  | zero =>
    rw [pow_zero, zero_mul]
    exact (polyMult_eq_zero_iff one_ne_zero).mpr (by simp)
  | succ r ih =>
    rw [pow_succ, polyMult_mul (pow_ne_zero r hP) hP, ih]
    ring

/-! ## 3. Restriction to an affine line -/

/-- Univariate polynomial `s ↦ P(f - s • g)` along an affine line. -/
def lineRestrict {σ : Type*} (f g : σ → ℂ) (P : MvPolynomial σ ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (f i) - Polynomial.C (g i) * Polynomial.X) P

lemma lineRestrict_eq_aeval_translate {σ : Type*} (f g : σ → ℂ) (P : MvPolynomial σ ℂ) :
    lineRestrict f g P =
      MvPolynomial.aeval (fun i => -(Polynomial.C (g i) * Polynomial.X)) (translatePoly f P) := by
  have hcomp :
      (MvPolynomial.aeval (fun i => -(Polynomial.C (g i) * Polynomial.X))).comp (translatePoly f) =
        MvPolynomial.aeval (fun i => Polynomial.C (f i) - Polynomial.C (g i) * Polynomial.X) := by
    ext i
    simp [translatePoly, sub_eq_add_neg, add_comm]
  exact (AlgHom.congr_fun hcomp P).symm

lemma X_pow_dvd_lineRestrict {σ : Type*} {f g : σ → ℂ} {k : ℕ} {P : MvPolynomial σ ℂ}
    (h : HasOrderAtLeast f k P) :
    Polynomial.X ^ k ∣ lineRestrict f g P := by
  rw [lineRestrict_eq_aeval_translate, (translatePoly f P).as_sum, map_sum]
  refine Finset.dvd_sum fun m hm => ?_
  have hmk : k ≤ m.degree := h m hm
  rw [MvPolynomial.aeval_monomial]
  have hdvd : Polynomial.X ^ m.degree ∣
      m.prod (fun i e => (-(Polynomial.C (g i) * Polynomial.X)) ^ e) := by
    have hprod : m.prod (fun i e => (-(Polynomial.C (g i) * Polynomial.X)) ^ e) =
        (m.prod (fun i e => (-Polynomial.C (g i)) ^ e)) * Polynomial.X ^ m.degree := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow]
      ring
    rw [hprod]
    exact dvd_mul_left _ _
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow Polynomial.X hmk) hdvd) _

/-- Restricting a polynomial `P` to an affine line `s ↦ f - s • g` cannot decrease its order of
vanishing at `s = 0` below `mult_f P`. -/
theorem polyMult_le_rootMultiplicity_line {σ : Type*} {f g : σ → ℂ} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) (hne : lineRestrict f g P ≠ 0) :
    polyMult f P ≤ (lineRestrict f g P).rootMultiplicity 0 := by
  rw [Polynomial.le_rootMultiplicity_iff hne]
  simpa using X_pow_dvd_lineRestrict (g := g) (hasOrderAtLeast_polyMult hP)

/-- Shifted pencil form: `ord_{λ = λ₀} P(F - λ G) ≥ mult_{F - λ₀ G} P`. -/
theorem polyMult_le_rootMultiplicity_pencil {σ : Type*} {F G : σ → ℂ} {P : MvPolynomial σ ℂ}
    (lam0 : ℂ) (hP : P ≠ 0) (hne : lineRestrict F G P ≠ 0) :
    polyMult (F - lam0 • G) P ≤ (lineRestrict F G P).rootMultiplicity lam0 := by
  have hcomp : (lineRestrict F G P).comp (Polynomial.X + Polynomial.C lam0) =
      lineRestrict (F - lam0 • G) G P := by
    clear hP hne
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp [lineRestrict]
    | add p q hp hq =>
      simp only [lineRestrict, map_add, Polynomial.add_comp] at hp hq ⊢
      rw [hp, hq]
    | mul_X p i hp =>
      simp only [lineRestrict, map_mul, MvPolynomial.aeval_X, Polynomial.mul_comp,
        Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hp ⊢
      rw [hp]
      simp only [map_sub, map_mul]
      ring
  have hdvd : Polynomial.X ^ polyMult (F - lam0 • G) P ∣
      (lineRestrict F G P).comp (Polynomial.X + Polynomial.C lam0) := by
    rw [hcomp]
    exact X_pow_dvd_lineRestrict (hasOrderAtLeast_polyMult hP)
  rw [Polynomial.le_rootMultiplicity_iff hne]
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q.comp (Polynomial.X - Polynomial.C lam0), ?_⟩
  have hsub := congr_arg (fun r => r.comp (Polynomial.X - Polynomial.C lam0)) hq
  simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.mul_comp, Polynomial.pow_comp] at hsub
  have hcancel : Polynomial.X - Polynomial.C lam0 + Polynomial.C lam0 = Polynomial.X := by ring
  rw [hcancel, Polynomial.comp_X] at hsub
  exact hsub

/-! ## 4. Basis completion helper and determinant multiplicity ≥ corank -/

/-- Given a subspace `K ≤ (Fin N → ℂ)` of dimension `c`, construct a basis `b` of `Fin N → ℂ`
whose first `c` vectors lie in `K` (and span `K`). -/
lemma exists_basis_adapted_to_submodule {N c : ℕ} (K : Submodule ℂ (Fin N → ℂ))
    (hK : Module.finrank ℂ K = c) :
    ∃ (b : Module.Basis (Fin N) ℂ (Fin N → ℂ)),
      (∀ i : Fin N, i.val < c → b i ∈ K) ∧
      (∀ v ∈ K, ∀ i : Fin N, c ≤ i.val → b.repr v i = 0) := by
  classical
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  have hc_le : c ≤ N := calc
    c = Module.finrank ℂ K := hK.symm
    _ ≤ Module.finrank ℂ (Fin N → ℂ) := Submodule.finrank_le K
    _ = N := Module.finrank_fin_fun ℂ
  have hdimL : Module.finrank ℂ L = N - c := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hKL
    rw [Module.finrank_fin_fun, hK] at hsum
    omega
  let bK : Module.Basis (Fin c) ℂ K := (Module.finBasis ℂ K).reindex (finCongr hK)
  let bL : Module.Basis (Fin (N - c)) ℂ L := (Module.finBasis ℂ L).reindex (finCongr hdimL)
  let eKL : (↥K × ↥L) ≃ₗ[ℂ] (Fin N → ℂ) := Submodule.prodEquivOfIsCompl K L hKL
  let bProd : Module.Basis (Fin c ⊕ Fin (N - c)) ℂ (Fin N → ℂ) := (bK.prod bL).map eKL
  let eIdx : Fin c ⊕ Fin (N - c) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hc_le))
  let b : Module.Basis (Fin N) ℂ (Fin N → ℂ) := bProd.reindex eIdx
  refine ⟨b, ?_, ?_⟩
  · intro i hi
    have hsymm : eIdx.symm i = Sum.inl ⟨i.val, hi⟩ := by
      apply eIdx.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [eIdx]
    have hbi : b i = (bK ⟨i.val, hi⟩ : Fin N → ℂ) := by
      simp only [b, Module.Basis.reindex_apply, hsymm, bProd, Module.Basis.map_apply,
        Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl]
      change (bK ⟨i.val, hi⟩ : Fin N → ℂ) + (0 : Fin N → ℂ) = _
      exact add_zero _
    rw [hbi]
    exact (bK ⟨i.val, hi⟩).2
  · intro v hv i hi
    have hsymm : eIdx.symm i = Sum.inr ⟨i.val - c, by omega⟩ := by
      apply eIdx.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [eIdx]
      omega
    have heKL : eKL.symm v = (⟨v, hv⟩, 0) := by
      apply eKL.injective
      rw [LinearEquiv.apply_symm_apply]
      change v = v + (0 : Fin N → ℂ)
      exact (add_zero v).symm
    simp [b, Module.Basis.repr_reindex, hsymm, bProd, Module.Basis.map_repr, heKL]

/-- For any square polynomial matrix `D(u)` with `det D ≠ 0` and any point `f`,
`mult_f (det D) ≥ corank D(f)`. -/
theorem polyMult_det_ge_corank {σ : Type*} {N : ℕ}
    (D : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ)) (f : σ → ℂ)
    (hdet : D.det ≠ 0) :
    N - (D.map (MvPolynomial.eval f)).rank ≤ polyMult f D.det := by
  classical
  let M : Matrix (Fin N) (Fin N) ℂ := D.map (MvPolynomial.eval f)
  let c : ℕ := N - M.rank
  let K : Submodule ℂ (Fin N → ℂ) := LinearMap.ker Mᵀ.mulVecLin
  have hrank_le : M.rank ≤ N := by
    calc M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := (Matrix.finrank_range_mulVecLin M).symm
    _ ≤ Module.finrank ℂ (Fin N → ℂ) := Submodule.finrank_le _
    _ = N := Module.finrank_fin_fun ℂ
  have hdimK : Module.finrank ℂ K = c := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    have hfin : Module.finrank ℂ (Fin N → ℂ) = N := Module.finrank_fin_fun ℂ
    have hrange : Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
      rw [Matrix.finrank_range_mulVecLin]
      exact Matrix.rank_transpose M
    rw [hfin, hrange] at hrn
    change M.rank + Module.finrank ℂ K = N at hrn
    dsimp only [c]
    omega
  have hc_le : c ≤ N := Nat.sub_le N M.rank
  obtain ⟨bN, hbN_mem, _⟩ := exists_basis_adapted_to_submodule K hdimK
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => bN i j
  have hU_det_ne : U.det ≠ 0 := by
    have hU_eq : Uᵀ = (Pi.basisFun ℂ (Fin N)).toMatrix bN := by
      ext j i
      simp [U, Matrix.transpose_apply, Module.Basis.toMatrix_apply]
    have hunit : IsUnit ((Pi.basisFun ℂ (Fin N)).toMatrix bN) :=
      isUnit_iff_exists_inv.mpr ⟨bN.toMatrix (Pi.basisFun ℂ (Fin N)),
        Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
    rw [← Matrix.det_transpose, hU_eq]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hUM_zero : ∀ (i : Fin N), i.val < c → ∀ j : Fin N, (U * M) i j = 0 := by
    intro i hi j
    have hker : Mᵀ.mulVec (bN i) = 0 := LinearMap.mem_ker.mp (hbN_mem i hi)
    have hj := congr_fun hker j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    simp only [Matrix.mul_apply, U, Matrix.of_apply]
    simpa [mul_comm] using hj
  let D' : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ) := U.map MvPolynomial.C * D
  have hdet' : D'.det = MvPolynomial.C U.det * D.det := by
    rw [Matrix.det_mul]
    congr 1
    change (MvPolynomial.C.mapMatrix U).det = MvPolynomial.C U.det
    rw [← RingHom.map_det]
  have hdet'_ne : D'.det ≠ 0 := by
    rw [hdet']
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hU_det_ne) hdet
  rw [← polyMult_C_mul f hU_det_ne hdet, ← hdet', le_polyMult_iff hdet'_ne]
  change HasOrderAtLeast f c D'.det
  rw [Matrix.det_apply']
  refine HasOrderAtLeast.sum Finset.univ _ fun π _ => ?_
  have hsign_cast : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ ℂ) *
      ∏ i : Fin N, D' (π i) i = MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : ℂ) *
      ∏ i : Fin N, D' (π i) i := by
    simp
  rw [hsign_cast]
  refine HasOrderAtLeast.C_mul _ ?_
  let degBound : Fin N → ℕ := fun i => if (π i).val < c then 1 else 0
  have hsum_deg : ∑ i : Fin N, degBound i = c := by
    have hre : ∑ i : Fin N, degBound i = ∑ j : Fin N, (if j.val < c then 1 else 0) :=
      Equiv.sum_comp π (fun j : Fin N => if j.val < c then 1 else 0)
    rw [hre, Finset.sum_boole, Nat.cast_id]
    have hbij : (Finset.univ.filter (fun j : Fin N => j.val < c)).card =
        (Finset.univ : Finset (Fin c)).card :=
      Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hc_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [← hsum_deg]
  refine HasOrderAtLeast.prod Finset.univ degBound _ fun i _ => ?_
  simp only [degBound]
  split_ifs with hi
  · rw [hasOrderAtLeast_one_iff]
    have hmap : D'.map (MvPolynomial.eval f) = U * M := by
      simp only [D', M, Matrix.map_mul]
      congr 1
      ext a b
      simp
    have hev := congr_fun (congr_fun hmap (π i)) i
    simpa [Matrix.map_apply] using hev.trans (hUM_zero (π i) hi i)
  · exact hasOrderAtLeast_zero_order f _

/-! ## 5. Universal Macaulay Resultant structure, uniqueness, and unconditional `n=1`, `d=1` -/

lemma le_degreeOf_of_mem_support {σ : Type*} [DecidableEq σ] (v : σ) {p : MvPolynomial σ ℂ}
    {m : σ →₀ ℕ} (hm : m ∈ p.support) : m v ≤ MvPolynomial.degreeOf v p := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun d : σ →₀ ℕ => d v) hm

/-- Any unit in `MvPolynomial σ ℂ` is a nonzero constant polynomial. -/
lemma mvPoly_isUnit_iff_eq_C {σ : Type*} {p : MvPolynomial σ ℂ} :
    IsUnit p ↔ ∃ c : ℂ, c ≠ 0 ∧ p = MvPolynomial.C c := by
  classical
  constructor
  · intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hp_ne : p ≠ 0 := hu.ne_zero
    have hq_ne : q ≠ 0 := fun h => one_ne_zero (by rw [← hq, h, mul_zero])
    have hdeg0 : ∀ v : σ, MvPolynomial.degreeOf v p = 0 := by
      intro v
      have h1 := MvPolynomial.degreeOf_mul_eq (n := v) hp_ne hq_ne
      rw [hq, MvPolynomial.degreeOf_one] at h1
      omega
    have hpC : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simp [MvPolynomial.constantCoeff_eq]
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
        by_contra hne
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
        have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle : m v ≤ MvPolynomial.degreeOf v p :=
          le_degreeOf_of_mem_support v (MvPolynomial.mem_support_iff.mpr hne)
        rw [hdeg0 v] at hle
        omega
    have hc_ne : MvPolynomial.constantCoeff p ≠ 0 := fun h => hp_ne (by rw [hpC, h, map_zero])
    exact ⟨MvPolynomial.constantCoeff p, hc_ne, hpC⟩
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map MvPolynomial.C

/-- Every indeterminate `X i` is irreducible in `MvPolynomial σ ℂ`. -/
lemma mvPoly_irreducible_X {σ : Type*} (i : σ) :
    Irreducible (MvPolynomial.X i : MvPolynomial σ ℂ) := by
  classical
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c, _, hc⟩ := mvPoly_isUnit_iff_eq_C.mp hu
    have h0 := congr_arg (MvPolynomial.eval (0 : σ → ℂ)) hc
    have h1 := congr_arg (MvPolynomial.eval (fun _ : σ => (1 : ℂ))) hc
    simp at h0 h1
    rw [← h0] at h1
    exact one_ne_zero h1
  · have hdvd : p ∣ MvPolynomial.X i := ⟨q, hpq⟩
    obtain ⟨r, hr, hp | hp⟩ := MvPolynomial.dvd_X_iff_exists.mp hdvd
    · left; rw [hp]; exact hr.map MvPolynomial.C
    · right
      rw [hp, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc] at hpq
      have hq1 : MvPolynomial.C r * q = 1 := by
        have hmul : (MvPolynomial.X i : MvPolynomial σ ℂ) * (MvPolynomial.C r * q) =
            MvPolynomial.X i * 1 := by
          rw [mul_one, ← mul_assoc, mul_comm (MvPolynomial.X i), mul_assoc]
          exact hpq.symm
        exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hmul
      exact isUnit_iff_exists_inv'.mpr ⟨MvPolynomial.C r, hq1⟩

/-- The universal Macaulay resultant polynomial `Res ∈ ℂ[u_{i, α}]` for `n` homogeneous forms of
degree `d` in `n` variables (Canino–Flavi–Galuppi–Luan Theorem 2.1, Lemma 2.3, Def. 2.4). -/
structure MacaulayResultant (n d : ℕ) where
  poly : UnivRing n d
  isHomogeneous : poly.IsHomogeneous (n * d ^ (n - 1))
  irreducible : Irreducible poly
  eval_eq_zero_iff : ∀ f : CoeffIdx n d → ℂ,
    MvPolynomial.eval f poly = 0 ↔ HasNontrivialZero (coeffsToForms f)

lemma MacaulayResultant.ne_zero {n d : ℕ} (R : MacaulayResultant n d) : R.poly ≠ 0 :=
  R.irreducible.ne_zero

/-- Any nonzero homogeneous polynomial `P ∈ A` of degree `r * (n * d^(n-1))` whose zero locus is
contained in `{Res = 0}` must be a nonzero scalar multiple of `Res^r`. -/
theorem MacaulayResultant.eq_C_mul_pow_of_zeroLocus {n d r : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R : MacaulayResultant n d)
    {P : UnivRing n d} (hP_ne : P ≠ 0)
    (hP_hom : P.IsHomogeneous (r * (n * d ^ (n - 1))))
    (hzero : ∀ f : CoeffIdx n d → ℂ, MvPolynomial.eval f P = 0 → MvPolynomial.eval f R.poly = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ P = MvPolynomial.C c * R.poly ^ r := by
  have hrad : R.poly ∈ (Ideal.span {P}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro f hf
    rw [MvPolynomial.zeroLocus_span] at hf
    have hPf : MvPolynomial.eval f P = 0 := by simpa using hf P rfl
    simpa using hzero f hPf
  obtain ⟨k, hk⟩ := hrad
  rw [Ideal.mem_span_singleton] at hk
  have hprime : Prime R.poly := UniqueFactorizationMonoid.irreducible_iff_prime.mp R.irreducible
  obtain ⟨e, _, hassoc⟩ := (dvd_prime_pow hprime k).mp hk
  obtain ⟨u, hu⟩ := hassoc.symm
  obtain ⟨c, hc_ne, huC⟩ := mvPoly_isUnit_iff_eq_C.mp u.isUnit
  have hP_eq : P = MvPolynomial.C c * R.poly ^ e := by
    rw [← hu, huC, mul_comm]
  have hdeg_eq : r * (n * d ^ (n - 1)) = e * (n * d ^ (n - 1)) := by
    have hPe_hom : P.IsHomogeneous (e * (n * d ^ (n - 1))) := by
      rw [hP_eq, MvPolynomial.C_mul']
      have hpow : (R.poly ^ e).IsHomogeneous (e * (n * d ^ (n - 1))) := by
        simpa [mul_comm] using R.isHomogeneous.pow e
      exact (MvPolynomial.homogeneousSubmodule _ ℂ _).smul_mem c hpow
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP_ne
    have h1 := hP_hom (MvPolynomial.mem_support_iff.mp hm)
    have h2 := hPe_hom (MvPolynomial.mem_support_iff.mp hm)
    omega
  have hnd_pos : 0 < n * d ^ (n - 1) := Nat.mul_pos hn (Nat.pow_pos hd)
  have her : e = r := Nat.eq_of_mul_eq_mul_right hnd_pos hdeg_eq.symm
  exact ⟨c, hc_ne, her ▸ hP_eq⟩

/-- Any two `MacaulayResultant n d` differ by a nonzero complex scalar. -/
theorem MacaulayResultant.unique_up_to_scalar {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R₁ R₂ : MacaulayResultant n d) :
    ∃ c : ℂ, c ≠ 0 ∧ R₁.poly = MvPolynomial.C c * R₂.poly := by
  have h := R₂.eq_C_mul_pow_of_zeroLocus hn hd R₁.ne_zero (r := 1)
    (by simpa using R₁.isHomogeneous)
    (fun f hf => (R₂.eval_eq_zero_iff f).mpr ((R₁.eval_eq_zero_iff f).mp hf))
  simpa using h

theorem MacaulayResultant.polyMult_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R₁ R₂ : MacaulayResultant n d) (f : CoeffIdx n d → ℂ) :
    polyMult f R₁.poly = polyMult f R₂.poly := by
  obtain ⟨c, hc, heq⟩ := MacaulayResultant.unique_up_to_scalar hn hd R₁ R₂
  rw [heq, polyMult_C_mul f hc R₂.ne_zero]

/-! ### Unconditional Macaulay Resultant for `n = 1`, all `d ≥ 1` -/

/-- The unique degree-`d` monomial in 1 variable. -/
def monoIdxOne (d : ℕ) : MonoIdx 1 d :=
  ⟨fun _ => d, by simp⟩

lemma monoIdxOne_eq (d : ℕ) (α : MonoIdx 1 d) : α = monoIdxOne d := by
  ext i
  fin_cases i
  simpa [monoIdxOne] using α.2

/-- Unconditional universal Macaulay resultant for `n = 1` and any `d ≥ 1`: `Res(a x^d) = a`. -/
def macaulayResultant_n_one (d : ℕ) : MacaulayResultant 1 d where
  poly := MvPolynomial.X (0, monoIdxOne d)
  isHomogeneous := by simpa using MvPolynomial.isHomogeneous_X ℂ (0, monoIdxOne d)
  irreducible := mvPoly_irreducible_X (0, monoIdxOne d)
  eval_eq_zero_iff := fun f => by
    simp only [MvPolynomial.eval_X, HasNontrivialZero]
    constructor
    · intro h0
      refine ⟨fun _ => 1, fun h => one_ne_zero (congr_fun h 0), fun i => ?_⟩
      fin_cases i
      rw [coeffsToForms_linear_eval]
      have huniv : (Finset.univ : Finset (MonoIdx 1 d)) = {monoIdxOne d} := by
        ext α; simp [monoIdxOne_eq d α]
      rw [huniv, Finset.sum_singleton]
      change f (0, monoIdxOne d) * ∏ j : Fin 1, (1 : ℂ) ^ (monoIdxOne d).1 j = 0
      rw [h0, zero_mul]
    · rintro ⟨x, hx, hfx⟩
      have hx0 : x 0 ≠ 0 := by
        intro h0; apply hx; ext i; fin_cases i; exact h0
      have hf0 := hfx 0
      rw [coeffsToForms_linear_eval] at hf0
      have huniv : (Finset.univ : Finset (MonoIdx 1 d)) = {monoIdxOne d} := by
        ext α; simp [monoIdxOne_eq d α]
      rw [huniv, Finset.sum_singleton] at hf0
      simp only [monoIdxOne, Fin.prod_univ_one] at hf0
      exact (mul_eq_zero.mp hf0).resolve_right (pow_ne_zero d hx0)

/-! ### Unconditional Macaulay Resultant for `d = 1`, all `n ≥ 1` (`det M(u)`) -/

/-- Degree-1 monomial `x_j` in `n` variables. -/
def monoIdxLinear (n : ℕ) (j : Fin n) : MonoIdx n 1 :=
  ⟨fun k => if k = j then 1 else 0, by simp⟩

lemma monoIdxLinear_injective (n : ℕ) : Function.Injective (monoIdxLinear n) := by
  intro j₁ j₂ h
  have := congr_fun (congr_arg Subtype.val h) j₁
  simp [monoIdxLinear] at this
  exact this

lemma monoIdxLinear_surjective (n : ℕ) : Function.Surjective (monoIdxLinear n) := by
  intro α
  have hsum : ∑ k : Fin n, α.1 k = 1 := α.2
  have hex : ∃ j : Fin n, α.1 j ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hsum
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  ext k
  simp only [monoIdxLinear]
  have hle : α.1 j ≤ 1 := by
    calc α.1 j ≤ ∑ i, α.1 i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = 1 := hsum
  have hj1 : α.1 j = 1 := by omega
  split_ifs with hkj
  · subst hkj; exact hj1.symm
  · have hpair : α.1 k + α.1 j ≤ ∑ i, α.1 i := by
      have hsub : ({k, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      calc α.1 k + α.1 j = ∑ i ∈ ({k, j} : Finset (Fin n)), α.1 i := by
            rw [Finset.sum_pair hkj]
      _ ≤ ∑ i, α.1 i := Finset.sum_le_sum_of_subset hsub
    omega

/-- Coefficient matrix `M(f)` of an `n`-tuple of linear forms. -/
def linearCoeffMatrix {n : ℕ} (f : CoeffIdx n 1 → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => f (i, monoIdxLinear n j)

/-- Universal `n × n` matrix of indeterminates for `d = 1`. -/
def genericLinearMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (UnivRing n 1) :=
  Matrix.of fun i j => MvPolynomial.X (i, monoIdxLinear n j)

lemma eval_genericLinearMatrix_det {n : ℕ} (f : CoeffIdx n 1 → ℂ) :
    MvPolynomial.eval f (genericLinearMatrix n).det = (linearCoeffMatrix f).det := by
  rw [RingHom.map_det (MvPolynomial.eval f)]
  congr 1
  ext i j
  simp [genericLinearMatrix, linearCoeffMatrix]

lemma coeffsToForms_d_one_eval {n : ℕ} (f : CoeffIdx n 1 → ℂ) (x : Fin n → ℂ) (i : Fin n) :
    MvPolynomial.eval x (coeffsToForms f i) = (linearCoeffMatrix f).mulVec x i := by
  rw [coeffsToForms_linear_eval]
  let e : Fin n ≃ MonoIdx n 1 :=
    Equiv.ofBijective (monoIdxLinear n) ⟨monoIdxLinear_injective n, monoIdxLinear_surjective n⟩
  rw [← Equiv.sum_comp e]
  simp only [Matrix.mulVec, dotProduct, linearCoeffMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hej : e j = monoIdxLinear n j := rfl
  rw [hej]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp [monoIdxLinear]
  · intro k _ hkj; simp [monoIdxLinear, hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma prod_X_eq_monomial {σ ι : Type*} [DecidableEq σ] (s : Finset ι) (g : ι → σ) :
    ∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial σ ℂ) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Every monomial in `det (genericLinearMatrix n)` comes from a permutation `π : Perm (Fin n)`. -/
lemma support_genericLinearMatrix_det {n : ℕ} {m : CoeffIdx n 1 →₀ ℕ}
    (hm : m ∈ (genericLinearMatrix n).det.support) :
    ∃ π : Equiv.Perm (Fin n), m = ∑ i : Fin n, Finsupp.single (π i, monoIdxLinear n i) 1 := by
  rw [Matrix.det_apply'] at hm
  obtain ⟨π, _, hπ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hprod : ∏ i : Fin n, genericLinearMatrix n (π i) i =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (π i, monoIdxLinear n i) 1) (1 : ℂ) := by
    exact prod_X_eq_monomial Finset.univ (fun i => (π i, monoIdxLinear n i))
  have hterm : (((Equiv.Perm.sign π : ℤ) : UnivRing n 1) *
      ∏ i : Fin n, genericLinearMatrix n (π i) i) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (π i, monoIdxLinear n i) 1)
        ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    rw [hprod]
    have hcast : ((Equiv.Perm.sign π : ℤ) : UnivRing n 1) =
        MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : ℂ) := by simp
    rw [hcast, MvPolynomial.C_mul_monomial, mul_one]
  rw [hterm] at hπ
  exact ⟨π, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hπ)⟩

lemma coeff_genericLinearMatrix_det_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (genericLinearMatrix n).det.coeff (∑ i : Fin n, Finsupp.single (π i, monoIdxLinear n i) 1) = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
  rw [Matrix.det_apply', MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single π]
  · have hprod : ∏ i : Fin n, genericLinearMatrix n (π i) i =
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (π i, monoIdxLinear n i) 1) (1 : ℂ) :=
      prod_X_eq_monomial Finset.univ (fun i => (π i, monoIdxLinear n i))
    have hcast : ((Equiv.Perm.sign π : ℤ) : UnivRing n 1) =
        MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : ℂ) := by simp
    rw [hprod, hcast, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro σ _ hσ
    have hprod : ∏ i : Fin n, genericLinearMatrix n (σ i) i =
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (σ i, monoIdxLinear n i) 1) (1 : ℂ) :=
      prod_X_eq_monomial Finset.univ (fun i => (σ i, monoIdxLinear n i))
    have hcast : ((Equiv.Perm.sign σ : ℤ) : UnivRing n 1) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
    rw [hprod, hcast, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hne : ∑ i : Fin n, Finsupp.single (σ i, monoIdxLinear n i) 1 ≠
        ∑ i : Fin n, Finsupp.single (π i, monoIdxLinear n i) 1 := by
      intro heq
      apply hσ
      ext i
      have hi := DFunLike.congr_fun heq (σ i, monoIdxLinear n i)
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simp only [↓reduceIte] at hi
        rw [Finset.sum_eq_single i] at hi
        · split_ifs at hi with h
          exact congr_arg Fin.val (Prod.mk.inj h).1.symm
        · intro k _ hki
          have : (π k, monoIdxLinear n k) ≠ (σ i, monoIdxLinear n i) :=
            fun h => hki (monoIdxLinear_injective n (Prod.mk.inj h).2)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hki
        have : (σ k, monoIdxLinear n k) ≠ (σ i, monoIdxLinear n i) :=
          fun h => hki (monoIdxLinear_injective n (Prod.mk.inj h).2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ π) h

/-- Degree-1 helper: if `p * q` has degree `≤ 1` in `v` and `w` and never contains both `v` and `w`
in the same monomial, then `v` cannot appear in `p` while `w` appears in `q`. -/
lemma not_sep_vars_of_no_pair {σ : Type*} [DecidableEq σ]
    {p q : MvPolynomial σ ℂ} {v w : σ}
    (hdeg_v : ∀ m ∈ (p * q).support, m v ≤ 1)
    (hdeg_w : ∀ m ∈ (p * q).support, m w ≤ 1)
    (hno_pair : ∀ m ∈ (p * q).support, ¬ (1 ≤ m v ∧ 1 ≤ m w))
    (hpv : ∃ m ∈ p.support, 1 ≤ m v)
    (hqw : ∃ m ∈ q.support, 1 ≤ m w) : False := by
  have hp_ne : p ≠ 0 := by
    obtain ⟨m, hm, _⟩ := hpv; exact MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  have hq_ne : q ≠ 0 := by
    obtain ⟨m, hm, _⟩ := hqw; exact MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  have hdv_le : MvPolynomial.degreeOf v (p * q) ≤ 1 := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun m hm => hdeg_v m hm
  have hdw_le : MvPolynomial.degreeOf w (p * q) ≤ 1 := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun m hm => hdeg_w m hm
  have hpv1 : 1 ≤ MvPolynomial.degreeOf v p := by
    obtain ⟨m, hm, hmv⟩ := hpv; exact le_trans hmv (le_degreeOf_of_mem_support v hm)
  have hqw1 : 1 ≤ MvPolynomial.degreeOf w q := by
    obtain ⟨m, hm, hmw⟩ := hqw; exact le_trans hmw (le_degreeOf_of_mem_support w hm)
  have hmul_v := MvPolynomial.degreeOf_mul_eq (n := v) hp_ne hq_ne
  have hmul_w := MvPolynomial.degreeOf_mul_eq (n := w) hp_ne hq_ne
  have hqv0 : MvPolynomial.degreeOf v q = 0 := by omega
  have hpw0 : MvPolynomial.degreeOf w p = 0 := by omega
  have hvw : v ≠ w := by rintro rfl; omega
  let p₁ : MvPolynomial σ ℂ :=
    ∑ m ∈ p.support.filter (fun m => m v = 1),
      MvPolynomial.monomial (m - Finsupp.single v 1) (p.coeff m)
  let q₁ : MvPolynomial σ ℂ :=
    ∑ m ∈ q.support.filter (fun m => m w = 1),
      MvPolynomial.monomial (m - Finsupp.single w 1) (q.coeff m)
  have hp₁_ne : p₁ ≠ 0 := by
    obtain ⟨m, hm, hmv⟩ := hpv
    have hmv1 : m v = 1 := by have := le_degreeOf_of_mem_support v hm; omega
    intro h0
    have hc := congr_arg (fun r => r.coeff (m - Finsupp.single v 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    dsimp only [p₁] at hc
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hc
    · simp only [MvPolynomial.coeff_monomial] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc
    · intro m' hm' hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hne
      have hm'1 : m' v = 1 := (Finset.mem_filter.mp hm').2
      ext x
      have hx := DFunLike.congr_fun heq x
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hx
      by_cases hxv : x = v
      · subst hxv; omega
      · simpa [Ne.symm hxv] using hx
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, hmv1⟩) h
  have hq₁_ne : q₁ ≠ 0 := by
    obtain ⟨m, hm, hmw⟩ := hqw
    have hmw1 : m w = 1 := by have := le_degreeOf_of_mem_support w hm; omega
    intro h0
    have hc := congr_arg (fun r => r.coeff (m - Finsupp.single w 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    dsimp only [q₁] at hc
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hc
    · simp only [MvPolynomial.coeff_monomial] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc
    · intro m' hm' hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hne
      have hm'1 : m' w = 1 := (Finset.mem_filter.mp hm').2
      ext x
      have hx := DFunLike.congr_fun heq x
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hx
      by_cases hxw : x = w
      · subst hxw; omega
      · simpa [Ne.symm hxw] using hx
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, hmw1⟩) h
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hp₁_ne hq₁_ne)
  let mvw : σ →₀ ℕ := s + Finsupp.single v 1 + Finsupp.single w 1
  have hcoeff_p₁ : ∀ a : σ →₀ ℕ, p₁.coeff a =
      if a v = 0 then p.coeff (a + Finsupp.single v 1) else 0 := by
    intro a
    dsimp only [p₁]
    rw [MvPolynomial.coeff_sum]
    split_ifs with hav
    · by_cases hmem : a + Finsupp.single v 1 ∈ p.support
      · have hv1 : (a + Finsupp.single v 1 : σ →₀ ℕ) v = 1 := by
          rw [Finsupp.add_apply, Finsupp.single_eq_same, hav, zero_add]
        rw [Finset.sum_eq_single (a + Finsupp.single v 1)]
        · have hsub : a + Finsupp.single v 1 - Finsupp.single v 1 = a := by
            ext x; simp
          rw [MvPolynomial.coeff_monomial, ite_eq_left hsub]
        · intro m' hm' hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          apply hne
          have hm'1 : m' v = 1 := (Finset.mem_filter.mp hm').2
          ext x
          have hx := DFunLike.congr_fun heq x
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
          by_cases hxv : x = v
          · subst hxv; rw [ite_eq_left rfl] at hx; simp only [↓reduceIte]; omega
          · simpa [Ne.symm hxv] using hx
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hv1⟩) h
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hmem
        have hm'1 : m' v = 1 := (Finset.mem_filter.mp hm').2
        have hmeq : a + Finsupp.single v 1 = m' := by
          ext x
          have hx := DFunLike.congr_fun heq x
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
          by_cases hxv : x = v
          · subst hxv; rw [ite_eq_left rfl] at hx ⊢; omega
          · simpa [Ne.symm hxv] using hx.symm
        rw [hmeq]
        exact (Finset.mem_filter.mp hm').1
    · refine Finset.sum_eq_zero fun m' hm' => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hm'1 : m' v = 1 := (Finset.mem_filter.mp hm').2
      have hxv := DFunLike.congr_fun heq v
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hm'1, Nat.sub_self] at hxv
      exact hav hxv.symm
  have hcoeff_q₁ : ∀ b : σ →₀ ℕ, q₁.coeff b =
      if b w = 0 then q.coeff (b + Finsupp.single w 1) else 0 := by
    intro b
    dsimp only [q₁]
    rw [MvPolynomial.coeff_sum]
    split_ifs with hbw
    · by_cases hmem : b + Finsupp.single w 1 ∈ q.support
      · have hw1 : (b + Finsupp.single w 1 : σ →₀ ℕ) w = 1 := by
          rw [Finsupp.add_apply, Finsupp.single_eq_same, hbw, zero_add]
        rw [Finset.sum_eq_single (b + Finsupp.single w 1)]
        · have hsub : b + Finsupp.single w 1 - Finsupp.single w 1 = b := by
            ext x; simp
          rw [MvPolynomial.coeff_monomial, ite_eq_left hsub]
        · intro m' hm' hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          apply hne
          have hm'1 : m' w = 1 := (Finset.mem_filter.mp hm').2
          ext x
          have hx := DFunLike.congr_fun heq x
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
          by_cases hxw : x = w
          · subst hxw; rw [ite_eq_left rfl] at hx; simp only [↓reduceIte]; omega
          · simpa [Ne.symm hxw] using hx
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hw1⟩) h
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hmem
        have hm'1 : m' w = 1 := (Finset.mem_filter.mp hm').2
        have hmeq : b + Finsupp.single w 1 = m' := by
          ext x
          have hx := DFunLike.congr_fun heq x
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
          by_cases hxw : x = w
          · subst hxw; rw [ite_eq_left rfl] at hx ⊢; omega
          · simpa [Ne.symm hxw] using hx.symm
        rw [hmeq]
        exact (Finset.mem_filter.mp hm').1
    · refine Finset.sum_eq_zero fun m' hm' => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hm'1 : m' w = 1 := (Finset.mem_filter.mp hm').2
      have hxw := DFunLike.congr_fun heq w
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hm'1, Nat.sub_self] at hxw
      exact hbw hxw.symm
  have hsv0 : s v = 0 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    have ha0 : a v = 0 := by
      by_contra hne
      have := hcoeff_p₁ a; rw [ite_eq_right hne] at this
      exact MvPolynomial.mem_support_iff.mp ha this
    have hb0 : b v = 0 := by
      by_contra hne
      have := hcoeff_q₁ b
      by_cases hbw : b w = 0
      · rw [ite_eq_left hbw] at this
        have hsup : b + Finsupp.single w 1 ∈ q.support :=
          MvPolynomial.mem_support_iff.mpr (this ▸ MvPolynomial.mem_support_iff.mp hb)
        have hle := le_degreeOf_of_mem_support v hsup
        rw [hqv0] at hle
        rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hvw), add_zero] at hle
        omega
      · rw [ite_eq_right hbw] at this
        exact MvPolynomial.mem_support_iff.mp hb this
    simp [ha0, hb0]
  have hsw0 : s w = 0 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    have hb0 : b w = 0 := by
      by_contra hne
      have := hcoeff_q₁ b; rw [ite_eq_right hne] at this
      exact MvPolynomial.mem_support_iff.mp hb this
    have ha0 : a w = 0 := by
      by_contra hne
      have := hcoeff_p₁ a
      by_cases hav : a v = 0
      · rw [ite_eq_left hav] at this
        have hsup : a + Finsupp.single v 1 ∈ p.support :=
          MvPolynomial.mem_support_iff.mpr (this ▸ MvPolynomial.mem_support_iff.mp ha)
        have hle := le_degreeOf_of_mem_support w hsup
        rw [hpw0] at hle
        rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hvw, add_zero] at hle
        omega
      · rw [ite_eq_right hav] at this
        exact MvPolynomial.mem_support_iff.mp ha this
    simp [ha0, hb0]
  have hcoeff_eq : (p * q).coeff mvw = (p₁ * q₁).coeff s := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_bij_ne_zero
      (fun y _ _ => (y.1 + Finsupp.single v 1, y.2 + Finsupp.single w 1))
      (fun y hy _ => by
        rw [Finset.mem_antidiagonal] at hy ⊢
        calc y.1 + Finsupp.single v 1 + (y.2 + Finsupp.single w 1)
            = (y.1 + y.2) + Finsupp.single v 1 + Finsupp.single w 1 := by abel
        _ = mvw := by rw [hy])
      (fun y₁ _ _ y₂ _ _ h => by
        exact Prod.ext (add_right_cancel (congr_arg Prod.fst h))
          (add_right_cancel (congr_arg Prod.snd h)))
      (fun x hx hxne => by
        have hx1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxne)
        have hx2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxne)
        have hx2v : x.2 v = 0 := by have := le_degreeOf_of_mem_support v hx2; omega
        have hx1w : x.1 w = 0 := by have := le_degreeOf_of_mem_support w hx1; omega
        have hsum := Finset.mem_antidiagonal.mp hx
        have hx1v : x.1 v = 1 := by
          have := DFunLike.congr_fun hsum v
          simp only [Finsupp.add_apply, mvw, Finsupp.single_apply, hsv0, hx2v,
            ↓reduceIte, ite_eq_right (Ne.symm hvw)] at this
          omega
        have hx2w : x.2 w = 1 := by
          have := DFunLike.congr_fun hsum w
          simp only [Finsupp.add_apply, mvw, Finsupp.single_apply, hsw0, hx1w,
            ↓reduceIte, ite_eq_right hvw] at this
          omega
        let y : (σ →₀ ℕ) × (σ →₀ ℕ) := (x.1 - Finsupp.single v 1, x.2 - Finsupp.single w 1)
        have hy1_add : y.1 + Finsupp.single v 1 = x.1 := by
          ext z; simp only [y, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hzv : z = v
          · subst hzv; rw [ite_eq_left rfl, hx1v]
          · rw [ite_eq_right (Ne.symm hzv)]; omega
        have hy2_add : y.2 + Finsupp.single w 1 = x.2 := by
          ext z; simp only [y, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hzw : z = w
          · subst hzw; rw [ite_eq_left rfl, hx2w]
          · rw [ite_eq_right (Ne.symm hzw)]; omega
        have hy_mem : y ∈ Finset.antidiagonal s := by
          rw [Finset.mem_antidiagonal]
          apply add_right_cancel (b := Finsupp.single v 1 + Finsupp.single w 1)
          calc y.1 + y.2 + (Finsupp.single v 1 + Finsupp.single w 1)
              = (y.1 + Finsupp.single v 1) + (y.2 + Finsupp.single w 1) := by abel
          _ = x.1 + x.2 := by rw [hy1_add, hy2_add]
          _ = mvw := hsum
          _ = s + (Finsupp.single v 1 + Finsupp.single w 1) := by simp [mvw, add_assoc]
        have hy1v : y.1 v = 0 := by simp [y, hx1v]
        have hy2w : y.2 w = 0 := by simp [y, hx2w]
        refine ⟨y, hy_mem, ?_, Prod.ext hy1_add hy2_add⟩
        rw [hcoeff_p₁, ite_eq_left hy1v, hcoeff_q₁, ite_eq_left hy2w, hy1_add, hy2_add]
        exact hxne)
      (fun y hy _ => by
        have hy1v : y.1 v = 0 := by
          have := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hy) v
          simp only [Finsupp.add_apply, hsv0] at this; omega
        have hy2w : y.2 w = 0 := by
          have := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hy) w
          simp only [Finsupp.add_apply, hsw0] at this; omega
        rw [hcoeff_p₁, ite_eq_left hy1v, hcoeff_q₁, ite_eq_left hy2w])
  have hmvw_mem : mvw ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact MvPolynomial.mem_support_iff.mp hs
  apply hno_pair mvw hmvw_mem
  simp [mvw, hsv0, hsw0, hvw, Ne.symm hvw]

/-- The determinant of the generic `n × n` matrix of indeterminates is irreducible over `ℂ`
for every `n ≥ 1`. -/
theorem irreducible_genericLinearMatrix_det {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (genericLinearMatrix n).det := by
  have hdet_ne : (genericLinearMatrix n).det ≠ 0 := by
    intro h0
    let idf : CoeffIdx n 1 → ℂ := fun ⟨i, α⟩ => if α = monoIdxLinear n i then 1 else 0
    have hev := congr_arg (MvPolynomial.eval idf) h0
    rw [eval_genericLinearMatrix_det, map_zero] at hev
    have hmat : linearCoeffMatrix idf = 1 := by
      ext i j
      simp only [linearCoeffMatrix, Matrix.of_apply, idf, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : monoIdxLinear n j ≠ monoIdxLinear n i :=
          fun h => hij (monoIdxLinear_injective n h).symm
        simp [hij, hne]
    rw [hmat, Matrix.det_one] at hev
    exact one_ne_zero hev
  have hnot_unit : ¬ IsUnit (genericLinearMatrix n).det := by
    intro hu
    have hev := hu.map (MvPolynomial.eval (0 : CoeffIdx n 1 → ℂ))
    rw [eval_genericLinearMatrix_det] at hev
    have hmat : linearCoeffMatrix (0 : CoeffIdx n 1 → ℂ) = 0 := by ext i j; rfl
    rw [hmat] at hev
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Matrix.det_zero] at hev
    exact not_isUnit_zero hev
  refine ⟨hnot_unit, fun p q hpq => ?_⟩
  have hp_ne : p ≠ 0 := fun h => hdet_ne (by rw [hpq, h, zero_mul])
  have hq_ne : q ≠ 0 := fun h => hdet_ne (by rw [hpq, h, mul_zero])
  have isUnit_of_all_deg_zero : ∀ r : UnivRing n 1, r ≠ 0 →
      (∀ v : CoeffIdx n 1, ¬ ∃ m ∈ r.support, 1 ≤ m v) → IsUnit r := by
    intro r hr hall
    apply mvPoly_isUnit_iff_eq_C.mpr
    have hrC : r = MvPolynomial.C (MvPolynomial.constantCoeff r) := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simp [MvPolynomial.constantCoeff_eq]
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
        by_contra hne
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
        exact hall v ⟨m, MvPolynomial.mem_support_iff.mpr hne,
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)⟩
    exact ⟨MvPolynomial.constantCoeff r, fun h => hr (by rw [hrC, h, map_zero]), hrC⟩
  by_contra hneither
  push Not at hneither
  obtain ⟨hp_nu, hq_nu⟩ := hneither
  have hex_p : ∃ v : CoeffIdx n 1, ∃ m ∈ p.support, 1 ≤ m v := by
    by_contra hall; push Not at hall
    exact hp_nu (isUnit_of_all_deg_zero p hp_ne fun v ⟨m, hm, h1⟩ => by have := hall v m hm; omega)
  have hex_q : ∃ w : CoeffIdx n 1, ∃ m ∈ q.support, 1 ≤ m w := by
    by_contra hall; push Not at hall
    exact hq_nu (isUnit_of_all_deg_zero q hq_ne fun w ⟨m, hm, h1⟩ => by have := hall w m hm; omega)
  obtain ⟨⟨i₁, α₁⟩, hpv⟩ := hex_p
  obtain ⟨⟨i₂, α₂⟩, hqw⟩ := hex_q
  obtain ⟨j₁, rfl⟩ := monoIdxLinear_surjective n α₁
  obtain ⟨j₂, rfl⟩ := monoIdxLinear_surjective n α₂
  have hdeg_le_one : ∀ v : CoeffIdx n 1, ∀ m ∈ (p * q).support, m v ≤ 1 := by
    intro ⟨i, α⟩ m hm
    rw [← hpq] at hm
    obtain ⟨π, rfl⟩ := support_genericLinearMatrix_det hm
    obtain ⟨j, rfl⟩ := monoIdxLinear_surjective n α
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · split_ifs <;> omega
    · intro k _ hkj
      have hne : (π k, monoIdxLinear n k) ≠ (i, monoIdxLinear n j) :=
        fun h => hkj (monoIdxLinear_injective n (Prod.mk.inj h).2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hno_same_row : ∀ (i j a : Fin n), j ≠ a →
      ∀ m ∈ (p * q).support,
        ¬ (1 ≤ m (i, monoIdxLinear n j) ∧ 1 ≤ m (i, monoIdxLinear n a)) := by
    intro i j a hja m hm ⟨h1, h2⟩
    rw [← hpq] at hm
    obtain ⟨π, rfl⟩ := support_genericLinearMatrix_det hm
    have heval : ∀ c : Fin n, (∑ k : Fin n, Finsupp.single (π k, monoIdxLinear n k) 1)
        (i, monoIdxLinear n c) = if π c = i then 1 else 0 := by
      intro c
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single c]
      · by_cases h : π c = i
        · simp [h]
        · have hne : (π c, monoIdxLinear n c) ≠ (i, monoIdxLinear n c) :=
            fun he => h (Prod.mk.inj he).1
          simp [h, hne]
      · intro k _ hkc
        have hne : (π k, monoIdxLinear n k) ≠ (i, monoIdxLinear n c) :=
          fun he => hkc (monoIdxLinear_injective n (Prod.mk.inj he).2)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [heval j] at h1
    rw [heval a] at h2
    split_ifs at h1 h2 with h1' h2'
    · exact hja (π.injective (h1'.trans h2'.symm))
    all_goals omega
  have hno_same_col : ∀ (i k j : Fin n), i ≠ k →
      ∀ m ∈ (p * q).support,
        ¬ (1 ≤ m (i, monoIdxLinear n j) ∧ 1 ≤ m (k, monoIdxLinear n j)) := by
    intro i k j hik m hm ⟨h1, h2⟩
    rw [← hpq] at hm
    obtain ⟨π, rfl⟩ := support_genericLinearMatrix_det hm
    have heval : ∀ r : Fin n, (∑ t : Fin n, Finsupp.single (π t, monoIdxLinear n t) 1)
        (r, monoIdxLinear n j) = if π j = r then 1 else 0 := by
      intro r
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single j]
      · by_cases h : π j = r
        · simp [h]
        · have hne : (π j, monoIdxLinear n j) ≠ (r, monoIdxLinear n j) :=
            fun he => h (Prod.mk.inj he).1
          simp [h, hne]
      · intro t _ htj
        have hne : (π t, monoIdxLinear n t) ≠ (r, monoIdxLinear n j) :=
          fun he => htj (monoIdxLinear_injective n (Prod.mk.inj he).2)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [heval i] at h1
    rw [heval k] at h2
    split_ifs at h1 h2 with h1' h2'
    · exact hik (h1'.symm.trans h2')
    all_goals omega
  let u : CoeffIdx n 1 := (i₁, monoIdxLinear n j₂)
  have hu_in_pq : ∃ m ∈ (p * q).support, 1 ≤ m u := by
    let π : Equiv.Perm (Fin n) := Equiv.swap j₂ i₁
    let m : CoeffIdx n 1 →₀ ℕ := ∑ k : Fin n, Finsupp.single (π k, monoIdxLinear n k) 1
    refine ⟨m, ?_, ?_⟩
    · rw [← hpq, MvPolynomial.mem_support_iff, coeff_genericLinearMatrix_det_perm π]
      exact Int.cast_ne_zero.mpr (Equiv.Perm.sign π).ne_zero
    · simp only [m, u, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single j₂]
      · have hπ : π j₂ = i₁ := Equiv.swap_apply_left j₂ i₁
        simp [hπ]
      · intro k _ hkj
        have hne : (π k, monoIdxLinear n k) ≠ (i₁, monoIdxLinear n j₂) :=
          fun h => hkj (monoIdxLinear_injective n (Prod.mk.inj h).2)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₂) h
  have hu_split : (∃ m ∈ p.support, 1 ≤ m u) ∨ (∃ m ∈ q.support, 1 ≤ m u) := by
    obtain ⟨m, hm, hmu⟩ := hu_in_pq
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    simp only [Finsupp.add_apply] at hmu
    by_cases hau : 1 ≤ a u
    · exact Or.inl ⟨a, ha, hau⟩
    · exact Or.inr ⟨b, hb, by omega⟩
  have hno_same_var : ∀ v : CoeffIdx n 1,
      (∃ m ∈ p.support, 1 ≤ m v) → (∃ m ∈ q.support, 1 ≤ m v) → False := by
    intro v ⟨a, ha, hav⟩ ⟨b, hb, hbv⟩
    have h1 : 1 ≤ MvPolynomial.degreeOf v p := le_trans hav (le_degreeOf_of_mem_support v ha)
    have h2 : 1 ≤ MvPolynomial.degreeOf v q := le_trans hbv (le_degreeOf_of_mem_support v hb)
    have hmul := MvPolynomial.degreeOf_mul_eq (n := v) hp_ne hq_ne
    have hle1 : MvPolynomial.degreeOf v (p * q) ≤ 1 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun m hm => hdeg_le_one v m hm
    omega
  rcases hu_split with hup | huq
  · by_cases hi : i₁ = i₂
    · subst hi; exact hno_same_var u hup hqw
    · exact not_sep_vars_of_no_pair (hdeg_le_one u) (hdeg_le_one (i₂, monoIdxLinear n j₂))
        (hno_same_col i₁ i₂ j₂ hi) hup hqw
  · by_cases hj : j₁ = j₂
    · subst hj; exact hno_same_var u hpv huq
    · exact not_sep_vars_of_no_pair (hdeg_le_one (i₁, monoIdxLinear n j₁)) (hdeg_le_one u)
        (hno_same_row i₁ j₁ j₂ hj) hpv huq

/-- Unconditional universal Macaulay resultant for `d = 1` and any `n ≥ 1`: `Res(f) = det M(f)`. -/
def macaulayResultant_d_one (n : ℕ) (hn : 1 ≤ n) : MacaulayResultant n 1 where
  poly := (genericLinearMatrix n).det
  isHomogeneous := by
    have hdeg : n * 1 ^ (n - 1) = n := by simp
    rw [hdeg, Matrix.det_apply']
    refine (MvPolynomial.homogeneousSubmodule (CoeffIdx n 1) ℂ n).sum_mem fun π _ => ?_
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have hprod : (∏ i : Fin n, genericLinearMatrix n (π i) i).IsHomogeneous n := by
      have h := MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i : Fin n => genericLinearMatrix n (π i) i) (fun _ => 1) fun i _ =>
          MvPolynomial.isHomogeneous_X ℂ (π i, monoIdxLinear n i)
      simpa using h
    have hcast : (((Equiv.Perm.sign π : ℤ) : UnivRing n 1) *
        ∏ i : Fin n, genericLinearMatrix n (π i) i) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) • ∏ i : Fin n, genericLinearMatrix n (π i) i := by
      simp [Algebra.smul_def]
    rw [hcast]
    exact (MvPolynomial.homogeneousSubmodule _ ℂ _).smul_mem _ hprod
  irreducible := irreducible_genericLinearMatrix_det hn
  eval_eq_zero_iff := fun f => by
    rw [eval_genericLinearMatrix_det]
    constructor
    · intro hdet0
      obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact ⟨x, hx, fun i => by rw [coeffsToForms_d_one_eval, hMx]; rfl⟩
    · rintro ⟨x, hx, hfx⟩
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨x, hx, ?_⟩
      ext i
      rw [← coeffsToForms_d_one_eval, hfx i]
      rfl

/-- Exact multiplicity formula for `d = 1`: `mult_f (det M) = corank M(f)`. -/
theorem polyMult_genericLinearMatrix_det_eq_corank {n : ℕ} (hn : 1 ≤ n) (f : CoeffIdx n 1 → ℂ) :
    polyMult f (genericLinearMatrix n).det = n - (linearCoeffMatrix f).rank := by
  classical
  have hdet_ne : (genericLinearMatrix n).det ≠ 0 := (macaulayResultant_d_one n hn).ne_zero
  have hge : n - (linearCoeffMatrix f).rank ≤ polyMult f (genericLinearMatrix n).det := by
    have h := polyMult_det_ge_corank (genericLinearMatrix n) f hdet_ne
    have hmap : (genericLinearMatrix n).map (MvPolynomial.eval f) = linearCoeffMatrix f := by
      ext i j; simp [genericLinearMatrix, linearCoeffMatrix]
    rwa [hmap] at h
  let M : Matrix (Fin n) (Fin n) ℂ := linearCoeffMatrix f
  let c : ℕ := n - M.rank
  let K : Submodule ℂ (Fin n → ℂ) := LinearMap.ker M.mulVecLin
  have hrank_le : M.rank ≤ n := by
    calc M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := (Matrix.finrank_range_mulVecLin M).symm
    _ ≤ Module.finrank ℂ (Fin n → ℂ) := Submodule.finrank_le _
    _ = n := Module.finrank_fin_fun ℂ
  have hdimK : Module.finrank ℂ K = c := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
    have hrange : Module.finrank ℂ (LinearMap.range M.mulVecLin) = M.rank := Matrix.finrank_range_mulVecLin M
    rw [hfin, hrange] at hrn
    change M.rank + Module.finrank ℂ K = n at hrn
    dsimp only [c]; omega
  have hc_le : c ≤ n := Nat.sub_le n M.rank
  obtain ⟨bDom, hbDom_mem, hbDom_zero⟩ := exists_basis_adapted_to_submodule K hdimK
  let Rsub : Submodule ℂ (Fin n → ℂ) := LinearMap.range M.mulVecLin
  obtain ⟨Rcomp, hRcompl⟩ := Submodule.exists_isCompl Rsub
  have hdimR : Module.finrank ℂ Rsub = n - c := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun, hdimK] at hrn
    change Module.finrank ℂ Rsub + c = n at hrn
    omega
  have hdimRcomp : Module.finrank ℂ Rcomp = c := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hRcompl
    rw [Module.finrank_fin_fun, hdimR] at hsum
    omega
  let bRcomp : Module.Basis (Fin c) ℂ Rcomp :=
    (Module.finBasis ℂ Rcomp).reindex (finCongr hdimRcomp)
  let imgVec : Fin (n - c) → Rsub :=
    fun j => ⟨M.mulVec (bDom ⟨c + j.val, by omega⟩), ⟨bDom ⟨c + j.val, by omega⟩, rfl⟩⟩
  have himg_lin : LinearIndependent ℂ imgVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv : (∑ j : Fin (n - c), g j • bDom ⟨c + j.val, by omega⟩) ∈ K := by
      rw [LinearMap.mem_ker, map_sum]
      have hg' := congr_arg Subtype.val hg
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
        imgVec] at hg'
      simpa [map_smul] using hg'
    intro j
    have hj_ge : c ≤ (⟨c + j.val, by omega⟩ : Fin n).val := Nat.le_add_right c j.val
    have h0 := hbDom_zero _ hv ⟨c + j.val, by omega⟩ hj_ge
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
    rw [Finset.sum_eq_single j] at h0
    · simpa using h0
    · intro k _ hkj
      have hne : (⟨c + k.val, by omega⟩ : Fin n) ≠ ⟨c + j.val, by omega⟩ := by
        intro h
        apply hkj
        ext
        have hval := congr_arg Fin.val h
        exact Nat.add_left_cancel hval
      rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have himg_span : ⊤ ≤ Submodule.span ℂ (Set.range imgVec) := by
    have htop : Submodule.span ℂ (Set.range imgVec) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card himg_lin, Fintype.card_fin, hdimR])
    exact htop.ge
  let bRsub : Module.Basis (Fin (n - c)) ℂ Rsub := Module.Basis.mk himg_lin himg_span
  let eCodEquiv : (↥Rcomp × ↥Rsub) ≃ₗ[ℂ] (Fin n → ℂ) :=
    Submodule.prodEquivOfIsCompl Rcomp Rsub hRcompl.symm
  let eIdx : Fin c ⊕ Fin (n - c) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hc_le))
  let bCod : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
    ((bRcomp.prod bRsub).map eCodEquiv).reindex eIdx
  have hbCod_img : ∀ i : Fin n, ¬ i.val < c → bCod i = M.mulVec (bDom i) := by
    intro i hi
    have hsymm : eIdx.symm i = Sum.inr ⟨i.val - c, by omega⟩ := by
      apply eIdx.injective
      rw [Equiv.apply_symm_apply]
      ext; simp [eIdx]; omega
    have hstep : bCod i = (imgVec ⟨i.val - c, by omega⟩ : Fin n → ℂ) := by
      simp only [bCod, Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply,
        Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr]
      change (0 : Fin n → ℂ) + (bRsub ⟨i.val - c, by omega⟩ : Fin n → ℂ) = _
      rw [zero_add]
      simp [bRsub]
    rw [hstep]
    change M.mulVec (bDom ⟨c + (i.val - c), _⟩) = M.mulVec (bDom i)
    congr 2; ext; dsimp only; omega
  have hbDom_ker : ∀ i : Fin n, i.val < c → M.mulVec (bDom i) = 0 :=
    fun i hi => LinearMap.mem_ker.mp (hbDom_mem i hi)
  let Wlin : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    bDom.constr ℂ (fun i : Fin n => if i.val < c then -(bCod i) else 0)
  let Wmat : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' Wlin
  let g : CoeffIdx n 1 → ℂ := fun ⟨i, α⟩ =>
    Wmat i (Classical.choose (monoIdxLinear_surjective n α))
  have hg_mat : ∀ i j, g (i, monoIdxLinear n j) = Wmat i j := by
    intro i j
    simp only [g]
    congr 1
    exact monoIdxLinear_injective n
      (Classical.choose_spec (monoIdxLinear_surjective n (monoIdxLinear n j)))
  let Lpoly : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    M.map Polynomial.C - (Polynomial.X : Polynomial ℂ) • Wmat.map Polynomial.C
  have hline_eq : lineRestrict f g (genericLinearMatrix n).det = Lpoly.det := by
    let φ : UnivRing n 1 →+* Polynomial ℂ :=
      (MvPolynomial.aeval (fun i => Polynomial.C (f i) - Polynomial.C (g i) * Polynomial.X)).toRingHom
    change φ (genericLinearMatrix n).det = Lpoly.det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [φ, Lpoly, genericLinearMatrix, linearCoeffMatrix, Matrix.map_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, hg_mat, M,
      RingHom.mapMatrix_apply, mul_comm]
  let P : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix bDom
  let Q : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix bCod
  have hQ_unit : IsUnit Q.det := by
    have hu : IsUnit Q := isUnit_iff_exists_inv.mpr
      ⟨bCod.toMatrix (Pi.basisFun ℂ (Fin n)), Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
    exact (Matrix.isUnit_iff_isUnit_det Q).mp hu
  let Diag : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Matrix.diagonal fun i : Fin n => if i.val < c then Polynomial.X else 1
  have hbasis_eq : Lpoly * P.map Polynomial.C = Q.map Polynomial.C * Diag := by
    ext r j
    simp only [Lpoly, Diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hPcol : ∀ k, P k j = bDom j k := fun k => by simp [P, Module.Basis.toMatrix_apply]
    have hQcol : Q r j = bCod j r := by simp [Q, Module.Basis.toMatrix_apply]
    simp_rw [hPcol]
    rw [hQcol]
    have hsum1 : ∑ k : Fin n, (Polynomial.C (M r k) - Polynomial.X * Polynomial.C (Wmat r k)) *
        Polynomial.C (bDom j k) =
        Polynomial.C (M.mulVec (bDom j) r) - Polynomial.X * Polynomial.C (Wmat.mulVec (bDom j) r) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, map_sum, map_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum1]
    have hWapply : Wmat.mulVec (bDom j) = if j.val < c then -(bCod j) else 0 := by
      have : Wmat.mulVec (bDom j) = Wlin (bDom j) := by simp [Wmat]
      rw [this]
      exact Module.Basis.constr_basis bDom ℂ _ j
    rw [hWapply]
    split_ifs with hj
    · rw [hbDom_ker j hj]; simp
    · rw [hbCod_img j hj]; simp
  have hdet_poly : Lpoly.det * Polynomial.C P.det =
      Polynomial.C Q.det * Polynomial.X ^ c := by
    have h1 := congr_arg Matrix.det hbasis_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
    have hPdet : (P.map Polynomial.C).det = Polynomial.C P.det := by
      change (Polynomial.C.mapMatrix P).det = _; rw [← RingHom.map_det]
    have hQdet : (Q.map Polynomial.C).det = Polynomial.C Q.det := by
      change (Polynomial.C.mapMatrix Q).det = _; rw [← RingHom.map_det]
    rw [hPdet, hQdet] at h1
    have hprodX : (∏ i : Fin n, (if i.val < c then Polynomial.X else (1 : Polynomial ℂ))) =
        Polynomial.X ^ c := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      have hbij : (Finset.univ.filter (fun i : Fin n => i.val < c)).card =
          (Finset.univ : Finset (Fin c)).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hc_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rwa [hprodX] at h1
  have hdvd : Polynomial.X ^ polyMult f (genericLinearMatrix n).det ∣ Lpoly.det := by
    rw [← hline_eq]
    exact X_pow_dvd_lineRestrict (hasOrderAtLeast_polyMult hdet_ne)
  have hdvd2 : Polynomial.X ^ polyMult f (genericLinearMatrix n).det ∣
      Polynomial.C Q.det * Polynomial.X ^ c := by
    rw [← hdet_poly]
    exact dvd_mul_of_dvd_left hdvd _
  obtain ⟨q, hq⟩ := hdvd2
  have hcoeff_c := congr_arg (fun r => r.coeff c) hq
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one] at hcoeff_c
  have hle : polyMult f (genericLinearMatrix n).det ≤ c := by
    by_contra hgt
    push Not at hgt
    rw [Polynomial.coeff_X_pow_mul'] at hcoeff_c
    rw [ite_eq_right (not_le.mpr hgt)] at hcoeff_c
    exact hQ_unit.ne_zero hcoeff_c
  exact le_antisymm hle hge

end Galuppi
