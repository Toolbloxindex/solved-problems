module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Infinite Solvable Counterexamples to Moreto's Global Picky Conjectures

Challenge interface for the disproof of Alexander Moreto's Conjectures 2.4 and 2.5
(`arXiv:2605.11988v3`) via an infinite family of pairwise non-isomorphic finite solvable groups
at `p = 2` with a three-element picky subset yielding `1100` irreducible characters in `G`
versus `1148` in `N_G(P)` while agreeing (`0, 932, 1040`) on every proper subset.
-/

@[expose] public section

noncomputable section

open scoped BigOperators MonoidAlgebra

namespace MoretoPicky

/-- The set of complex irreducible characters of a group `G`, realized via finite-dimensional
irreducible representations on `Fin n → ℂ`. -/
def Irr (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ρ.IsIrreducible ∧ χ = ρ.character}

/-- For a subset `X ⊆ G`, `IrrX G X` is the set of complex irreducible characters of `G`
that are nonzero at some element of `X`. -/
def IrrX (G : Type*) [Group G] (X : Set G) : Set (G → ℂ) :=
  {χ ∈ Irr G | ∃ x ∈ X, χ x ≠ 0}

/-- A `p`-element `x` is *picky* in `P ∈ Syl_p(G)` if `x ∈ P` and `P` is the unique Sylow
`p`-subgroup of `G` containing `x`. -/
def IsPicky (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (P : Sylow p G) (x : G) : Prop :=
  x ∈ P ∧ ∀ Q : Sylow p G, x ∈ Q → Q = P

/-- The degree of a character `χ : G → ℂ`, extracted as a natural number from `χ 1`. -/
def charDeg {G : Type*} [Group G] (χ : G → ℂ) : ℕ :=
  Nat.floor (χ 1).re

/-- The Sylow normalizer `N_G(P)` as a subgroup of `G`. -/
abbrev sylowNormalizer {p : ℕ} {G : Type*} [Group G] (P : Sylow p G) : Subgroup G :=
  Subgroup.normalizer (P : Subgroup G)

/-- Lift a subset `X ⊆ G` into `N_G(P)` via preimage along the subgroup inclusion. -/
def liftToNormalizer {p : ℕ} {G : Type*} [Group G] (P : Sylow p G) (X : Set G) :
    Set (sylowNormalizer P) :=
  Subtype.val ⁻¹' X

/-- Verbatim statement of Moretó's Conjecture 2.4 (`arXiv:2605.11988v3`, p. 7):
for every finite group `G`, prime `p`, `P ∈ Syl_p(G)`, and subset `X ⊆ P` of picky elements,
`|Irr_X(G)| = |Irr_X(N_G(P))|`. -/
def MoretoConjecture24 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (X : Set G),
    (∀ x ∈ X, IsPicky p P x) →
    Nat.card (IrrX G X) = Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P X))

/-- Solvable restriction of Moretó's Conjecture 2.4. -/
def MoretoConjecture24_solvable : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (X : Set G),
    (∀ x ∈ X, IsPicky p P x) →
    Nat.card (IrrX G X) = Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P X))

/-- Verbatim statement of Moretó's Conjecture 2.5 (`arXiv:2605.11988v3`, p. 7):
there exists a bijection `Irr_X(G) ≃ Irr_X(N_G(P))` preserving degree `p`-parts, fields of
character values at every `x ∈ X`, and individual supports on `X`. -/
def MoretoConjecture25 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (X : Set G) (hX : ∀ x ∈ X, IsPicky p P x),
    ∃ e : IrrX G X ≃ IrrX (sylowNormalizer P) (liftToNormalizer P X),
      ∀ χ : IrrX G X,
        (charDeg χ.1).factorization p = (charDeg (e χ).1).factorization p ∧
        ∀ (x : G) (hx : x ∈ X),
          let xN : sylowNormalizer P := ⟨x, Subgroup.le_normalizer (hX x hx).1⟩
          IntermediateField.adjoin ℚ ({χ.1 x} : Set ℂ) =
            IntermediateField.adjoin ℚ ({(e χ).1 xN} : Set ℂ) ∧
          (χ.1 x ≠ 0 ↔ (e χ).1 xN ≠ 0)

end MoretoPicky

open MoretoPicky

set_option warn.sorry false

/-- Disproof of Moreto's Conjecture 2.4 already within the class of finite solvable groups. -/
theorem moreto_not_conjecture24_solvable : ¬ MoretoConjecture24_solvable := by sorry

/-- Disproof of Moreto's Conjecture 2.4 for general finite groups. -/
theorem moreto_not_conjecture24 : ¬ MoretoConjecture24 := by sorry

/-- Disproof of Moreto's Conjecture 2.5 for general finite groups. -/
theorem moreto_not_conjecture25 : ¬ MoretoConjecture25 := by sorry

/-- Infinite family of pairwise non-isomorphic finite solvable counterexamples `G_k`
(`m = 2k + 1`), each of order `3 * (8 * 3^(2m + 1))^3` with a non-normal Sylow 2-subgroup `P`
of order `512` and three distinct picky 2-elements whose character counts agree (`0, 932, 1040`)
on every proper subset while differing (`1100` vs `1148`) on the full three-element set. -/
theorem moreto_infinite_solvable_counterexamples :
    ∃ (G : ℕ → Type) (_ : ∀ k, Group (G k)) (_ : ∀ k, Fintype (G k))
      (_ : ∀ k, Group.IsSolvable (G k)),
      (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → IsEmpty (G k₁ ≃* G k₂)) ∧
      (∀ k : ℕ,
        let m := 2 * k + 1
        Fintype.card (G k) = 3 * (8 * 3 ^ (2 * m + 1)) ^ 3 ∧
        ∃ (P : Sylow 2 (G k)) (x : Fin 3 → G k),
          ¬ (P : Subgroup (G k)).Normal ∧
          Nat.card (P : Subgroup (G k)) = 512 ∧
          Nat.card (sylowNormalizer P) = 41472 ∧
          Function.Injective x ∧
          (∀ i : Fin 3, IsPicky 2 P (x i)) ∧
          (∀ Y : Finset (Fin 3),
            let SY : Set (G k) := x '' (Y : Set (Fin 3))
            Nat.card (IrrX (G k) SY) =
              (match Y.card with
               | 0 => 0
               | 1 => 932
               | 2 => 1040
               | _ => 1100) ∧
            Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P SY)) =
              (match Y.card with
               | 0 => 0
               | 1 => 932
               | 2 => 1040
               | _ => 1148))) := by sorry

/-- Concrete smallest counterexample (`m = 1`): a finite solvable group of order `30,233,088`
whose Sylow 2-subgroup `P` has order `512` and normalizer order `41,472`, with three distinct
picky 2-elements giving `|Irr_X(G)| = 1100` versus `|Irr_X(N_G(P))| = 1148`. -/
theorem moreto_smallest_solvable_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Group.IsSolvable G)
      (P : Sylow 2 G) (x : Fin 3 → G),
      Fintype.card G = 30233088 ∧
      Nat.card (P : Subgroup G) = 512 ∧
      Nat.card (sylowNormalizer P) = 41472 ∧
      ¬ (P : Subgroup G).Normal ∧
      Function.Injective x ∧
      (∀ i : Fin 3, IsPicky 2 P (x i)) ∧
      Nat.card (IrrX G (Set.range x)) = 1100 ∧
      Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P (Set.range x))) = 1148 := by sorry
