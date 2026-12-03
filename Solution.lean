module

public import Mathlib

/-!
# A finite generation bound for graph automorphism invariants

For every vertex count there is a uniform finite bound on the degrees needed to generate the complex polynomial invariant ring of a simple graph under its automorphism action.

Mathematical source: https://mathoverflow.net/questions/433948
-/

@[expose] public section

namespace OMA.S_mo_433948

/-- The complex polynomial subalgebra fixed by all automorphisms of the graph. -/
noncomputable def invariantSubalgebra {n : ℕ} (G : SimpleGraph (Fin n)) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  ⨅ σ : SimpleGraph.Iso G G,
    AlgHom.equalizer (MvPolynomial.rename (fun i => σ i))
      (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ))

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ n : ℕ, ∃ d : ℕ, ∀ G : SimpleGraph (Fin n),
      ∃ generators : Finset (MvPolynomial (Fin n) ℂ),
        (∀ p ∈ generators, p.totalDegree ≤ d) ∧
          Algebra.adjoin ℂ (generators : Set (MvPolynomial (Fin n) ℂ)) =
            invariantSubalgebra G

end OMA.S_mo_433948

open OMA.S_mo_433948
open scoped BigOperators

lemma mo433948_finite_of_monic {n : ℕ} (S : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (hcoeff : ∀ k, (∏ j : Fin n,
      (Polynomial.X - Polynomial.C (MvPolynomial.X (R := ℂ) j))).coeff k ∈ S) :
    Module.Finite S (MvPolynomial (Fin n) ℂ) := by
  let P : Polynomial (MvPolynomial (Fin n) ℂ) :=
    ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j))
  have hlift : P ∈ Polynomial.lifts (algebraMap S (MvPolynomial (Fin n) ℂ)) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun k => ⟨⟨P.coeff k, hcoeff k⟩, rfl⟩
  have hmonic : P.Monic := Polynomial.monic_prod_X_sub_C MvPolynomial.X Finset.univ
  obtain ⟨Q, hQ, _, hQmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hmonic
  have hvar (i : Fin n) : IsIntegral S (MvPolynomial.X (R := ℂ) i) := by
    refine ⟨Q, hQmonic, ?_⟩
    rw [← Polynomial.eval_map, hQ]
    dsimp only [P]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have : Algebra.IsIntegral S (MvPolynomial (Fin n) ℂ) := ⟨fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change IsIntegral S (algebraMap ℂ (MvPolynomial (Fin n) ℂ) a)
      rw [IsScalarTower.algebraMap_apply ℂ S (MvPolynomial (Fin n) ℂ)]
      exact isIntegral_algebraMap
    | add _ _ hp hq => exact hp.add hq
    | mul_X _ i hp => exact hp.mul (hvar i)⟩
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (MvPolynomial (Fin n) ℂ)
  exact Algebra.IsIntegral.finite

lemma mo433948_coeff_invariant {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X (R := ℂ) j))).coeff k ∈
      invariantSubalgebra G := by
  classical
  let P : Polynomial (MvPolynomial (Fin n) ℂ) :=
    ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j))
  change P.coeff k ∈ invariantSubalgebra G
  rw [invariantSubalgebra, Algebra.mem_iInf]
  intro σ
  rw [AlgHom.mem_equalizer, AlgHom.id_apply]
  let f := MvPolynomial.rename (R := ℂ) (fun j => σ j)
  have hP : P.map f.toRingHom = P := by
    change Polynomial.mapRingHom f.toRingHom
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j))) = P
    rw [map_prod]
    change (∏ j : Fin n, Polynomial.map f.toRingHom
      (Polynomial.X - Polynomial.C (MvPolynomial.X j))) = P
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change (∏ j : Fin n, (Polynomial.X - Polynomial.C (f (MvPolynomial.X j)))) = P
    dsimp only [f]
    simp only [MvPolynomial.rename_X]
    exact Equiv.prod_comp σ.toEquiv
      (fun j => Polynomial.X - Polynomial.C (MvPolynomial.X j))
  change f.toRingHom (P.coeff k) = P.coeff k
  rw [← Polynomial.coeff_map f.toRingHom, hP]

lemma mo433948_invariant_fg {n : ℕ} (G : SimpleGraph (Fin n)) :
    (invariantSubalgebra G).FG := by
  let S := invariantSubalgebra G
  have : Module.Finite S (MvPolynomial (Fin n) ℂ) :=
    mo433948_finite_of_monic S (mo433948_coeff_invariant G)
  apply (Subalgebra.fg_iff_finiteType S).2
  constructor
  exact fg_of_fg_of_fg ℂ S (MvPolynomial (Fin n) ℂ)
    (Algebra.FiniteType.out (R := ℂ) (A := MvPolynomial (Fin n) ℂ))
    (Module.Finite.fg_top (R := S) (M := MvPolynomial (Fin n) ℂ))
    Subtype.val_injective

theorem OMA.solution : @OMA.S_mo_433948.claim := by
  classical
  intro n
  let _ := Fintype.ofFinite (SimpleGraph (Fin n))
  have hg (G : SimpleGraph (Fin n)) :
      ∃ s : Finset (MvPolynomial (Fin n) ℂ),
        Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin n) ℂ)) = invariantSubalgebra G := by
    obtain ⟨s, hs, h⟩ := Subalgebra.fg_def.mp (mo433948_invariant_fg G)
    exact ⟨hs.toFinset, by simpa only [Set.Finite.coe_toFinset] using h⟩
  choose s hs using hg
  refine ⟨Finset.univ.sup (fun G => (s G).sup MvPolynomial.totalDegree), ?_⟩
  intro G
  refine ⟨s G, ?_, hs G⟩
  intro p hp
  exact (Finset.le_sup hp).trans
    (Finset.le_sup (f := fun H => (s H).sup MvPolynomial.totalDegree) (Finset.mem_univ G))
