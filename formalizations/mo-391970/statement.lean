import Mathlib

/-!
# Acyclicity of simplicial relative Kähler differentials

Source: https://mathoverflow.net/questions/391970 (Kenny Lau, 2021-05-05; CC BY-SA).
Credit: @Toolbloxindex

For a quasi-isomorphism of simplicial rings $A_\bullet \to B_\bullet$, the relative Kähler
differentials have degree $n$ term $\Omega^1_{B_n/A_n}$. “My question is whether it follows that $\Omega^1_{B_\bullet/A_\bullet}$ is acyclic (i.e. quasi-isomorphic to the zero module) from these assumptions.”

Conventions: The rings are commutative with unit. Simplicial objects are functors on
the opposite simplex category, with degrees indexed by $\mathbb{N}$ starting at zero.
Quasi-isomorphism and acyclicity use the normalized Moore complex of the underlying
simplicial abelian groups. In each degree the ring map supplies the algebra structure
for Mathlib's `KaehlerDifferential`. The additive diagram is specified up to
degreewise identifications carrying its structure maps to the semilinear maps that
commute with the universal derivations. The conclusion says this diagram has acyclic
normalized Moore complex.

Not stated here: Independence of the cotangent complex from the choice of free resolution,
the comparison map and short exact sequence for the two resolutions, preservation of
quasi-isomorphisms by tensoring free simplicial modules, and variants with cofibration
or ind-smoothness hypotheses discussed in the comments.
-/

open CategoryTheory

namespace OMA.S_mo_391970

universe u

/-- The normalized Moore complex of a simplicial commutative ring's additive groups. -/
noncomputable def additiveMoore (A : SimplicialObject CommRingCat.{u}) :
    ChainComplex AddCommGrpCat.{u} ℕ :=
  (AlgebraicTopology.normalizedMooreComplex AddCommGrpCat).obj
    (A ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

/-- The normalized Moore chain map on the additive groups of a simplicial ring map. -/
noncomputable def additiveMooreMap {A B : SimplicialObject CommRingCat.{u}} (f : A ⟶ B) :
    additiveMoore A ⟶ additiveMoore B :=
  (AlgebraicTopology.normalizedMooreComplex AddCommGrpCat).map
    (Functor.whiskerRight f (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat))

/-- The additive group of relative Kähler differentials for the algebra induced by a ring map. -/
noncomputable def differentialGroup {R S : CommRingCat.{u}} (f : R ⟶ S) : AddCommGrpCat.{u} :=
  letI : Algebra R S := f.hom.toAlgebra
  AddCommGrpCat.of (KaehlerDifferential R S)

/-- The underlying additive diagram of the levelwise relative Kähler differentials.
The identifications transport each simplicial map to the semilinear map commuting with
the universal derivations. -/
def IsDifferentialDiagram {A B : SimplicialObject CommRingCat.{u}} (f : A ⟶ B)
    (M : SimplicialObject AddCommGrpCat.{u}) : Prop :=
  ∃ e : ∀ i, M.obj i ≅ differentialGroup (f.app i),
    ∀ ⦃i j⦄ (g : i ⟶ j),
      letI : Algebra (A.obj i) (B.obj i) := (f.app i).hom.toAlgebra
      letI : Algebra (A.obj j) (B.obj j) := (f.app j).hom.toAlgebra
      let m : KaehlerDifferential (A.obj i) (B.obj i) →
          KaehlerDifferential (A.obj j) (B.obj j) :=
        fun w => ((e i).inv ≫ M.map g ≫ (e j).hom) w
      (∀ (b : B.obj i) (w : KaehlerDifferential (A.obj i) (B.obj i)),
        m (b • w) = (B.map g) b • m w) ∧
      (∀ b : B.obj i,
        m (KaehlerDifferential.D (A.obj i) (B.obj i) b) =
          KaehlerDifferential.D (A.obj j) (B.obj j) ((B.map g) b))

theorem main :
    ∀ (A B : SimplicialObject CommRingCat.{u}) (f : A ⟶ B),
      (QuasiIso (additiveMooreMap f) →
        ∃ M : SimplicialObject AddCommGrpCat.{u},
          IsDifferentialDiagram f M ∧
            ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat).obj M).Acyclic) := by
  sorry

end OMA.S_mo_391970
