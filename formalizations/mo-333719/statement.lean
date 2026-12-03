import Mathlib

/-!
# Lifting homology classes over a fraction field

Source: https://mathoverflow.net/questions/333719 (user127776, 2019-06-11; CC BY-SA).
Credit: @Toolbloxindex

Let $A$ be a Noetherian integral domain of finite Krull dimension with fraction field $F$. For
$x\in H_k(BGL_{n+1}(A))$ and $y\in H_k(BGL_n(F))$ satisfying
$j_{*n}(y)=\varphi_{*(n+1)}(x)$, the source asks, “Does that imply that $y$ is in the image of $\varphi_{*n}$?”

Conventions: Both the rank $n$ and the homological degree $k$ are natural numbers, including zero.
The ring $A$ is a `CommRing` with `IsDomain` and `IsNoetherianRing`. Finite Krull dimension means
that `Ring.KrullDimLE d A` holds for some natural number $d$. The field $F$ has an `Algebra A F`
structure with `IsFractionRing A F`, and both rings are in a common universe.
We use `Matrix.GeneralLinearGroup` with indices `Fin n` over each ring.
Stabilization adds a final $1$ on the diagonal, with zero entries between the two blocks.
The maps $\varphi_n$ and $\varphi_{n+1}$ apply the fraction-field algebra map to the entries.
We use `groupHomology` and `groupHomology.map` for homology of the classifying space of a discrete
group, with trivial coefficients in a universe lift of $\mathbb{Z}$. The implication applies to each
witness $y$ of the displayed equality.

Not stated here: nothing.
-/

namespace OMA.S_mo_333719

open CategoryTheory

universe u

/-- The row and column indices for the original block and the final one-dimensional block. -/
private abbrev BlockIndex (n : ℕ) (b : Bool) : Type :=
  bif b then Fin 1 else Fin n

/-- The natural matrix stabilization that adds a final identity block of size one. -/
def stabilize (R : Type u) [CommRing R] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin (n + 1)) R :=
  letI : (b : Bool) → DecidableEq (BlockIndex n b) :=
    Bool.rec (motive := fun b => DecidableEq (BlockIndex n b))
      (inferInstance : DecidableEq (Fin n)) (inferInstance : DecidableEq (Fin 1))
  letI : (b : Bool) → Fintype (BlockIndex n b) :=
    Bool.rec (motive := fun b => Fintype (BlockIndex n b))
      (inferInstance : Fintype (Fin n)) (inferInstance : Fintype (Fin 1))
  let blocks : Matrix (Fin n) (Fin n) R →*
      ((b : Bool) → Matrix (BlockIndex n b) (BlockIndex n b) R) :=
    MonoidHom.pi (Bool.rec
      (motive := fun b => Matrix (Fin n) (Fin n) R →* Matrix (BlockIndex n b) (BlockIndex n b) R)
      (MonoidHom.id (Matrix (Fin n) (Fin n) R))
      (1 : Matrix (Fin n) (Fin n) R →* Matrix (Fin 1) (Fin 1) R))
  let reindex : (Σ b, BlockIndex n b) ≃ Fin (n + 1) :=
    (Equiv.sumEquivSigmaBool (Fin n) (Fin 1)).symm.trans finSumFinEquiv
  Units.map ((Matrix.reindexRingEquiv R reindex).toMonoidHom.comp
    ((Matrix.blockDiagonal'RingHom (BlockIndex n) R).toMonoidHom.comp blocks))

noncomputable section

/-- The trivial representation on the integers, lifted to the universe of the group. -/
abbrev integralCoefficients (G : Type u) [Group G] : Rep (ULift.{u} ℤ) G :=
  Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)

/-- The integral homology of the classifying space of a discrete group. -/
def integralHomology (G : Type u) [Group G] (k : ℕ) : ModuleCat (ULift.{u} ℤ) :=
  groupHomology (integralCoefficients G) k

/-- The map on integral homology induced by a group homomorphism. -/
def integralHomologyMap {G H : Type u} [Group G] [Group H] (k : ℕ) (f : G →* H) :
    integralHomology G k ⟶ integralHomology H k :=
  groupHomology.map f (𝟙 (integralCoefficients G)) k

end

theorem main :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A],
      (∃ d : ℕ, Ring.KrullDimLE d A) →
      ∀ (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] (n k : ℕ)
        (x : integralHomology (Matrix.GeneralLinearGroup (Fin (n + 1)) A) k)
        (y : integralHomology (Matrix.GeneralLinearGroup (Fin n) F) k),
        (integralHomologyMap k (stabilize F n) y =
          integralHomologyMap k
            (Matrix.GeneralLinearGroup.map (n := Fin (n + 1)) (algebraMap A F)) x) →
        y ∈ Set.range (fun z =>
          integralHomologyMap k (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap A F)) z) := by
  sorry

end OMA.S_mo_333719
