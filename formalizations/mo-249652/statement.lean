import Mathlib

/-!
# Time-dependent Sobolev spaces

Source: https://mathoverflow.net/questions/249652 (Rabio, 2016-09-12; CC BY-SA).
Credit: @Toolbloxindex

For $g$ in $H^1((a,b); H^2(\mathbb{R}))$ and a smooth compactly supported multiplier $f$ on the time-space strip, apply the spatial Laplacian to the product. Is it true that $t \mapsto \Delta(f(t)g(t)) \in H^1((a,b); L^2(\mathbb{R}))$ and is it then true that $\frac{d}{dt}\left(\Delta(f(t)g(t)) \right) = \Delta \left( \frac{d}{dt} (f(t)g(t))\right)$ for a.e. $t$?

Conventions: The endpoints are real and $a < b$. The functions are real-valued,
with Lebesgue measure in space and Lebesgue measure restricted to the open
time interval. Mathlib's `Lp` gives spatial $L^2$ classes. The spatial
$H^2$ space is represented by triples consisting of the class of the function
and the classes of its first and second weak derivatives. The Laplacian in one
spatial dimension is the second derivative coordinate. Time $H^1$ uses
`MemLp` for the map and its weak derivative, and uses the Bochner integral
against scalar Mathlib `TestFunction`s for the weak derivative identity. Both
maps in $H^2$-valued time $H^1$ take values in the spatial Sobolev graph
almost everywhere. Test functions and the time-space multiplier are represented by
their smooth zero extensions, with compact topological support contained in
the relevant open set. The product is identified by its function coordinate
almost everywhere in space for almost every time. The product and its
$H^2$-valued weak time derivative are supplied as in the setup. The claimed
output derivative equality is in spatial $L^2$ for almost every time.

Not stated here: The density suggestion and the general Bochner integration
observation from the comments.
-/

namespace OMA.S_mo_249652

open MeasureTheory Set
open scoped ENNReal

/-- Spatial $L^2$ for real-valued functions on the real line. -/
abbrev SpaceL2 : Type := Lp ℝ 2 (volume : Measure ℝ)

/-- The ambient space for the function and two spatial derivative coordinates. -/
abbrev SpaceH2Coordinates := SpaceL2 × SpaceL2 × SpaceL2

/-- The first weak derivative identity on an open subset of the real line. -/
def HasWeakDerivativeOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : TopologicalSpace.Opens ℝ) (u v : ℝ → E) : Prop :=
  ∀ φ : TestFunction s ℝ ⊤,
    (∫ x in (s : Set ℝ), deriv (⇑φ) x • u x ∂volume) =
      -(∫ x in (s : Set ℝ), φ x • v x ∂volume)

/-- The spatial Sobolev graph identifies the second and third coordinates as weak derivatives. -/
def IsSpatialH2 (u : SpaceH2Coordinates) : Prop :=
  HasWeakDerivativeOn ⊤ (fun x => u.1 x) (fun x => u.2.1 x) ∧
  HasWeakDerivativeOn ⊤ (fun x => u.2.1 x) (fun x => u.2.2 x)

/-- Membership in time $H^1$ with a specified $L^2$ weak time derivative. -/
def HasL2WeakDerivativeOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : TopologicalSpace.Opens ℝ) (u v : ℝ → E) : Prop :=
  MemLp u 2 (volume.restrict s) ∧ MemLp v 2 (volume.restrict s) ∧
    HasWeakDerivativeOn s u v

/-- Time $H^1$ with values in the spatial Sobolev graph and a specified weak derivative. -/
def HasH2TimeDerivative (s : TopologicalSpace.Opens ℝ) (u v : ℝ → SpaceH2Coordinates) : Prop :=
  HasL2WeakDerivativeOn s u v ∧
    (∀ᵐ t ∂volume.restrict s, IsSpatialH2 (u t) ∧ IsSpatialH2 (v t))

/-- The spatial function coordinate of the product agrees with pointwise multiplication. -/
def IsTimeSpaceProduct (s : TopologicalSpace.Opens ℝ) (f : ℝ × ℝ → ℝ)
    (g fg : ℝ → SpaceH2Coordinates) : Prop :=
  ∀ᵐ t ∂volume.restrict s, ∀ᵐ x ∂(volume : Measure ℝ),
    (fg t).1 x = f (t, x) * (g t).1 x

/-- The spatial Laplacian of a Sobolev graph element is its second derivative coordinate. -/
def spatialLaplacian (u : SpaceH2Coordinates) : SpaceL2 := u.2.2

theorem main :
    ∀ a b : ℝ, (a < b →
      let I : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
      let strip : TopologicalSpace.Opens (ℝ × ℝ) :=
        ⟨Ioo a b ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩
      ∀ g dg : ℝ → SpaceH2Coordinates, (HasH2TimeDerivative I g dg →
        ∀ f : TestFunction strip ℝ ⊤,
          ∀ fg dfg : ℝ → SpaceH2Coordinates,
            ((IsTimeSpaceProduct I f g fg ∧ HasH2TimeDerivative I fg dfg) →
              ∃ dLap : ℝ → SpaceL2,
                HasL2WeakDerivativeOn I (fun t => spatialLaplacian (fg t)) dLap ∧
                  (dLap =ᵐ[volume.restrict I] (fun t => spatialLaplacian (dfg t)))))) := by
  sorry

end OMA.S_mo_249652
