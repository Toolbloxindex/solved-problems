import Mathlib

/-!
# Pushout of schemes along submersions

Source: https://mathoverflow.net/questions/377400 (ofiz, 2020-11-25; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a scheme of finite type over a field and $f : X \rightarrow B$ and $g : X \rightarrow C$ two smooth surjective morphisms with connected fibres. I am wondering if the pushout of the diagram
$$
\newcommand{\da}[1]{\left\downarrow{\scriptstyle#1}\vphantom{\displaystyle\int_0^1}\right.}
%
\begin{array}{llllllllllll}
X & \xrightarrow{f} & B \\
\downarrow{g} \\
C \\
\end{array}
$$

exist.

Conventions: The field carrier and schemes range over an arbitrary common universe. A structure
morphism to the spectrum of the field gives the finite-type condition via
LocallyOfFiniteType and QuasiCompact. The maps are morphisms in Scheme, with Smooth and
Surjective as in Mathlib. Each fibre is the scheme-theoretic fibre over the residue field
of a point of the target, with ConnectedSpace on its underlying topological space.
HasPushout expresses existence of the pushout in Scheme.

Not stated here: The surrounding remarks on closed immersions and finite morphisms, and the
comment referring to Kollár.
-/

namespace OMA.S_mo_377400

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k))
      (_ : LocallyOfFiniteType s) (_ : QuasiCompact s)
      (B C : Scheme.{u}) (f : X ⟶ B) (g : X ⟶ C),
      (Smooth f → Surjective f → (∀ b : B, ConnectedSpace ↥(f.fiber b)) →
        Smooth g → Surjective g → (∀ c : C, ConnectedSpace ↥(g.fiber c)) →
        HasPushout f g) := by
  sorry

end OMA.S_mo_377400
