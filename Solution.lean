module

public import SCG

/-!
# Canonical Chamberlin-Courant Tilings of Rectangular Single-Crossing Grids Are Laminar

Complete pure-`Init` proofs of the two exported results from
Zenodo DOI 10.5281/zenodo.25025676, delegating to the `SCG` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

universe u

open SCG

/-- Every canonical (best-in-committee) assignment on a finite rectangular single-crossing grid
with strict preferences admits a recursive laminar guillotine dissection. -/
theorem scg_canonical_laminar {m : Nat} (B : Box) (p : Profile m) (w : Assignment m)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right)
    (sc : SingleCrossing B p) (strict : Strict B p) (can : Canonical B p w) :
    Laminar w B :=
  SCG.canonical_laminar B p w hr hc sc strict can

/-- Every feasible optimal assignment under any transitive cost monotone under pointwise rank
improvement can be replaced by a feasible laminar optimal assignment at the same budget `k`. -/
theorem scg_laminar_optimum {m : Nat} {Cost : Type u} (B : Box) (p : Profile m) (k : Nat)
    (w : Assignment m) (value : Assignment m → Cost) (leCost : Cost → Cost → Prop)
    (trans : ∀ ⦃x y z⦄, leCost x y → leCost y z → leCost x z)
    (monotone : ∀ x y, (∀ i j, B.Has i j → p i j (x i j) ≤ p i j (y i j)) →
      leCost (value x) (value y))
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right) (sc : SingleCrossing B p)
    (strict : Strict B p) (feasible : Feasible B k w)
    (optimal : ∀ x, Feasible B k x → leCost (value w) (value x)) :
    ∃ z, Feasible B k z ∧ Laminar z B ∧ ∀ x, Feasible B k x → leCost (value z) (value x) :=
  SCG.laminar_optimum B p k w value leCost trans monotone hr hc sc strict feasible optimal

#print axioms scg_canonical_laminar
#print axioms scg_laminar_optimum
