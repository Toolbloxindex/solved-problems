import Mathlib

/-!
# Singular locus of absolute hypersurface rings

Source: https://mathoverflow.net/questions/489156 (uno, 2025-03-10; CC BY-SA).
Credit: @Toolbloxindex

Let $(S,\mathfrak n)$ be a regular local ring and let $0\neq x \in \mathfrak n^2$.
Is the singular locus of $S/xS$ always Zariski closed?

Conventions: Rings are commutative with identity and may live in any universe.
Mathlib's `IsRegularLocalRing` expresses regularity both for $S$ and for the
local rings at points of the quotient spectrum. The ideal $\mathfrak n$ is
`IsLocalRing.maximalIdeal S`, its square is the ordinary ideal power, and
$xS$ is the ideal spanned by the singleton $\{x\}$. The singular locus consists
of all prime ideals of the quotient at which the localization
(`Localization.AtPrime`) is not a regular local ring. Closedness is `IsClosed`
for the Zariski topology on `PrimeSpectrum` of the quotient.

Not stated here: The ambient closed immersion and the equivalent description
via second symbolic powers. The comments also discuss factoriality, reduction
to irreducible elements, specialization, $J$-2 rings, G-rings, and formal
hypersurfaces.
-/

namespace OMA.S_mo_489156

universe u

/-- The prime ideals at which the localization is not a regular local ring. -/
def singularLocus (R : Type u) [CommRing R] : Set (PrimeSpectrum R) :=
  {p | ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal)}

theorem main :
    ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] (x : S),
      (x ≠ 0 → (x ∈ IsLocalRing.maximalIdeal S ^ 2 →
        IsClosed (singularLocus (S ⧸ Ideal.span ({x} : Set S))))) := by
  sorry

end OMA.S_mo_489156
