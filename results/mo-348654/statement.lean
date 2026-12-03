import Mathlib

/-!
# Deforming commuting symplectomorphisms of the two-sphere

Source: https://mathoverflow.net/questions/348654 (aglearner, 2019-12-18; CC BY-SA).
Credit: @Toolbloxindex

“Suppose $f_1$ and $f_2$ are two commuting symplectomorphisms of the sphere $\mathbb S^2$, of orders different from $2$. Is it possible to deform the pair $(f_1,f_2)$ to the pair of identity maps via a continuous family of pairs of commuting symplectomorphisms?”

Conventions: The sphere is the unit sphere in Euclidean $\mathbb R^3$ with its outward area form. A sphere map is represented by its norm-preserving, positively homogeneous radial extension, an `Equiv.Perm` of the ambient space fixing the origin. On the punctured space, `ContDiffOn` requires smoothness in both directions and the determinant of `fderiv` is one, expressing preservation of the spherical area form in radial coordinates. `Commute` uses composition, and `orderOf` uses natural numbers with zero for infinite order. The parameter space is Mathlib's real `unitInterval`, traversed from the given pair at zero to the identity pair at one. Continuity in the compact-open $C^\infty$ topology is expressed by joint continuity on the interval times the punctured space of `iteratedFDeriv` for each natural derivative order, including zero.

Not stated here: nothing.
-/

namespace OMA.S_mo_348654

open scoped ContDiff

/-- Euclidean three-space, with the unit sphere carrying its outward area form. -/
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- The domain on which radial extensions are required to be smooth. -/
def punctured : Set Ambient := {x | x ≠ 0}

/-- The radial extension of a symplectomorphism of the unit sphere. -/
def IsSymplecticRadialExtension (f : Equiv.Perm Ambient) : Prop :=
  (∀ x, ‖f x‖ = ‖x‖) ∧
  (∀ (r : ℝ) (x : Ambient), (0 < r → f (r • x) = r • f x)) ∧
  ContDiffOn ℝ ∞ (f : Ambient → Ambient) punctured ∧
  ContDiffOn ℝ ∞ (f.symm : Ambient → Ambient) punctured ∧
  (∀ x ∈ punctured, LinearMap.det (fderiv ℝ (f : Ambient → Ambient) x).toLinearMap = 1)

/-- Continuity of a family of radial extensions in the compact-open smooth topology. -/
def IsContinuousInSmoothTopology (F : unitInterval → Equiv.Perm Ambient) : Prop :=
  ∀ n : ℕ,
    ContinuousOn
      (fun p : unitInterval × Ambient => iteratedFDeriv ℝ n (F p.1 : Ambient → Ambient) p.2)
      (Set.univ ×ˢ punctured)

theorem main :
    ∀ f₁ f₂ : Equiv.Perm Ambient,
      (IsSymplecticRadialExtension f₁ ∧ IsSymplecticRadialExtension f₂ ∧
        Commute f₁ f₂ ∧ orderOf f₁ ≠ 2 ∧ orderOf f₂ ≠ 2 →
        ∃ F : unitInterval → Equiv.Perm Ambient × Equiv.Perm Ambient,
          F 0 = (f₁, f₂) ∧ F 1 = (1, 1) ∧
          (∀ t, IsSymplecticRadialExtension (F t).1 ∧
            IsSymplecticRadialExtension (F t).2 ∧ Commute (F t).1 (F t).2) ∧
          IsContinuousInSmoothTopology (fun t => (F t).1) ∧
          IsContinuousInSmoothTopology (fun t => (F t).2)) := by
  sorry

end OMA.S_mo_348654
