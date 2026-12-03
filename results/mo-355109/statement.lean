import Mathlib

/-!
# Uniform BV boundedness of zero-set indicators

Source: https://mathoverflow.net/questions/355109 (FavorExistingPopularTags, 2020-03-17; CC BY-SA).
Credit: @Toolbloxindex

For a sequence uniformly bounded in $H^2(\Omega) \cap C^0(\bar\Omega)$ on a smooth bounded domain of dimension at most three, assume that its terms are nonnegative almost everywhere and that the zero-set indicators have a weak-* limit in $L^\infty(\Omega)$. The question asks: I want to know whether the characteristic functions of the zero level sets 
$$\chi_{\{f_n=0\}}(x) = \begin{cases}
1 : f_n(x)=0\\
0 : f_n(x) \neq 0
\end{cases}$$ 
are such that $\chi_{\{f_n=0\}}$ is bounded uniformly in $n$ in the BV space.

Conventions: The ambient space is Mathlib's real Euclidean space indexed by `Fin d` for a fixed positive natural dimension `d`. The sequence has natural indices, independently of `d`. A domain is nonempty, connected, and open, and smoothness means that its boundary admits local smooth defining functions with nonzero derivative. Functions are real-valued ambient representatives whose restriction to the closure is continuous. All norms, almost-everywhere conditions, and integrals over the open domain use restricted Lebesgue measure, apart from the pointwise supremum norm over the closure. The $H^2$ norm uses `eLpNorm` and the $L^2$ distributional partials through order two, counting each mixed multi-index once. Weak-* convergence is tested against every $L^1(\Omega)$ function. The indicator is `Set.indicator` of the pointwise zero set. The relative BV norm is the $L^1$ norm plus the divergence-test variation in the question, with an extended nonnegative real supremum and a finite uniform bound.

Not stated here: The coarea-formula reduction as a separate assertion, and the comment about closed sets as zero sets of smooth functions.
-/

namespace OMA.S_mo_355109

open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal Topology

/-- The real Euclidean space in ambient dimension `d`. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An open, connected, bounded set with a smooth local defining function at each boundary point. -/
def IsSmoothBoundedDomain {d : ℕ} (Ω : Set (Ambient d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ U : Set (Ambient d), IsOpen U ∧ x ∈ U ∧
      ∃ ρ : Ambient d → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
        Ω ∩ U = {y ∈ U | ρ y < 0}

/-- The distributional identity for `v` to be the `i`-th weak partial of `u` on `Ω`. -/
def IsWeakPartial {d : ℕ} (Ω : Set (Ambient d)) (i : Fin d) (u v : Ambient d → ℝ) : Prop :=
  ∀ η : Ambient d → ℝ,
    ((ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω) →
      (∫ x in Ω, u x * fderiv ℝ η x (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, v x * η x))

/-- Uniform bounds for the closure supremum norm and the Sobolev norm through order two. -/
def UniformlyBoundedH2AndContinuous {d : ℕ} (Ω : Set (Ambient d))
    (f : ℕ → Ambient d → ℝ) : Prop :=
  let μ := volume.restrict Ω
  ∃ M : ℝ≥0, ∀ k,
    ContinuousOn (f k) (closure Ω) ∧ (∀ x ∈ closure Ω, |f k x| ≤ (M : ℝ)) ∧
      ∃ (g : Fin d → Ambient d → ℝ) (h : Fin d → Fin d → Ambient d → ℝ),
        MemLp (f k) 2 μ ∧
          (∀ i, MemLp (g i) 2 μ ∧ IsWeakPartial Ω i (f k) (g i)) ∧
          (∀ i j, MemLp (h i j) 2 μ ∧ IsWeakPartial Ω j (g i) (h i j)) ∧
          eLpNorm (f k) 2 μ ^ 2 + (∑ i, eLpNorm (g i) 2 μ ^ 2) +
              (∑ i, ∑ j, if i ≤ j then eLpNorm (h i j) 2 μ ^ 2 else 0) ≤
            (M : ℝ≥0∞) ^ 2

/-- The real-valued characteristic function of the pointwise zero set. -/
noncomputable def zeroIndicator {d : ℕ} (u : Ambient d → ℝ) : Ambient d → ℝ :=
  {x | u x = 0}.indicator (fun _ => 1)

/-- Weak-* convergence of the zero-set indicators in the duality of `L∞` with `L¹`. -/
def ZeroIndicatorsWeakStarConverge {d : ℕ} (Ω : Set (Ambient d))
    (f : ℕ → Ambient d → ℝ) : Prop :=
  let μ := volume.restrict Ω
  (∀ k, MemLp (zeroIndicator (f k)) ∞ μ) ∧
    ∃ u : Ambient d → ℝ, MemLp u ∞ μ ∧
      ∀ g : Ambient d → ℝ,
        (MemLp g 1 μ →
          Filter.Tendsto (fun k => ∫ x in Ω, zeroIndicator (f k) x * g x) Filter.atTop
            (𝓝 (∫ x in Ω, u x * g x)))

/-- The extended BV norm of an integrable function, with test fields supported inside `Ω`. -/
noncomputable def bvNorm {d : ℕ} (Ω : Set (Ambient d)) (u : Ambient d → ℝ) : ℝ≥0∞ :=
  eLpNorm u 1 (volume.restrict Ω) +
    ⨆ φ : {φ : Ambient d → Ambient d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ Ω ∧ ∀ x, ‖φ x‖ ≤ 1},
      ENNReal.ofReal (∫ x in Ω,
        u x * (∑ i, (fderiv ℝ φ.val x (EuclideanSpace.single i 1)) i))

theorem main : ∀ (d : ℕ),
    ((1 ≤ d ∧ d ≤ 3) → ∀ Ω : Set (Ambient d),
      (IsSmoothBoundedDomain Ω → ∀ f : ℕ → Ambient d → ℝ,
        ((UniformlyBoundedH2AndContinuous Ω f ∧
            (∀ k, ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f k x) ∧
            ZeroIndicatorsWeakStarConverge Ω f) →
          ∃ C : ℝ≥0, ∀ k,
            MemLp (zeroIndicator (f k)) 1 (volume.restrict Ω) ∧
              bvNorm Ω (zeroIndicator (f k)) ≤ (C : ℝ≥0∞)))) := by
  sorry

end OMA.S_mo_355109
