module

public import Mathlib

@[expose] public section

/-!
# Quantitative Skorokhod embedding

Source: https://mathoverflow.net/questions/420813 (Dor, 2022-04-21; CC BY-SA).
Credit: @Toolbloxindex

For every centered real random variable of finite second moment, the question asks for a
Skorokhod embedding whose stopping-time variance is bounded using a universal constant:
“More precisely, suppose that there is a coupling of $X$ and $N\sim N(0,1)$ such that almost surely $|X-N|\le \epsilon $. Can you find in this case a stopping time $\tau $ such that $X=B_{\tau }$ and also $Var(\tau )\le C \epsilon ^4$?”

Conventions: The constant is a positive real and ε is a nonnegative real, including zero.
The coupling is a probability measure on the Borel space ℝ × ℝ with marginals given by
`HasLaw`, the second being `gaussianReal 0 1`. The hypotheses on X use the Bochner integral
and `MemLp` at exponent two. Time is indexed by ℝ≥0. The witnesses live on a probability
space that can be chosen for the embedding. The equality X = B_τ means that the stopped
value has the law of X on that space. The process satisfies `IsBrownianReal` and is
Brownian relative to the same filtration used in `IsStoppingTime`. The finite stopping
time is coerced to `WithTop ℝ≥0` for the stopping-time predicate and to ℝ for
`variance`. Its `MemLp` condition ensures the variance is finite.

Not stated here: The qualitative Skorokhod embedding theorem and the existence and minimal-variance properties of Root's embedding.
-/

namespace OMA.S_mo_420813

open MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

/-- A coupling of the given law and the standard normal law with the stated almost-sure distance bound. -/
def HasBoundedNormalCoupling (μ : Measure ℝ) (ε : ℝ≥0) : Prop :=
  ∃ γ : Measure (ℝ × ℝ),
    IsProbabilityMeasure γ ∧
      HasLaw Prod.fst μ γ ∧
      HasLaw Prod.snd (gaussianReal 0 1) γ ∧
      (∀ᵐ z ∂γ, |z.1 - z.2| ≤ (ε : ℝ))

/-- A real Brownian motion adapted to the filtration and with future increments independent of its past σ-algebras. -/
def IsBrownianForFiltration {Ω : Type u} {m : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianReal B P ∧
    Adapted ℱ B ∧
    ∀ s t : ℝ≥0, (s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

abbrev claim : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : @Measure Ω m)
        (X : Ω → ℝ) (ε : ℝ≥0),
        (IsProbabilityMeasure P →
          (∫ ω, X ω ∂P) = 0 →
          MemLp X 2 P →
          HasBoundedNormalCoupling (Measure.map X P) ε →
          ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (Q : @Measure Ω' m')
            (ℱ : Filtration ℝ≥0 m') (B : ℝ≥0 → Ω' → ℝ) (τ : Ω' → ℝ≥0),
            IsProbabilityMeasure Q ∧
              IsBrownianForFiltration Q ℱ B ∧
              IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) ∧
              HasLaw (fun ω => B (τ ω) ω) (Measure.map X P) Q ∧
              MemLp (fun ω => (τ ω : ℝ)) 2 Q ∧
              variance (fun ω => (τ ω : ℝ)) Q ≤ C * (ε : ℝ) ^ 4)

end OMA.S_mo_420813


/-!
# A counterexample to a fourth-power variance bound for Brownian embeddings

A centered square-integrable law may admit a coupling within ε of a standard normal even though there is no universal constant C giving a Skorokhod embedding with square-integrable stopping time and variance at most Cε⁴.

Mathematical source: https://mathoverflow.net/questions/420813
-/

theorem OMA.disproof : ¬ (@OMA.S_mo_420813.claim) := by
  sorry
