module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fixation and time in the birth-death Moran process

In each step a parent is sampled proportionally to fitness. Its type replaces
that of a uniformly chosen neighbor. One uniformly chosen vertex starts mutant.
Fixation means reaching the all-mutant state. The times count all updates,
including those that leave the state unchanged.

For a valid graph and positive fitness the finite boundary system has a unique
solution. The running reward is zero for fixation probability, one for absorption
time and the current fixation probability for the time weighted by fixation.

These results concern [sharp suppression and optimal amplification speed](https://doi.org/10.5281/zenodo.25120528).
The minimum permits fitness-dependent graphs. The two existence results
choose a single sequence or family before quantifying over fitness.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics

/-- Sites occupied by mutants on the labelled vertex set. -/
abbrev State (n : ℕ) := Finset (Fin n)

/-- Simple undirected graph on exactly n vertices. -/
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

variable {n : ℕ} (G : Graph n) (r : ℝ) (S : State n)

/-- Degree of a vertex, viewed as a real number. -/
def deg (v : Fin n) : ℝ := G.degree v

/-- Probability of choosing u as the target when v is the parent. -/
def arrow (v u : Fin n) : ℝ := if G.Adj v u then 1 / deg G v else 0

/-- Reproductive fitness, equal to r on mutants and one on residents. -/
def fit (v : Fin n) : ℝ := if v ∈ S then r else 1

/-- Sum of reproductive fitnesses over all vertices. -/
def total : ℝ := n + (r - 1) * S.card

/-- State after u receives the type of v. -/
def copySite (v u : Fin n) : State n := if v ∈ S then insert u S else S.erase u

/-- Mean increment multiplied by total fitness. -/
def gen (f : State n → ℝ) : ℝ :=
  ∑ v, ∑ u, arrow G v u * (fit r S v * (f (copySite S v u) - f S))

/-- Conditional expectation of f after one update from S. -/
def step (f : State n → ℝ) : ℝ :=
  (∑ v, ∑ u, arrow G v u * (fit r S v * f (copySite S v u))) / total r S

/-- Transition probability from S to T, including holding probability. -/
def kernel (T : State n) : ℝ :=
  step G r S (fun U => if U = T then 1 else 0)

/-- Connectivity and the order assumption that rules out isolated sites. -/
structure Valid (G : Graph n) : Prop where
  size : 2 ≤ n
  conn : G.Connected

/-- States where both types are present. -/
def Interior (S : State n) : Prop := S ≠ ∅ ∧ S ≠ univ

/-- The boundary rows are the identity. Interior rows represent minus the generator. -/
def boundaryOp (G : Graph n) (r : ℝ) (f : State n → ℝ) (S : State n) : ℝ :=
  if Interior S then -gen G r S f else f S

/-- Solution of the finite boundary system with right-hand side b, or zero if unsolvable. -/
def solve (G : Graph n) (r : ℝ) (b : State n → ℝ) : State n → ℝ :=
  if e : ∃ f, boundaryOp G r f = b then e.choose else 0

/-- Expected reward up to absorption with a terminal payment at fixation. -/
def value (G : Graph n) (r c : ℝ) (q : State n → ℝ) :=
  solve G r fun S => if Interior S then total r S * q S else if S = univ then c else 0

/-- Reward recurrence with payment q per interior step and c upon fixation. -/
def Equations (G : Graph n) (r c : ℝ) (q f : State n → ℝ) : Prop :=
  f ∅ = 0 ∧ f univ = c ∧ ∀ S, Interior S → f S = q S + step G r S f

/-- Unit payoff at fixation and zero running reward. -/
def fixationProb (G : Graph n) (r : ℝ) := value G r 1 0

/-- Fixation probability as a function of the initial mutant set. -/
abbrev fixation (G : Graph n) (r : ℝ) := fixationProb G r

/-- Boundary values and one-step equation characterizing fixation probability. -/
def Harmonic (G : Graph n) (r : ℝ) (f : State n → ℝ) : Prop :=
  f ∅ = 0 ∧ f univ = 1 ∧ ∀ S, Interior S → f S = ∑ T, kernel G r S T * f T

/-- Uniform mean over the n singleton initial states. -/
def initialMean (f : State n → ℝ) : ℝ := (1 / (n : ℝ)) * ∑ v, f {v}

/-- Fixation probability from one uniformly located mutant. -/
def rho (G : Graph n) (r : ℝ) := initialMean (fixationProb G r)

/-- All uniform fixation probabilities on connected graphs of this order. -/
def minima (n : ℕ) (r : ℝ) : Finset ℝ :=
  (univ.filter fun G : Graph n => G.Connected).image fun G => rho G r

/-- Minimum attainable probability, with value zero for an empty set of graphs. -/
def p_min (n : ℕ) (r : ℝ) : ℝ :=
  if e : (minima n r).Nonempty then (minima n r).min' e else 0

/-- Expected time to reach either absorbing state from each initial state. -/
def absorption (G : Graph n) (r : ℝ) := value G r 0 1

/-- Expected absorption time with runs ending in extinction counted as zero. -/
def jointTime (G : Graph n) (r : ℝ) := value G r 0 (fixationProb G r)

/-- Expected time given fixation, set to zero when fixation is impossible. -/
def conditional (G : Graph n) (r : ℝ) := jointTime G r / fixationProb G r

/-- Mean absorption time from a uniform singleton. -/
def absTime (G : Graph n) (r : ℝ) := initialMean (absorption G r)

/-- Mean fixation time with the initial distribution conditioned on fixation. -/
def fixTime (G : Graph n) (r : ℝ) := initialMean (jointTime G r) / rho G r

/-- Probability of losing the initial mutant lineage. -/
def extinction (G : Graph n) (r : ℝ) := 1 - rho G r

/-- The conditional recurrence after multiplying by the probability of fixation. -/
def ConditionalEq (G : Graph n) (r : ℝ) (t : State n → ℝ) : Prop :=
  t ∅ = 0 ∧ t univ = 0 ∧
  ∀ S, Interior S → fixationProb G r S * t S =
    fixationProb G r S + ∑ T, kernel G r S T * (fixationProb G r T * t T)

/-- Fitness factor in the bound on slow replacement rates. -/
def slowConstant (r : ℝ) := 128 * r ^ 3

open Real MeasureTheory

/-- Affine argument of the inverse hyperbolic cosine in the optimal profile. -/
def u (r x : ℝ) : ℝ := r - (r - 1 / r) * x / 2

/-- Larger root of the quadratic with root sum twice u and root product one. -/
def A (r x : ℝ) : ℝ := u r x + √(u r x ^ 2 - 1)

/-- Endpoint contribution plus half the integral of the logarithmic profile. -/
def I (r : ℝ) : ℝ := log (A r 0) + (1 / 2) * ∫ x in (0:ℝ)..1, log (A r x)

/-- Asymptotic scale of minimum fixation, including the square root prefactor. -/
def sharpScale (n : ℕ) (r : ℝ) : ℝ :=
  √(log n) / n * exp (2 * √(I r * log n))

/-- Upper cutoff on the logarithmic profile imposed by the larger fitness. -/
def cap (r R : ℝ) : ℝ := arcosh R - arcosh (R / r)

/-- The second fitness caps the logarithm of the optimal drop. -/
def I₂ (r R : ℝ) : ℝ :=
  arcosh R + (1 / 2) * ∫ x in (0:ℝ)..1, min (log (A r x)) (cap r R)

end EvoMoranAsymptotics

open EvoMoranAsymptotics Real Filter

set_option warn.sorry false

/-- The minimum over all connected graphs has the stated scale up to fitness-dependent factors. -/
theorem sharp_min_fixation_asymptotics {r : ℝ} (hr : 1 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      c * sharpScale n r ≤ p_min n r ∧ p_min n r ≤ C * sharpScale n r := by sorry

/-- One graph sequence suppresses every fixed advantageous fitness, with a quantitative rate. -/
theorem universal_suppression_exists :
    ∃ G : ∀ n, Graph n, (∀ n, 2 ≤ n → (G n).Connected) ∧ ∀ r : ℝ, 1 < r →
      Tendsto (fun n : ℕ => log (n * rho (G n) r) / log n) atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, log (n * rho (G n) r) ≤ 64 * √(log n * log (log n)) := by sorry

/-- The larger endpoint term more than compensates for clipping the logarithmic profile. -/
theorem two_fitness_separation {r R : ℝ} (hr : 1 < r) (hR : r < R) : I r < I₂ r R := by sorry

/-- Uniform dichotomy over all connected graphs and its consequence for sequences
attaining the optimal leading constant at the smaller fitness. -/
theorem two_fitness_rigidity {r R : ℝ} (hr : 1 < r) (hR : r < R) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, G.Connected →
      exp ((2 * √(I r) + δ) * √(log n)) ≤ n * rho G r ∨ (n : ℝ)^δ ≤ n * rho G R) ∧
    (∀ F : ∀ n, Graph n, (∀ᶠ n in atTop, (F n).Connected) →
      Tendsto (fun n : ℕ => log (n * rho (F n) r) / √(log n)) atTop (nhds (2 * √(I r))) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ)^δ ≤ n * rho (F n) R) := by sorry

/-- A lower bound on fixation probability gives explicit time bounds using actual extinction. -/
theorem strong_amplification_lower {n : ℕ} {G : Graph n} {r c : ℝ}
    (h : Valid G) (hr : 1 < r) (hc : 0 < c) (hq : c ≤ rho G r) (hn : 4 ≤ n * c ^ 2) :
    let scale := (n : ℝ) * log n / extinction G r ^ 2
    0 < extinction G r ∧
    (1 / (2 * r * slowConstant r)) * scale ≤ fixTime G r ∧
    (c / (2 * r * slowConstant r)) * scale ≤ absTime G r := by sorry

/-- One family attains both time bounds. The edge constants are absolute. -/
theorem strong_amplification_matching :
    ∃ G : ℕ → ∀ n, Graph n, ∀ r : ℝ, 1 < r →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, 512 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
        ∀ n : ℕ, B^2 * (B + 3) ≤ n →
          let H := G B n
          let ε := extinction H r
          let L := (n : ℝ) * log n / ε^2
          Valid H ∧ (c / B ≤ ε ∧ ε ≤ C / B) ∧
          (c^3 * L ≤ absTime H r ∧ absTime H r ≤ C^3 * L) ∧
          (c^3 * L ≤ fixTime H r ∧ fixTime H r ≤ C^3 * L) ∧
          n * B ≤ 52224 * H.edgeFinset.card ∧ H.edgeFinset.card ≤ 103 * (n * B) := by sorry
