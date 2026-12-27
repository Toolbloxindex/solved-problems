module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic

/-!
# A 1.913-Competitive Randomized Online Algorithm for Makespan Minimization on Identical Machines

Statements of Theorems 1 and 2 and their asymptotic corollary from
*A 1.913-Competitive Randomized Online Algorithm for Makespan Minimization on Identical Machines*
(Version 2.0, https://doi.org/10.5281/zenodo.25408312).
-/

@[expose] public section

namespace RandomizedMakespan1913

open scoped Classical

/-- A job sequence is valid if every job has strictly positive processing time. -/
def ValidJobs (σ : List ℝ) : Prop := ∀ p ∈ σ, (0 : ℝ) < p

/-- A deterministic online algorithm on `m` identical machines assigns each arriving
job irrevocably to a machine based solely on the prefix of previously arrived jobs
and the current job size. -/
structure DetAlg (m : ℕ) where
  assign : List ℝ → ℝ → Fin m

/-- Execute a deterministic online algorithm from a given prefix and load state. -/
def runDetAux {m : ℕ} (D : DetAlg m) : List ℝ → (Fin m → ℝ) → List ℝ → (Fin m → ℝ)
  | _, loads, [] => loads
  | hist, loads, p :: rest =>
    let j := D.assign hist p
    runDetAux D (hist ++ [p]) (Function.update loads j (loads j + p)) rest

/-- Final machine load vector of deterministic algorithm `D` on job sequence `σ`. -/
def loadsOf {m : ℕ} (D : DetAlg m) (σ : List ℝ) : Fin m → ℝ :=
  runDetAux D [] (fun _ => 0) σ

/-- Makespan of a machine load vector (maximum load across `m` machines). -/
def vecMakespan {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ loads

/-- Makespan of deterministic algorithm `D` on job sequence `σ`. -/
def makespan {m : ℕ} (hm : 0 < m) (D : DetAlg m) (σ : List ℝ) : ℝ :=
  vecMakespan hm (loadsOf D σ)

/-- A randomized online algorithm against an oblivious adversary is a finite convex
combination of deterministic online algorithms. -/
structure RandAlg (m : ℕ) where
  numBranches : ℕ
  weights : Fin numBranches → ℝ
  algs : Fin numBranches → DetAlg m
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum : ∑ i, weights i = 1

/-- Expected makespan of randomized algorithm `A` on job sequence `σ`. -/
def expectedMakespan {m : ℕ} (hm : 0 < m) (A : RandAlg m) (σ : List ℝ) : ℝ :=
  ∑ i : Fin A.numBranches, A.weights i * makespan hm (A.algs i) σ

/-- Offline machine load under a full assignment `f : Fin σ.length → Fin m`. -/
def offlineLoad {m : ℕ} (σ : List ℝ) (f : Fin σ.length → Fin m) (j : Fin m) : ℝ :=
  ∑ i : Fin σ.length, if f i = j then σ.get i else 0

/-- Makespan of an offline assignment `f`. -/
def offlineMakespan {m : ℕ} (hm : 0 < m) (σ : List ℝ) (f : Fin σ.length → Fin m) : ℝ :=
  vecMakespan hm (offlineLoad σ f)

/-- Minimum offline makespan `OPT(σ)` on `m` identical machines. -/
noncomputable def OPT {m : ℕ} (hm : 0 < m) (σ : List ℝ) : ℝ :=
  Finset.inf' Finset.univ ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩ (offlineMakespan hm σ)

/-- Competitive ratio predicate for a randomized algorithm. -/
def IsCompetitive {m : ℕ} (hm : 0 < m) (A : RandAlg m) (r : ℝ) : Prop :=
  ∀ σ : List ℝ, ValidJobs σ → expectedMakespan hm A σ ≤ r * OPT hm σ

/-- Optimal randomized competitive ratio `R_m` on `m` identical machines. -/
noncomputable def R_m (m : ℕ) : ℝ :=
  if hm : 0 < m then sInf { r : ℝ | ∃ A : RandAlg m, IsCompetitive hm A r } else 0

end RandomizedMakespan1913

open RandomizedMakespan1913

set_option warn.sorry false

/-- Theorem 1: For every `m ≥ 10,000`, the optimal randomized competitive ratio for
non-preemptive online makespan minimization on `m` identical parallel machines satisfies
`R_m ≤ 1913 / 1000 = 1.913`, witnessed by an explicit `(11/20, 9/20)` mixture of two
deterministic online schedules. -/
theorem randomized_makespan_upper_1913 (m : ℕ) (hm : 10000 ≤ m) :
    R_m m ≤ 1913 / 1000 ∧
    ∃ D₀ D₁ : DetAlg m, ∀ σ : List ℝ, ValidJobs σ →
      (11 / 20 : ℝ) * makespan (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) D₀ σ +
        (9 / 20 : ℝ) * makespan (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) D₁ σ ≤
        (1913 / 1000 : ℝ) * OPT (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) σ := by sorry

/-- Theorem 2: For every `m ≥ 10,000`, the optimal randomized competitive ratio satisfies
the explicit finite-rounding lower bound `R_m ≥ 9896104151 / 6250000000 - 1 / m`. -/
theorem randomized_makespan_lower_158337 (m : ℕ) (hm : 10000 ≤ m) :
    (9896104151 : ℝ) / 6250000000 - 1 / (m : ℝ) ≤ R_m m := by sorry

/-- Asymptotic corollary of Theorems 1 and 2:
`1.58337666416 ≤ liminf_{m → ∞} R_m ≤ limsup_{m → ∞} R_m ≤ 1.913`. -/
theorem randomized_makespan_asymptotic_bounds :
    (9896104151 : ℝ) / 6250000000 ≤ Filter.liminf R_m Filter.atTop ∧
    Filter.liminf R_m Filter.atTop ≤ Filter.limsup R_m Filter.atTop ∧
    Filter.limsup R_m Filter.atTop ≤ 1913 / 1000 := by sorry
