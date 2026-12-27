module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Sharp Three-Steady-State Bound and Bistability for Odd-Order Sequestration Networks

Challenge interface for Theorem 1 and Corollary 3 of
[Zenodo DOI 10.5281/zenodo.25002955](https://doi.org/10.5281/zenodo.25002955),
settling Conjecture 1 of Xiaoxian Tang and Jie Wang
(*Discrete Contin. Dyn. Syst. Ser. B* 26(3), 2021, 1337-1357)
for every odd order `n ≥ 3`, every integer production factor `m ≥ 2`,
and every strictly positive mass-action rate vector.
-/

@[expose] public section

open scoped Matrix

namespace TangWang

/-- General positive chain parameters `(a, b, d, c)` for an `n`-species sequestration network,
where `d 0` already incorporates the conversion loss `k` and `c = m * k > 0`. -/
structure ChainParams (n : ℕ) where
  a : Fin (n - 1) → ℝ
  b : Fin n → ℝ
  d : Fin n → ℝ
  c : ℝ
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  hd : ∀ i, 0 < d i
  hc : 0 < c

/-- Literal physical mass-action rate constants for the fully open sequestration network
`\widetilde K_{m,n}`:
- pair removals `X_i + X_{i+1} → 0` with rates `a_i > 0` (`0 ≤ i < n - 1`),
- conversion `X_1 → m X_n` with rate `k > 0`,
- inflows `0 → X_i` with rates `b_i > 0` (`0 ≤ i < n`),
- linear outflows `X_i → 0` with rates `e_i > 0` (`0 ≤ i < n`). -/
structure SequestrationNetwork (n m : ℕ) where
  a : Fin (n - 1) → ℝ
  k : ℝ
  b : Fin n → ℝ
  e : Fin n → ℝ
  ha : ∀ i, 0 < a i
  hk : 0 < k
  hb : ∀ i, 0 < b i
  he : ∀ i, 0 < e i

/-- Reduce physical mass-action rates to `ChainParams` by setting `d 0 = e 0 + k`,
`d i = e i` for `i > 0`, and `c = m * k`. -/
def SequestrationNetwork.toChainParams {n m : ℕ} (N : SequestrationNetwork n m)
    (hm : 1 ≤ m) : ChainParams n where
  a := N.a
  b := N.b
  d := fun i => if i.val = 0 then N.e i + N.k else N.e i
  c := (m : ℝ) * N.k
  ha := N.ha
  hb := N.hb
  hd := fun i =>
    dite (i.val = 0)
      (fun h => (ite_eq_left h).symm ▸ add_pos (N.he i) N.hk)
      (fun h => (ite_eq_right h).symm ▸ N.he i)
  hc := mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)) N.hk

namespace ChainParams

variable {n : ℕ} (P : ChainParams n)

/-- Safe `ℕ`-indexed accessor for pair-removal rates `a_i`. -/
def aVal (i : ℕ) : ℝ := if h : i < n - 1 then P.a ⟨i, h⟩ else 1

/-- Safe `ℕ`-indexed accessor for inflows `b_i`. -/
def bVal (i : ℕ) : ℝ := if h : i < n then P.b ⟨i, h⟩ else 1

/-- Safe `ℕ`-indexed accessor for total linear losses `d_i`. -/
def dVal (i : ℕ) : ℝ := if h : i < n then P.d ⟨i, h⟩ else 1

/-- Pair-removal flux `y_j = a_j x_j x_{j+1}` for `j + 1 < n`, and `0` out of range. -/
def pairFlux (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j + 1 < n then
    P.a ⟨j, Nat.lt_sub_of_add_lt h⟩ * x ⟨j, Nat.lt_of_succ_lt h⟩ * x ⟨j + 1, h⟩
  else 0

/-- Mass-action vector field `f(x)` of the fully open sequestration network. -/
def vectorField (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  P.b i +
    (if h : i.val + 1 = n then P.c * x ⟨0, h ▸ Nat.succ_pos i.val⟩ else 0) -
    P.d i * x i -
    (if _h : 0 < i.val then P.pairFlux x (i.val - 1) else 0) -
    (if _h : i.val + 1 < n then P.pairFlux x i.val else 0)

/-- Predicate for a positive steady state of `P.vectorField`. -/
def IsSeqSteadyState (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i, P.vectorField x i = 0

/-- The set of all positive steady states of `P`. -/
def seqSteadyStates : Set (Fin n → ℝ) :=
  {x | P.IsSeqSteadyState x}

/-- Exact Jacobian matrix `Df(x)` of `P.vectorField` at `x : Fin n → ℝ`. -/
def jacobian (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then
      -P.d i
      - (if h : 0 < i.val then
          P.a ⟨i.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h) i.isLt⟩ *
            x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) i.isLt⟩
        else 0)
      - (if h : i.val + 1 < n then
          P.a ⟨i.val, Nat.lt_sub_of_add_lt h⟩ * x ⟨i.val + 1, h⟩
        else 0)
    else 0)
    + (if h : j.val + 1 = i.val then
        -P.a ⟨j.val, Nat.lt_sub_of_add_lt (h.symm ▸ i.isLt)⟩ * x i
      else 0)
    + (if h : i.val + 1 = j.val then
        -P.a ⟨i.val, Nat.lt_sub_of_add_lt (h.symm ▸ j.isLt)⟩ * x i
      else 0)
    + (if i.val + 1 = n ∧ j.val = 0 then P.c else 0)

noncomputable section

/-- Recursive computation of `(x_i(t), y_i(t))` along the positive chain starting at `x_0(t) = t`. -/
def chainPair (P : ChainParams n) : ℕ → ℝ → ℝ × ℝ
  | 0, t => (t, P.bVal 0 - P.dVal 0 * t)
  | i + 1, t =>
    let p := P.chainPair i t
    let x' := p.2 / (P.aVal i * p.1)
    (x', P.bVal (i + 1) - P.dVal (i + 1) * x' - p.2)

/-- `i`-th concentration `x_i(t)` along the chain (0-indexed). -/
def chainX (P : ChainParams n) (i : ℕ) (t : ℝ) : ℝ := (P.chainPair i t).1

/-- `i`-th pair-removal flux `y_i(t) = a_i x_i(t) x_{i+1}(t)` along the chain (0-indexed). -/
def chainY (P : ChainParams n) (i : ℕ) (t : ℝ) : ℝ := (P.chainPair i t).2

/-- Terminal loss `G(t) = d_{n-1} x_{n-1}(t) + y_{n-2}(t)`. -/
def terminalLoss (t : ℝ) : ℝ :=
  P.dVal (n - 1) * P.chainX (n - 1) t + P.chainY (n - 2) t

/-- Prefix admissibility domain where `x_0, ..., x_k > 0` and `y_0, ..., y_{k-1} > 0`. -/
def domPrefix (P : ChainParams n) : ℕ → Set ℝ
  | 0 => Set.Ioi 0
  | k + 1 => {t ∈ P.domPrefix k | 0 < P.chainY k t}

/-- Full positive chain domain `I = domPrefix P (n - 1)`. -/
def domChain : Set ℝ := P.domPrefix (n - 1)

/-- Extended anchored secant slope `H(t) = (G(t) - G(t₀)) / (t - t₀)` for `t ≠ t₀` and
`H(t₀) = G'(t₀)`. -/
def anchoredSecant (t₀ t : ℝ) : ℝ :=
  if t = t₀ then deriv P.terminalLoss t₀
  else (P.terminalLoss t - P.terminalLoss t₀) / (t - t₀)

end

end ChainParams

/-- Literal mass-action vector field directly in terms of physical rates `(a, k, b, e, m)`. -/
def SequestrationNetwork.vectorField {n m : ℕ} (N : SequestrationNetwork n m)
    (hm : 1 ≤ m) (x : Fin n → ℝ) : Fin n → ℝ :=
  (N.toChainParams hm).vectorField x

/-- Literal positive mass-action steady states of `\widetilde K_{m,n}`. -/
def SequestrationNetwork.posSteadyStates {n m : ℕ} (N : SequestrationNetwork n m)
    (hm : 1 ≤ m) : Set (Fin n → ℝ) :=
  (N.toChainParams hm).seqSteadyStates

/-- Exact Jacobian matrix `Df(x)` for a physical `SequestrationNetwork n m`. -/
def SequestrationNetwork.jacobian {n m : ℕ} (N : SequestrationNetwork n m) (hm : 1 ≤ m)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (N.toChainParams hm).jacobian x

/-- Hurwitz stability predicate: every complex eigenvalue of `M` has strictly negative real part. -/
def IsHurwitz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (u : Fin n → ℂ), u ≠ 0 → M.map Complex.ofReal *ᵥ u = μ • u → μ.re < 0

/-- Linear instability predicate: `M` admits a strictly positive real eigenvalue. -/
def HasPosRealEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (μ : ℝ) (u : Fin n → ℝ), 0 < μ ∧ u ≠ 0 ∧ M *ᵥ u = μ • u

end TangWang

open TangWang

set_option warn.sorry false

/-- **Theorem 1 (Upper Bound, Conjecture 1 of Tang and Wang 2021):**
For every odd `n ≥ 3`, every integer `m ≥ 2`, and every strictly positive rate vector
`N : SequestrationNetwork n m`, the set `S` of positive mass-action steady states
is finite and satisfies `S.ncard ≤ 3`. -/
theorem tang_wang_at_most_three_steady_states
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m) :
    let S := N.posSteadyStates (Nat.le_of_succ_le hm2)
    S.Finite ∧ S.ncard ≤ 3 := by sorry

/-- **Theorem 1 (Nondegeneracy and Full Spectral Stability Pattern):**
Whenever an odd-order fully open sequestration network attains three distinct positive
steady states, all three are nondegenerate and, ordered by increasing first coordinate
`x₁ 0 < x₂ 0 < x₃ 0`, the outer two are Hurwitz stable and the middle one is linearly
unstable (admits a strictly positive real eigenvalue). -/
theorem tang_wang_three_spectral_stability
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (Nat.le_of_succ_le hm2)).ncard = 3) :
    ∃ x₁ x₂ x₃ : Fin n → ℝ,
      x₁ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₃ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      N.posSteadyStates (Nat.le_of_succ_le hm2) = {x₁, x₂, x₃} ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₁).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₂).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (Nat.le_of_succ_le hm2) x₂) ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₃) := by sorry

/-- **Theorem 1 (Unconditional Attainment for All Odd Orders):**
For every odd `n ≥ 3` and every integer `m ≥ 2`, there exists a positive mass-action rate
vector `N : SequestrationNetwork n m` attaining exactly 3 distinct nondegenerate positive
steady states with stability pattern (Hurwitz stable, linearly unstable, Hurwitz stable). -/
theorem tang_wang_three_attained_all_odd
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    ∃ (N : SequestrationNetwork n m) (x₁ x₂ x₃ : Fin n → ℝ),
      (N.posSteadyStates (Nat.le_of_succ_le hm2)).Finite ∧
      (N.posSteadyStates (Nat.le_of_succ_le hm2)).ncard = 3 ∧
      x₁ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₃ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      N.posSteadyStates (Nat.le_of_succ_le hm2) = {x₁, x₂, x₃} ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₁).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₂).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (Nat.le_of_succ_le hm2) x₂) ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₃) := by sorry

/-- **Corollary 3 (Convexity of Anchored Secant Sublevel Sets):**
For every odd `n ≥ 3`, positive `P : ChainParams n`, anchor `t₀ ∈ P.domChain`, and level `γ`,
the strict lower sublevel set `{t ∈ P.domChain | P.anchoredSecant t₀ t < γ}` is convex. -/
theorem tang_wang_sublevel_convex
    {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (P : ChainParams n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (γ : ℝ) :
    Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ} := by sorry

/-- **ODE and Jacobian Fidelity:**
For every `n ≥ 3`, `m ≥ 1`, physical network `N : SequestrationNetwork n m`, and state `x`,
entry `(i, j)` of `N.jacobian` is literally the partial derivative `∂(N.vectorField · i)/∂x_j` at `x`. -/
theorem tang_wang_jacobian_is_literal_deriv
    {n m : ℕ} (hn3 : 3 ≤ n) (hm : 1 ≤ m)
    (N : SequestrationNetwork n m) (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s => N.vectorField hm (Function.update x j s) i)
      (N.jacobian hm x i j) (x j) := by sorry
