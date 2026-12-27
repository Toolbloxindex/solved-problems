module

public import TangWang.CrntCore
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Monotone

/-!
# PositiveChain: Monotone Chain Parameterization and Endpoint Limits

This module formalizes Section 2 and the endpoint-limit portion of Section 4 of
`ALL-ODD-ORDERS.md` for the fully open sequestration network `\widetilde K_{m,n}`
for every `n ≥ 3` (and odd `n` for the terminal monotonicity and endpoint limits).

Main contents:
1. `ChainParams` and `SequestrationNetwork`, with the literal mass-action ODE vector
   field `vectorField` and steady-state set `seqSteadyStates`.
2. Alternating signs `σ i = (-1 : ℝ) ^ i` and the recursive chain `chainX`, `chainY`,
   terminal loss `terminalLoss` (`G`), and scalar residual `residual` (`b_n + c * t - G(t)`).
3. Positive prefix domains `domPrefix P k` and final domain `domChain P`, proved open,
   convex, bounded in `(0, b_0 / d_0)`, with `ContDiffOn ℝ ⊤` regularity (hence `HasDeriv3On`)
   and strict alternating derivative signs `0 < σ k * deriv (chainX P k) t` and
   `0 < (-σ k) * deriv (chainY P k) t`.
4. Exact bijection `chainVec_bijOn` between scalar roots `{t ∈ domChain P | residual P t = 0}`
   and positive mass-action steady states `seqSteadyStates P`.
5. For odd `n ≥ 3` and nonempty `domChain P`: exact open-interval representation
   `domChain P = Set.Ioo α β`, left endpoint limit `terminalLoss → 0` (so `residual → b_n + c α > 0`),
   and right endpoint limit `terminalLoss → +∞` (so `residual → -∞`).
-/

@[expose] public section

namespace TangWang

/-! ## 1. Sequestration Network Parameters and Mass-Action Equations -/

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

lemma aVal_pos (i : ℕ) : 0 < P.aVal i := by
  unfold aVal
  split_ifs with h
  · exact P.ha ⟨i, h⟩
  · exact zero_lt_one

lemma bVal_pos (i : ℕ) : 0 < P.bVal i := by
  unfold bVal
  split_ifs with h
  · exact P.hb ⟨i, h⟩
  · exact zero_lt_one

lemma dVal_pos (i : ℕ) : 0 < P.dVal i := by
  unfold dVal
  split_ifs with h
  · exact P.hd ⟨i, h⟩
  · exact zero_lt_one

lemma aVal_eq {i : ℕ} (h : i < n - 1) : P.aVal i = P.a ⟨i, h⟩ := dite_eq_left h
lemma bVal_eq {i : ℕ} (h : i < n) : P.bVal i = P.b ⟨i, h⟩ := dite_eq_left h
lemma dVal_eq {i : ℕ} (h : i < n) : P.dVal i = P.d ⟨i, h⟩ := dite_eq_left h

/-- Pair-removal flux `y_j = a_j x_j x_{j+1}` for `j + 1 < n`, and `0` out of range. -/
def pairFlux (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j + 1 < n then
    P.a ⟨j, Nat.lt_sub_of_add_lt h⟩ * x ⟨j, Nat.lt_of_succ_lt h⟩ * x ⟨j + 1, h⟩
  else 0

/-- Mass-action vector field `f(x)` of the fully open sequestration network:
- `f_0(x) = b_0 - d_0 x_0 - a_0 x_0 x_1` (for `n ≥ 2`),
- `f_i(x) = b_i - d_i x_i - a_{i-1} x_{i-1} x_i - a_i x_i x_{i+1}` (`0 < i < n - 1`),
- `f_{n-1}(x) = b_{n-1} + c x_0 - d_{n-1} x_{n-1} - a_{n-2} x_{n-2} x_{n-1}`. -/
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

lemma vectorField_zero (hn : 2 ≤ n) (x : Fin n → ℝ) :
    P.vectorField x ⟨0, by omega⟩ =
      P.b ⟨0, by omega⟩ - P.d ⟨0, by omega⟩ * x ⟨0, by omega⟩ -
        P.a ⟨0, by omega⟩ * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ := by
  unfold vectorField pairFlux
  have h1 : ¬ ((0 : ℕ) + 1 = n) := by omega
  have h3 : (0 : ℕ) + 1 < n := by omega
  simp [h1, h3]

lemma vectorField_mid (x : Fin n → ℝ) {i : ℕ} (hi0 : 0 < i) (hin : i + 1 < n) :
    P.vectorField x ⟨i, by omega⟩ =
      P.b ⟨i, by omega⟩ - P.d ⟨i, by omega⟩ * x ⟨i, by omega⟩ -
        P.a ⟨i - 1, by omega⟩ * x ⟨i - 1, by omega⟩ * x ⟨i, by omega⟩ -
        P.a ⟨i, by omega⟩ * x ⟨i, by omega⟩ * x ⟨i + 1, hin⟩ := by
  unfold vectorField pairFlux
  have h1 : ¬ (i + 1 = n) := by omega
  have h2 : i < n := by omega
  have h3 : i - 1 + 1 = i := by omega
  simp [h1, hi0, hin, h3, h2]

lemma vectorField_last (hn : 2 ≤ n) (x : Fin n → ℝ) :
    P.vectorField x ⟨n - 1, by omega⟩ =
      P.b ⟨n - 1, by omega⟩ + P.c * x ⟨0, by omega⟩ -
        P.d ⟨n - 1, by omega⟩ * x ⟨n - 1, by omega⟩ -
        P.a ⟨n - 2, by omega⟩ * x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩ := by
  unfold vectorField pairFlux
  have h1 : n - 1 + 1 = n := by omega
  have h2 : 0 < n - 1 := by omega
  have h5 : n - 1 - 1 = n - 2 := by omega
  have h6 : n - 2 + 1 = n - 1 := by omega
  have h7 : n - 1 < n := by omega
  simp [h1, h2, h5, h6, h7]

end ChainParams

/-- Literal mass-action vector field directly in terms of physical rates `(a, k, b, e, m)`. -/
def SequestrationNetwork.vectorField {n m : ℕ} (N : SequestrationNetwork n m)
    (hm : 1 ≤ m) (x : Fin n → ℝ) : Fin n → ℝ :=
  (N.toChainParams hm).vectorField x

/-- Literal positive mass-action steady states of `\widetilde K_{m,n}`. -/
def SequestrationNetwork.posSteadyStates {n m : ℕ} (N : SequestrationNetwork n m)
    (hm : 1 ≤ m) : Set (Fin n → ℝ) :=
  (N.toChainParams hm).seqSteadyStates

/-! ## 2. Alternating Signs and Recursive Positive Chain -/

/-- Alternating sign `σ i = (-1) ^ i` (`σ 0 = 1`, `σ 1 = -1`, ...). -/
def σ (i : ℕ) : ℝ := (-1 : ℝ) ^ i

lemma σ_zero : σ 0 = 1 := by simp [σ]

lemma σ_succ (i : ℕ) : σ (i + 1) = -σ i := by
  simp [σ, pow_succ]

lemma σ_sq (i : ℕ) : σ i * σ i = 1 := by
  induction i with
  | zero => simp [σ]
  | succ i ih => rw [σ_succ]; linarith

lemma σ_ne_zero (i : ℕ) : σ i ≠ 0 := by
  intro h
  have := σ_sq i
  rw [h, mul_zero] at this
  norm_num at this

lemma σ_eq_one_or_neg_one (i : ℕ) : σ i = 1 ∨ σ i = -1 := by
  induction i with
  | zero => left; exact σ_zero
  | succ i ih =>
    rw [σ_succ]
    rcases ih with h | h
    · right; linarith
    · left; linarith

lemma σ_even {i : ℕ} (hi : Even i) : σ i = 1 := by
  rcases hi with ⟨k, rfl⟩
  simp [σ, ← two_mul, pow_mul]

lemma σ_odd {i : ℕ} (hi : Odd i) : σ i = -1 := by
  rcases hi with ⟨k, rfl⟩
  simp [σ, pow_succ, pow_mul]

lemma σ_last_of_odd {n : ℕ} (hn_odd : Odd n) (hn : 1 ≤ n) : σ (n - 1) = 1 := by
  apply σ_even
  rcases hn_odd with ⟨k, rfl⟩
  exact ⟨k, by omega⟩

lemma σ_prev_last_of_odd {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) : σ (n - 2) = -1 := by
  apply σ_odd
  rcases hn_odd with ⟨k, rfl⟩
  exact ⟨k - 1, by omega⟩

namespace ChainParams

variable {n : ℕ} (P : ChainParams n)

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

@[simp] lemma chainX_zero (t : ℝ) : P.chainX 0 t = t := rfl
@[simp] lemma chainY_zero (t : ℝ) : P.chainY 0 t = P.bVal 0 - P.dVal 0 * t := rfl

lemma chainX_succ (i : ℕ) (t : ℝ) :
    P.chainX (i + 1) t = P.chainY i t / (P.aVal i * P.chainX i t) := rfl

lemma chainY_succ (i : ℕ) (t : ℝ) :
    P.chainY (i + 1) t = P.bVal (i + 1) - P.dVal (i + 1) * P.chainX (i + 1) t - P.chainY i t := rfl

/-- Vector of all `n` concentrations along the chain at `x_0 = t`. -/
def chainVec (t : ℝ) : Fin n → ℝ := fun i => P.chainX i.val t

/-- Terminal loss `G(t) = d_{n-1} x_{n-1}(t) + y_{n-2}(t)`. -/
def terminalLoss (t : ℝ) : ℝ :=
  P.dVal (n - 1) * P.chainX (n - 1) t + P.chainY (n - 2) t

/-- Scalar residual `R(t) = b_{n-1} + c * t - G(t)` of the last steady-state equation. -/
def residual (t : ℝ) : ℝ :=
  P.bVal (n - 1) + P.c * t - P.terminalLoss t

/-! ## 3. Positive Prefix Domains, Smoothness, and Alternating Monotonicity -/

/-- Prefix admissibility domain where `x_0, ..., x_k > 0` and `y_0, ..., y_{k-1} > 0`. -/
def domPrefix (P : ChainParams n) : ℕ → Set ℝ
  | 0 => Set.Ioi 0
  | k + 1 => {t ∈ P.domPrefix k | 0 < P.chainY k t}

/-- Full positive chain domain `I = domPrefix P (n - 1)`. -/
def domChain : Set ℝ := P.domPrefix (n - 1)

lemma domPrefix_succ_subset (k : ℕ) : P.domPrefix (k + 1) ⊆ P.domPrefix k :=
  fun _ ht => ht.1

lemma domPrefix_antitone {j k : ℕ} (h : j ≤ k) : P.domPrefix k ⊆ P.domPrefix j := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact Set.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact Set.Subset.rfl
    · exact (P.domPrefix_succ_subset k).trans (ih (by omega))

lemma chainX_pos_of_mem_domPrefix {k j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    0 < P.chainX j t := by
  induction j with
  | zero =>
    have ht0 : t ∈ P.domPrefix 0 := P.domPrefix_antitone (Nat.zero_le k) ht
    simpa [domPrefix] using ht0
  | succ j ih =>
    have hx : 0 < P.chainX j t := ih (by omega)
    have ht' : t ∈ P.domPrefix (j + 1) := P.domPrefix_antitone hjk ht
    have hy : 0 < P.chainY j t := ht'.2
    rw [chainX_succ]
    exact div_pos hy (mul_pos (P.aVal_pos j) hx)

lemma chainY_pos_of_mem_domPrefix {k j : ℕ} (hjk : j < k) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    0 < P.chainY j t :=
  (P.domPrefix_antitone hjk ht).2

lemma chainX_pos_of_mem_domChain (hn : 1 ≤ n) {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ P.domChain) :
    0 < P.chainX j t :=
  P.chainX_pos_of_mem_domPrefix (k := n - 1) (by omega) ht

lemma chainY_pos_of_mem_domChain {j : ℕ} (hj : j < n - 1) {t : ℝ} (ht : t ∈ P.domChain) :
    0 < P.chainY j t :=
  P.chainY_pos_of_mem_domPrefix (k := n - 1) hj ht

lemma chainY_lt_bVal_of_mem_domPrefix {k j : ℕ} (hjk : j < k) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    P.chainY j t < P.bVal j := by
  have hx : 0 < P.chainX j t := P.chainX_pos_of_mem_domPrefix (by omega) ht
  have hd : 0 < P.dVal j := P.dVal_pos j
  cases j with
  | zero =>
    rw [chainX_zero] at hx
    rw [chainY_zero]
    nlinarith
  | succ j =>
    rw [chainY_succ]
    have hyprev : 0 < P.chainY j t := P.chainY_pos_of_mem_domPrefix (by omega) ht
    nlinarith

lemma chainX_lt_bVal_div_dVal_of_mem_domPrefix {k j : ℕ} (hjk : j < k) {t : ℝ}
    (ht : t ∈ P.domPrefix k) :
    P.chainX j t < P.bVal j / P.dVal j := by
  have hy : 0 < P.chainY j t := P.chainY_pos_of_mem_domPrefix hjk ht
  have hd : 0 < P.dVal j := P.dVal_pos j
  rw [lt_div_iff₀ hd]
  cases j with
  | zero =>
    rw [chainY_zero] at hy
    rw [chainX_zero]
    linarith
  | succ j =>
    rw [chainY_succ] at hy
    have hyprev : 0 < P.chainY j t := P.chainY_pos_of_mem_domPrefix (by omega) ht
    linarith

lemma domChain_subset_Ioo (hn : 2 ≤ n) :
    P.domChain ⊆ Set.Ioo 0 (P.bVal 0 / P.dVal 0) := by
  intro t ht
  refine ⟨?_, ?_⟩
  · simpa [chainX_zero] using P.chainX_pos_of_mem_domChain (by omega) (j := 0) (by omega) ht
  · simpa [chainX_zero] using P.chainX_lt_bVal_div_dVal_of_mem_domPrefix (k := n - 1) (j := 0)
      (by omega) ht

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `chainX P k` and `chainY P k` on `domPrefix P k`. -/
lemma contDiffAt_chainXY (k : ℕ) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    ContDiffAt ℝ ⊤ (P.chainX k) t ∧ ContDiffAt ℝ ⊤ (P.chainY k) t := by
  induction k with
  | zero =>
    constructor
    · change ContDiffAt ℝ ⊤ (fun s => s) t
      exact contDiffAt_id
    · change ContDiffAt ℝ ⊤ (fun s => P.bVal 0 - P.dVal 0 * s) t
      exact contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  | succ k ih =>
    have htk : t ∈ P.domPrefix k := ht.1
    rcases ih htk with ⟨hX, hY⟩
    have hxpos : 0 < P.chainX k t := P.chainX_pos_of_mem_domPrefix le_rfl htk
    have hden_ne : P.aVal k * P.chainX k t ≠ 0 := (mul_pos (P.aVal_pos k) hxpos).ne'
    have hX' : ContDiffAt ℝ ⊤ (P.chainX (k + 1)) t := by
      change ContDiffAt ℝ ⊤ (fun s => P.chainY k s / (P.aVal k * P.chainX k s)) t
      exact hY.div (contDiffAt_const.mul hX) hden_ne
    have hY' : ContDiffAt ℝ ⊤ (P.chainY (k + 1)) t := by
      change ContDiffAt ℝ ⊤
        (fun s => P.bVal (k + 1) - P.dVal (k + 1) * P.chainX (k + 1) s - P.chainY k s) t
      exact (contDiffAt_const.sub (contDiffAt_const.mul hX')).sub hY
    exact ⟨hX', hY'⟩

lemma contDiffAt_chainX {k j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    ContDiffAt ℝ ⊤ (P.chainX j) t :=
  (P.contDiffAt_chainXY j (P.domPrefix_antitone hjk ht)).1

lemma contDiffAt_chainY {k j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    ContDiffAt ℝ ⊤ (P.chainY j) t :=
  (P.contDiffAt_chainXY j (P.domPrefix_antitone hjk ht)).2

lemma differentiableAt_chainX {k j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    DifferentiableAt ℝ (P.chainX j) t :=
  (P.contDiffAt_chainX hjk ht).differentiableAt (by simp)

lemma differentiableAt_chainY {k j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ∈ P.domPrefix k) :
    DifferentiableAt ℝ (P.chainY j) t :=
  (P.contDiffAt_chainY hjk ht).differentiableAt (by simp)

/-- Helper: if `f` has strictly positive or strictly negative derivative everywhere on a convex
set `J`, then `{t ∈ J | 0 < f t}` is convex. -/
private lemma convex_pos_sublevel_of_signed_deriv {J : Set ℝ} (hJ : Convex ℝ J)
    {f : ℝ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdiff : ∀ t ∈ J, DifferentiableAt ℝ f t)
    (hsign : ∀ t ∈ J, 0 < s * deriv f t) :
    Convex ℝ {t ∈ J | 0 < f t} := by
  have hmono : StrictMonoOn (fun t => s * f t) J := by
    refine strictMonoOn_of_deriv_pos hJ ?_ ?_
    · exact fun t ht => ((hdiff t ht).continuousAt.const_mul s).continuousWithinAt
    · intro t ht
      have htJ : t ∈ J := interior_subset ht
      have hd : HasDerivAt (fun x => s * f x) (s * deriv f t) t :=
        (hdiff t htJ).hasDerivAt.const_mul s
      rw [hd.deriv]
      exact hsign t htJ
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hzJ : z ∈ J := hJ.ordConnected.out hx.1 hy.1 hz
  refine ⟨hzJ, ?_⟩
  rcases hs with rfl | rfl
  · have hxz : x ≤ z := hz.1
    rcases eq_or_lt_of_le hxz with rfl | hlt
    · exact hx.2
    · have hlt' := hmono hx.1 hzJ hlt
      simp only [one_mul] at hlt'
      linarith [hx.2]
  · have hzy : z ≤ y := hz.2
    rcases eq_or_lt_of_le hzy with rfl | hlt
    · exact hy.2
    · have hlt' := hmono hzJ hy.1 hlt
      simp only [neg_one_mul] at hlt'
      linarith [hy.2]

/-- Main prefix induction: each `domPrefix P k` is open and convex, and on it
`0 < σ k * deriv (chainX P k) t` and `0 < (-σ k) * deriv (chainY P k) t`. -/
lemma domPrefix_props (k : ℕ) :
    IsOpen (P.domPrefix k) ∧
    Convex ℝ (P.domPrefix k) ∧
    (∀ t ∈ P.domPrefix k, 0 < σ k * deriv (P.chainX k) t) ∧
    (∀ t ∈ P.domPrefix k, 0 < (-σ k) * deriv (P.chainY k) t) := by
  induction k with
  | zero =>
    refine ⟨isOpen_Ioi, convex_Ioi 0, ?_, ?_⟩
    · intro t _
      have hd : HasDerivAt (P.chainX 0) 1 t := by
        change HasDerivAt (fun s : ℝ => s) 1 t
        exact hasDerivAt_id t
      rw [hd.deriv, σ_zero]
      norm_num
    · intro t _
      have hd : HasDerivAt (P.chainY 0) (-P.dVal 0) t := by
        change HasDerivAt (fun s : ℝ => P.bVal 0 - P.dVal 0 * s) (-P.dVal 0) t
        have h1 : HasDerivAt (fun s : ℝ => P.dVal 0 * s) (P.dVal 0) t := by
          simpa using (hasDerivAt_id t).const_mul (P.dVal 0)
        exact h1.const_sub (P.bVal 0)
      rw [hd.deriv, σ_zero]
      linarith [P.dVal_pos 0]
  | succ k ih =>
    rcases ih with ⟨hopen_k, hconv_k, hdx_k, hdy_k⟩
    have hopen_succ : IsOpen (P.domPrefix (k + 1)) := by
      have hcont : ContinuousOn (P.chainY k) (P.domPrefix k) :=
        fun t ht => (P.differentiableAt_chainY le_rfl ht).continuousAt.continuousWithinAt
      exact hcont.isOpen_inter_preimage hopen_k isOpen_Ioi
    have hconv_succ : Convex ℝ (P.domPrefix (k + 1)) := by
      have hs : -σ k = 1 ∨ -σ k = -1 := by
        rcases σ_eq_one_or_neg_one k with h | h
        · right; linarith
        · left; linarith
      exact convex_pos_sublevel_of_signed_deriv hconv_k hs
        (fun t ht => P.differentiableAt_chainY le_rfl ht) hdy_k
    have hdx_succ : ∀ t ∈ P.domPrefix (k + 1), 0 < σ (k + 1) * deriv (P.chainX (k + 1)) t := by
      intro t ht
      have htk : t ∈ P.domPrefix k := ht.1
      have hy_pos : 0 < P.chainY k t := ht.2
      have hx_pos : 0 < P.chainX k t := P.chainX_pos_of_mem_domPrefix le_rfl htk
      have ha_pos : 0 < P.aVal k := P.aVal_pos k
      have hdX : HasDerivAt (P.chainX k) (deriv (P.chainX k) t) t :=
        (P.differentiableAt_chainX le_rfl htk).hasDerivAt
      have hdY : HasDerivAt (P.chainY k) (deriv (P.chainY k) t) t :=
        (P.differentiableAt_chainY le_rfl htk).hasDerivAt
      have hdDen : HasDerivAt (fun s => P.aVal k * P.chainX k s)
          (P.aVal k * deriv (P.chainX k) t) t := hdX.const_mul (P.aVal k)
      have hden_ne : P.aVal k * P.chainX k t ≠ 0 := (mul_pos ha_pos hx_pos).ne'
      have hdX' : HasDerivAt (P.chainX (k + 1))
          ((deriv (P.chainY k) t * (P.aVal k * P.chainX k t) -
            P.chainY k t * (P.aVal k * deriv (P.chainX k) t)) /
            (P.aVal k * P.chainX k t) ^ 2) t := by
        change HasDerivAt (fun s => P.chainY k s / (P.aVal k * P.chainX k s)) _ t
        exact hdY.div hdDen hden_ne
      rw [hdX'.deriv, σ_succ]
      have h1 : 0 < (-σ k) * deriv (P.chainY k) t := hdy_k t htk
      have h2 : 0 < σ k * deriv (P.chainX k) t := hdx_k t htk
      have hnum : 0 < (-σ k) * (deriv (P.chainY k) t * (P.aVal k * P.chainX k t) -
            P.chainY k t * (P.aVal k * deriv (P.chainX k) t)) := by
        have heq : (-σ k) * (deriv (P.chainY k) t * (P.aVal k * P.chainX k t) -
            P.chainY k t * (P.aVal k * deriv (P.chainX k) t)) =
            ((-σ k) * deriv (P.chainY k) t) * (P.aVal k * P.chainX k t) +
            (P.chainY k t * P.aVal k) * (σ k * deriv (P.chainX k) t) := by ring
        rw [heq]
        positivity
      have hden_pos : 0 < (P.aVal k * P.chainX k t) ^ 2 := sq_pos_of_pos (mul_pos ha_pos hx_pos)
      calc 0 < (-σ k) * (deriv (P.chainY k) t * (P.aVal k * P.chainX k t) -
                P.chainY k t * (P.aVal k * deriv (P.chainX k) t)) /
                (P.aVal k * P.chainX k t) ^ 2 := div_pos hnum hden_pos
        _ = (-σ k) * ((deriv (P.chainY k) t * (P.aVal k * P.chainX k t) -
                P.chainY k t * (P.aVal k * deriv (P.chainX k) t)) /
                (P.aVal k * P.chainX k t) ^ 2) := by ring
    have hdy_succ : ∀ t ∈ P.domPrefix (k + 1), 0 < (-σ (k + 1)) * deriv (P.chainY (k + 1)) t := by
      intro t ht
      have htk : t ∈ P.domPrefix k := ht.1
      have hdX' : HasDerivAt (P.chainX (k + 1)) (deriv (P.chainX (k + 1)) t) t :=
        (P.differentiableAt_chainX le_rfl ht).hasDerivAt
      have hdY : HasDerivAt (P.chainY k) (deriv (P.chainY k) t) t :=
        (P.differentiableAt_chainY le_rfl htk).hasDerivAt
      have hdY' : HasDerivAt (P.chainY (k + 1))
          (0 - P.dVal (k + 1) * deriv (P.chainX (k + 1)) t - deriv (P.chainY k) t) t := by
        change HasDerivAt
          (fun s => P.bVal (k + 1) - P.dVal (k + 1) * P.chainX (k + 1) s - P.chainY k s) _ t
        exact ((hasDerivAt_const t (P.bVal (k + 1))).sub
          (hdX'.const_mul (P.dVal (k + 1)))).sub hdY
      rw [hdY'.deriv]
      have h1 : 0 < σ (k + 1) * deriv (P.chainX (k + 1)) t := hdx_succ t ht
      have h2 : 0 < (-σ k) * deriv (P.chainY k) t := hdy_k t htk
      have hd_pos : 0 < P.dVal (k + 1) := P.dVal_pos (k + 1)
      have heq : (-σ (k + 1)) * (0 - P.dVal (k + 1) * deriv (P.chainX (k + 1)) t -
          deriv (P.chainY k) t) =
          P.dVal (k + 1) * (σ (k + 1) * deriv (P.chainX (k + 1)) t) +
          (-σ k) * deriv (P.chainY k) t := by
        rw [σ_succ]
        ring
      rw [heq]
      positivity
    exact ⟨hopen_succ, hconv_succ, hdx_succ, hdy_succ⟩

lemma isOpen_domChain : IsOpen P.domChain := (P.domPrefix_props (n - 1)).1
lemma convex_domChain : Convex ℝ P.domChain := (P.domPrefix_props (n - 1)).2.1

lemma signed_deriv_chainX_pos {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ P.domChain) :
    0 < σ j * deriv (P.chainX j) t :=
  (P.domPrefix_props j).2.2.1 t (P.domPrefix_antitone (by omega) ht)

lemma signed_deriv_chainY_pos {j : ℕ} (hj : j < n - 1) {t : ℝ} (ht : t ∈ P.domChain) :
    0 < (-σ j) * deriv (P.chainY j) t :=
  (P.domPrefix_props j).2.2.2 t (P.domPrefix_antitone (by omega) ht)

/-- Smoothness (`ContDiffOn ℝ ⊤`) implies `HasDeriv3On` on any open set. -/
lemma hasDeriv3On_of_contDiffOn_top {f : ℝ → ℝ} {S : Set ℝ}
    (hopen : IsOpen S) (hf : ContDiffOn ℝ ⊤ f S) :
    HasDeriv3On f (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f))) S := by
  have hf1 : ContDiffOn ℝ ⊤ (deriv f) S :=
    hf.deriv_of_isOpen hopen (by simp)
  have hf2 : ContDiffOn ℝ ⊤ (deriv (deriv f)) S :=
    hf1.deriv_of_isOpen hopen (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (hf.differentiableOn (by simp) t ht).differentiableAt (hopen.mem_nhds ht) |>.hasDerivAt
  · intro t ht
    exact (hf1.differentiableOn (by simp) t ht).differentiableAt (hopen.mem_nhds ht) |>.hasDerivAt
  · intro t ht
    exact (hf2.differentiableOn (by simp) t ht).differentiableAt (hopen.mem_nhds ht) |>.hasDerivAt

lemma contDiffOn_chainX {j : ℕ} (hj : j < n) : ContDiffOn ℝ ⊤ (P.chainX j) P.domChain :=
  fun t ht => (P.contDiffAt_chainX (k := n - 1) (by omega) ht).contDiffWithinAt

lemma contDiffOn_chainY {j : ℕ} (hj : j < n - 1) : ContDiffOn ℝ ⊤ (P.chainY j) P.domChain :=
  fun t ht => (P.contDiffAt_chainY (k := n - 1) (by omega) ht).contDiffWithinAt

lemma contDiffOn_terminalLoss (hn : 2 ≤ n) : ContDiffOn ℝ ⊤ P.terminalLoss P.domChain := by
  unfold terminalLoss
  exact (contDiffOn_const.mul (P.contDiffOn_chainX (by omega))).add
    (P.contDiffOn_chainY (by omega))

lemma contDiffOn_residual (hn : 2 ≤ n) : ContDiffOn ℝ ⊤ P.residual P.domChain := by
  unfold residual
  exact (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).sub (P.contDiffOn_terminalLoss hn)

lemma hasDeriv3On_terminalLoss (hn : 2 ≤ n) :
    HasDeriv3On P.terminalLoss
      (deriv P.terminalLoss)
      (deriv (deriv P.terminalLoss))
      (deriv (deriv (deriv P.terminalLoss)))
      P.domChain :=
  hasDeriv3On_of_contDiffOn_top P.isOpen_domChain (P.contDiffOn_terminalLoss hn)

lemma hasDerivAt_residual (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ P.domChain) :
    HasDerivAt P.residual (P.c - deriv P.terminalLoss t) t := by
  unfold residual
  have hG : HasDerivAt P.terminalLoss (deriv P.terminalLoss t) t :=
    (P.hasDeriv3On_terminalLoss hn).deriv1 t ht
  have hc : HasDerivAt (fun x => P.bVal (n - 1) + P.c * x) P.c t :=
    hasDerivAt_affine (P.bVal (n - 1)) P.c t
  exact hc.sub hG

lemma deriv_residual (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ P.domChain) :
    deriv P.residual t = P.c - deriv P.terminalLoss t :=
  (P.hasDerivAt_residual hn ht).deriv

lemma hasDerivAt_deriv_residual (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ P.domChain) :
    HasDerivAt (fun x => P.c - deriv P.terminalLoss x)
      (-deriv (deriv P.terminalLoss) t) t :=
  ((P.hasDeriv3On_terminalLoss hn).deriv2 t ht).const_sub P.c

lemma strictMonoOn_signed_chainX {j : ℕ} (hj : j < n) :
    StrictMonoOn (fun t => σ j * P.chainX j t) P.domChain := by
  refine strictMonoOn_of_deriv_pos P.convex_domChain ?_ ?_
  · exact fun t ht =>
      ((P.differentiableAt_chainX (k := n - 1) (by omega) ht).continuousAt.const_mul
        (σ j)).continuousWithinAt
  · intro t ht
    have htI : t ∈ P.domChain := interior_subset ht
    have hd : HasDerivAt (fun x => σ j * P.chainX j x) (σ j * deriv (P.chainX j) t) t :=
      (P.differentiableAt_chainX (k := n - 1) (by omega) htI).hasDerivAt.const_mul (σ j)
    rw [hd.deriv]
    exact P.signed_deriv_chainX_pos hj htI

lemma strictMonoOn_signed_chainY {j : ℕ} (hj : j < n - 1) :
    StrictMonoOn (fun t => (-σ j) * P.chainY j t) P.domChain := by
  refine strictMonoOn_of_deriv_pos P.convex_domChain ?_ ?_
  · exact fun t ht =>
      ((P.differentiableAt_chainY (k := n - 1) (by omega) ht).continuousAt.const_mul
        (-σ j)).continuousWithinAt
  · intro t ht
    have htI : t ∈ P.domChain := interior_subset ht
    have hd : HasDerivAt (fun x => (-σ j) * P.chainY j x) ((-σ j) * deriv (P.chainY j) t) t :=
      (P.differentiableAt_chainY (k := n - 1) (by omega) htI).hasDerivAt.const_mul (-σ j)
    rw [hd.deriv]
    exact P.signed_deriv_chainY_pos hj htI

lemma strictMonoOn_chainX_of_even {j : ℕ} (hj : j < n) (heven : Even j) :
    StrictMonoOn (P.chainX j) P.domChain := by
  have h := P.strictMonoOn_signed_chainX hj
  simpa [σ_even heven] using h

lemma strictAntiOn_chainX_of_odd {j : ℕ} (hj : j < n) (hodd : Odd j) :
    StrictAntiOn (P.chainX j) P.domChain := by
  intro x hx y hy hxy
  have h := P.strictMonoOn_signed_chainX hj hx hy hxy
  rw [σ_odd hodd] at h
  linarith

lemma strictMonoOn_chainY_of_odd {j : ℕ} (hj : j < n - 1) (hodd : Odd j) :
    StrictMonoOn (P.chainY j) P.domChain := by
  have h := P.strictMonoOn_signed_chainY hj
  simpa [σ_odd hodd] using h

lemma strictAntiOn_chainY_of_even {j : ℕ} (hj : j < n - 1) (heven : Even j) :
    StrictAntiOn (P.chainY j) P.domChain := by
  intro x hx y hy hxy
  have h := P.strictMonoOn_signed_chainY hj hx hy hxy
  rw [σ_even heven] at h
  linarith

/-! ## 4. Exact Bijection with Positive Mass-Action Steady States -/

lemma pairFlux_chainVec (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 < n) {t : ℝ} (ht : t ∈ P.domChain) :
    P.pairFlux (P.chainVec t) j = P.chainY j t := by
  unfold pairFlux chainVec
  rw [dite_eq_left hj]
  have hx : 0 < P.chainX j t := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht
  have ha : 0 < P.a ⟨j, by omega⟩ := P.ha ⟨j, by omega⟩
  rw [chainX_succ, P.aVal_eq (by omega)]
  field_simp [ha.ne', hx.ne']

lemma vectorField_chainVec_lt (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ P.domChain)
    {i : Fin n} (hi : i.val + 1 < n) :
    P.vectorField (P.chainVec t) i = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hipos
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0.symm
    rw [hi_eq, P.vectorField_zero hn]
    have hpf := P.pairFlux_chainVec hn (j := 0) (by omega) ht
    unfold pairFlux at hpf
    rw [dite_eq_left (by omega)] at hpf
    have h0 : P.a ⟨0, by omega⟩ * P.chainVec t ⟨0, by omega⟩ * P.chainVec t ⟨1, by omega⟩ =
        P.chainY 0 t := hpf
    rw [h0, chainY_zero, P.bVal_eq (by omega), P.dVal_eq (by omega)]
    change P.b ⟨0, by omega⟩ - P.d ⟨0, by omega⟩ * P.chainX 0 t -
      (P.b ⟨0, by omega⟩ - P.d ⟨0, by omega⟩ * t) = 0
    simp [chainX_zero]
  · have hi_eq : i = ⟨i.val, i.isLt⟩ := rfl
    rw [hi_eq, P.vectorField_mid (P.chainVec t) hipos hi]
    have hpf1 := P.pairFlux_chainVec hn (j := i.val - 1) (by omega) ht
    have hpf2 := P.pairFlux_chainVec hn (j := i.val) hi ht
    unfold pairFlux at hpf1 hpf2
    rw [dite_eq_left (by omega)] at hpf1
    rw [dite_eq_left hi] at hpf2
    have hsub : i.val - 1 + 1 = i.val := by omega
    have h1 : P.a ⟨i.val - 1, by omega⟩ * P.chainVec t ⟨i.val - 1, by omega⟩ *
        P.chainVec t ⟨i.val, i.isLt⟩ = P.chainY (i.val - 1) t := by
      simpa [hsub] using hpf1
    have h2 : P.a ⟨i.val, by omega⟩ * P.chainVec t ⟨i.val, i.isLt⟩ *
        P.chainVec t ⟨i.val + 1, hi⟩ = P.chainY i.val t := hpf2
    rw [h1, h2]
    have hys : P.chainY i.val t = P.chainY ((i.val - 1) + 1) t := by rw [hsub]
    rw [hys, chainY_succ, hsub, P.bVal_eq i.isLt, P.dVal_eq i.isLt]
    change P.b ⟨i.val, i.isLt⟩ - P.d ⟨i.val, i.isLt⟩ * P.chainX i.val t -
      P.chainY (i.val - 1) t -
      (P.b ⟨i.val, i.isLt⟩ - P.d ⟨i.val, i.isLt⟩ * P.chainX i.val t - P.chainY (i.val - 1) t) = 0
    ring

lemma vectorField_chainVec_last (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ P.domChain) :
    P.vectorField (P.chainVec t) ⟨n - 1, by omega⟩ = P.residual t := by
  rw [P.vectorField_last hn]
  have hpf := P.pairFlux_chainVec hn (j := n - 2) (by omega) ht
  unfold pairFlux at hpf
  rw [dite_eq_left (by omega)] at hpf
  have hsub : n - 2 + 1 = n - 1 := by omega
  have h1 : P.a ⟨n - 2, by omega⟩ * P.chainVec t ⟨n - 2, by omega⟩ *
      P.chainVec t ⟨n - 1, by omega⟩ = P.chainY (n - 2) t := by
    simpa [hsub] using hpf
  rw [h1]
  unfold residual terminalLoss chainVec
  rw [P.bVal_eq (by omega), P.dVal_eq (by omega), chainX_zero]
  ring

/-- Reconstruct chain membership and equality from any positive steady state. -/
lemma eq_chainVec_of_isSeqSteadyState (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : P.IsSeqSteadyState x) :
    let t := x ⟨0, by omega⟩
    t ∈ P.domChain ∧ P.chainVec t = x ∧ P.residual t = 0 := by
  intro t
  have hrec : ∀ k (hk : k < n),
      t ∈ P.domPrefix k ∧
      P.chainX k t = x ⟨k, hk⟩ ∧
      (∀ hk' : k + 1 < n, P.chainY k t = P.a ⟨k, by omega⟩ * x ⟨k, hk⟩ * x ⟨k + 1, hk'⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨hx.1 ⟨0, hk⟩, rfl, ?_⟩
      intro hk'
      have h0 := hx.2 ⟨0, hk⟩
      rw [P.vectorField_zero hn] at h0
      rw [chainY_zero, P.bVal_eq (by omega), P.dVal_eq (by omega)]
      linarith
    | succ k ih =>
      intro hk
      obtain ⟨htk, hXk, hYk⟩ := ih (by omega)
      have hyk_eq : P.chainY k t = P.a ⟨k, by omega⟩ * x ⟨k, by omega⟩ * x ⟨k + 1, hk⟩ := hYk hk
      have hyk_pos : 0 < P.chainY k t := by
        rw [hyk_eq]
        exact mul_pos (mul_pos (P.ha ⟨k, by omega⟩) (hx.1 ⟨k, by omega⟩)) (hx.1 ⟨k + 1, hk⟩)
      have htk1 : t ∈ P.domPrefix (k + 1) := ⟨htk, hyk_pos⟩
      have hXk1 : P.chainX (k + 1) t = x ⟨k + 1, hk⟩ := by
        rw [chainX_succ, hyk_eq, hXk, P.aVal_eq (by omega)]
        field_simp [(P.ha ⟨k, by omega⟩).ne', (hx.1 ⟨k, by omega⟩).ne']
      refine ⟨htk1, hXk1, ?_⟩
      intro hk'
      have hmid := hx.2 ⟨k + 1, hk⟩
      rw [P.vectorField_mid x (by omega) hk'] at hmid
      rw [chainY_succ, hXk1, hyk_eq, P.bVal_eq hk, P.dVal_eq hk]
      have hsub : k + 1 - 1 = k := by omega
      simp only [hsub] at hmid
      linarith
  have htI : t ∈ P.domChain := (hrec (n - 1) (by omega)).1
  have hvec : P.chainVec t = x := by
    funext i
    exact (hrec i.val i.isLt).2.1
  have hres : P.residual t = 0 := by
    rw [← P.vectorField_chainVec_last hn htI, hvec]
    exact hx.2 ⟨n - 1, by omega⟩
  exact ⟨htI, hvec, hres⟩

/-- Exact bijection between scalar roots `{t ∈ domChain P | residual P t = 0}` and
positive mass-action steady states `seqSteadyStates P`. -/
theorem chainVec_bijOn (hn : 2 ≤ n) :
    Set.BijOn P.chainVec {t ∈ P.domChain | P.residual t = 0} P.seqSteadyStates := by
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨ht, hres⟩
    refine ⟨fun i => P.chainX_pos_of_mem_domChain (by omega) i.isLt ht, fun i => ?_⟩
    by_cases hi : i.val + 1 < n
    · exact P.vectorField_chainVec_lt hn ht hi
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
      rw [hi_eq, P.vectorField_chainVec_last hn ht, hres]
  · intro t₁ _ t₂ _ heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simpa [chainVec, chainX_zero] using h0
  · intro x hx
    obtain ⟨htI, hvec, hres⟩ := P.eq_chainVec_of_isSeqSteadyState hn hx
    exact ⟨x ⟨0, by omega⟩, ⟨htI, hres⟩, hvec⟩

/-! ## 5. Open-Interval Representation and Endpoint Limits (Odd `n ≥ 3`) -/

/-- Any nonempty, open, convex, bounded subset of `ℝ` is the open interval `(sInf S, sSup S)`. -/
lemma eq_Ioo_sInf_sSup_of_isOpen_convex {S : Set ℝ}
    (hopen : IsOpen S) (hconv : Convex ℝ S) (hne : S.Nonempty)
    (hbddL : BddBelow S) (hbddU : BddAbove S) :
    S = Set.Ioo (sInf S) (sSup S) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hlt_mem : x - ε / 2 ∈ S := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hgt_mem : x + ε / 2 ∈ S := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    exact ⟨lt_of_le_of_lt (csInf_le hbddL hlt_mem) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hbddU hgt_mem)⟩
  · rintro ⟨hα, hβ⟩
    obtain ⟨a, haS, hax⟩ := exists_lt_of_csInf_lt hne hα
    obtain ⟨b, hbS, hxb⟩ := exists_lt_of_lt_csSup hne hβ
    exact hconv.ordConnected.out haS hbS ⟨hax.le, hxb.le⟩

lemma domChain_bddBelow (hn : 2 ≤ n) : BddBelow P.domChain :=
  ⟨0, fun _ ht => (P.domChain_subset_Ioo hn ht).1.le⟩

lemma domChain_bddAbove (hn : 2 ≤ n) : BddAbove P.domChain :=
  ⟨P.bVal 0 / P.dVal 0, fun _ ht => (P.domChain_subset_Ioo hn ht).2.le⟩

lemma domChain_eq_Ioo (hn : 2 ≤ n) (hne : P.domChain.Nonempty) :
    P.domChain = Set.Ioo (sInf P.domChain) (sSup P.domChain) :=
  eq_Ioo_sInf_sSup_of_isOpen_convex P.isOpen_domChain P.convex_domChain hne
    (P.domChain_bddBelow hn) (P.domChain_bddAbove hn)

lemma sInf_lt_sSup_domChain (hn : 2 ≤ n) (hne : P.domChain.Nonempty) :
    sInf P.domChain < sSup P.domChain := by
  obtain ⟨t, ht⟩ := hne
  rw [P.domChain_eq_Ioo hn ⟨t, ht⟩] at ht
  exact ht.1.trans ht.2

lemma sInf_domChain_nonneg (hn : 2 ≤ n) (hne : P.domChain.Nonempty) :
    0 ≤ sInf P.domChain :=
  le_csInf hne fun _ ht => (P.domChain_subset_Ioo hn ht).1.le

/-- Helper: every bounded monotone or antitone function on `Ioo α β` (`α < β`) has a finite
one-sided limit at `α⁺` and at `β⁻`. -/
private lemma exists_tendsto_left_of_monotone_or_antitone {α β : ℝ} (hαβ : α < β)
    {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Ioo α β) ∨ AntitoneOn f (Set.Ioo α β))
    (hbddL : BddBelow (f '' Set.Ioo α β)) (hbddU : BddAbove (f '' Set.Ioo α β)) :
    ∃ L : ℝ, Filter.Tendsto f (nhdsWithin α (Set.Ioi α)) (nhds L) := by
  have hne : (Set.Ioo α β).Nonempty := Set.nonempty_Ioo.mpr hαβ
  rcases hmono with hm | ha
  · exact ⟨sInf (f '' Set.Ioo α β), hm.tendsto_nhdsWithin_Ioo_right hne hbddL⟩
  · exact ⟨sSup (f '' Set.Ioo α β), ha.tendsto_nhdsWithin_Ioo_right hne hbddU⟩

private lemma exists_tendsto_right_of_monotone_or_antitone {α β : ℝ} (hαβ : α < β)
    {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Ioo α β) ∨ AntitoneOn f (Set.Ioo α β))
    (hbddL : BddBelow (f '' Set.Ioo α β)) (hbddU : BddAbove (f '' Set.Ioo α β)) :
    ∃ R : ℝ, Filter.Tendsto f (nhdsWithin β (Set.Iio β)) (nhds R) := by
  have hne : (Set.Ioo α β).Nonempty := Set.nonempty_Ioo.mpr hαβ
  rcases hmono with hm | ha
  · exact ⟨sSup (f '' Set.Ioo α β), hm.tendsto_nhdsWithin_Ioo_left hne hbddU⟩
  · exact ⟨sInf (f '' Set.Ioo α β), ha.tendsto_nhdsWithin_Ioo_left hne hbddL⟩

lemma chainX_monotone_or_antitone {j : ℕ} (hj : j < n) :
    MonotoneOn (P.chainX j) P.domChain ∨ AntitoneOn (P.chainX j) P.domChain := by
  rcases Nat.even_or_odd j with he | ho
  · exact Or.inl (P.strictMonoOn_chainX_of_even hj he).monotoneOn
  · exact Or.inr (P.strictAntiOn_chainX_of_odd hj ho).antitoneOn

lemma chainY_monotone_or_antitone {j : ℕ} (hj : j < n - 1) :
    MonotoneOn (P.chainY j) P.domChain ∨ AntitoneOn (P.chainY j) P.domChain := by
  rcases Nat.even_or_odd j with he | ho
  · exact Or.inr (P.strictAntiOn_chainY_of_even hj he).antitoneOn
  · exact Or.inl (P.strictMonoOn_chainY_of_odd hj ho).monotoneOn

lemma chainX_bddBelow_on_domChain (hn : 1 ≤ n) {j : ℕ} (hj : j < n) :
    BddBelow (P.chainX j '' P.domChain) :=
  ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (P.chainX_pos_of_mem_domChain hn hj ht).le⟩

lemma chainX_bddAbove_on_domChain {j : ℕ} (hj : j < n - 1) :
    BddAbove (P.chainX j '' P.domChain) :=
  ⟨P.bVal j / P.dVal j, by
    rintro _ ⟨t, ht, rfl⟩
    exact (P.chainX_lt_bVal_div_dVal_of_mem_domPrefix (k := n - 1) hj ht).le⟩

lemma chainY_bddBelow_on_domChain {j : ℕ} (hj : j < n - 1) :
    BddBelow (P.chainY j '' P.domChain) :=
  ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (P.chainY_pos_of_mem_domChain hj ht).le⟩

lemma chainY_bddAbove_on_domChain {j : ℕ} (hj : j < n - 1) :
    BddAbove (P.chainY j '' P.domChain) :=
  ⟨P.bVal j, by
    rintro _ ⟨t, ht, rfl⟩
    exact (P.chainY_lt_bVal_of_mem_domPrefix (k := n - 1) hj ht).le⟩

/-- If every `chainX j` (`j < n`) has a strictly positive limit along a filter converging to `e`
within `domChain`, then `e ∈ domChain`. -/
private lemma mem_domChain_of_pos_limits (hn : 2 ≤ n) {e : ℝ}
    {l : Filter ℝ} [Filter.NeBot l]
    (hl_dom : ∀ᶠ t in l, t ∈ P.domChain)
    (hl_id : Filter.Tendsto id l (nhds e))
    {L : ℕ → ℝ} (hL_pos : ∀ j < n, 0 < L j)
    (hL_lim : ∀ j < n, Filter.Tendsto (P.chainX j) l (nhds (L j))) :
    e ∈ P.domChain := by
  have hrec : ∀ k (hk : k < n),
      e ∈ P.domPrefix k ∧ P.chainX k e = L k ∧
      (∀ hk' : k < n - 1, P.chainY k e = P.aVal k * L k * L (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : e = L 0 := tendsto_nhds_unique hl_id (hL_lim 0 hk)
      have he0 : 0 < e := by rw [h0]; exact hL_pos 0 hk
      refine ⟨he0, by simpa [chainX_zero] using h0, ?_⟩
      intro hk'
      have hy_lim1 : Filter.Tendsto (P.chainY 0) l (nhds (P.bVal 0 - P.dVal 0 * L 0)) := by
        have h : (P.chainY 0) = fun t => P.bVal 0 - P.dVal 0 * P.chainX 0 t := by
          ext t; simp [chainY_zero, chainX_zero]
        rw [h]
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hL_lim 0 hk))
      have hy_lim2 : Filter.Tendsto (P.chainY 0) l (nhds (P.aVal 0 * L 0 * L 1)) := by
        have hev : ∀ᶠ t in l, P.aVal 0 * P.chainX 0 t * P.chainX 1 t = P.chainY 0 t := by
          refine hl_dom.mono fun t ht => ?_
          have hx0 : 0 < P.chainX 0 t := P.chainX_pos_of_mem_domChain (by omega) hk ht
          rw [chainX_succ]
          field_simp [(P.aVal_pos 0).ne', hx0.ne']
        exact ((tendsto_const_nhds.mul (hL_lim 0 hk)).mul (hL_lim 1 (by omega))).congr' hev
      have heq := tendsto_nhds_unique hy_lim1 hy_lim2
      rw [chainY_zero, h0]
      exact heq
    | succ k ih =>
      intro hk
      obtain ⟨hek, hXk, hYk⟩ := ih (by omega)
      have hyk_eq : P.chainY k e = P.aVal k * L k * L (k + 1) := hYk (by omega)
      have hyk_pos : 0 < P.chainY k e := by
        rw [hyk_eq]
        exact mul_pos (mul_pos (P.aVal_pos k) (hL_pos k (by omega))) (hL_pos (k + 1) hk)
      have hek1 : e ∈ P.domPrefix (k + 1) := ⟨hek, hyk_pos⟩
      have hXk1 : P.chainX (k + 1) e = L (k + 1) := by
        rw [chainX_succ, hyk_eq, hXk]
        field_simp [(P.aVal_pos k).ne', (hL_pos k (by omega)).ne']
      refine ⟨hek1, hXk1, ?_⟩
      intro hk'
      have hyprev_lim : Filter.Tendsto (P.chainY k) l (nhds (P.aVal k * L k * L (k + 1))) := by
        have hev : ∀ᶠ t in l, P.aVal k * P.chainX k t * P.chainX (k + 1) t = P.chainY k t := by
          refine hl_dom.mono fun t ht => ?_
          have hxk : 0 < P.chainX k t := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht
          rw [chainX_succ]
          field_simp [(P.aVal_pos k).ne', hxk.ne']
        exact ((tendsto_const_nhds.mul (hL_lim k (by omega))).mul (hL_lim (k + 1) hk)).congr' hev
      have hy_lim1 : Filter.Tendsto (P.chainY (k + 1)) l
          (nhds (P.bVal (k + 1) - P.dVal (k + 1) * L (k + 1) -
            P.aVal k * L k * L (k + 1))) := by
        have h : P.chainY (k + 1) =
            fun t => P.bVal (k + 1) - P.dVal (k + 1) * P.chainX (k + 1) t - P.chainY k t := by
          ext t; exact P.chainY_succ k t
        rw [h]
        exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hL_lim (k + 1) hk))).sub hyprev_lim
      have hy_lim2 : Filter.Tendsto (P.chainY (k + 1)) l
          (nhds (P.aVal (k + 1) * L (k + 1) * L (k + 2))) := by
        have hev : ∀ᶠ t in l,
            P.aVal (k + 1) * P.chainX (k + 1) t * P.chainX (k + 2) t = P.chainY (k + 1) t := by
          refine hl_dom.mono fun t ht => ?_
          have hxk1 : 0 < P.chainX (k + 1) t := P.chainX_pos_of_mem_domChain (by omega) hk ht
          rw [P.chainX_succ (k + 1)]
          field_simp [(P.aVal_pos (k + 1)).ne', hxk1.ne']
        exact ((tendsto_const_nhds.mul (hL_lim (k + 1) hk)).mul (hL_lim (k + 2) (by omega))).congr' hev
      have heq := tendsto_nhds_unique hy_lim1 hy_lim2
      rw [chainY_succ, hXk1, hyk_eq]
      exact heq
  exact (hrec (n - 1) (by omega)).1

/-- No coordinate `x_j` with `j < n - 2` can tend to `0` along a filter on `domChain` where
all `x_i` (`i < n - 1`) have finite nonnegative limits. -/
private lemma limit_pos_of_lt_sub_two (hn : 3 ≤ n)
    {l : Filter ℝ} [Filter.NeBot l]
    (hl_dom : ∀ᶠ t in l, t ∈ P.domChain)
    {L : ℕ → ℝ} (hL_nonneg : ∀ j < n - 1, 0 ≤ L j)
    (hL_lim : ∀ j < n - 1, Filter.Tendsto (P.chainX j) l (nhds (L j)))
    {j : ℕ} (hj : j < n - 2) : 0 < L j := by
  have hj_nonneg : 0 ≤ L j := hL_nonneg j (by omega)
  rcases eq_or_lt_of_le hj_nonneg with hzero | hpos
  · exfalso
    have hyj_lim : Filter.Tendsto (P.chainY j) l (nhds (P.aVal j * L j * L (j + 1))) := by
      have hev : ∀ᶠ t in l, P.aVal j * P.chainX j t * P.chainX (j + 1) t = P.chainY j t := by
        refine hl_dom.mono fun t ht => ?_
        have hxj : 0 < P.chainX j t := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht
        rw [chainX_succ]
        field_simp [(P.aVal_pos j).ne', hxj.ne']
      exact ((tendsto_const_nhds.mul (hL_lim j (by omega))).mul
        (hL_lim (j + 1) (by omega))).congr' hev
    cases j with
    | zero =>
      have hy0_lim : Filter.Tendsto (P.chainY 0) l (nhds (P.bVal 0 - P.dVal 0 * L 0)) := by
        have h : P.chainY 0 = fun t => P.bVal 0 - P.dVal 0 * P.chainX 0 t := by
          ext t; simp [chainY_zero, chainX_zero]
        rw [h]
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hL_lim 0 (by omega)))
      have heq := tendsto_nhds_unique hy0_lim hyj_lim
      rw [← hzero] at heq
      linarith [P.bVal_pos 0]
    | succ j =>
      have hyprev_lim : Filter.Tendsto (P.chainY j) l (nhds (P.aVal j * L j * L (j + 1))) := by
        have hev : ∀ᶠ t in l, P.aVal j * P.chainX j t * P.chainX (j + 1) t = P.chainY j t := by
          refine hl_dom.mono fun t ht => ?_
          have hxj : 0 < P.chainX j t := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht
          rw [chainX_succ]
          field_simp [(P.aVal_pos j).ne', hxj.ne']
        exact ((tendsto_const_nhds.mul (hL_lim j (by omega))).mul
          (hL_lim (j + 1) (by omega))).congr' hev
      have hy_lim2 : Filter.Tendsto (P.chainY (j + 1)) l
          (nhds (P.bVal (j + 1) - P.dVal (j + 1) * L (j + 1) -
            P.aVal j * L j * L (j + 1))) := by
        have h : P.chainY (j + 1) =
            fun t => P.bVal (j + 1) - P.dVal (j + 1) * P.chainX (j + 1) t - P.chainY j t := by
          ext t; exact P.chainY_succ j t
        rw [h]
        exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hL_lim (j + 1) (by omega)))).sub
          hyprev_lim
      have heq := tendsto_nhds_unique hy_lim2 hyj_lim
      rw [← hzero] at heq
      linarith [P.bVal_pos (j + 1)]
  · exact hpos

/-- Left endpoint limit (for odd `n ≥ 3` and nonempty `domChain`):
`G(t) → 0` and `R(t) → b_{n-1} + c * α > 0` as `t → α⁺`. -/
theorem tendsto_residual_left (hn_odd : Odd n) (hn3 : 3 ≤ n) (hne : P.domChain.Nonempty) :
    let α := sInf P.domChain
    Filter.Tendsto P.terminalLoss (nhdsWithin α (Set.Ioi α)) (nhds 0) ∧
    Filter.Tendsto P.residual (nhdsWithin α (Set.Ioi α)) (nhds (P.bVal (n - 1) + P.c * α)) ∧
    0 < P.bVal (n - 1) + P.c * α := by
  intro α
  let β := sSup P.domChain
  have hIoo : P.domChain = Set.Ioo α β := P.domChain_eq_Ioo (by omega) hne
  have hαβ : α < β := P.sInf_lt_sSup_domChain (by omega) hne
  have hα0 : 0 ≤ α := P.sInf_domChain_nonneg (by omega) hne
  have hpos_val : 0 < P.bVal (n - 1) + P.c * α := by
    have hb := P.bVal_pos (n - 1)
    have hc := P.hc
    nlinarith
  have hl_dom : ∀ᶠ t in nhdsWithin α (Set.Ioi α), t ∈ P.domChain := by
    rw [hIoo]
    exact Ioo_mem_nhdsGT hαβ
  -- Every `chainX j` for `j < n - 1` has a finite limit `L j` at `α⁺`.
  have hex_lt : ∀ j < n - 1, ∃ L : ℝ,
      Filter.Tendsto (P.chainX j) (nhdsWithin α (Set.Ioi α)) (nhds L) := by
    intro j hj
    have hmo := P.chainX_monotone_or_antitone (j := j) (by omega)
    have hbL := P.chainX_bddBelow_on_domChain (by omega) (j := j) (by omega)
    have hbU := P.chainX_bddAbove_on_domChain hj
    rw [hIoo] at hmo hbL hbU
    exact exists_tendsto_left_of_monotone_or_antitone hαβ hmo hbL hbU
  -- Also `chainX (n - 1)` is strictly increasing (`n - 1` even) and bounded below by `0`,
  -- so it has a finite nonnegative limit `L_{n-1}` at `α⁺`.
  have hn1_even : Even (n - 1) := by
    rcases hn_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hmono_last : MonotoneOn (P.chainX (n - 1)) (Set.Ioo α β) := by
    rw [← hIoo]
    exact (P.strictMonoOn_chainX_of_even (by omega) hn1_even).monotoneOn
  have hbL_last : BddBelow (P.chainX (n - 1) '' Set.Ioo α β) := by
    rw [← hIoo]
    exact P.chainX_bddBelow_on_domChain (by omega) (by omega)
  have hlim_last : Filter.Tendsto (P.chainX (n - 1)) (nhdsWithin α (Set.Ioi α))
      (nhds (sInf (P.chainX (n - 1) '' Set.Ioo α β))) :=
    hmono_last.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr hαβ) hbL_last
  choose L_raw hL_raw using hex_lt
  let L : ℕ → ℝ := fun j =>
    if hj : j < n - 1 then L_raw j hj else sInf (P.chainX (n - 1) '' Set.Ioo α β)
  have hL_lim : ∀ j < n, Filter.Tendsto (P.chainX j) (nhdsWithin α (Set.Ioi α)) (nhds (L j)) := by
    intro j hj
    by_cases hj' : j < n - 1
    · simpa [L, hj'] using hL_raw j hj'
    · have hj_eq : j = n - 1 := by omega
      subst hj_eq
      simpa [L, hj'] using hlim_last
  have hL_nonneg : ∀ j < n, 0 ≤ L j := by
    intro j hj
    exact ge_of_tendsto (hL_lim j hj)
      (hl_dom.mono fun t ht => (P.chainX_pos_of_mem_domChain (by omega) hj ht).le)
  -- `L (n - 2) > 0` because `n - 2` is odd, so `chainX (n - 2)` is strictly decreasing.
  have hn2_odd : Odd (n - 2) := by
    rcases hn_odd with ⟨k, rfl⟩
    exact ⟨k - 1, by omega⟩
  have hL_n2_pos : 0 < L (n - 2) := by
    obtain ⟨t₀, ht₀⟩ := hne
    have ht₀_Ioo : t₀ ∈ Set.Ioo α β := by rwa [← hIoo]
    have hgt : ∀ᶠ t in nhdsWithin α (Set.Ioi α), P.chainX (n - 2) t₀ ≤ P.chainX (n - 2) t := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_Ioo.1] with t ht
      have ht_dom : t ∈ P.domChain := by rw [hIoo]; exact ⟨ht.1, ht.2.trans ht₀_Ioo.2⟩
      exact (P.strictAntiOn_chainX_of_odd (by omega) hn2_odd ht_dom ht₀ ht.2).le
    have hle := ge_of_tendsto (hL_lim (n - 2) (by omega)) hgt
    exact lt_of_lt_of_le (P.chainX_pos_of_mem_domChain (by omega) (by omega) ht₀) hle
  -- `L (n - 1)` MUST be `0`, otherwise `α ∈ domChain = Ioo α β`, impossible!
  have hL_last_zero : L (n - 1) = 0 := by
    rcases eq_or_lt_of_le (hL_nonneg (n - 1) (by omega)) with hzero | hpos
    · exact hzero.symm
    · exfalso
      have hL_all_pos : ∀ j < n, 0 < L j := by
        intro j hj
        by_cases hj2 : j < n - 2
        · exact P.limit_pos_of_lt_sub_two hn3 hl_dom
            (fun i hi => hL_nonneg i (by omega))
            (fun i hi => hL_lim i (by omega)) hj2
        · by_cases hje : j = n - 2
          · subst hje; exact hL_n2_pos
          · have : j = n - 1 := by omega
            subst this; exact hpos
      have hα_mem : α ∈ P.domChain :=
        P.mem_domChain_of_pos_limits (by omega) hl_dom
          (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
          hL_all_pos hL_lim
      rw [hIoo] at hα_mem
      exact lt_irrefl α hα_mem.1
  -- Therefore `chainY (n - 2) → 0` and `terminalLoss → 0`.
  have hY_last_lim : Filter.Tendsto (P.chainY (n - 2)) (nhdsWithin α (Set.Ioi α)) (nhds 0) := by
    have hev : ∀ᶠ t in nhdsWithin α (Set.Ioi α),
        P.aVal (n - 2) * P.chainX (n - 2) t * P.chainX (n - 1) t = P.chainY (n - 2) t := by
      refine hl_dom.mono fun t ht => ?_
      have hx : 0 < P.chainX (n - 2) t := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht
      have hsub : n - 2 + 1 = n - 1 := by omega
      rw [← hsub, chainX_succ]
      field_simp [(P.aVal_pos (n - 2)).ne', hx.ne']
    have hprod := ((tendsto_const_nhds (x := P.aVal (n - 2))).mul
      (hL_lim (n - 2) (by omega))).mul (hL_lim (n - 1) (by omega))
    rw [hL_last_zero, mul_zero] at hprod
    exact hprod.congr' hev
  have hG_lim : Filter.Tendsto P.terminalLoss (nhdsWithin α (Set.Ioi α)) (nhds 0) := by
    unfold terminalLoss
    have h1 := (tendsto_const_nhds (x := P.dVal (n - 1))).mul (hL_lim (n - 1) (by omega))
    rw [hL_last_zero, mul_zero] at h1
    simpa using h1.add hY_last_lim
  have hR_lim : Filter.Tendsto P.residual (nhdsWithin α (Set.Ioi α))
      (nhds (P.bVal (n - 1) + P.c * α)) := by
    unfold residual
    have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin α (Set.Ioi α)) (nhds α) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have h1 := (tendsto_const_nhds (x := P.bVal (n - 1))).add
      ((tendsto_const_nhds (x := P.c)).mul hid)
    simpa using h1.sub hG_lim
  exact ⟨hG_lim, hR_lim, hpos_val⟩

/-- Right endpoint limit (for odd `n ≥ 3` and nonempty `domChain`):
`G(t) → +∞` and `R(t) → -∞` as `t → β⁻`. -/
theorem tendsto_residual_right (hn_odd : Odd n) (hn3 : 3 ≤ n) (hne : P.domChain.Nonempty) :
    let β := sSup P.domChain
    Filter.Tendsto P.terminalLoss (nhdsWithin β (Set.Iio β)) Filter.atTop ∧
    Filter.Tendsto P.residual (nhdsWithin β (Set.Iio β)) Filter.atBot := by
  intro β
  let α := sInf P.domChain
  have hIoo : P.domChain = Set.Ioo α β := P.domChain_eq_Ioo (by omega) hne
  have hαβ : α < β := P.sInf_lt_sSup_domChain (by omega) hne
  have hl_dom : ∀ᶠ t in nhdsWithin β (Set.Iio β), t ∈ P.domChain := by
    rw [hIoo]
    exact Ioo_mem_nhdsLT hαβ
  have hex_lt : ∀ j < n - 1, ∃ R : ℝ,
      Filter.Tendsto (P.chainX j) (nhdsWithin β (Set.Iio β)) (nhds R) := by
    intro j hj
    have hmo := P.chainX_monotone_or_antitone (j := j) (by omega)
    have hbL := P.chainX_bddBelow_on_domChain (by omega) (j := j) (by omega)
    have hbU := P.chainX_bddAbove_on_domChain hj
    rw [hIoo] at hmo hbL hbU
    exact exists_tendsto_right_of_monotone_or_antitone hαβ hmo hbL hbU
  choose R_raw hR_raw using hex_lt
  have hR_nonneg : ∀ j (hj : j < n - 1), 0 ≤ R_raw j hj := by
    intro j hj
    exact ge_of_tendsto (hR_raw j hj)
      (hl_dom.mono fun t ht => (P.chainX_pos_of_mem_domChain (by omega) (by omega) ht).le)
  -- `chainY (n - 2)` is strictly increasing (`n - 2` odd) and bounded above by `b_{n-2}`,
  -- so it has a strictly positive limit `Y_last > 0` at `β⁻`.
  have hn2_odd : Odd (n - 2) := by
    rcases hn_odd with ⟨k, rfl⟩
    exact ⟨k - 1, by omega⟩
  obtain ⟨Y_last, hY_lim⟩ : ∃ Y : ℝ,
      Filter.Tendsto (P.chainY (n - 2)) (nhdsWithin β (Set.Iio β)) (nhds Y) := by
    have hmo := P.chainY_monotone_or_antitone (j := n - 2) (by omega)
    have hbL := P.chainY_bddBelow_on_domChain (j := n - 2) (by omega)
    have hbU := P.chainY_bddAbove_on_domChain (j := n - 2) (by omega)
    rw [hIoo] at hmo hbL hbU
    exact exists_tendsto_right_of_monotone_or_antitone hαβ hmo hbL hbU
  have hY_pos : 0 < Y_last := by
    obtain ⟨t₀, ht₀⟩ := hne
    have ht₀_Ioo : t₀ ∈ Set.Ioo α β := by rwa [← hIoo]
    have hge : ∀ᶠ t in nhdsWithin β (Set.Iio β), P.chainY (n - 2) t₀ ≤ P.chainY (n - 2) t := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_Ioo.2] with t ht
      have ht_dom : t ∈ P.domChain := by rw [hIoo]; exact ⟨ht₀_Ioo.1.trans ht.1, ht.2⟩
      exact (P.strictMonoOn_chainY_of_odd (by omega) hn2_odd ht₀ ht_dom ht.1).le
    have hle := ge_of_tendsto hY_lim hge
    exact lt_of_lt_of_le (P.chainY_pos_of_mem_domChain (by omega) ht₀) hle
  -- `R_raw (n - 2)` MUST be `0`, otherwise `β ∈ domChain = Ioo α β`, impossible!
  have hR_n2_zero : R_raw (n - 2) (by omega) = 0 := by
    rcases eq_or_lt_of_le (hR_nonneg (n - 2) (by omega)) with hzero | hpos
    · exact hzero.symm
    · exfalso
      let L : ℕ → ℝ := fun j =>
        if hj : j < n - 1 then R_raw j hj else Y_last / (P.aVal (n - 2) * R_raw (n - 2) (by omega))
      have hL_lim : ∀ j < n, Filter.Tendsto (P.chainX j) (nhdsWithin β (Set.Iio β)) (nhds (L j)) := by
        intro j hj
        by_cases hj' : j < n - 1
        · simpa [L, hj'] using hR_raw j hj'
        · have hj_eq : j = n - 1 := by omega
          subst hj_eq
          have hsub : n - 2 + 1 = n - 1 := by omega
          have hfn : P.chainX (n - 1) =
              fun t => P.chainY (n - 2) t / (P.aVal (n - 2) * P.chainX (n - 2) t) := by
            ext t; rw [← hsub, chainX_succ]
          have hne' : P.aVal (n - 2) * R_raw (n - 2) (by omega) ≠ 0 :=
            (mul_pos (P.aVal_pos (n - 2)) hpos).ne'
          have hdiv : Filter.Tendsto
              (fun t => P.chainY (n - 2) t / (P.aVal (n - 2) * P.chainX (n - 2) t))
              (nhdsWithin β (Set.Iio β))
              (nhds (Y_last / (P.aVal (n - 2) * R_raw (n - 2) (by omega)))) :=
            hY_lim.div ((tendsto_const_nhds (x := P.aVal (n - 2))).mul (hR_raw (n - 2) (by omega)))
              hne'
          simpa [L, hj', hfn] using hdiv
      have hL_all_pos : ∀ j < n, 0 < L j := by
        intro j hj
        by_cases hj2 : j < n - 2
        · exact P.limit_pos_of_lt_sub_two hn3 hl_dom
            (fun i hi => by simpa [L, hi] using hR_nonneg i hi)
            (fun i hi => hL_lim i (by omega)) hj2
        · by_cases hje : j = n - 2
          · subst hje; simpa [L, show n - 2 < n - 1 by omega] using hpos
          · have hje' : j = n - 1 := by omega
            subst hje'
            simp only [L, show ¬ (n - 1 < n - 1) by omega, ↓reduceDIte]
            exact div_pos hY_pos (mul_pos (P.aVal_pos (n - 2)) hpos)
      have hβ_mem : β ∈ P.domChain :=
        P.mem_domChain_of_pos_limits (by omega) hl_dom
          (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
          hL_all_pos hL_lim
      rw [hIoo] at hβ_mem
      exact lt_irrefl β hβ_mem.2
  -- Since `chainX (n - 2) → 0⁺` and `chainY (n - 2) → Y_last > 0`, `chainX (n - 1) → +∞`.
  have hX_n2_zero_pos : Filter.Tendsto (fun t => P.aVal (n - 2) * P.chainX (n - 2) t)
      (nhdsWithin β (Set.Iio β)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hl_dom.mono fun t ht =>
      mul_pos (P.aVal_pos (n - 2)) (P.chainX_pos_of_mem_domChain (by omega) (by omega) ht)⟩
    have h := (tendsto_const_nhds (x := P.aVal (n - 2))).mul (hR_raw (n - 2) (by omega))
    simpa [hR_n2_zero] using h
  have hInv_top : Filter.Tendsto (fun t => (P.aVal (n - 2) * P.chainX (n - 2) t)⁻¹)
      (nhdsWithin β (Set.Iio β)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hX_n2_zero_pos
  have hX_last_top : Filter.Tendsto (P.chainX (n - 1)) (nhdsWithin β (Set.Iio β)) Filter.atTop := by
    have hsub : n - 2 + 1 = n - 1 := by omega
    have hfn : P.chainX (n - 1) =
        fun t => P.chainY (n - 2) t * (P.aVal (n - 2) * P.chainX (n - 2) t)⁻¹ := by
      ext t; rw [← hsub, chainX_succ, div_eq_mul_inv]
    rw [hfn]
    exact Filter.Tendsto.pos_mul_atTop hY_pos hY_lim hInv_top
  have hG_top : Filter.Tendsto P.terminalLoss (nhdsWithin β (Set.Iio β)) Filter.atTop := by
    unfold terminalLoss
    have h1 : Filter.Tendsto (fun t => P.dVal (n - 1) * P.chainX (n - 1) t)
        (nhdsWithin β (Set.Iio β)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (P.dVal_pos (n - 1)) hX_last_top
    rw [Filter.tendsto_atTop]
    intro M
    have hM1 : ∀ᶠ t in nhdsWithin β (Set.Iio β), M ≤ P.dVal (n - 1) * P.chainX (n - 1) t :=
      (Filter.tendsto_atTop.mp h1) M
    exact (hM1.and hl_dom).mono fun t ⟨ht1, ht2⟩ => by
      have hy : 0 < P.chainY (n - 2) t := P.chainY_pos_of_mem_domChain (by omega) ht2
      linarith
  have hR_bot : Filter.Tendsto P.residual (nhdsWithin β (Set.Iio β)) Filter.atBot := by
    unfold residual
    have hlin : Filter.Tendsto (fun t => P.bVal (n - 1) + P.c * t)
        (nhdsWithin β (Set.Iio β)) (nhds (P.bVal (n - 1) + P.c * β)) := by
      have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin β (Set.Iio β)) (nhds β) :=
        tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
    rw [Filter.tendsto_atBot]
    intro M
    have h1 : ∀ᶠ t in nhdsWithin β (Set.Iio β),
        P.bVal (n - 1) + P.c * t < P.bVal (n - 1) + P.c * β + 1 :=
      hlin.eventually (Iio_mem_nhds (by linarith))
    have h2 : ∀ᶠ t in nhdsWithin β (Set.Iio β),
        P.bVal (n - 1) + P.c * β + 1 - M ≤ P.terminalLoss t :=
      (Filter.tendsto_atTop.mp hG_top) _
    exact (h1.and h2).mono fun t ⟨ht1, ht2⟩ => by linarith
  exact ⟨hG_top, hR_bot⟩

/-- Convenience: near the left endpoint of a nonempty `domChain`, `residual > 0`. -/
lemma eventually_residual_pos_left (hn_odd : Odd n) (hn3 : 3 ≤ n) (hne : P.domChain.Nonempty) :
    let α := sInf P.domChain
    ∀ᶠ t in nhdsWithin α (Set.Ioi α), 0 < P.residual t := by
  obtain ⟨_, hR_lim, hpos⟩ := P.tendsto_residual_left hn_odd hn3 hne
  exact hR_lim.eventually (Ioi_mem_nhds hpos)

/-- Convenience: near the right endpoint of a nonempty `domChain`, `residual < 0`. -/
lemma eventually_residual_neg_right (hn_odd : Odd n) (hn3 : 3 ≤ n) (hne : P.domChain.Nonempty) :
    let β := sSup P.domChain
    ∀ᶠ t in nhdsWithin β (Set.Iio β), P.residual t < 0 := by
  obtain ⟨_, hR_bot⟩ := P.tendsto_residual_right hn_odd hn3 hne
  exact (Filter.tendsto_atBot.mp hR_bot) (-1) |>.mono fun _ h => by linarith

end

end ChainParams

end TangWang
