module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Tactic

/-!
# Reduced-Nilpotency Group-Ring Bounds Below Base 4 for EGZ Constants

Challenge interface for Theorems 1 through 5 of
[Reduced-Nilpotency Group-Ring Bounds Below Base 4 for Erdos-Ginzburg-Ziv Constants,
Product-Code Hollow Bounds, and Weighted Zero-Sum Variants](https://doi.org/10.5281/zenodo.25391999).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace EGZBelow4

open Finset

/-- A finite abelian group `G` has a zero-sum subsequence of exact length `L` in every
sequence of length `N`. -/
def HasZeroSumLen (G : Type*) [AddCommGroup G] (L N : ℕ) : Prop :=
  ∀ a : Fin N → G, ∃ I : Finset (Fin N), I.card = L ∧ ∑ i ∈ I, a i = 0

/-- A subset `A ⊆ G` avoids `m` pairwise distinct elements summing to `0`. -/
def IsZeroSumFreeSet (G : Type*) [AddCommGroup G] (m : ℕ) (A : Finset G) : Prop :=
  ∀ I ⊆ A, I.card = m → ∑ x ∈ I, x ≠ 0

/-- A subset `A ⊆ G` is `m`-hollow: every `m`-tuple from `A` (with repetitions allowed)
summing to `0` is constant. -/
def IsHollowSet (G : Type*) [AddCommGroup G] (m : ℕ) (A : Finset G) : Prop :=
  ∀ f : Fin m → G, (∀ i, f i ∈ A) → (∑ i, f i = 0) → ∀ i j, f i = f j

/-- Weighted zero-sum predicate on `F_p^n`: every sequence of length `N` has `p` distinct
positions with independent weights in `W` whose weighted sum is `0`. -/
def HasWeightedZeroSum (p n : ℕ) (W : Finset (ZMod p)) (N : ℕ) : Prop :=
  ∀ a : Fin N → (Fin n → ZMod p),
    ∃ (I : Finset (Fin N)) (w : Fin N → ZMod p),
      I.card = p ∧ (∀ i ∈ I, w i ∈ W) ∧ ∑ i ∈ I, (w i) • (a i) = 0

/-- Exact prescribed-length zero-sum constant `s_L(G)`. -/
noncomputable def sLenConst (G : Type*) [AddCommGroup G] [Fintype G] (L : ℕ) : ℕ :=
  open Classical in
  if h : ∃ N, HasZeroSumLen G L N then Nat.find h else 0

/-- Exact Erdos-Ginzburg-Ziv constant `s(G) = s_{exp(G)}(G)`. -/
noncomputable def egzConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sLenConst G (AddMonoid.exponent G)

/-- Distinct zero-sum-free subset constant `g(G)`, where `g(G) - 1` is the maximum size of a
subset avoiding `exp(G)` pairwise distinct elements summing to `0`. -/
noncomputable def gConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  open Classical in
  (Finset.univ.filter (IsZeroSumFreeSet G (AddMonoid.exponent G))).sup Finset.card + 1

/-- Maximum size `w(G)` of an `exp(G)`-hollow subset of `G`. -/
noncomputable def wConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  open Classical in
  (Finset.univ.filter (IsHollowSet G (AddMonoid.exponent G))).sup Finset.card

/-- Exact weighted zero-sum constant `s_W(F_p^n)`. -/
noncomputable def sWeightedConst (p n : ℕ) (W : Finset (ZMod p)) : ℕ :=
  open Classical in
  if h : ∃ N, HasWeightedZeroSum p n W N then Nat.find h else 0

/-- The box of reduced exponent vectors `{alpha : Fin n -> N | forall i, alpha i < q i}`. -/
def redExpBox {n : ℕ} (q : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (q i))

/-- Total degree `|alpha| = sum_i alpha_i`. -/
def expDeg {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, α i

/-- Olson capacity `S = sum_i (q_i - 1)`. -/
def olsonCap {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (q i - 1)

/-- Reduced monomial count `B(d) = #{alpha in redExpBox q | |alpha| <= d}`. -/
def boxCount {n : ℕ} (q : Fin n → ℕ) (d : ℕ) : ℕ :=
  ((redExpBox q).filter (fun α => expDeg α ≤ d)).card

/-- Exact degree-`d` reduced monomial count `A(d) = #{alpha in redExpBox q | |alpha| = d}`. -/
def layerCount {n : ℕ} (q : Fin n → ℕ) (d : ℕ) : ℕ :=
  ((redExpBox q).filter (fun α => expDeg α = d)).card

/-- Uniform reduced-monomial count `M_q(n, D)`. -/
def MCount (q n D : ℕ) : ℕ :=
  boxCount (fun _ : Fin n => q) D

/-- Sharp degree cutoff `D_p(n) = floor(n(p - 1)/p)`. -/
def Dp (p n : ℕ) : ℕ :=
  n * (p - 1) / p

/-- Main reduced-monomial count `b_p(n) = M_p(n, D_p(n))`. -/
def bp (p n : ℕ) : ℕ :=
  MCount p n (Dp p n)

/-- Largest prime divisor `P^+(m)` of a natural number `m` (`0` for `m <= 1`). -/
def largestPrimeFactor (m : ℕ) : ℕ :=
  if h : m.primeFactors.Nonempty then m.primeFactors.max' h else 0

/-- Real polynomial `N_q(t) = sum_{j=0}^{q-1} t^j`. -/
noncomputable def NPoly (q : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range q, t ^ j

/-- Objective function `N_q(t) / t^((q - 1) / L)` defining `Gamma_{q, L}`. -/
noncomputable def gammaObj (q L : ℕ) (t : ℝ) : ℝ :=
  NPoly q t / t ^ (((q - 1 : ℕ) : ℝ) / (L : ℝ))

/-- Exponential base `Gamma_{q, L} = inf_{0 < t <= 1} N_q(t) / t^((q - 1) / L)`. -/
noncomputable def Gamma (q L : ℕ) : ℝ :=
  sInf (gammaObj q L '' Set.Ioc (0 : ℝ) 1)

/-- Coordinate orders `q_i = p^(e_i)` for a mixed `p`-group. -/
def qOf (p : ℕ) {n : ℕ} (e : Fin n → ℕ) : Fin n → ℕ :=
  fun i => p ^ e i

/-- Mixed abelian `p`-group `Pi i : Fin n, ZMod (p^(e_i))`. -/
abbrev PGroup (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :=
  ∀ i : Fin n, ZMod (p ^ e i)

/-- Recursive chain delta `sum_t (prod_{l < t} q_l) * (q_t - 1) * C_t` for a list of `(q_t, C_t)`. -/
def chainDelta : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q, C) :: rest => (q - 1) * C + q * chainDelta rest

/-- Total chain upper bound `1 + chainDelta L`. -/
def chainCost (L : List (ℕ × ℕ)) : ℕ :=
  1 + chainDelta L

/-- Prime-layer sequence produced by peeling a list of primes `qs` from `G = Pi i, ZMod (m i)`. -/
def primeLayerCosts {n : ℕ} : (Fin n → ℕ) → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | m, q :: rest =>
    (q, 2 * bp q (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card) ::
      primeLayerCosts (fun i => m i / Nat.gcd (m i) q) rest

/-- Residue defect `theta = p - 1 - (n(p - 1) mod p)`. -/
def hollowTheta (p n : ℕ) : ℕ :=
  p - 1 - (n * (p - 1)) % p

/-- Residual degree `R_0 = D_p(n) - theta`. -/
def hollowR0 (p n : ℕ) : ℕ :=
  Dp p n - hollowTheta p n

/-- Splitting-number cap `H = min(M_p(n, R_0), floor(M_p(n, R_0 + 1) / (theta + 2)))`. -/
def hollowH (p n : ℕ) : ℕ :=
  min (MCount p n (hollowR0 p n)) (MCount p n (hollowR0 p n + 1) / (hollowTheta p n + 2))

/-- The `p`-part `Q_0 = p^{v_p(L)}` of a natural number `L`. -/
def pPart (p L : ℕ) : ℕ :=
  p ^ (L.factorization p)

/-- Composite allocation cost for invariant factors `m : Fin n -> N`,
list `spec : List (N × N)` of pairs `(q_t, a_t)` (layer length `L_t = q_t ^ (1 + a_t)`),
and leftover multiplier `k' >= 1`. -/
def compAllocCost {n : ℕ} : (Fin n → ℕ) → List (ℕ × ℕ) → ℕ → ℕ
  | _, [], k' => k' - 1
  | m, (q, a) :: rest, k' =>
    let L₀ := q ^ (1 + a)
    let r₀ := (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card
    2 * (L₀ - 1) * MCount q r₀ (r₀ * (q - 1) / L₀) +
      L₀ * compAllocCost (fun i => m i / Nat.gcd (m i) q) rest k'

/-- Moment sum `lambda_j = sum_{w in W} c_w * w^j`. -/
def momentSum {p : ℕ} (W : Finset (ZMod p)) (c : ZMod p → ZMod p) (j : ℕ) : ZMod p :=
  ∑ w ∈ W, c w * w ^ j

/-- Weighted reduced monomial rank `b_W(D; c) = sum_{0 <= j <= D, lambda_j != 0} A_p(n, j)`. -/
def bW (p n : ℕ) (W : Finset (ZMod p)) (c : ZMod p → ZMod p) (D : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (D + 1)).filter (fun j => momentSum W c j ≠ 0),
    layerCount (fun _ : Fin n => p) j

end EGZBelow4

open EGZBelow4 Filter Topology

set_option warn.sorry false

/-- Theorem 1 (`thm:main`): Sharp reduced-nilpotency EGZ, `g`, and `w` bounds with exponential
base `Gamma_{P, P} < 4` for each fixed prime `p >= 2` and composite modulus `m >= 2`
(`s(F_p^n) <= 1 + 2(p - 1) b_p(n) <= 1 + 2(p - 1) Gamma_{p, p}^n` and
`s(C_m^n) <= 1 + 2(m - 1) b_P(n) <= 1 + 2(m - 1) Gamma_{P, P}^n` for `P = P^+(m)`),
explicit two-sided bounds on `Gamma_{p, p} < 4`, exact asymptotic limit
`b_p(n)^(1/n) -> Gamma_{p, p}`, and the Han-Zhang crossover at `n > P`. -/
theorem egz_below_4_main :
    (∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n →
      egzConst (Fin n → ZMod p) ≤ 1 + 2 * (p - 1) * bp p n ∧
      gConst (Fin n → ZMod p) - 1 ≤ 2 * (p - 1) * bp p n ∧
      wConst (Fin n → ZMod p) ≤ 2 * bp p n ∧
      (bp p n : ℝ) ≤ (Gamma p p) ^ n) ∧
    (∀ (m n : ℕ) [NeZero m], 2 ≤ m → 1 ≤ n →
      egzConst (Fin n → ZMod m) ≤ 1 + 2 * (m - 1) * bp (largestPrimeFactor m) n ∧
      (egzConst (Fin n → ZMod m) : ℝ) ≤
        1 + 2 * ((m - 1 : ℕ) : ℝ) * (Gamma (largestPrimeFactor m) (largestPrimeFactor m)) ^ n) ∧
    (∀ p : ℕ, 2 ≤ p →
      (4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) ≤ Gamma p p ∧
       Gamma p p ≤ 4 * (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (2 : ℝ) ^ (-(p : ℝ))) ∧
       4 * (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (2 : ℝ) ^ (-(p : ℝ))) < 4) ∧
      Tendsto (fun n : ℕ => (bp p n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (nhds (Gamma p p))) ∧
    (∀ P n : ℕ, 2 ≤ P → 1 ≤ n →
      (n ≤ P → 2 * bp P n = (2 * n).choose n) ∧
      (P < n →
        2 * bp P n ≤ 2 * (2 * n - 2).choose n ∧
        2 * (2 * n - 2).choose n < (2 * n - 1).choose n ∧
        (2 * n - 1).choose n < (2 * n).choose n)) := by sorry

/-- Theorem 2 (`thm:flex`): Exact binary EGZ `s(F_2^n) = 2^n + 1`, globally optimal nonincreasing
prime-layer chain bounds for arbitrary finite abelian groups with strict improvement whenever
some invariant factor is smaller than the exponent, and the mixed-group witnesses
`s(C_2 + C_6 + C_12) <= 45` and `s(C_2^8 + C_64) <= 205`. -/
theorem egz_flexible_prime_layer_bounds :
    (∀ n : ℕ, 1 ≤ n → egzConst (Fin n → ZMod 2) = 2 ^ n + 1) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ) [∀ i, NeZero (m i)], (∀ i, 0 < m i) → 2 ≤ Finset.univ.lcm m →
      let M := Finset.univ.lcm m
      ∃ qs_opt : List ℕ,
        (∀ q ∈ qs_opt, q.Prime) ∧
        qs_opt.prod = M ∧
        (primeLayerCosts m qs_opt).Pairwise (fun x y => y.2 ≤ x.2) ∧
        egzConst (∀ i : Fin n, ZMod (m i)) ≤ chainCost (primeLayerCosts m qs_opt) ∧
        (∀ qs : List ℕ, (∀ q ∈ qs, q.Prime) → qs.prod = M →
          chainCost (primeLayerCosts m qs_opt) ≤ chainCost (primeLayerCosts m qs)) ∧
        chainCost (primeLayerCosts m qs_opt) ≤ 1 + 2 * (M - 1) * bp (largestPrimeFactor M) n ∧
        ((∃ i₀ : Fin n, m i₀ < M) →
          chainCost (primeLayerCosts m qs_opt) < 1 + 2 * (M - 1) * bp (largestPrimeFactor M) n)) ∧
    (egzConst (ZMod 2 × ZMod 6 × ZMod 12) ≤ 45 ∧
     (let e : Fin 9 → ℕ := fun i => if i.1 < 8 then 1 else 6
      egzConst (PGroup 2 e) ≤ 205)) := by sorry

/-- Theorem 3 (`thm:hollow`): Product-code bound for `p`-hollow sets in `F_p^n` via
Mirandola-Zemor's code Kneser inequality, strict bound `w(F_p^n) <= 2 b_p(n) - 1` for odd primes
`p >= 3` and `n >= 2`, and strict ternary cap-set improvements beating Petrov at `n = 4, 5, 6`. -/
theorem egz_product_code_hollow_bound :
    (∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n →
      wConst (Fin n → ZMod p) ≤
        bp p n + (MCount p n (hollowR0 p n) + (p - 2) * hollowH p n) / (p - 1) ∧
      (3 ≤ p → 2 ≤ n → wConst (Fin n → ZMod p) ≤ 2 * bp p n - 1)) ∧
    (wConst (Fin 4 → ZMod 3) ≤ 29 ∧
     wConst (Fin 5 → ZMod 3) ≤ 70 ∧
     wConst (Fin 6 → ZMod 3) ≤ 191) := by sorry

/-- Theorem 4 (`thm:lucas`): (a) For prime `p`, `L >= 1`, and `g >= 0`, exact equivalence between
`((L + g).choose L) != 0 (mod p)` together with `((L + g - j).choose (L - j)) = 0 (mod p)` for all
`1 <= j < L`, and the Lucas conditions `L = p^{v_p(L)}`, `g = -1 (mod L)`, and
`floor(g / L) + 1 != 0 (mod p)`; (b) for abelian `p`-groups with coordinate exponents `e_i <= k`,
`L > 0`, and `p^k | L`, the prescribed-length bound `s_L(G) <= s_{Q_0}(G) + L - Q_0 <=
1 + L - Q_0 + 2(Q_0 - 1) B(q, floor(S / Q_0))` (`Q_0 = p^{v_p(L)}`), plus exact equality
`s_L(G) = L + S` when `S < p^{v_p(L)}`; and (c) composite length-allocation bounds
`s_{k' * prod L_t}(G)`. -/
theorem egz_lucas_prescribed_lengths :
    (∀ (p : ℕ) [Fact p.Prime] (L : ℕ), 1 ≤ L → ∀ g : ℕ,
      let M := L + g
      ((((M.choose L : ℕ) : ZMod p) ≠ 0) ∧
        ∀ j : ℕ, 1 ≤ j → j < L → (((M - j).choose (L - j) : ℕ) : ZMod p) = 0) ↔
      (L = pPart p L ∧ g % L = L - 1 ∧ (((g / L + 1 : ℕ) : ZMod p) ≠ 0))) ∧
    (∀ (p n k L : ℕ) [Fact p.Prime] (e : Fin n → ℕ) [∀ i, NeZero (p ^ e i)],
      (∀ i, e i ≤ k) → 0 < L → p ^ k ∣ L →
      let Q₀ := pPart p L
      sLenConst (PGroup p e) L ≤ sLenConst (PGroup p e) Q₀ + L - Q₀ ∧
      sLenConst (PGroup p e) Q₀ + L - Q₀ ≤
        1 + L - Q₀ + 2 * (Q₀ - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / Q₀) ∧
      (olsonCap (qOf p e) < Q₀ → sLenConst (PGroup p e) L = L + olsonCap (qOf p e))) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ) [∀ i, NeZero (m i)], (∀ i, 0 < m i) →
      ∀ (spec : List (ℕ × ℕ)),
      (∀ x ∈ spec, x.1.Prime) → (spec.map Prod.fst).prod = Finset.univ.lcm m →
      ∀ k' : ℕ, 1 ≤ k' →
      sLenConst (∀ i : Fin n, ZMod (m i)) (k' * (spec.map (fun x => x.1 ^ (1 + x.2))).prod) - 1 ≤
        compAllocCost m spec k') := by sorry

/-- Theorem 5 (`thm:weighted`): Truncated-logarithm weighted zero-sum upper bound
`s_W(F_p^n) <= 1 + 2(p - 1) b_W(D_p; c)` for any weight set `W ⊆ F_p` and unit-sum coefficients `c`,
together with the signed-weight witnesses `s_{+-1}(F_3^2) <= 5`, `s_{+-1}(F_5^4) <= 89`, and
`s_{+-1}(F_7^4) <= 133`. -/
theorem egz_weighted_truncated_log_bound :
    (∀ (p n : ℕ) [Fact p.Prime] (W : Finset (ZMod p)) (c : ZMod p → ZMod p),
      ∑ w ∈ W, c w = 1 →
      sWeightedConst p n W ≤ 1 + 2 * (p - 1) * bW p n W c (Dp p n)) ∧
    (sWeightedConst 3 2 ({1, -1} : Finset (ZMod 3)) ≤ 5 ∧
     sWeightedConst 5 4 ({1, -1} : Finset (ZMod 5)) ≤ 89 ∧
     sWeightedConst 7 4 ({1, -1} : Finset (ZMod 7)) ≤ 133) := by sorry
