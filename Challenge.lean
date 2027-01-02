module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Coding-Theoretic Zero-Sum Incidence Identities and Davenport Constants

Challenge interface for Theorems 1 through 5 (including Lemma 4.1 and Corollary 4.1) of
[Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness, and Exact
Thresholds for Elementary Abelian 2-Groups](https://doi.org/10.5281/zenodo.25393943).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DavenportIncidence

open Finset

section CoreDefs

variable {G : Type*} [AddCommGroup G]

/-- Predicate that a subset `E` of indices is a nonempty zero-sum subsequence of `U`. -/
def IsZeroSet {N : ℕ} (U : Fin N → G) (E : Finset (Fin N)) : Prop :=
  E.Nonempty ∧ ∑ j ∈ E, U j = 0

/-- The finite family `Z(U)` of all nonempty zero-sum index subsets of `U`. -/
noncomputable def zeroSets {N : ℕ} (U : Fin N → G) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter (IsZeroSet U)

/-- Every sequence of length `L` over `G` contains a nonempty zero-sum subsequence. -/
def HasZeroSumSeq (G : Type*) [AddCommGroup G] (L : ℕ) : Prop :=
  ∀ U : Fin L → G, (zeroSets U).Nonempty

end CoreDefs

section IncidenceIdentities

/-- An `I_t`-identity over a commutative ring `R` for an indexed sequence `U : Fin N → G`. -/
structure IncidenceIdentity (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]
    {N : ℕ} (U : Fin N → G) (t : ℕ) where
  coeff : Finset (Fin N) → R
  sum_eq_one : ∑ E ∈ zeroSets U, coeff E = 1
  moment_eq_zero : ∀ J : Finset (Fin N), 1 ≤ J.card → J.card ≤ t →
    ∑ E ∈ (zeroSets U).filter (fun E => J ⊆ E), coeff E = 0

/-- Existence of an `I_t`-identity for `U` over `R`. -/
def HasIncidenceIdentity (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]
    {N : ℕ} (U : Fin N → G) (t : ℕ) : Prop :=
  Nonempty (IncidenceIdentity R U t)

end IncidenceIdentities

section CodingAndMatrixDefs

/-- The binary linear code `C(U) = { (ℓ(u_1), ..., ℓ(u_N)) : ℓ ∈ (F_2^r)^* } ⊆ F_2^N`
associated to a sequence `U : Fin N → C_2^r`. -/
def binaryCode {r N : ℕ} (U : Fin N → (Fin r → ZMod 2)) : Finset (Fin N → ZMod 2) :=
  Finset.univ.image (fun ℓ : Fin r → ZMod 2 => fun j : Fin N => ∑ i : Fin r, ℓ i * U j i)

/-- The `4t` evaluation triples `(a, w, y)` arranged in four blocks `R_0, R_1, R_2, R_3`
of size `t`, with `q = 2^(m - 2)`. -/
def simplexRowTriple (m t : ℕ) (r : Fin (4 * t)) : ℕ × ℕ × ℕ :=
  let q := 2 ^ (m - 2)
  if r.val < t then
    (0, 0, 2 * r.val)
  else if r.val < 2 * t then
    (1, 2 * q - 2, 2 * (r.val - t) + 1)
  else if r.val < 3 * t then
    (2, 2 * q - 2, 2 * (r.val - 2 * t))
  else
    (0, 2 * q, 2 * (r.val - 3 * t))

/-- Evaluation of the `c`-th basis function (`C_A, C_B, C_C, C_D`) at `(a, w, y)`. -/
def simplexColEval (t : ℕ) (c : Fin (4 * t)) (a w y : ℕ) : ℤ :=
  if c.val < t + 1 then
    (y.choose c.val : ℤ)
  else if c.val < 2 * t + 1 then
    (a : ℤ) * (y.choose (c.val - (t + 1)) : ℤ)
  else if c.val < 3 * t + 1 then
    (w : ℤ) * (y.choose (c.val - (2 * t + 1)) : ℤ)
  else
    (a.choose 2 : ℤ) * (y.choose (c.val - (3 * t + 1)) : ℤ)

/-- The `4t × 4t` integer simplex interpolation matrix `M_{m, t}` of Lemma 4.1. -/
def simplexMatrix (m t : ℕ) : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ :=
  Matrix.of fun r c =>
    let triple := simplexRowTriple m t r
    simplexColEval t c triple.1 triple.2.1 triple.2.2

/-- Exact integral threshold length function for `C_2^4`: `L_4(0) = 5` and `L_4(t) = 2t + 6`
for all `t ≥ 1`. -/
def L4 (t : ℕ) : ℕ :=
  if t = 0 then 5 else 2 * t + 6

/-- Condition defining the additive constant `c_r` in Theorem 5 (`thm:general-r`):
`c ≥ r + 1`, and either `c ≥ 2^{r-1}` or (with `t^* := 2^{r-1} - c ≥ 1`)
`2^r * ∑_{k=0}^{t^*} C(2^r - c, k) < 2^{2^r - c}`. -/
def crCond (r c : ℕ) : Prop :=
  r + 1 ≤ c ∧
    (2 ^ (r - 1) ≤ c ∨
      2 ^ r * ∑ k ∈ Finset.range (2 ^ (r - 1) - c + 1), (2 ^ r - c).choose k < 2 ^ (2 ^ r - c))

end CodingAndMatrixDefs

end DavenportIncidence

open DavenportIncidence

/-- The Davenport constant `D(G)` of a finite additive commutative group `G`: the least
positive integer `L` such that every `L`-term sequence over `G` contains a nonempty
zero-sum subsequence. -/
noncomputable def davenportNum (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  open Classical in
  if h : ∃ L : ℕ, 1 ≤ L ∧ HasZeroSumSeq G L then Nat.find h else 0

/-- The incidence threshold `kappa_t(G; K)`: the least integer `N ≥ 1` such that every
indexed sequence of length `N` over `G` admits an `I_t`-identity over `K`. -/
noncomputable def kappaNum (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [CommRing K] (t : ℕ) : ℕ :=
  open Classical in
  if h : ∃ N : ℕ, 1 ≤ N ∧ ∀ U : Fin N → G, HasIncidenceIdentity K U t then Nat.find h else 0

/-- The unique integer `m(r) ≥ 2` satisfying `2^m - m - 1 ≤ r ≤ 2^(m+1) - m - 3` for `r ≥ 1`. -/
noncomputable def mOfNum (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m : ℕ, 2 ≤ m ∧ r ≤ 2 ^ (m + 1) - m - 3 then Nat.find h else 0

/-- Minimum `N ≥ 1` satisfying the degree-1 sphere-packing inequality `2^r (N + 1) < 2^N`. -/
noncomputable def kappa1SphereMinNum (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ N : ℕ, 1 ≤ N ∧ 2 ^ r * (N + 1) < 2 ^ N then Nat.find h else 0

/-- The least integer `c_r ≥ r + 1` satisfying the Theorem 5 threshold condition. -/
noncomputable def cConstNum (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ c : ℕ, crCond r c then
    @Nat.find (crCond r) (fun c => Classical.propDecidable (crCond r c)) h
  else 0

set_option warn.sorry false

/-- Theorem 1 (`thm:charp`): Iterated characteristic-`p` transfer
`kappa_s(Q × H; F_p) ≤ kappa_{s + D(H) - 1}(Q; F_p)` for a finite abelian `p`-group `H`
(for the same prime `p` as the characteristic of `F_p`), exact threshold
`kappa_t(H; K) = D(H) + t` for a finite abelian `p`-group `H` over any field `K` of
characteristic `p`, universal lower bound `D(G) + t ≤ kappa_t(G; K)`, and non-homocyclic
lower bound `m_last * t + D^*(Q) ≤ kappa_t(Q; K)` whenever `char(K) = 0` or `char(K) ∤ m_last`. -/
theorem davenport_charp_exactness_and_transfer :
    (∀ (p s : ℕ) [Fact p.Prime] (Q H : Type) [AddCommGroup Q] [Fintype Q]
      [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) →
      kappaNum (Q × H) (ZMod p) s ≤ kappaNum Q (ZMod p) (s + davenportNum H - 1)) ∧
    (∀ (p t : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) → ∀ (K : Type) [Field K] [CharP K p],
      kappaNum H K t = davenportNum H + t) ∧
    (∀ (G K : Type) [AddCommGroup G] [Fintype G] [Field K] (t : ℕ),
      davenportNum G + t ≤ kappaNum G K t) ∧
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] {r : ℕ} (m : Fin (r + 1) → ℕ),
      (∀ i, 1 < m i) → (∀ i j : Fin (r + 1), i ≤ j → m i ∣ m j) →
      (Q ≃+ ∀ i : Fin (r + 1), ZMod (m i)) →
      ∀ (K : Type) [Field K],
      (ringChar K = 0 ∨ ¬ ringChar K ∣ m (Fin.last r)) → ∀ t : ℕ,
      m (Fin.last r) * t + (1 + ∑ i : Fin (r + 1), (m i - 1)) ≤ kappaNum Q K t) := by sorry

/-- Theorem 2 (`thm:fourier`): Sphere-packing volume bound for integral `I_t`-identities
over any finite abelian group of exponent dividing `m ≥ 2`, binary covering-radius
`{+1, -1}`-weighted criterion over `C_2^r`, and hyperplane-Fourier identity
`c_E = (-1)^{|E|+1}` for `N ≥ 2^{r-1} + t + 1` distinct elements of `C_2^r`. -/
theorem davenport_fourier_coding_criteria :
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] {m : ℕ}, 2 ≤ m →
      (∀ q : Q, m • q = 0) → ∀ {N t : ℕ},
      Fintype.card Q * ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) < m ^ N →
      ∀ U : Fin N → Q, HasIncidenceIdentity ℤ U t) ∧
    (∀ {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2)) (w : Fin N → ZMod 2),
      (∀ c ∈ binaryCode U, t + 1 ≤ hammingDist w c) →
      ∃ c : IncidenceIdentity ℤ U t, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1) ∧
    (∀ {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2)),
      Function.Injective U → 2 ^ (r - 1) + t + 1 ≤ N →
      ∃ c : IncidenceIdentity ℤ U t, ∀ E, c.coeff E = (-1 : ℤ) ^ (E.card + 1)) := by sorry

/-- Lemma 4.1 (`lem:det`) & Theorem 3 (`thm:hamming`): Exact `4t × 4t` simplex interpolation
determinant `|det(M_{m, t})| = 2^{2t^2 + (m-3)t + 1}` for `m ≥ 3` and `t ≥ 1`, universal
Hamming-simplex lower bound `kappa_t(C_2^r; K) ≥ 2t + r + m - 1` for `char(K) ≠ 2`, `m ≥ 3`,
`r ≥ 2^m - 1 - m`, and `t ≥ 1`, and for every `r ≥ 1` both integral `I_1`-identity existence
at length `r + m(r) + 1` with `{+1, -1}` weights and the exact field threshold
`kappa_1(C_2^r; K) = min{N ≥ 1 : 2^r(N+1) < 2^N} = r + m(r) + 1` when `char(K) ≠ 2`. -/
theorem davenport_hamming_simplex_and_kappa1 :
    (∀ {m t : ℕ}, 3 ≤ m → 1 ≤ t →
      |(simplexMatrix m t).det| = (2 : ℤ) ^ (2 * t ^ 2 + (m - 3) * t + 1)) ∧
    (∀ {m r t : ℕ}, 3 ≤ m → 2 ^ m - 1 - m ≤ r → 1 ≤ t →
      ∀ (K : Type) [Field K], ringChar K ≠ 2 →
      2 * t + r + m - 1 ≤ kappaNum (Fin r → ZMod 2) K t) ∧
    (∀ {r : ℕ}, 1 ≤ r →
      (∀ U : Fin (r + mOfNum r + 1) → (Fin r → ZMod 2),
        ∃ c : IncidenceIdentity ℤ U 1, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1) ∧
      (∀ (K : Type) [Field K], ringChar K ≠ 2 →
        kappaNum (Fin r → ZMod 2) K 1 = kappa1SphereMinNum r ∧
        kappaNum (Fin r → ZMod 2) K 1 = r + mOfNum r + 1)) := by sorry

/-- Theorem 4 (`thm:c24`) & Corollary 4.1 (`cor:c24`): Complete integral hierarchy and exact
determination of `kappa_t(C_2^4; K)` for all fields `K` and `t ≥ 0`, transferred bound
`D(C_2^4 × H) ≤ 2 D(H) + 4` for nontrivial finite abelian odd `p`-groups `H`, sharp rank-4
bracket `D^*(G) ≤ D(G) ≤ D^*(G) + 1` for `G = C_2^4 × H` with `H` a nontrivial odd `p`-group
presented as an ordered product of four cyclic `p`-power factors, and concrete brackets for
`C_6^4` and `C_{10}^4`. -/
theorem davenport_rank_four_hierarchy :
    (∀ (t : ℕ) (U : Fin (L4 t) → (Fin 4 → ZMod 2)), HasIncidenceIdentity ℤ U t) ∧
    (∀ (K : Type) [Field K] (t : ℕ),
      kappaNum (Fin 4 → ZMod 2) K 0 = 5 ∧
      (ringChar K ≠ 2 → 1 ≤ t → kappaNum (Fin 4 → ZMod 2) K t = 2 * t + 6) ∧
      (ringChar K = 2 → kappaNum (Fin 4 → ZMod 2) K t = t + 5)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H],
      IsPGroup p (Multiplicative H) →
      davenportNum ((Fin 4 → ZMod 2) × H) ≤ 2 * davenportNum H + 4) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H]
      (e : Fin 4 → ℕ), (∀ i j : Fin 4, i ≤ j → e i ≤ e j) →
      (H ≃+ ∀ i : Fin 4, ZMod (p ^ e i)) →
      1 + ∑ i : Fin 4, (2 * p ^ e i - 1) ≤ davenportNum ((Fin 4 → ZMod 2) × H) ∧
      davenportNum ((Fin 4 → ZMod 2) × H) ≤ 2 + ∑ i : Fin 4, (2 * p ^ e i - 1)) ∧
    ((21 ≤ davenportNum (Fin 4 → ZMod 6) ∧ davenportNum (Fin 4 → ZMod 6) ≤ 22) ∧
     (37 ≤ davenportNum (Fin 4 → ZMod 10) ∧ davenportNum (Fin 4 → ZMod 10) ≤ 38)) := by sorry

/-- Theorem 5 (`thm:general-r`): General rank-`r` integral `I_t`-identity hierarchy for `C_2^r`
at length `2t + c_r` (`r ≥ 2, t ≥ 1`), square-root bound `c_r ≤ ceil(sqrt((2 ln 2) r) 2^{r/2})`
(`r ≥ 2`), transferred Davenport bound `D(C_2^r × H) ≤ 2(D(H) - 1) + c_r` for `r ≥ 2` and any
nontrivial finite abelian `p`-group `H` for an odd prime `p`, and exact small-rank constants
`c_2 = 3, c_3 = 4, c_4 = 6, c_5 = 10`. -/
theorem davenport_general_rank_hierarchy :
    (∀ {r : ℕ}, 2 ≤ r → ∀ {t : ℕ}, 1 ≤ t →
      ∀ U : Fin (2 * t + cConstNum r) → (Fin r → ZMod 2), HasIncidenceIdentity ℤ U t) ∧
    (∀ {r : ℕ}, 2 ≤ r →
      cConstNum r ≤ Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2))) ∧
    (∀ {r p : ℕ}, 2 ≤ r → [Fact p.Prime] → p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H],
      IsPGroup p (Multiplicative H) →
      davenportNum ((Fin r → ZMod 2) × H) ≤ 2 * (davenportNum H - 1) + cConstNum r ∧
      2 * (davenportNum H - 1) + cConstNum r ≤
        2 * (davenportNum H - 1) +
          Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2))) ∧
    (cConstNum 2 = 3 ∧ cConstNum 3 = 4 ∧ cConstNum 4 = 6 ∧ cConstNum 5 = 10) := by sorry
