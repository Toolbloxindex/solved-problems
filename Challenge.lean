module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Singular-Locus Hyperplanes of Directed-Cycle Linear Compartmental Models

This module states Theorems 1.1(a)-(c) and 1.2(a),(c) of
[the manuscript](https://doi.org/10.5281/zenodo.25068397), resolving Conjecture 4.6 of
Ahmed et al. (*SIAM J. Appl. Dyn. Syst.* 25(1), 2026) with a complete necessary-and-sufficient
dichotomy across all generically locally identifiable single-input, single-output
directed-cycle linear compartmental models.
-/

@[expose] public section

namespace AhmedShiuCycle

open scoped BigOperators Matrix

/-- The `k`-th elementary symmetric polynomial of `f : ι → R` over a finite index set `s`. -/
def esymmOf {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R) (k : ℕ) : R :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i

/-- Parameter indices: `inl i` = cycle edge rate `k_{i+1,i}`; `inr l` = leak rate `k_{0,l}`. -/
abbrev ParamIdx (n : ℕ) (Leak : Finset (Fin n)) := Fin n ⊕ {l : Fin n // l ∈ Leak}

/-- Real parameter space `ℝ^{n + |Leak|}`. -/
abbrev Param (n : ℕ) (Leak : Finset (Fin n)) := ParamIdx n Leak → ℝ

/-- Coefficient indices: `inl r` = denominator coeff `c_{r+1}`; `inr s` = numerator coeff `c^*_s`. -/
abbrev CoeffIdx (n p : ℕ) := Fin n ⊕ Fin (n - p + 1)

/-- Total exit rate `d_i = k_{i+1,i} + (k_{0i} if i ∈ Leak else 0)` in `ℤ[θ]`. -/
noncomputable def exitRatePoly (n : ℕ) (Leak : Finset (Fin n)) (i : Fin n) :
    MvPolynomial (ParamIdx n Leak) ℤ :=
  if h : i ∈ Leak then MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr ⟨i, h⟩)
  else MvPolynomial.X (Sum.inl i)

/-- Forward path product `κ = ∏_{i ∈ [p-1]} k_{i+1,i}` in `ℤ[θ]`. -/
noncomputable def kappaPoly (n p : ℕ) (Leak : Finset (Fin n)) :
    MvPolynomial (ParamIdx n Leak) ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < p), MvPolynomial.X (Sum.inl i)

/-- Exact polynomial coefficient map `c : ℤ[θ]^{2n - p + 1}` from the input-output equation. -/
noncomputable def coeffPoly (n p : ℕ) (Leak : Finset (Fin n)) :
    CoeffIdx n p → MvPolynomial (ParamIdx n Leak) ℤ
  | Sum.inl r =>
      if r.val + 1 < n then
        esymmOf Finset.univ (exitRatePoly n Leak) (r.val + 1)
      else
        esymmOf Finset.univ (exitRatePoly n Leak) n - ∏ i : Fin n, MvPolynomial.X (Sum.inl i)
  | Sum.inr s =>
      esymmOf (Finset.univ.filter (fun i : Fin n => p ≤ i.val + 1 ∧ i.val + 1 ≠ p))
        (exitRatePoly n Leak) s.val * kappaPoly n p Leak

/-- Symbolic Jacobian matrix `J_poly` over `ℤ[θ]`. -/
noncomputable def jacobianPoly (n p : ℕ) (Leak : Finset (Fin n)) :
    Matrix (CoeffIdx n p) (ParamIdx n Leak) (MvPolynomial (ParamIdx n Leak) ℤ) :=
  fun r c => MvPolynomial.pderiv c (coeffPoly n p Leak r)

/-- Evaluated real Jacobian matrix `J(θ)` over `ℝ`. -/
noncomputable def jacobian (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak) :
    Matrix (CoeffIdx n p) (ParamIdx n Leak) ℝ :=
  fun r c => MvPolynomial.aeval θ (jacobianPoly n p Leak r c)

/-- Singular locus `S_M`: parameters where `J(θ)` drops below full column rank. -/
def SingularLocus (n p : ℕ) (Leak : Finset (Fin n)) : Set (Param n Leak) :=
  {θ | (jacobian n p Leak θ).rank < Fintype.card (ParamIdx n Leak)}

/-- Generic local identifiability: full column rank at some parameter vector. -/
def GenericallyLocallyIdentifiable (n p : ℕ) (Leak : Finset (Fin n)) : Prop :=
  ∃ θ : Param n Leak, (jacobian n p Leak θ).rank = Fintype.card (ParamIdx n Leak)

/-- Predicted hyperplane `H_{a,l} = {k_{l+1,l} + k_{0l} = k_{a+1,a}}`. -/
def Hyperplane (n : ℕ) (Leak : Finset (Fin n)) (a : Fin n) (l : {x : Fin n // x ∈ Leak}) :
    Set (Param n Leak) :=
  {θ | θ (Sum.inl l.1) + θ (Sum.inr l) = θ (Sum.inl a)}

/-- Polynomial `P_m(x_1,...,x_m; y) = ∑_{r=0}^{m-1} (-1)^r e_{m-1-r}(x) y^r`. -/
noncomputable def minorPolyP {R : Type*} [CommRing R] (m : ℕ) (x : Fin m → R) (y : R) : R :=
  ∑ r ∈ Finset.range m, (-1 : R) ^ r * esymmOf Finset.univ x (m - 1 - r) * y ^ r

/-- Index type for the `(n + 1) × (n + 1)` Jacobian submatrix `M` when `Leak = {p}`. -/
abbrev MinorIdx (n p : ℕ) := Fin (p - 1) ⊕ Unit ⊕ Unit ⊕ Fin (n - p)

theorem p_sub_one_lt {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ n) : p - 1 < n :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hp2) Nat.zero_lt_one) hpn

theorem fin_p_sub_one_lt {n p : ℕ} (hpn : p ≤ n) (i : Fin (p - 1)) : i.val < n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le p 1)) hpn

theorem p_add_fin_lt {n p : ℕ} (hpn : p ≤ n) (j : Fin (n - p)) : p + j.val < n :=
  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt p) (Nat.add_sub_of_le hpn)

theorem n_sub_one_lt_of_hp2 {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ n) : n - 1 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_trans hp2 hpn)) Nat.zero_lt_one

theorem n_sub_one_lt {n : ℕ} (hn : 3 ≤ n) : n - 1 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_trans (Nat.le_succ 2) hn)) Nat.zero_lt_one

theorem fin_n_sub_one_lt {n : ℕ} (i : Fin (n - 1)) : i.val < n :=
  Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)

/-- Row selection map `MinorIdx n p → CoeffIdx n p` matching Theorem 1.2:
`(e_1, ..., e_{p-1}, κ, e_n - ∏ k, e_1^* κ, ..., e_{n-p}^* κ)`. -/
def minorRowMap (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) : MinorIdx n p → CoeffIdx n p
  | Sum.inl i => Sum.inl ⟨i.val, fin_p_sub_one_lt hpn i⟩
  | Sum.inr (Sum.inl ()) => Sum.inr ⟨0, Nat.succ_pos (n - p)⟩
  | Sum.inr (Sum.inr (Sum.inl ())) => Sum.inl ⟨n - 1, n_sub_one_lt_of_hp2 hp2 hpn⟩
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Column map `MinorIdx n p → ParamIdx n {pFin}` matching Theorem 1.2:
`(x_1, ..., x_{p-1}, k_{p+1,p}, k_{0p}, z_1, ..., z_{n-p})`. -/
def minorColMap (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    MinorIdx n p → ParamIdx n {⟨p - 1, p_sub_one_lt hp2 hpn⟩}
  | Sum.inl i => Sum.inl ⟨i.val, fin_p_sub_one_lt hpn i⟩
  | Sum.inr (Sum.inl ()) => Sum.inl ⟨p - 1, p_sub_one_lt hp2 hpn⟩
  | Sum.inr (Sum.inr (Sum.inl ())) =>
      Sum.inr ⟨⟨p - 1, p_sub_one_lt hp2 hpn⟩, Finset.mem_singleton_self _⟩
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inl ⟨p + j.val, p_add_fin_lt hpn j⟩

/-- Submatrix `M` of `jacobianPoly` for `Leak = {p}`, ordered identically to Theorem 1.2. -/
noncomputable def minorSubmatrixPoly (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    Matrix (MinorIdx n p) (MinorIdx n p)
      (MvPolynomial (ParamIdx n {⟨p - 1, p_sub_one_lt hp2 hpn⟩}) ℤ) :=
  (jacobianPoly n p {⟨p - 1, p_sub_one_lt hp2 hpn⟩}).submatrix
    (minorRowMap n p hp2 hpn) (minorColMap n p hp2 hpn)

end AhmedShiuCycle

open AhmedShiuCycle
open scoped BigOperators Matrix

set_option warn.sorry false

/-- Theorem 1.1(a): Infinite-family disproof of Conjecture 4.6 for `Leak = {p}` (`n ≥ 3`,
`2 ≤ p ≤ n`), with an explicit strictly positive integer point and a nonempty principal
Zariski-open subset of `H_{a,p}` outside `SingularLocus`. -/
theorem ahmed_shiu_disproof_sole_output_leak (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin n) (ha : a.val + 1 < p) :
    let pFin : Fin n := ⟨p - 1, p_sub_one_lt hp2 hpn⟩
    let l : {x : Fin n // x ∈ ({pFin} : Finset (Fin n))} := ⟨pFin, Finset.mem_singleton_self _⟩
    let H := Hyperplane n {pFin} a l
    ¬ (H ⊆ SingularLocus n p {pFin}) ∧
    (∃ (θZ : ParamIdx n {pFin} → ℤ),
      (∀ c, 0 < θZ c) ∧
      (fun c => (θZ c : ℝ)) ∈ H \ SingularLocus n p {pFin}) ∧
    (∃ P : MvPolynomial (ParamIdx n {pFin}) ℝ,
      ({θ ∈ H | MvPolynomial.eval θ P ≠ 0}).Nonempty ∧
      {θ ∈ H | MvPolynomial.eval θ P ≠ 0} ⊆ H \ SingularLocus n p {pFin}) := by
  sorry

/-- Theorem 1.1(b): Complete affirmative resolution of Conjecture 4.6 whenever
`Leak ∩ [p - 1]` is nonempty: every predicted hyperplane `H_{a,l}` lies in `SingularLocus`. -/
theorem ahmed_shiu_affirmative_upstream_leak (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hUp : (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty)
    (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak)
    (l : {x : Fin n // x ∈ Leak}) (hl : l.1.val + 1 ≤ p) :
    Hyperplane n Leak a l ⊆ SingularLocus n p Leak := by
  sorry

/-- Theorem 1.1(c): Exact necessary-and-sufficient dichotomy for Conjecture 4.6 across all
generically locally identifiable directed-cycle models. -/
theorem ahmed_shiu_complete_dichotomy (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hGLI : GenericallyLocallyIdentifiable n p Leak)
    (hNonempty : (∃ a : Fin n, a.val + 1 < p ∧ a ∉ Leak) ∧
                 (∃ l : Fin n, l ∈ Leak ∧ l.val + 1 ≤ p)) :
    (∀ (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak)
       (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
       Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ↔
    (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty := by
  sorry

/-- Theorem 1.2(a): Exact signed global `(n + 1) × (n + 1)` Jacobian minor factorization in `ℤ[θ]`
for `Leak = {p}` (`n ≥ 3`, `2 ≤ p ≤ n`). -/
theorem ahmed_shiu_global_minor_factorization (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    let pFin : Fin n := ⟨p - 1, p_sub_one_lt hp2 hpn⟩
    let x : Fin (p - 1) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun i => MvPolynomial.X (Sum.inl ⟨i.val, fin_p_sub_one_lt hpn i⟩)
    let y : MvPolynomial (ParamIdx n {pFin}) ℤ :=
      MvPolynomial.X (Sum.inl pFin) + MvPolynomial.X (Sum.inr ⟨pFin, Finset.mem_singleton_self _⟩)
    let z : Fin (n - p) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun j => MvPolynomial.X (Sum.inl ⟨p + j.val, p_add_fin_lt hpn j⟩)
    (minorSubmatrixPoly n p hp2 hpn).det =
      -(kappaPoly n p {pFin}) ^ (n - p + 1) *
      (∏ j : Fin (n - p), z j) *
      (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
      (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      minorPolyP (p - 1) x y := by
  sorry

/-- Theorem 1.2(c): Irreducibility of `P_m(x_1,...,x_m; y)` over `ℂ` for all `m ≥ 2` and the
exact defining hypersurface of `SingularLocus n n {n}` for all `n ≥ 3`. -/
theorem ahmed_shiu_irreducible_and_singular_locus_p_eq_n :
    (∀ m : ℕ, 2 ≤ m →
      Irreducible (minorPolyP m
        (fun i : Fin m => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Unit) ℂ))
        (MvPolynomial.X (Sum.inr ())))) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n) (θ : Param n {⟨n - 1, n_sub_one_lt hn⟩}),
      let nFin : Fin n := ⟨n - 1, n_sub_one_lt hn⟩
      let x : Fin (n - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, fin_n_sub_one_lt i⟩)
      let y : ℝ := θ (Sum.inl nFin) + θ (Sum.inr ⟨nFin, Finset.mem_singleton_self _⟩)
      θ ∈ SingularLocus n n {nFin} ↔
        (∏ i : Fin (n - 1), x i) *
        (∏ i : Fin (n - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        minorPolyP (n - 1) x y = 0) := by
  sorry
