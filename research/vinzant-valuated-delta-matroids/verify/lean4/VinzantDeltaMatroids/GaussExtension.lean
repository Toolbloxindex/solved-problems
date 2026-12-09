import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import VinzantDeltaMatroids.Defs

/-!
# Weighted Gauss Valuation Extension

Given a field `K` with a real-valued nonarchimedean valuation `ν : AddValuation K (WithTop ℝ)`,
a valuation-preserving automorphic involution `σ : K ≃+* K`, and an arbitrary real weight vector
`w : Fin n → ℝ`, this file constructs:
- `GaussField n K := FractionRing (MvPolynomial (Fin n) K)`;
- `gaussVal ν w : AddValuation (GaussField n K) (WithTop ℝ)`, extending `ν` with
  `gaussVal ν w (varX i) = w i / 2`;
- `gaussInvolution σ : GaussField n K ≃+* GaussField n K`, an automorphic involution extending `σ`,
  fixing every `varX i`, and preserving `gaussVal ν w`.

The proof of multiplicativity on polynomials follows the lexicographic-minimum argument in
`PAPER.md`: pick the lexicographically least minimum-weight exponents `m₀, n₀` in `p, q`; by
additive strict monotonicity of the lexicographic order on `Fin n →₀ ℕ`, the pair `(m₀, n₀)` is
the unique minimum-weight contributor to the coefficient of `m₀ + n₀` in `p * q`.
-/

namespace VinzantDeltaMatroids

open Finset MvPolynomial

section WeightedPolyValuation

variable {K : Type*} [Field K] {n : ℕ}

/-- Linear weight `∑ i, m_i * (w_i / 2)` of a monomial exponent `m : Fin n →₀ ℕ`. -/
noncomputable def expWeight (w : Fin n → ℝ) (m : Fin n →₀ ℕ) : ℝ :=
  ∑ i : Fin n, (m i : ℝ) * (w i / 2)

@[simp]
lemma expWeight_zero (w : Fin n → ℝ) : expWeight w 0 = 0 := by
  simp [expWeight]

lemma expWeight_add (w : Fin n → ℝ) (m₁ m₂ : Fin n →₀ ℕ) :
    expWeight w (m₁ + m₂) = expWeight w m₁ + expWeight w m₂ := by
  simp only [expWeight, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

@[simp]
lemma expWeight_single (w : Fin n → ℝ) (i : Fin n) :
    expWeight w (Finsupp.single i 1) = w i / 2 := by
  simp only [expWeight]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Weighted valuation of the `m`-th term of `p`: `ν(coeff m p) + expWeight w m`. -/
noncomputable def termVal (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) : WithTop ℝ :=
  ν (MvPolynomial.coeff m p) + ((expWeight w m : ℝ) : WithTop ℝ)

/-- Weighted Gauss valuation on `MvPolynomial (Fin n) K`:
`min_{m : coeff m p ≠ 0} (ν(coeff m p) + (1/2) ∑_i m_i w_i)`. -/
noncomputable def polyValFun (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p : MvPolynomial (Fin n) K) : WithTop ℝ :=
  p.support.inf (termVal ν w p)

@[simp]
lemma polyValFun_zero (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) :
    polyValFun ν w (0 : MvPolynomial (Fin n) K) = ⊤ := by
  simp [polyValFun]

lemma polyValFun_le_termVal (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    polyValFun ν w p ≤ termVal ν w p m := by
  by_cases hm : m ∈ p.support
  · exact Finset.inf_le hm
  · have h0 : MvPolynomial.coeff m p = 0 := MvPolynomial.notMem_support_iff.mp hm
    simp [termVal, h0]

lemma polyValFun_eq_top_iff (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p : MvPolynomial (Fin n) K) :
    polyValFun ν w p = ⊤ ↔ p = 0 := by
  constructor
  · intro htop
    by_contra hne
    have hsupp : p.support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    rcases hsupp with ⟨m, hm⟩
    have hc : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hν : ν (MvPolynomial.coeff m p) ≠ ⊤ := (ν.ne_top_iff).mpr hc
    have hle : polyValFun ν w p ≤ termVal ν w p m := Finset.inf_le hm
    rw [htop] at hle
    have hterm_top : termVal ν w p m = ⊤ := top_le_iff.mp hle
    dsimp only [termVal] at hterm_top
    cases h : ν (MvPolynomial.coeff m p) with
    | top => exact hν h
    | coe r =>
      rw [h, ← WithTop.coe_add] at hterm_top
      exact WithTop.coe_ne_top hterm_top
  · rintro rfl
    exact polyValFun_zero ν w

lemma polyValFun_C (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) (a : K) :
    polyValFun ν w (MvPolynomial.C a) = ν a := by
  apply le_antisymm
  · calc
      polyValFun ν w (MvPolynomial.C a) ≤ termVal ν w (MvPolynomial.C a) 0 :=
        polyValFun_le_termVal ν w _ 0
      _ = ν a := by simp [termVal]
  · refine Finset.le_inf fun m hm => ?_
    have hc : MvPolynomial.coeff m (MvPolynomial.C a) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hm0 : m = 0 := by
      by_contra hne
      apply hc
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)]
    subst hm0
    simp [termVal]

@[simp]
lemma polyValFun_one (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) :
    polyValFun ν w (1 : MvPolynomial (Fin n) K) = 0 := by
  rw [← MvPolynomial.C_1, polyValFun_C, ν.map_one]

lemma polyValFun_X (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) (i : Fin n) :
    polyValFun ν w (MvPolynomial.X i : MvPolynomial (Fin n) K) =
      ((w i / 2 : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · calc
      polyValFun ν w (MvPolynomial.X i) ≤ termVal ν w (MvPolynomial.X i) (Finsupp.single i 1) :=
        polyValFun_le_termVal ν w _ _
      _ = ((w i / 2 : ℝ) : WithTop ℝ) := by simp [termVal, MvPolynomial.coeff_X]
  · refine Finset.le_inf fun m hm => ?_
    have hc : MvPolynomial.coeff m (MvPolynomial.X i : MvPolynomial (Fin n) K) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    have hm_eq : m = Finsupp.single i 1 := by
      by_contra hne
      apply hc
      rw [MvPolynomial.coeff_X, if_neg (Ne.symm hne)]
    subst hm_eq
    simp [termVal, MvPolynomial.coeff_X]

lemma withTop_add_le_iff {a b : WithTop ℝ} {c : ℝ} :
    a ≤ b + (c : WithTop ℝ) ↔ a + ((-c : ℝ) : WithTop ℝ) ≤ b := by
  cases a with
  | top =>
    cases b <;> simp
  | coe ra =>
    cases b with
    | top => simp
    | coe rb =>
      simp only [← WithTop.coe_add, WithTop.coe_le_coe]
      constructor <;> intro h <;> linarith

lemma withTop_add_lt_add_right_iff {a b : WithTop ℝ} {c : ℝ} :
    a + (c : WithTop ℝ) < b + (c : WithTop ℝ) ↔ a < b := by
  cases a with
  | top => simp
  | coe ra =>
    cases b with
    | top =>
      rw [← WithTop.coe_add, WithTop.top_add]
      simp [WithTop.coe_lt_top]
    | coe rb =>
      simp only [← WithTop.coe_add, WithTop.coe_lt_coe]
      constructor <;> intro h <;> linarith

lemma withTop_add_lt_add_of_lt_of_le {a b c d : WithTop ℝ} (hc : c ≠ ⊤)
    (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  cases c with
  | top => exact (hc rfl).elim
  | coe rc =>
    cases a with
    | top => exact (not_lt_of_ge le_top hab).elim
    | coe ra =>
      cases b with
      | top =>
        cases d with
        | top =>
          rw [← WithTop.coe_add, WithTop.top_add]
          exact WithTop.coe_lt_top _
        | coe rd =>
          rw [← WithTop.coe_add, WithTop.top_add]
          exact WithTop.coe_lt_top _
      | coe rb =>
        cases d with
        | top =>
          rw [← WithTop.coe_add, WithTop.add_top]
          exact WithTop.coe_lt_top _
        | coe rd =>
          simp only [← WithTop.coe_add, WithTop.coe_lt_coe] at hab ⊢
          have hcd' : rc ≤ rd := WithTop.coe_le_coe.mp hcd
          linarith

lemma polyValFun_add (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p q : MvPolynomial (Fin n) K) :
    min (polyValFun ν w p) (polyValFun ν w q) ≤ polyValFun ν w (p + q) := by
  refine Finset.le_inf fun m _ => ?_
  have hp : polyValFun ν w p ≤ termVal ν w p m := polyValFun_le_termVal ν w p m
  have hq : polyValFun ν w q ≤ termVal ν w q m := polyValFun_le_termVal ν w q m
  have hmin : min (polyValFun ν w p) (polyValFun ν w q) ≤
      min (termVal ν w p m) (termVal ν w q m) := min_le_min hp hq
  refine hmin.trans ?_
  dsimp only [termVal]
  rw [MvPolynomial.coeff_add]
  have hdist :
      min (ν (MvPolynomial.coeff m p) + ((expWeight w m : ℝ) : WithTop ℝ))
          (ν (MvPolynomial.coeff m q) + ((expWeight w m : ℝ) : WithTop ℝ)) =
        min (ν (MvPolynomial.coeff m p)) (ν (MvPolynomial.coeff m q)) +
          ((expWeight w m : ℝ) : WithTop ℝ) := by
    exact min_add_add_right (α := WithTop ℝ) _ _ _
  rw [hdist]
  exact add_le_add_left (ν.map_add _ _) _

lemma polyValFun_mul (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p q : MvPolynomial (Fin n) K) :
    polyValFun ν w (p * q) = polyValFun ν w p + polyValFun ν w q := by
  by_cases hp : p = 0
  · subst hp; simp
  by_cases hq : q = 0
  · subst hq; simp
  have hp_ne : polyValFun ν w p ≠ ⊤ := mt (polyValFun_eq_top_iff ν w p).mp hp
  have hq_ne : polyValFun ν w q ≠ ⊤ := mt (polyValFun_eq_top_iff ν w q).mp hq
  apply le_antisymm
  · -- Upper bound via lexicographically least minimum-weight exponents `m₀, n₀`.
    have hpsupp : p.support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    have hqsupp : q.support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    let Sp : Finset (Fin n →₀ ℕ) :=
      p.support.filter (fun m => termVal ν w p m = polyValFun ν w p)
    let Sq : Finset (Fin n →₀ ℕ) :=
      q.support.filter (fun m => termVal ν w q m = polyValFun ν w q)
    have hSp_ne : Sp.Nonempty := by
      rcases Finset.exists_mem_eq_inf p.support hpsupp (termVal ν w p) with ⟨m, hm, hmin⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmin.symm⟩⟩
    have hSq_ne : Sq.Nonempty := by
      rcases Finset.exists_mem_eq_inf q.support hqsupp (termVal ν w q) with ⟨m, hm, hmin⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmin.symm⟩⟩
    have hlex_min : ∀ (S : Finset (Fin n →₀ ℕ)), S.Nonempty →
        ∃ m₀ ∈ S, ∀ m ∈ S, toLex m₀ ≤ toLex m := by
      intro S hS
      let SLex : Finset (Lex (Fin n →₀ ℕ)) := S.image toLex
      have hmem : SLex.min' (hS.image toLex) ∈ SLex := Finset.min'_mem SLex (hS.image toLex)
      rcases Finset.mem_image.mp hmem with ⟨m₀, hm₀, heq⟩
      refine ⟨m₀, hm₀, fun m hm => ?_⟩
      rw [heq]
      exact Finset.min'_le SLex (toLex m) (Finset.mem_image_of_mem toLex hm)
    rcases hlex_min Sp hSp_ne with ⟨m₀, hm₀_mem, hm₀_le⟩
    rcases hlex_min Sq hSq_ne with ⟨n₀, hn₀_mem, hn₀_le⟩
    have hm₀_val : termVal ν w p m₀ = polyValFun ν w p := (Finset.mem_filter.mp hm₀_mem).2
    have hn₀_val : termVal ν w q n₀ = polyValFun ν w q := (Finset.mem_filter.mp hn₀_mem).2
    have hm₀_supp : m₀ ∈ p.support := (Finset.mem_filter.mp hm₀_mem).1
    have hn₀_supp : n₀ ∈ q.support := (Finset.mem_filter.mp hn₀_mem).1
    have hlead_ne : ν (MvPolynomial.coeff m₀ p * MvPolynomial.coeff n₀ q) ≠ ⊤ := by
      rw [ν.ne_top_iff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀_supp)
        (MvPolynomial.mem_support_iff.mp hn₀_supp)
    have hlead_sum :
        ν (MvPolynomial.coeff m₀ p * MvPolynomial.coeff n₀ q) +
            ((expWeight w (m₀ + n₀) : ℝ) : WithTop ℝ) =
          polyValFun ν w p + polyValFun ν w q := by
      rw [ν.map_mul, expWeight_add, WithTop.coe_add, ← hm₀_val, ← hn₀_val]
      dsimp only [termVal]
      ac_rfl
    have hstrict : ∀ x ∈ (Finset.antidiagonal (m₀ + n₀)).erase (m₀, n₀),
        ν (MvPolynomial.coeff m₀ p * MvPolynomial.coeff n₀ q) <
          ν (MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q) := by
      intro x hx
      have hx_ne : x ≠ (m₀, n₀) := (Finset.mem_erase.mp hx).1
      have hx_add : x.1 + x.2 = m₀ + n₀ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have h1 : polyValFun ν w p ≤ termVal ν w p x.1 := polyValFun_le_termVal ν w p x.1
      have h2 : polyValFun ν w q ≤ termVal ν w q x.2 := polyValFun_le_termVal ν w q x.2
      have hlt_or : polyValFun ν w p < termVal ν w p x.1 ∨
          polyValFun ν w q < termVal ν w q x.2 := by
        by_contra hnot
        push Not at hnot
        have heq1 : termVal ν w p x.1 = polyValFun ν w p := le_antisymm hnot.1 h1
        have heq2 : termVal ν w q x.2 = polyValFun ν w q := le_antisymm hnot.2 h2
        have hx1_supp : x.1 ∈ p.support := by
          rw [MvPolynomial.mem_support_iff]
          intro hc0
          apply hp_ne
          rw [← heq1]
          simp [termVal, hc0]
        have hx2_supp : x.2 ∈ q.support := by
          rw [MvPolynomial.mem_support_iff]
          intro hc0
          apply hq_ne
          rw [← heq2]
          simp [termVal, hc0]
        have hx1_Sp : x.1 ∈ Sp := Finset.mem_filter.mpr ⟨hx1_supp, heq1⟩
        have hx2_Sq : x.2 ∈ Sq := Finset.mem_filter.mpr ⟨hx2_supp, heq2⟩
        have hle1 : toLex m₀ ≤ toLex x.1 := hm₀_le x.1 hx1_Sp
        have hle2 : toLex n₀ ≤ toLex x.2 := hn₀_le x.2 hx2_Sq
        have hlt_sum : toLex m₀ + toLex n₀ < toLex x.1 + toLex x.2 := by
          by_cases h1eq : x.1 = m₀
          · have h2ne : x.2 ≠ n₀ := fun h2eq => hx_ne (Prod.ext h1eq h2eq)
            have hlt2 : toLex n₀ < toLex x.2 :=
              lt_of_le_of_ne hle2 (fun h => h2ne (congrArg ofLex h).symm)
            rw [h1eq]
            exact add_lt_add_right hlt2 (toLex m₀)
          · have hlt1 : toLex m₀ < toLex x.1 :=
              lt_of_le_of_ne hle1 (fun h => h1eq (congrArg ofLex h).symm)
            calc
              toLex m₀ + toLex n₀ < toLex x.1 + toLex n₀ := add_lt_add_left hlt1 (toLex n₀)
              _ ≤ toLex x.1 + toLex x.2 := add_le_add_right hle2 (toLex x.1)
        have heq_sum : toLex x.1 + toLex x.2 = toLex m₀ + toLex n₀ := by
          change toLex (x.1 + x.2) = toLex (m₀ + n₀)
          rw [hx_add]
        rw [heq_sum] at hlt_sum
        exact lt_irrefl _ hlt_sum
      have hsum_lt :
          polyValFun ν w p + polyValFun ν w q < termVal ν w p x.1 + termVal ν w q x.2 := by
        rcases hlt_or with hlt1 | hlt2
        · exact withTop_add_lt_add_of_lt_of_le hq_ne hlt1 h2
        · rw [add_comm (polyValFun ν w p), add_comm (termVal ν w p x.1)]
          exact withTop_add_lt_add_of_lt_of_le hp_ne hlt2 h1
      have hrhs_eq :
          termVal ν w p x.1 + termVal ν w q x.2 =
            ν (MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q) +
              ((expWeight w (m₀ + n₀) : ℝ) : WithTop ℝ) := by
        dsimp only [termVal]
        rw [ν.map_mul, ← hx_add, expWeight_add, WithTop.coe_add]
        ac_rfl
      rw [← hlead_sum, hrhs_eq] at hsum_lt
      exact withTop_add_lt_add_right_iff.mp hsum_lt
    have hcoeff_split :
        MvPolynomial.coeff (m₀ + n₀) (p * q) =
          MvPolynomial.coeff m₀ p * MvPolynomial.coeff n₀ q +
            ∑ x ∈ (Finset.antidiagonal (m₀ + n₀)).erase (m₀, n₀),
              MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q := by
      rw [MvPolynomial.coeff_mul]
      exact (Finset.add_sum_erase (Finset.antidiagonal (m₀ + n₀))
        (fun x => MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q)
        ((Finset.mem_antidiagonal (a := (m₀, n₀))).mpr rfl)).symm
    have hrest_gt :
        ν (MvPolynomial.coeff m₀ p * MvPolynomial.coeff n₀ q) <
          ν (∑ x ∈ (Finset.antidiagonal (m₀ + n₀)).erase (m₀, n₀),
              MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q) :=
      ν.map_lt_sum hlead_ne hstrict
    have hcoeff_val :
        ν (MvPolynomial.coeff (m₀ + n₀) (p * q)) =
          ν (MvPolynomial.coeff m₀ p * MvPolynomial.coeff n₀ q) := by
      rw [hcoeff_split]
      exact ν.map_add_eq_of_lt_left hrest_gt
    calc
      polyValFun ν w (p * q) ≤ termVal ν w (p * q) (m₀ + n₀) :=
        polyValFun_le_termVal ν w (p * q) (m₀ + n₀)
      _ = ν (MvPolynomial.coeff m₀ p * MvPolynomial.coeff n₀ q) +
            ((expWeight w (m₀ + n₀) : ℝ) : WithTop ℝ) := by
        dsimp only [termVal]
        rw [hcoeff_val]
      _ = polyValFun ν w p + polyValFun ν w q := hlead_sum
  · -- Lower bound: every antidiagonal term has weight ≥ `polyValFun p + polyValFun q`.
    refine Finset.le_inf fun m _ => ?_
    dsimp only [termVal]
    rw [withTop_add_le_iff, MvPolynomial.coeff_mul]
    refine ν.map_le_sum fun x hx => ?_
    have hx_add : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    rw [← withTop_add_le_iff]
    calc
      polyValFun ν w p + polyValFun ν w q
          ≤ termVal ν w p x.1 + termVal ν w q x.2 :=
            add_le_add (polyValFun_le_termVal ν w p x.1) (polyValFun_le_termVal ν w q x.2)
      _ = ν (MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q) +
            ((expWeight w m : ℝ) : WithTop ℝ) := by
        dsimp only [termVal]
        rw [ν.map_mul, ← hx_add, expWeight_add, WithTop.coe_add]
        ac_rfl

/-- The weighted Gauss additive valuation on `MvPolynomial (Fin n) K`. -/
noncomputable def polyAddVal (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) :
    AddValuation (MvPolynomial (Fin n) K) (WithTop ℝ) :=
  AddValuation.of (polyValFun ν w) (polyValFun_zero ν w) (polyValFun_one ν w)
    (polyValFun_add ν w) (polyValFun_mul ν w)

@[simp]
lemma polyAddVal_apply (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p : MvPolynomial (Fin n) K) :
    polyAddVal ν w p = polyValFun ν w p :=
  rfl

lemma polyValFun_map_involution (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hνσ : ∀ x, ν (σ x) = ν x) (w : Fin n → ℝ) (p : MvPolynomial (Fin n) K) :
    polyValFun ν w (MvPolynomial.map (σ : K →+* K) p) = polyValFun ν w p := by
  have hterm : ∀ m : Fin n →₀ ℕ,
      termVal ν w (MvPolynomial.map (σ : K →+* K) p) m = termVal ν w p m := by
    intro m
    simp [termVal, MvPolynomial.coeff_map, hνσ]
  apply le_antisymm
  · refine Finset.le_inf fun m _ => ?_
    rw [← hterm m]
    exact polyValFun_le_termVal ν w _ m
  · refine Finset.le_inf fun m _ => ?_
    rw [hterm m]
    exact polyValFun_le_termVal ν w _ m

end WeightedPolyValuation

section RationalFunctionFieldExtension

variable {K : Type*} [Field K] {n : ℕ}

/-- The rational function field `L = K(z_1, ..., z_n)` modeled as the fraction field of
`MvPolynomial (Fin n) K`. -/
abbrev GaussField (n : ℕ) (K : Type*) [Field K] :=
  FractionRing (MvPolynomial (Fin n) K)

/-- Canonical field embedding `K →+* GaussField n K`. -/
noncomputable def gaussEmbed (n : ℕ) (K : Type*) [Field K] : K →+* GaussField n K :=
  (algebraMap (MvPolynomial (Fin n) K) (GaussField n K)).comp MvPolynomial.C

/-- The `i`-th indeterminate `z_i` in `GaussField n K`. -/
noncomputable def gaussVar (K : Type*) [Field K] (i : Fin n) : GaussField n K :=
  algebraMap (MvPolynomial (Fin n) K) (GaussField n K) (MvPolynomial.X i)

lemma nonZeroDivisors_le_polySuppPrimeCompl (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) :
    nonZeroDivisors (MvPolynomial (Fin n) K) ≤
      (polyAddVal ν w).toValuation.supp.primeCompl := by
  intro s hs
  have hsne : s ≠ 0 := nonZeroDivisors.ne_zero hs
  change (polyAddVal ν w).toValuation s ≠ 0
  have hntop : polyValFun ν w s ≠ ⊤ := mt (polyValFun_eq_top_iff ν w s).mp hsne
  intro hzero
  exact hntop hzero

/-- The weighted Gauss additive valuation on `L = K(z_1, ..., z_n)`, extending `ν` with
`gaussVal ν w (gaussVar K i) = w i / 2`. -/
noncomputable def gaussVal (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) :
    AddValuation (GaussField n K) (WithTop ℝ) :=
  AddValuation.ofValuation
    ((polyAddVal ν w).toValuation.extendToLocalization
      (nonZeroDivisors_le_polySuppPrimeCompl ν w) (GaussField n K))

@[simp]
lemma gaussVal_algebraMap (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (p : MvPolynomial (Fin n) K) :
    gaussVal ν w (algebraMap (MvPolynomial (Fin n) K) (GaussField n K) p) = polyValFun ν w p := by
  change OrderDual.ofDual (Multiplicative.toAdd
    (((polyAddVal ν w).toValuation.extendToLocalization
      (nonZeroDivisors_le_polySuppPrimeCompl ν w) (GaussField n K))
      (algebraMap (MvPolynomial (Fin n) K) (GaussField n K) p))) = polyValFun ν w p
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

@[simp]
lemma gaussVal_embed (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) (a : K) :
    gaussVal ν w (gaussEmbed n K a) = ν a := by
  simp [gaussEmbed, polyValFun_C]

@[simp]
lemma gaussVal_var (ν : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) (i : Fin n) :
    gaussVal ν w (gaussVar K i) = ((w i / 2 : ℝ) : WithTop ℝ) := by
  simp [gaussVar, polyValFun_X]

/-- Extension of the automorphic involution `σ : K ≃+* K` to `L = K(z_1, ..., z_n)` fixing every
indeterminate `z_i`. -/
noncomputable def gaussInvolution (n : ℕ) (σ : K ≃+* K) :
    GaussField n K ≃+* GaussField n K :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv (Fin n) σ)

lemma gaussInvolution_algebraMap (σ : K ≃+* K) (p : MvPolynomial (Fin n) K) :
    gaussInvolution n σ (algebraMap (MvPolynomial (Fin n) K) (GaussField n K) p) =
      algebraMap (MvPolynomial (Fin n) K) (GaussField n K) (MvPolynomial.map (σ : K →+* K) p) := by
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := GaussField n K) (L := GaussField n K)
    (MvPolynomial.mapEquiv (Fin n) σ) p

@[simp]
lemma gaussInvolution_embed (σ : K ≃+* K) (a : K) :
    gaussInvolution n σ (gaussEmbed n K a) = gaussEmbed n K (σ a) := by
  simp [gaussEmbed, gaussInvolution_algebraMap]

@[simp]
lemma gaussInvolution_var (σ : K ≃+* K) (i : Fin n) :
    gaussInvolution n σ (gaussVar K i) = gaussVar K i := by
  simp [gaussVar, gaussInvolution_algebraMap]

lemma gaussInvolution_involutive (σ : K ≃+* K) (hσ : Function.Involutive σ) :
    Function.Involutive (gaussInvolution n σ) := by
  intro x
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) x with ⟨p, q, _, rfl⟩
  rw [map_div₀, map_div₀, gaussInvolution_algebraMap, gaussInvolution_algebraMap,
    gaussInvolution_algebraMap, gaussInvolution_algebraMap]
  have hcomp : ∀ r : MvPolynomial (Fin n) K,
      MvPolynomial.map (σ : K →+* K) (MvPolynomial.map (σ : K →+* K) r) = r := by
    intro r
    rw [MvPolynomial.map_map]
    have hσ2 : (σ : K →+* K).comp (σ : K →+* K) = RingHom.id K := by
      ext a; exact hσ a
    rw [hσ2, MvPolynomial.map_id]
  rw [hcomp p, hcomp q]

lemma gaussVal_comp_gaussInvolution (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hνσ : ∀ x, ν (σ x) = ν x) (w : Fin n → ℝ) (x : GaussField n K) :
    gaussVal ν w (gaussInvolution n σ x) = gaussVal ν w x := by
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) x with ⟨p, q, _, rfl⟩
  rw [map_div₀, gaussInvolution_algebraMap, gaussInvolution_algebraMap,
    (gaussVal ν w).map_div, (gaussVal ν w).map_div,
    gaussVal_algebraMap, gaussVal_algebraMap, gaussVal_algebraMap, gaussVal_algebraMap,
    polyValFun_map_involution ν σ hνσ w p, polyValFun_map_involution ν σ hνσ w q]

end RationalFunctionFieldExtension

end VinzantDeltaMatroids
