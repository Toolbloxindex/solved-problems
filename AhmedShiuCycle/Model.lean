module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import AhmedShiuCycle.SymmetricPoly

/-!
# Directed-Cycle Linear Compartmental Models, Coefficient Map, and Jacobian

This module formalizes the exact objects of Ahmed et al. (SIAM J. Appl. Dyn. Syst. 25, 2026)
for an `n`-compartment directed-cycle linear compartmental model with single input at compartment 1
(`0 : Fin n`), single output at compartment `p` (`⟨p - 1, _⟩ : Fin n`), and leak set `Leak`:
- `ParamIdx`, `Param`, `CoeffIdx`, `exitRatePoly`, `kappaPoly`, `coeffPoly`, `coeffMap`;
- the `n × n` compartmental matrix `compartmentalMatrix` and the exact characteristic-polynomial
  bridge `charpoly_compartmentalMatrix_eq`;
- the symbolic Jacobian `jacobianPoly`, evaluated real Jacobian `jacobian`, and analytic
  partial-derivative bridge `jacobian_eq_partial_deriv`;
- `SingularLocus`, `GenericallyLocallyIdentifiable`, `IsLeakInterlacing`, `Hyperplane`, and
  the nullvector characterization `mem_singularLocus_iff_exists_nullvec`.
-/

@[expose] public section

namespace AhmedShiuCycle

open scoped BigOperators Matrix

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

/-- Real coefficient map `c : ℝ^{n + |Leak|} → ℝ^{2n - p + 1}`. -/
noncomputable def coeffMap (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak) :
    CoeffIdx n p → ℝ :=
  fun r => MvPolynomial.aeval θ (coeffPoly n p Leak r)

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

/-- Combinatorial leak-interlacing condition for 1-input (`1`), 1-output (`p`) directed cycles. -/
def IsLeakInterlacing (n p : ℕ) (Leak : Finset (Fin n)) : Prop :=
  (Leak.filter (fun i : Fin n => i.val + 1 < p)).card ≤ 1 ∧
  (Leak.filter (fun i : Fin n => p ≤ i.val + 1)).card ≤ 1 ∧
  (p = n → Leak.card ≤ 1)

/-- Predicted hyperplane `H_{a,l} = {k_{l+1,l} + k_{0l} = k_{a+1,a}}`. -/
def Hyperplane (n : ℕ) (Leak : Finset (Fin n)) (a : Fin n) (l : {x : Fin n // x ∈ Leak}) :
    Set (Param n Leak) :=
  {θ | θ (Sum.inl l.1) + θ (Sum.inr l) = θ (Sum.inl a)}

/-- The `n × n` cyclic compartmental matrix `A` over `ℤ[θ]`. -/
noncomputable def compartmentalMatrix (n : ℕ) (Leak : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n Leak) ℤ) :=
  Matrix.of fun i j =>
    (if i = j then -exitRatePoly n Leak i else 0) +
    (if (j.val + 1) % n = i.val then MvPolynomial.X (Sum.inl j) else 0)

section PDerivExitRate

variable (n : ℕ) (Leak : Finset (Fin n))

theorem pderiv_exitRatePoly_inl (i j : Fin n) :
    MvPolynomial.pderiv (Sum.inl j) (exitRatePoly n Leak i) = if i = j then 1 else 0 := by
  unfold exitRatePoly
  by_cases hi : i ∈ Leak <;> by_cases hij : i = j
  · subst hij
    simp [hi, MvPolynomial.pderiv_X]
  · simp [hi, hij, MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
  · subst hij
    simp [hi, MvPolynomial.pderiv_X]
  · simp [hi, hij, MvPolynomial.pderiv_X, Pi.single_eq_of_ne]

theorem pderiv_exitRatePoly_inr (i : Fin n) (l : {x : Fin n // x ∈ Leak}) :
    MvPolynomial.pderiv (Sum.inr l) (exitRatePoly n Leak i) = if i = l.1 then 1 else 0 := by
  unfold exitRatePoly
  by_cases hi : i ∈ Leak <;> by_cases hil : i = l.1
  · subst hil
    simp [hi, MvPolynomial.pderiv_X]
  · have hne : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ l := fun heq =>
      hil (congrArg Subtype.val heq)
    simp [hi, hil, MvPolynomial.pderiv_X, Pi.single_eq_of_ne, Ne.symm hne]
  · subst hil
    exact absurd l.2 hi
  · simp [hi, hil, MvPolynomial.pderiv_X]

theorem pderiv_esymmOf_exitRate_inl (s : Finset (Fin n)) (j : Fin n) (k : ℕ) :
    MvPolynomial.pderiv (Sum.inl j) (esymmOf s (exitRatePoly n Leak) (k + 1)) =
      if j ∈ s then esymmOf (s.erase j) (exitRatePoly n Leak) k else 0 := by
  rw [pderiv_esymmOf]
  simp only [pderiv_exitRatePoly_inl, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']

theorem pderiv_esymmOf_exitRate_inr (s : Finset (Fin n)) (l : {x : Fin n // x ∈ Leak}) (k : ℕ) :
    MvPolynomial.pderiv (Sum.inr l) (esymmOf s (exitRatePoly n Leak) (k + 1)) =
      if l.1 ∈ s then esymmOf (s.erase l.1) (exitRatePoly n Leak) k else 0 := by
  rw [pderiv_esymmOf]
  simp only [pderiv_exitRatePoly_inr, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']

theorem pderiv_prod_X_inl (s : Finset (Fin n)) (j : Fin n) :
    MvPolynomial.pderiv (Sum.inl j)
      (∏ i ∈ s, (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) =
      if j ∈ s then ∏ i ∈ s.erase j, MvPolynomial.X (Sum.inl i) else 0 := by
  rw [pderiv_prod]
  have hterm : ∀ i ∈ s,
      MvPolynomial.pderiv (Sum.inl j)
        (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ) *
        ∏ m ∈ s.erase i, MvPolynomial.X (Sum.inl m) =
      if j = i then ∏ m ∈ s.erase i, MvPolynomial.X (Sum.inl m) else 0 := by
    intro i _
    by_cases hji : j = i
    · subst hji; simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X, hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

theorem pderiv_prod_X_inr (s : Finset (Fin n)) (l : {x : Fin n // x ∈ Leak}) :
    MvPolynomial.pderiv (Sum.inr l)
      (∏ i ∈ s, (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) = 0 := by
  rw [pderiv_prod]
  exact Finset.sum_eq_zero fun i _ => by simp [MvPolynomial.pderiv_X]

theorem aeval_exitRatePoly (θ : Param n Leak) (i : Fin n) :
    MvPolynomial.aeval θ (exitRatePoly n Leak i) =
      if h : i ∈ Leak then θ (Sum.inl i) + θ (Sum.inr ⟨i, h⟩) else θ (Sum.inl i) := by
  unfold exitRatePoly
  split_ifs <;> simp

end PDerivExitRate

section CompartmentalCharpoly

/-- Cyclic shift permutation `i ↦ (i + 1) mod n` on `Fin n` (for `n ≥ 1`). -/
def cycleShift (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi]
      have : i.val + 1 + n - 1 = i.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi' : i.val + 1 = n := by omega
      rw [hi', Nat.mod_self, zero_add]
      have : n - 1 < n := by omega
      rw [Nat.mod_eq_of_lt this]
      omega
  right_inv i := by
    ext
    dsimp
    by_cases hi : i.val = 0
    · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
      have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt i.isLt]

private theorem cycleShift_pow_val (n : ℕ) (hn : 0 < n) (k : ℕ) (i : Fin n) :
    (((cycleShift n hn) ^ k) i).val = (i.val + k) % n := by
  induction k with
  | zero =>
      simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (((cycleShift n hn ^ k) i).val + 1) % n = (i.val + (k + 1)) % n
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem cycleShift_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cycleShift n (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycleShift] at hv
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hi' : i.val + 1 = n := by omega
    rw [hi', Nat.mod_self] at hv; omega

private theorem perm_eq_one_or_cycleShift {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ i = i ∨ σ i = cycleShift n (by omega) i) :
    σ = 1 ∨ σ = cycleShift n (by omega) := by
  by_cases h1 : σ = 1
  · exact Or.inl h1
  · right
    have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact h1 (Equiv.ext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hstep : ∀ j : Fin n, σ j = cycleShift n (by omega) j →
        σ (cycleShift n (by omega) j) = cycleShift n (by omega) (cycleShift n (by omega) j) := by
      intro j hj
      rcases hσ (cycleShift n (by omega) j) with hfix | hcyc
      · exfalso
        have hinj := σ.injective (hj.trans hfix.symm)
        exact cycleShift_ne_self hn j hinj.symm
      · exact hcyc
    have hpow : ∀ k : ℕ, σ (((cycleShift n (by omega)) ^ k) i₀) =
        cycleShift n (by omega) (((cycleShift n (by omega)) ^ k) i₀) := by
      intro k
      induction k with
      | zero =>
          simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
          exact (hσ i₀).resolve_left hi₀
      | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep _ ih
    refine Equiv.ext fun i => ?_
    let k : ℕ := (i.val + n - i₀.val) % n
    have hreach : ((cycleShift n (by omega)) ^ k) i₀ = i := by
      ext
      rw [cycleShift_pow_val]
      have hadd : i₀.val + (i.val + n - i₀.val) = i.val + n := by omega
      calc
        (i₀.val + (i.val + n - i₀.val) % n) % n
          = (i₀.val + (i.val + n - i₀.val)) % n := by rw [Nat.add_mod_mod]
        _ = (i.val + n) % n := by rw [hadd]
        _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [← hreach]
    exact hpow k

private theorem sign_cycleShift {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm.sign (cycleShift n (by omega)) = (-1 : ℤˣ) ^ (n - 1) := by
  have hcyc : (cycleShift n (by omega)).IsCycle := by
    refine ⟨⟨0, by omega⟩, cycleShift_ne_self hn _, ?_⟩
    intro y _
    refine ⟨y.val, ?_⟩
    ext
    change (((cycleShift n (by omega)) ^ (y.val : ℤ)) ⟨0, by omega⟩).val = y.val
    rw [zpow_natCast, cycleShift_pow_val, zero_add, Nat.mod_eq_of_lt y.isLt]
  have hsupp : (cycleShift n (by omega)).support = Finset.univ := by
    ext i
    simp [Equiv.Perm.mem_support, cycleShift_ne_self hn i]
  have hsign := hcyc.sign
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at hsign
  have heq : (-(-1 : ℤˣ) ^ n) = (-1 : ℤˣ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
        simp [pow_succ']
  rw [hsign, heq]

/-- Anti-loophole Bridge 1: The characteristic polynomial `det(s I - A)` of the explicit
`n × n` cyclic compartmental matrix `A` matches `coeffPoly (Sum.inl ·)` identically in
`(ℤ[θ])[X]`. -/
theorem charpoly_compartmentalMatrix_eq (n p : ℕ) (hn : 2 ≤ n) (Leak : Finset (Fin n)) :
    ((Polynomial.X : Polynomial (MvPolynomial (ParamIdx n Leak) ℤ)) •
        (1 : Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial (ParamIdx n Leak) ℤ))) -
      (compartmentalMatrix n Leak).map Polynomial.C).det =
    Polynomial.X ^ n +
      ∑ r : Fin n,
        Polynomial.C (coeffPoly n p Leak (Sum.inl r)) * Polynomial.X ^ (n - 1 - r.val) := by
  set B : Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial (ParamIdx n Leak) ℤ)) :=
    (Polynomial.X : Polynomial (MvPolynomial (ParamIdx n Leak) ℤ)) •
      (1 : Matrix (Fin n) (Fin n) _) - (compartmentalMatrix n Leak).map Polynomial.C
  have hB_diag : ∀ i : Fin n,
      B i i = Polynomial.X + Polynomial.C (exitRatePoly n Leak i) := by
    intro i
    have hne : (i.val + 1) % n ≠ i.val := fun h =>
      cycleShift_ne_self hn i (Fin.ext h)
    simp [B, compartmentalMatrix, hne, sub_neg_eq_add]
  have hB_sub : ∀ i : Fin n,
      B (cycleShift n (by omega) i) i =
        -Polynomial.C (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ) := by
    intro i
    have hne : cycleShift n (by omega) i ≠ i := cycleShift_ne_self hn i
    have hval : (i.val + 1) % n = (cycleShift n (by omega) i).val := rfl
    simp [B, compartmentalMatrix, hne, hval]
  have hB_zero : ∀ i j : Fin n, i ≠ j → i ≠ cycleShift n (by omega) j → B i j = 0 := by
    intro i j hij hicyc
    have hmod : (j.val + 1) % n ≠ i.val := fun h =>
      hicyc (Fin.ext h.symm)
    simp [B, compartmentalMatrix, hij, hmod]
  rw [Matrix.det_apply]
  have hne_one : cycleShift n (by omega) ≠ 1 := fun h => by
    have h0 := congrArg (fun f : Equiv.Perm (Fin n) => f ⟨0, by omega⟩) h
    exact cycleShift_ne_self hn ⟨0, by omega⟩ h0
  have hsum :
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i =
      (Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) • ∏ i : Fin n, B i i) +
      (Equiv.Perm.sign (cycleShift n (by omega)) •
        ∏ i : Fin n, B (cycleShift n (by omega) i) i) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({1, cycleShift n (by omega)} : Finset _))]
    · rw [Finset.sum_pair hne_one.symm]
      rfl
    · intro σ _ hσ_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ_not
      have hex : ∃ i : Fin n, σ i ≠ i ∧ σ i ≠ cycleShift n (by omega) i := by
        by_contra hall
        push Not at hall
        have hor : ∀ i, σ i = i ∨ σ i = cycleShift n (by omega) i := fun i => by
          by_cases hi : σ i = i
          · exact Or.inl hi
          · exact Or.inr (hall i hi)
        rcases perm_eq_one_or_cycleShift hn σ hor with rfl | rfl
        · exact hσ_not.1 rfl
        · exact hσ_not.2 rfl
      rcases hex with ⟨i, hi1, hi2⟩
      have hprod : ∏ j : Fin n, B (σ j) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (hB_zero (σ i) i hi1 hi2)
      rw [hprod, smul_zero]
  rw [hsum, map_one, one_smul]
  have hterm1 : ∏ i : Fin n, B i i =
      ∏ i : Fin n, (Polynomial.X + Polynomial.C (exitRatePoly n Leak i)) :=
    Finset.prod_congr rfl fun i _ => hB_diag i
  have hterm2 :
      Equiv.Perm.sign (cycleShift n (by omega)) •
        ∏ i : Fin n, B (cycleShift n (by omega) i) i =
      -Polynomial.C (∏ i : Fin n,
        (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) := by
    have hp : ∏ i : Fin n, B (cycleShift n (by omega) i) i =
        (-1 : Polynomial (MvPolynomial (ParamIdx n Leak) ℤ)) ^ n *
          Polynomial.C (∏ i : Fin n,
            (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) := by
      calc
        ∏ i : Fin n, B (cycleShift n (by omega) i) i
          = ∏ i : Fin n,
              (-Polynomial.C (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) :=
            Finset.prod_congr rfl fun i _ => hB_sub i
        _ = ∏ i : Fin n,
              ((-1 : Polynomial _) *
                Polynomial.C (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) := by
            refine Finset.prod_congr rfl fun i _ => by ring
        _ = (-1 : Polynomial _) ^ n *
              ∏ i : Fin n,
                Polynomial.C (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (-1 : Polynomial _) ^ n *
              Polynomial.C (∏ i : Fin n,
                (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) := by
            rw [map_prod]
    rw [sign_cycleShift hn, hp, Units.smul_def, zsmul_eq_mul]
    have hpow_neg :
        ((((-1 : ℤˣ) ^ (n - 1) : ℤˣ) : ℤ) : Polynomial (MvPolynomial (ParamIdx n Leak) ℤ)) *
          (-1 : Polynomial _) ^ n = -1 := by
      push_cast
      rw [← pow_add]
      have hodd : n - 1 + n = 2 * (n - 1) + 1 := by omega
      rw [hodd, pow_succ, pow_mul]
      norm_num
    rw [← mul_assoc, hpow_neg]
    ring
  rw [hterm1, hterm2, prod_X_add_C_eq_sum_esymmOf, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_range_succ' _ n]
  simp only [Nat.sub_zero, esymmOf_zero, map_one, one_mul]
  rw [add_comm _ (Polynomial.X ^ n), add_assoc]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  -- Isolate the last term `r = ⟨n - 1, _⟩`
  let lastFin : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastFin)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastFin)]
  have hlast_eq :
      Polynomial.C (esymmOf Finset.univ (exitRatePoly n Leak) (lastFin.val + 1)) *
          Polynomial.X ^ (n - (lastFin.val + 1)) +
        -Polynomial.C (∏ i : Fin n,
          (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) =
      Polynomial.C (coeffPoly n p Leak (Sum.inl lastFin)) *
        Polynomial.X ^ (n - 1 - lastFin.val) := by
    have h1 : lastFin.val + 1 = n := by dsimp [lastFin]; omega
    have h4 : n - 1 - lastFin.val = 0 := by dsimp [lastFin]; omega
    simp [coeffPoly, h1, h4]
    ring
  have hrest_eq :
      ∑ r ∈ Finset.univ.erase lastFin,
        Polynomial.C (esymmOf Finset.univ (exitRatePoly n Leak) (r.val + 1)) *
          Polynomial.X ^ (n - (r.val + 1)) =
      ∑ r ∈ Finset.univ.erase lastFin,
        Polynomial.C (coeffPoly n p Leak (Sum.inl r)) *
          Polynomial.X ^ (n - 1 - r.val) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : r ≠ lastFin := Finset.ne_of_mem_erase hr
    have hlt : r.val + 1 < n := by
      have : r.val ≠ n - 1 := fun h => hne (Fin.ext h)
      omega
    have hsub : n - (r.val + 1) = n - 1 - r.val := by omega
    simp [coeffPoly, hlt, hsub]
  rw [hrest_eq, ← hlast_eq]
  ring

end CompartmentalCharpoly

section AnalyticDerivBridge

/-- Symbolic `MvPolynomial.pderiv` coincides with the real analytic `HasDerivAt` along
each coordinate direction. -/
theorem hasDerivAt_aeval_update {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℤ) (θ : σ → ℝ) (c : σ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.aeval (Function.update θ c t) P)
      (MvPolynomial.aeval θ (MvPolynomial.pderiv c P)) (θ c) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hconst : (fun t : ℝ => MvPolynomial.aeval (Function.update θ c t) (MvPolynomial.C a)) =
          fun _ => (a : ℝ) := by
        ext t; simp
      rw [hconst, MvPolynomial.pderiv_C, map_zero]
      exact hasDerivAt_const (θ c) (a : ℝ)
  | add p q hp hq =>
      have hadd : (fun t : ℝ => MvPolynomial.aeval (Function.update θ c t) (p + q)) =
          fun t => MvPolynomial.aeval (Function.update θ c t) p +
            MvPolynomial.aeval (Function.update θ c t) q := by
        ext t; simp
      rw [hadd, map_add, map_add]
      exact HasDerivAt.add hp hq
  | mul_X p v hp =>
      have hmul : (fun t : ℝ => MvPolynomial.aeval (Function.update θ c t) (p * MvPolynomial.X v)) =
          fun t => MvPolynomial.aeval (Function.update θ c t) p * Function.update θ c t v := by
        ext t; simp
      have hcoord : HasDerivAt (fun t : ℝ => Function.update θ c t v)
          (if v = c then (1 : ℝ) else 0) (θ c) := by
        by_cases hvc : v = c
        · subst hvc
          simpa using hasDerivAt_id' (θ v)
        · have hfn : (fun t : ℝ => Function.update θ c t v) = fun _ => θ v := by
            ext t; simp [Function.update_of_ne hvc]
          rw [hfn, ite_eq_right hvc]
          exact hasDerivAt_const (θ c) (θ v)
      have hderiv := HasDerivAt.mul hp hcoord
      simp only [Function.update_eq_self] at hderiv
      have hpX : MvPolynomial.aeval θ
          (MvPolynomial.pderiv c (MvPolynomial.X v : MvPolynomial σ ℤ)) =
          if v = c then (1 : ℝ) else 0 := by
        by_cases hvc : v = c
        · subst hvc; simp [MvPolynomial.pderiv_X]
        · simp [hvc, MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
      rw [hmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        hpX, MvPolynomial.aeval_X]
      have hdeq :
          MvPolynomial.aeval θ p * (if v = c then (1 : ℝ) else 0) +
            θ v * MvPolynomial.aeval θ (MvPolynomial.pderiv c p) =
          MvPolynomial.aeval θ (MvPolynomial.pderiv c p) * θ v +
            MvPolynomial.aeval θ p * (if v = c then (1 : ℝ) else 0) := by ring
      rw [hdeq]
      exact hderiv

/-- Anti-loophole Bridge 2: Every entry `(r, c)` of `jacobian n p Leak θ` equals the exact
real analytic partial derivative of `coeffMap n p Leak · r` with respect to coordinate `c`. -/
theorem jacobian_eq_partial_deriv (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak)
    (r : CoeffIdx n p) (c : ParamIdx n Leak) :
    jacobian n p Leak θ r c =
      deriv (fun t : ℝ => coeffMap n p Leak (Function.update θ c t) r) (θ c) := by
  exact (hasDerivAt_aeval_update (coeffPoly n p Leak r) θ c).deriv.symm

end AnalyticDerivBridge

section RankNullvecBridge

/-- Anti-loophole Bridge 3: Membership in `SingularLocus` is equivalent to the existence of a
nonzero right nullvector of `jacobian n p Leak θ`. -/
theorem mem_singularLocus_iff_exists_nullvec (n p : ℕ) (Leak : Finset (Fin n))
    (θ : Param n Leak) :
    θ ∈ SingularLocus n p Leak ↔
      ∃ v : ParamIdx n Leak → ℝ, v ≠ 0 ∧ (jacobian n p Leak θ).mulVec v = 0 := by
  unfold SingularLocus
  simp only [Set.mem_ofPred_eq]
  set M := jacobian n p Leak θ
  have hrank : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
      Fintype.card (ParamIdx n Leak) := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at h
    exact h
  constructor
  · intro hlt
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by omega
    rcases Module.finrank_pos_iff_exists_ne_zero.mp hpos with ⟨⟨v, hv_ker⟩, hv_ne⟩
    refine ⟨v, fun h0 => hv_ne (Subtype.ext h0), LinearMap.mem_ker.mp hv_ker⟩
  · rintro ⟨v, hv_ne, hv_zero⟩
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker M.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨v, LinearMap.mem_ker.mpr hv_zero⟩, fun h => hv_ne (congrArg Subtype.val h)⟩
    omega

/-- If a square submatrix of `jacobian n p Leak θ` with surjective column map has nonzero
determinant, then `jacobian n p Leak θ` has full column rank and `θ ∉ SingularLocus`. -/
theorem rank_eq_card_of_submatrix_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak)
    (rIdx : ι → CoeffIdx n p) (cIdx : ι ≃ ParamIdx n Leak)
    (hdet : ((jacobian n p Leak θ).submatrix rIdx cIdx).det ≠ 0) :
    (jacobian n p Leak θ).rank = Fintype.card (ParamIdx n Leak) := by
  set M := jacobian n p Leak θ
  have hle : M.rank ≤ Fintype.card (ParamIdx n Leak) := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h' : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
        Fintype.card (ParamIdx n Leak) := by
      rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at h
      exact h
    omega
  by_contra hne
  have hlt : M.rank < Fintype.card (ParamIdx n Leak) := lt_of_le_of_ne hle hne
  rcases (mem_singularLocus_iff_exists_nullvec n p Leak θ).mp hlt with ⟨v, hv_ne, hv_zero⟩
  have hsub_zero : (M.submatrix rIdx cIdx).mulVec (v ∘ cIdx) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
    have hrow := congrFun hv_zero (rIdx i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [← hrow]
    exact Fintype.sum_equiv cIdx _ _ (fun _ => rfl)
  have hunit : IsUnit (M.submatrix rIdx cIdx).det := isUnit_iff_ne_zero.mpr hdet
  have hvc_zero : v ∘ cIdx = 0 := by
    have h := congrArg ((M.submatrix rIdx cIdx)⁻¹.mulVec) hsub_zero
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h
  apply hv_ne
  ext c
  have := congrFun hvc_zero (cIdx.symm c)
  simpa using this

theorem not_mem_singularLocus_of_submatrix_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak)
    (rIdx : ι → CoeffIdx n p) (cIdx : ι ≃ ParamIdx n Leak)
    (hdet : ((jacobian n p Leak θ).submatrix rIdx cIdx).det ≠ 0) :
    θ ∉ SingularLocus n p Leak := by
  have hr := rank_eq_card_of_submatrix_det_ne_zero n p Leak θ rIdx cIdx hdet
  simp [SingularLocus, hr]

end RankNullvecBridge

end AhmedShiuCycle
