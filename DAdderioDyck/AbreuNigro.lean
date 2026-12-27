module

public import DAdderioDyck.Graphs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

/-!
# Abreu-Nigro Modular-Law Uniqueness Theorem (from First Principles)

This module formalizes Abreu and Nigro's modular-law uniqueness theorem on Hessenberg functions
(Dyck graphs) completely from first principles, with zero external axioms:

Any function `F : HessenbergFn n → Polynomial ℤ` satisfying the Type 1 and Type 2 modular laws
  `(1 + q) F(h_1) = q F(h_0) + F(h_2)`
and vanishing on all ordered disjoint unions of contiguous cliques (`IsCliqueUnion h`)
vanishes identically on all Hessenberg functions `h : HessenbergFn n`.

Proof structure:
1. Chain telescoping lemma (`chain_vanish`): a Type 1 modular chain with vanishing endpoints
   vanishes at every intermediate Hessenberg function.
2. Direct-sum decomposition (`hsum`, `decomposable_vanish`): strong induction on `n` clears
   every decomposable Hessenberg function (`∃ c < n - 1, h c = c`).
3. Preimage-clearing lemma (`clear_preimage`): strong induction on `p` and `#{u | h u = p}`
   clears preimages of a plateau start `p`.
4. Main lexicographic induction (`abreu_nigro_uniqueness`) on `(r, j, cnt)` reduces every
   indecomposable Hessenberg function to cliques and decomposables.
-/

@[expose] public section

namespace DAdderioDyck

noncomputable section

/-! ## Type 1 and Type 2 Modular Triples of Hessenberg Functions -/

/-- Type 1 modular triple `(h0, h1, h2)` of Hessenberg functions (Abreu-Nigro Def. 2.1):
there exists `i < n - 1` with `(i = 0 ∨ h1 (i - 1) < h1 i)`, `h1 i < h1 (i + 1)`,
`h1 i < n - 1`, `h1 (h1 i) = h1 (h1 i + 1)`, such that `h0` lowers `h1 i` by 1,
`h2` raises `h1 i` by 1, and `h0, h1, h2` agree elsewhere. -/
def IsType1Triple {n : ℕ} (h0 h1 h2 : HessenbergFn n) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < n),
    (i = 0 ∨ h1 ⟨i - 1, by omega⟩ < h1 ⟨i, by omega⟩) ∧
    h1 ⟨i, by omega⟩ < h1 ⟨i + 1, hi⟩ ∧
    ∃ (hj : (h1 ⟨i, by omega⟩).val + 1 < n),
      h1 (h1 ⟨i, by omega⟩) = h1 ⟨(h1 ⟨i, by omega⟩).val + 1, hj⟩ ∧
      (h0 ⟨i, by omega⟩).val + 1 = (h1 ⟨i, by omega⟩).val ∧
      (h2 ⟨i, by omega⟩).val = (h1 ⟨i, by omega⟩).val + 1 ∧
      (∀ u : Fin n, u.val ≠ i → h0 u = h1 u ∧ h2 u = h1 u)

/-- Type 2 modular triple `(h0, h1, h2)` of Hessenberg functions (Abreu-Nigro Def. 2.1):
there exists `i < n - 1` with `h1 (i + 1) = h1 i + 1` and `i ∉ im(h1)`, such that
`h0` sets both `i, i + 1` to `h1 i`, `h2` sets both `i, i + 1` to `h1 (i + 1)`,
and `h0, h1, h2` agree elsewhere. -/
def IsType2Triple {n : ℕ} (h0 h1 h2 : HessenbergFn n) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < n),
    (h1 ⟨i + 1, hi⟩).val = (h1 ⟨i, by omega⟩).val + 1 ∧
    (∀ u : Fin n, (h1 u).val ≠ i) ∧
    h0 ⟨i, by omega⟩ = h1 ⟨i, by omega⟩ ∧
    h0 ⟨i + 1, hi⟩ = h1 ⟨i, by omega⟩ ∧
    h2 ⟨i, by omega⟩ = h1 ⟨i + 1, hi⟩ ∧
    h2 ⟨i + 1, hi⟩ = h1 ⟨i + 1, hi⟩ ∧
    (∀ u : Fin n, u.val ≠ i → u.val ≠ i + 1 → h0 u = h1 u ∧ h2 u = h1 u)

/-- A Hessenberg function is indecomposable if `i < h i` for every `i < n - 1`. -/
def IsIndecomposable {n : ℕ} (h : HessenbergFn n) : Prop :=
  ∀ u : Fin n, u.val + 1 < n → u < h u

/-! ## Helper Constructors on `HessenbergFn n` -/

/-- Modify a single entry `i` of `h` to `v`. -/
def setEntry {n : ℕ} (h : HessenbergFn n) (i : ℕ) (_hi : i < n) (v : Fin n)
    (hge : i ≤ v.val)
    (hleft : ∀ u : Fin n, u.val < i → h u ≤ v)
    (hright : ∀ u : Fin n, i < u.val → v ≤ h u) : HessenbergFn n where
  toFun u := if u.val = i then v else h u
  monotone := by
    intro a b hab
    have habv : a.val ≤ b.val := hab
    by_cases ha : a.val = i <;> by_cases hb : b.val = i
    · simp [ha, hb]
    · simp only [ha, hb, ite_true, ite_false]
      exact hright b (by omega)
    · simp only [ha, hb, ite_true, ite_false]
      exact hleft a (by omega)
    · simp only [ha, hb, ite_false]
      exact h.monotone hab
  ge_self := by
    intro u
    by_cases hu : u.val = i
    · simp only [hu, ite_true]; show u.val ≤ v.val; omega
    · simp only [hu, ite_false]; exact h.ge_self u

lemma setEntry_at {n : ℕ} (h : HessenbergFn n) (i : ℕ) (hi : i < n) (v : Fin n)
    (hge : i ≤ v.val) (hleft : ∀ u : Fin n, u.val < i → h u ≤ v)
    (hright : ∀ u : Fin n, i < u.val → v ≤ h u) :
    setEntry h i hi v hge hleft hright ⟨i, hi⟩ = v := by
  simp [setEntry]

lemma setEntry_ne {n : ℕ} (h : HessenbergFn n) (i : ℕ) (hi : i < n) (v : Fin n)
    (hge : i ≤ v.val) (hleft : ∀ u : Fin n, u.val < i → h u ≤ v)
    (hright : ∀ u : Fin n, i < u.val → v ≤ h u) (u : Fin n) (hne : u.val ≠ i) :
    setEntry h i hi v hge hleft hright u = h u := by
  simp [setEntry, hne]

/-- Modify two adjacent entries `i` and `i + 1` of `h` to `v`. -/
def setPair {n : ℕ} (h : HessenbergFn n) (i : ℕ) (_hi : i + 1 < n) (v : Fin n)
    (hge : i + 1 ≤ v.val)
    (hleft : ∀ u : Fin n, u.val < i → h u ≤ v)
    (hright : ∀ u : Fin n, i + 1 < u.val → v ≤ h u) : HessenbergFn n where
  toFun u := if u.val = i ∨ u.val = i + 1 then v else h u
  monotone := by
    intro a b hab
    have habv : a.val ≤ b.val := hab
    by_cases ha : a.val = i ∨ a.val = i + 1 <;> by_cases hb : b.val = i ∨ b.val = i + 1
    · simp [ha, hb]
    · simp only [ha, hb, ite_true, ite_false]
      exact hright b (by omega)
    · simp only [ha, hb, ite_true, ite_false]
      exact hleft a (by omega)
    · simp only [ha, hb, ite_false]
      exact h.monotone hab
  ge_self := by
    intro u
    by_cases hu : u.val = i ∨ u.val = i + 1
    · simp only [hu, ite_true]; show u.val ≤ v.val; omega
    · simp only [hu, ite_false]; exact h.ge_self u

lemma setPair_at0 {n : ℕ} (h : HessenbergFn n) (i : ℕ) (hi : i + 1 < n) (v : Fin n)
    (hge : i + 1 ≤ v.val) (hleft : ∀ u : Fin n, u.val < i → h u ≤ v)
    (hright : ∀ u : Fin n, i + 1 < u.val → v ≤ h u) :
    setPair h i hi v hge hleft hright ⟨i, by omega⟩ = v := by
  simp [setPair]

lemma setPair_at1 {n : ℕ} (h : HessenbergFn n) (i : ℕ) (hi : i + 1 < n) (v : Fin n)
    (hge : i + 1 ≤ v.val) (hleft : ∀ u : Fin n, u.val < i → h u ≤ v)
    (hright : ∀ u : Fin n, i + 1 < u.val → v ≤ h u) :
    setPair h i hi v hge hleft hright ⟨i + 1, hi⟩ = v := by
  simp [setPair]

lemma setPair_ne {n : ℕ} (h : HessenbergFn n) (i : ℕ) (hi : i + 1 < n) (v : Fin n)
    (hge : i + 1 ≤ v.val) (hleft : ∀ u : Fin n, u.val < i → h u ≤ v)
    (hright : ∀ u : Fin n, i + 1 < u.val → v ≤ h u) (u : Fin n)
    (h1 : u.val ≠ i) (h2 : u.val ≠ i + 1) :
    setPair h i hi v hge hleft hright u = h u := by
  simp [setPair, h1, h2]

/-! ## Chain Telescoping Lemma -/

lemma sum_X_pow_ne_zero {L : ℕ} (hL : 0 < L) :
    (∑ j ∈ Finset.range L, (Polynomial.X : Polynomial ℤ) ^ j) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
  have hterm : ∀ j ∈ Finset.range L, ((Polynomial.X : Polynomial ℤ) ^ j).coeff 0 =
      if j = 0 then 1 else 0 := by
    intro j _
    rw [Polynomial.coeff_X_pow]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hL)] at hc
  exact one_ne_zero hc

/-- Chain lemma: if `seq 0, ..., seq L` is a chain of Hessenberg functions (`L ≥ 1`) with each
consecutive triple `(seq (t - 1), seq t, seq (t + 1))` satisfying the modular law, and
`F (seq 0) = 0` and `F (seq L) = 0`, then `F (seq t) = 0` for all `0 ≤ t ≤ L`. -/
lemma chain_vanish {n : ℕ} (F : HessenbergFn n → Polynomial ℤ)
    (L : ℕ) (hL : 0 < L) (seq : ∀ t : ℕ, t ≤ L → HessenbergFn n)
    (hmod : ∀ t : ℕ, 0 < t → (ht : t < L) →
      (1 + Polynomial.X) * F (seq t (le_of_lt ht)) =
        Polynomial.X * F (seq (t - 1) (by omega)) + F (seq (t + 1) (Nat.succ_le_of_lt ht)))
    (h0 : F (seq 0 (Nat.zero_le L)) = 0)
    (hEnd : F (seq L le_rfl) = 0) :
    ∀ t : ℕ, (ht : t ≤ L) → F (seq t ht) = 0 := by
  have hdiff : ∀ t : ℕ, (ht : t < L) →
      F (seq (t + 1) (Nat.succ_le_of_lt ht)) - F (seq t (le_of_lt ht)) =
        Polynomial.X ^ t * (F (seq 1 hL) - F (seq 0 (Nat.zero_le L))) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hm := hmod (t + 1) (Nat.succ_pos t) ht
      have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
      simp only [hsub] at hm
      have hstep : F (seq (t + 1 + 1) (Nat.succ_le_of_lt ht)) - F (seq (t + 1) (le_of_lt ht)) =
          Polynomial.X * (F (seq (t + 1) (le_of_lt ht)) - F (seq t (by omega))) := by
        linear_combination -hm
      rw [hstep, ih (by omega), pow_succ']
      ring
  have htele : ∀ k : ℕ, (hk : k ≤ L) →
      F (seq k hk) - F (seq 0 (Nat.zero_le L)) =
        (∑ j ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ j) *
          (F (seq 1 hL) - F (seq 0 (Nat.zero_le L))) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, add_mul]
      have h1 := ih (by omega)
      have h2 := hdiff k hk
      linear_combination h1 + h2
  have hL_eq := htele L le_rfl
  rw [h0, hEnd, sub_zero, sub_zero] at hL_eq
  have h1_zero : F (seq 1 hL) = 0 := by
    rcases mul_eq_zero.mp hL_eq.symm with hsum0 | h10
    · exact absurd hsum0 (sum_X_pow_ne_zero hL)
    · exact h10
  intro t ht
  have ht_eq := htele t ht
  rw [h0, h1_zero, sub_self, mul_zero, sub_zero] at ht_eq
  exact ht_eq

/-! ## Direct Sum of Hessenberg Functions and Decomposable Reduction -/

/-- Direct sum `hL ⊕ hR` of Hessenberg functions on `Fin a` and `Fin (n - a)` (`a ≤ n`). -/
def hsum {n : ℕ} (a : ℕ) (ha : a ≤ n) (hL : HessenbergFn a) (hR : HessenbergFn (n - a)) :
    HessenbergFn n where
  toFun u :=
    if hu : u.val < a then ⟨(hL ⟨u.val, hu⟩).val, by have := (hL ⟨u.val, hu⟩).isLt; omega⟩
    else ⟨a + (hR ⟨u.val - a, by omega⟩).val, by have := (hR ⟨u.val - a, by omega⟩).isLt; omega⟩
  monotone := by
    intro u v huv
    have huv' : u.val ≤ v.val := huv
    show (if hu : u.val < a then _ else _) ≤ (if hv : v.val < a then _ else _)
    by_cases hu : u.val < a <;> by_cases hv : v.val < a
    · simp only [hu, hv, dite_true]
      exact hL.monotone (show (⟨u.val, hu⟩ : Fin a) ≤ ⟨v.val, hv⟩ from huv')
    · simp only [hu, hv, dite_true, dite_false, Fin.le_def]
      have := (hL ⟨u.val, hu⟩).isLt; omega
    · omega
    · simp only [hu, hv, dite_false, Fin.le_def]
      have hmono : hR ⟨u.val - a, by omega⟩ ≤ hR ⟨v.val - a, by omega⟩ :=
        hR.monotone (by simp [Fin.le_def]; omega)
      have hmv : (hR ⟨u.val - a, by omega⟩).val ≤ (hR ⟨v.val - a, by omega⟩).val := hmono
      omega
  ge_self := by
    intro u
    show u ≤ (if hu : u.val < a then _ else _)
    by_cases hu : u.val < a
    · simp only [hu, dite_true, Fin.le_def]
      exact hL.ge_self ⟨u.val, hu⟩
    · simp only [hu, dite_false, Fin.le_def]
      have hg : u.val - a ≤ (hR ⟨u.val - a, by omega⟩).val := hR.ge_self ⟨u.val - a, by omega⟩
      omega

lemma hsum_left {n : ℕ} (a : ℕ) (ha : a ≤ n) (hL : HessenbergFn a) (hR : HessenbergFn (n - a))
    (u : Fin n) (hu : u.val < a) :
    (hsum a ha hL hR u).val = (hL ⟨u.val, hu⟩).val := by
  simp [hsum, hu]

lemma hsum_right {n : ℕ} (a : ℕ) (ha : a ≤ n) (hL : HessenbergFn a) (hR : HessenbergFn (n - a))
    (u : Fin n) (hu : ¬ u.val < a) :
    (hsum a ha hL hR u).val = a + (hR ⟨u.val - a, by omega⟩).val := by
  simp [hsum, hu]

lemma hsum_isCliqueUnion {n : ℕ} (a : ℕ) (ha : a ≤ n) {hL : HessenbergFn a}
    {hR : HessenbergFn (n - a)} (hLc : IsCliqueUnion hL) (hRc : IsCliqueUnion hR) :
    IsCliqueUnion (hsum a ha hL hR) := by
  intro u
  ext
  by_cases hu : u.val < a
  · have hv : (hsum a ha hL hR u).val < a := by
      rw [hsum_left a ha hL hR u hu]; exact (hL ⟨u.val, hu⟩).isLt
    rw [hsum_left a ha hL hR _ hv]
    have hfin : (⟨(hsum a ha hL hR u).val, hv⟩ : Fin a) = hL ⟨u.val, hu⟩ :=
      Fin.ext (hsum_left a ha hL hR u hu)
    rw [hfin, hLc, ← hsum_left a ha hL hR u hu]
  · have hv : ¬ (hsum a ha hL hR u).val < a := by
      rw [hsum_right a ha hL hR u hu]; omega
    rw [hsum_right a ha hL hR _ hv]
    have hfin : (⟨(hsum a ha hL hR u).val - a, by omega⟩ : Fin (n - a)) = hR ⟨u.val - a, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hsum_right a ha hL hR u hu]; omega)
    rw [hfin, hRc, ← hsum_right a ha hL hR u hu]

lemma hsum_type1_left {n : ℕ} (a : ℕ) (ha : a ≤ n) {hL0 hL1 hL2 : HessenbergFn a}
    (hR : HessenbergFn (n - a)) (ht : IsType1Triple hL0 hL1 hL2) :
    IsType1Triple (hsum a ha hL0 hR) (hsum a ha hL1 hR) (hsum a ha hL2 hR) := by
  rcases ht with ⟨i, hi, hprev, hnext, hj, hplat, h0, h2, hrest⟩
  have hv1 : (hsum a ha hL1 hR ⟨i, by omega⟩).val = (hL1 ⟨i, by omega⟩).val :=
    hsum_left a ha hL1 hR _ (by dsimp only; omega)
  refine ⟨i, by omega, ?_, ?_, ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
  · rcases hprev with rfl | hlt
    · exact Or.inl rfl
    · right; rw [Fin.lt_def, hsum_left a ha hL1 hR _ (by dsimp only; omega), hv1]; exact hlt
  · rw [Fin.lt_def, hv1, hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact hnext
  · ext
    rw [hsum_left a ha hL1 hR _ (by omega)]
    conv_rhs => rw [hsum_left a ha hL1 hR _ (by dsimp only; omega)]
    have hfin1 : (⟨(hsum a ha hL1 hR ⟨i, by omega⟩).val, by omega⟩ : Fin a) = hL1 ⟨i, by omega⟩ :=
      Fin.ext hv1
    have hfin2 : (⟨(hsum a ha hL1 hR ⟨i, by omega⟩).val + 1, by omega⟩ : Fin a) =
        ⟨(hL1 ⟨i, by omega⟩).val + 1, hj⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin1, hfin2, hplat]
  · rw [hsum_left a ha hL0 hR _ (by dsimp only; omega),
      hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact h0
  · rw [hsum_left a ha hL2 hR _ (by dsimp only; omega),
      hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact h2
  · intro u hu
    by_cases hua : u.val < a
    · have hru := hrest ⟨u.val, hua⟩ hu
      constructor <;> ext <;>
        rw [hsum_left a ha _ hR u hua, hsum_left a ha _ hR u hua]
      · exact congrArg Fin.val hru.1
      · exact congrArg Fin.val hru.2
    · constructor <;> ext <;>
        rw [hsum_right a ha _ hR u hua, hsum_right a ha _ hR u hua]

lemma hsum_type2_left {n : ℕ} (a : ℕ) (ha : a ≤ n) {hL0 hL1 hL2 : HessenbergFn a}
    (hR : HessenbergFn (n - a)) (ht : IsType2Triple hL0 hL1 hL2) :
    IsType2Triple (hsum a ha hL0 hR) (hsum a ha hL1 hR) (hsum a ha hL2 hR) := by
  rcases ht with ⟨i, hi, hstep, hnoim, h0a, h0b, h2a, h2b, hrest⟩
  refine ⟨i, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum_left a ha hL1 hR _ (by dsimp only; omega),
      hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact hstep
  · intro u
    by_cases hua : u.val < a
    · rw [hsum_left a ha hL1 hR u hua]; exact hnoim ⟨u.val, hua⟩
    · rw [hsum_right a ha hL1 hR u hua]; omega
  · ext; rw [hsum_left a ha hL0 hR _ (by dsimp only; omega),
      hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact congrArg Fin.val h0a
  · ext; rw [hsum_left a ha hL0 hR _ (by dsimp only; omega),
      hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact congrArg Fin.val h0b
  · ext; rw [hsum_left a ha hL2 hR _ (by dsimp only; omega),
      hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact congrArg Fin.val h2a
  · ext; rw [hsum_left a ha hL2 hR _ (by dsimp only; omega),
      hsum_left a ha hL1 hR _ (by dsimp only; omega)]; exact congrArg Fin.val h2b
  · intro u h1 h2
    by_cases hua : u.val < a
    · have hru := hrest ⟨u.val, hua⟩ h1 h2
      constructor <;> ext <;>
        rw [hsum_left a ha _ hR u hua, hsum_left a ha _ hR u hua]
      · exact congrArg Fin.val hru.1
      · exact congrArg Fin.val hru.2
    · constructor <;> ext <;>
        rw [hsum_right a ha _ hR u hua, hsum_right a ha _ hR u hua]

lemma hsum_type1_right {n : ℕ} (a : ℕ) (ha : a ≤ n) (hL : HessenbergFn a)
    {hR0 hR1 hR2 : HessenbergFn (n - a)} (ht : IsType1Triple hR0 hR1 hR2) :
    IsType1Triple (hsum a ha hL hR0) (hsum a ha hL hR1) (hsum a ha hL hR2) := by
  rcases ht with ⟨i, hi, hprev, hnext, hj, hplat, h0, h2, hrest⟩
  have hval_i : (hsum a ha hL hR1 ⟨a + i, by omega⟩).val = a + (hR1 ⟨i, by omega⟩).val := by
    rw [hsum_right a ha hL hR1 _ (by dsimp only; omega)]
    have hfin : (⟨a + i - a, by omega⟩ : Fin (n - a)) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin]
  refine ⟨a + i, by omega, ?_, ?_, ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
  · rcases hprev with rfl | hlt
    · by_cases ha0 : a = 0
      · exact Or.inl (by omega)
      · right
        rw [Fin.lt_def, hsum_left a ha hL hR1 _ (by dsimp only; omega), hval_i]
        have := (hL ⟨a + 0 - 1, by omega⟩).isLt; omega
    · right
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        exact lt_irrefl _ hlt
      rw [Fin.lt_def, hsum_right a ha hL hR1 _ (by dsimp only; omega), hval_i]
      have hfin : (⟨a + i - 1 - a, by omega⟩ : Fin (n - a)) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]; have : (hR1 ⟨i - 1, by omega⟩).val < (hR1 ⟨i, by omega⟩).val := hlt; omega
  · rw [Fin.lt_def, hval_i, hsum_right a ha hL hR1 _ (by dsimp only; omega)]
    have hfin : (⟨a + i + 1 - a, by omega⟩ : Fin (n - a)) = ⟨i + 1, hi⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin]; have : (hR1 ⟨i, by omega⟩).val < (hR1 ⟨i + 1, hi⟩).val := hnext; omega
  · ext
    rw [hsum_right a ha hL hR1 _ (by omega)]
    conv_rhs => rw [hsum_right a ha hL hR1 _ (by dsimp only; omega)]
    have hfin1 : (⟨(hsum a ha hL hR1 ⟨a + i, by omega⟩).val - a, by omega⟩ : Fin (n - a)) =
        hR1 ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hfin2 : (⟨(hsum a ha hL hR1 ⟨a + i, by omega⟩).val + 1 - a, by omega⟩ : Fin (n - a)) =
        ⟨(hR1 ⟨i, by omega⟩).val + 1, hj⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin1, hfin2, hplat]
  · rw [hsum_right a ha hL hR0 _ (by dsimp only; omega), hval_i]
    have hfin : (⟨a + i - a, by omega⟩ : Fin (n - a)) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin]; omega
  · rw [hsum_right a ha hL hR2 _ (by dsimp only; omega), hval_i]
    have hfin : (⟨a + i - a, by omega⟩ : Fin (n - a)) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin]; omega
  · intro u hu
    by_cases hua : u.val < a
    · constructor <;> ext <;>
        rw [hsum_left a ha hL _ u hua, hsum_left a ha hL _ u hua]
    · have hru := hrest ⟨u.val - a, by omega⟩ (by dsimp only; omega)
      constructor <;> ext <;>
        rw [hsum_right a ha hL _ u hua, hsum_right a ha hL _ u hua]
      · exact congrArg (a + ·) (congrArg Fin.val hru.1)
      · exact congrArg (a + ·) (congrArg Fin.val hru.2)

lemma hsum_type2_right {n : ℕ} (a : ℕ) (ha : a ≤ n) (hL : HessenbergFn a)
    {hR0 hR1 hR2 : HessenbergFn (n - a)} (ht : IsType2Triple hR0 hR1 hR2) :
    IsType2Triple (hsum a ha hL hR0) (hsum a ha hL hR1) (hsum a ha hL hR2) := by
  rcases ht with ⟨i, hi, hstep, hnoim, h0a, h0b, h2a, h2b, hrest⟩
  have hfin0 : (⟨a + i - a, by omega⟩ : Fin (n - a)) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hfin1 : (⟨a + i + 1 - a, by omega⟩ : Fin (n - a)) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp only; omega)
  refine ⟨a + i, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum_right a ha hL hR1 _ (by dsimp only; omega),
      hsum_right a ha hL hR1 _ (by dsimp only; omega), hfin0, hfin1]; omega
  · intro u
    by_cases hua : u.val < a
    · rw [hsum_left a ha hL hR1 u hua]; have := (hL ⟨u.val, hua⟩).isLt; omega
    · rw [hsum_right a ha hL hR1 u hua]; have := hnoim ⟨u.val - a, by omega⟩; omega
  · ext; rw [hsum_right a ha hL hR0 _ (by dsimp only; omega),
      hsum_right a ha hL hR1 _ (by dsimp only; omega), hfin0, h0a]
  · ext; rw [hsum_right a ha hL hR0 _ (by dsimp only; omega),
      hsum_right a ha hL hR1 _ (by dsimp only; omega), hfin1, hfin0, h0b]
  · ext; rw [hsum_right a ha hL hR2 _ (by dsimp only; omega),
      hsum_right a ha hL hR1 _ (by dsimp only; omega), hfin0, hfin1, h2a]
  · ext; rw [hsum_right a ha hL hR2 _ (by dsimp only; omega),
      hsum_right a ha hL hR1 _ (by dsimp only; omega), hfin1, h2b]
  · intro u h1 h2
    by_cases hua : u.val < a
    · constructor <;> ext <;>
        rw [hsum_left a ha hL _ u hua, hsum_left a ha hL _ u hua]
    · have hru := hrest ⟨u.val - a, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      constructor <;> ext <;>
        rw [hsum_right a ha hL _ u hua, hsum_right a ha hL _ u hua]
      · exact congrArg (a + ·) (congrArg Fin.val hru.1)
      · exact congrArg (a + ·) (congrArg Fin.val hru.2)

/-- Split a decomposable Hessenberg function `h` (`h c = c`, `c + 1 < n`) as `hsum (c + 1) _ hL hR`. -/
lemma split_decomposable {n : ℕ} (h : HessenbergFn n) (c : ℕ) (hc : c + 1 < n)
    (hfix : (h ⟨c, by omega⟩).val = c) :
    ∃ (hL : HessenbergFn (c + 1)) (hR : HessenbergFn (n - (c + 1))),
      h = hsum (c + 1) (le_of_lt hc) hL hR := by
  let hL : HessenbergFn (c + 1) :=
    { toFun := fun u => ⟨(h ⟨u.val, by omega⟩).val, by
        have hle : h ⟨u.val, by omega⟩ ≤ h ⟨c, by omega⟩ :=
          h.monotone (by simp [Fin.le_def]; omega)
        have hlev : (h ⟨u.val, by omega⟩).val ≤ (h ⟨c, by omega⟩).val := hle
        omega⟩
      monotone := fun a b hab => h.monotone hab
      ge_self := fun u => h.ge_self ⟨u.val, by omega⟩ }
  let hR : HessenbergFn (n - (c + 1)) :=
    { toFun := fun v => ⟨(h ⟨c + 1 + v.val, by omega⟩).val - (c + 1), by
        have := (h ⟨c + 1 + v.val, by omega⟩).isLt; omega⟩
      monotone := fun a b hab => by
        have hle : h ⟨c + 1 + a.val, by omega⟩ ≤ h ⟨c + 1 + b.val, by omega⟩ :=
          h.monotone (by show c + 1 + a.val ≤ c + 1 + b.val; have : a.val ≤ b.val := hab; omega)
        have hlev : (h ⟨c + 1 + a.val, by omega⟩).val ≤ (h ⟨c + 1 + b.val, by omega⟩).val := hle
        show (h ⟨c + 1 + a.val, by omega⟩).val - (c + 1) ≤ (h ⟨c + 1 + b.val, by omega⟩).val - (c + 1)
        omega
      ge_self := fun v => by
        have hg : c + 1 + v.val ≤ (h ⟨c + 1 + v.val, by omega⟩).val := h.ge_self ⟨c + 1 + v.val, by omega⟩
        show v.val ≤ (h ⟨c + 1 + v.val, by omega⟩).val - (c + 1); omega }
  refine ⟨hL, hR, ?_⟩
  ext u
  by_cases hu : u.val < c + 1
  · rw [hsum_left (c + 1) (le_of_lt hc) hL hR u hu]
  · rw [hsum_right (c + 1) (le_of_lt hc) hL hR u hu]
    dsimp only [hR]
    have hfin : (⟨c + 1 + (u.val - (c + 1)), by omega⟩ : Fin n) = u := Fin.ext (by dsimp only; omega)
    rw [hfin]
    have hg : u.val ≤ (h u).val := h.ge_self u
    omega

/-! ## Preimage-Clearing Lemma for Indecomposable Hessenberg Functions -/

/-- Strong induction helper (`clear_preimage`): given a modular function `F` vanishing on all
decomposables, and an indecomposable `h` with a plateau starting at `p < n - 1` of value `< n - 1`,
if `F` vanishes on every indecomposable `g` agreeing with `h` on `≥ p` with strict step at `p`
and `p ∉ im(g)`, then `F h = 0`. -/
lemma clear_preimage {n : ℕ} (F : HessenbergFn n → Polynomial ℤ)
    (hT1 : ∀ h0 h1 h2 : HessenbergFn n, IsType1Triple h0 h1 h2 →
      (1 + Polynomial.X) * F h1 = Polynomial.X * F h0 + F h2)
    (hT2 : ∀ h0 h1 h2 : HessenbergFn n, IsType2Triple h0 h1 h2 →
      (1 + Polynomial.X) * F h1 = Polynomial.X * F h0 + F h2)
    (hdecomp : ∀ g : HessenbergFn n, ¬ IsIndecomposable g → F g = 0) :
    ∀ (p : ℕ) (hp : p + 1 < n) (h : HessenbergFn n),
      IsIndecomposable h →
      h ⟨p, by omega⟩ = h ⟨p + 1, hp⟩ →
      (h ⟨p, by omega⟩).val + 1 < n →
      (p = 0 ∨ h ⟨p - 1, by omega⟩ < h ⟨p, by omega⟩) →
      (∀ g : HessenbergFn n, IsIndecomposable g →
        (∀ u : Fin n, p ≤ u.val → g u = h u) →
        (p = 0 ∨ g ⟨p - 1, by omega⟩ < g ⟨p, by omega⟩) →
        (∀ u : Fin n, (g u).val ≠ p) → F g = 0) →
      F h = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ihp =>
    intro hp h
    induction hcnt : (Finset.univ.filter (fun u : Fin n => (h u).val = p)).card
        using Nat.strong_induction_on generalizing h with
    | ind c ihc =>
      intro hind hplat hlt_n hstart hbase
      set Sp := Finset.univ.filter (fun u : Fin n => (h u).val = p)
      have hSp_lt : ∀ u ∈ Sp, u.val < p := by
        intro u hu
        have hup : (h u).val = p := (Finset.mem_filter.mp hu).2
        by_contra hge
        have hpu : (⟨p, by omega⟩ : Fin n) ≤ u := by show p ≤ u.val; omega
        have hle := h.monotone hpu
        have hgt := hind ⟨p, by omega⟩ hp
        have : p < (h ⟨p, by omega⟩).val := hgt
        have : (h ⟨p, by omega⟩).val ≤ (h u).val := hle
        omega
      by_cases hc0 : c = 0
      · apply hbase h hind (fun _ _ => rfl) hstart
        intro u hu
        have hmem : u ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        have hpos : 0 < Sp.card := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      · by_cases hc1 : c = 1
        · -- Unique preimage `u < p` of `p`: use Type 1 chain at `u` from `p - 1` to `b`.
          have hSp_card : Sp.card = 1 := hcnt.trans hc1
          obtain ⟨u, hSp_eq⟩ := Finset.card_eq_one.mp hSp_card
          have hu_mem : u ∈ Sp := by rw [hSp_eq]; exact Finset.mem_singleton_self u
          have hu_val : (h u).val = p := (Finset.mem_filter.mp hu_mem).2
          have hu_lt_p : u.val < p := hSp_lt u hu_mem
          have hu_uniq : ∀ w : Fin n, (h w).val = p → w = u := fun w hw => by
            have hmem : w ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
            rw [hSp_eq, Finset.mem_singleton] at hmem
            exact hmem
          have hleft_u : ∀ w : Fin n, w.val < u.val → (h w).val < p := by
            intro w hw
            have hle : (h w).val ≤ (h u).val := h.monotone (le_of_lt hw)
            have hne : (h w).val ≠ p := fun heq => absurd (hu_uniq w heq) (ne_of_lt hw)
            omega
          have hu1_lt : u.val + 1 < n := by omega
          have hright_u : p < (h ⟨u.val + 1, hu1_lt⟩).val := by
            have hle : (h u).val ≤ (h ⟨u.val + 1, hu1_lt⟩).val :=
              h.monotone (by simp [Fin.le_def])
            have hne : (h ⟨u.val + 1, hu1_lt⟩).val ≠ p := fun heq => by
              have := congrArg Fin.val (hu_uniq _ heq); dsimp only at this; omega
            omega
          -- Right endpoint `r_end` of plateau of value `h p`.
          let platSet := Finset.univ.filter (fun w : Fin n => h w = h ⟨p, by omega⟩)
          have hplat_ne : platSet.Nonempty := ⟨⟨p, by omega⟩, by simp [platSet]⟩
          let r_end : ℕ := (platSet.max' hplat_ne).val
          have hr_mem : platSet.max' hplat_ne ∈ platSet := Finset.max'_mem platSet hplat_ne
          have hr_eq : h (platSet.max' hplat_ne) = h ⟨p, by omega⟩ := (Finset.mem_filter.mp hr_mem).2
          have hr_ge_p1 : p + 1 ≤ r_end := by
            have hmem : (⟨p + 1, hp⟩ : Fin n) ∈ platSet := by simp [platSet, hplat]
            exact Finset.le_max' platSet ⟨p + 1, hp⟩ hmem
          have hr_lt_hp : r_end < (h ⟨p, by omega⟩).val := by
            by_contra hge
            have hle : h (h ⟨p, by omega⟩) ≤ h (platSet.max' hplat_ne) :=
              h.monotone (by show (h ⟨p, by omega⟩).val ≤ r_end; omega)
            rw [hr_eq] at hle
            have hgt := hind (h ⟨p, by omega⟩) hlt_n
            exact not_lt_of_ge hle hgt
          let b : ℕ := min r_end (h ⟨u.val + 1, hu1_lt⟩).val
          have hp_lt_b : p < b := lt_min (by omega) hright_u
          have hb_lt_hp : b < (h ⟨p, by omega⟩).val := lt_of_le_of_lt (min_le_left _ _) hr_lt_hp
          have hb_le_u1 : b ≤ (h ⟨u.val + 1, hu1_lt⟩).val := min_le_right _ _
          let L : ℕ := b - (p - 1)
          have hL_pos : 0 < L := by omega
          have hseq_valid : ∀ t : ℕ, (ht : t ≤ L) →
              ∃ g : HessenbergFn n,
                (g u).val = (p - 1) + t ∧ (∀ w : Fin n, w ≠ u → g w = h w) := by
            intro t ht
            let v : Fin n := ⟨(p - 1) + t, by have := (h ⟨p, by omega⟩).isLt; omega⟩
            refine ⟨setEntry h u.val u.isLt v (by dsimp [v]; omega)
              (fun w hw => by
                have := hleft_u w hw; show (h w).val ≤ v.val; dsimp [v]; omega)
              (fun w hw => by
                have hle : (h ⟨u.val + 1, hu1_lt⟩).val ≤ (h w).val :=
                  h.monotone (by show u.val + 1 ≤ w.val; omega)
                show v.val ≤ (h w).val; dsimp [v]; omega), ?_, ?_⟩
            · simp [setEntry, v]
            · intro w hne
              exact setEntry_ne _ _ _ _ _ _ _ w (fun h => hne (Fin.ext h))
          let seq : ∀ t : ℕ, t ≤ L → HessenbergFn n := fun t ht => Classical.choose (hseq_valid t ht)
          have hseq_spec : ∀ t (ht : t ≤ L),
              (seq t ht u).val = (p - 1) + t ∧ (∀ w : Fin n, w ≠ u → seq t ht w = h w) :=
            fun t ht => Classical.choose_spec (hseq_valid t ht)
          have hseq_mod : ∀ t : ℕ, 0 < t → (ht : t < L) →
              (1 + Polynomial.X) * F (seq t (le_of_lt ht)) =
                Polynomial.X * F (seq (t - 1) (by omega)) + F (seq (t + 1) (Nat.succ_le_of_lt ht)) := by
            intro t ht0 htL
            apply hT1
            have htu := (hseq_spec t (le_of_lt htL)).1
            have htrest := (hseq_spec t (le_of_lt htL)).2
            have h0u := (hseq_spec (t - 1) (by omega)).1
            have h0rest := (hseq_spec (t - 1) (by omega)).2
            have h2u := (hseq_spec (t + 1) (Nat.succ_le_of_lt htL)).1
            have h2rest := (hseq_spec (t + 1) (Nat.succ_le_of_lt htL)).2
            have hufin : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
            have hj_lt : (seq t (le_of_lt htL) ⟨u.val, by omega⟩).val + 1 < n := by
              rw [hufin, htu]; have := (h ⟨p, by omega⟩).isLt; omega
            refine ⟨u.val, by omega, ?_, ?_, ⟨hj_lt, ?_, ?_, ?_, ?_⟩⟩
            · by_cases hu0 : u.val = 0
              · exact Or.inl hu0
              · right
                have hne : (⟨u.val - 1, by omega⟩ : Fin n) ≠ u := fun h => by
                  have := congrArg Fin.val h; dsimp only at this; omega
                rw [Fin.lt_def, htrest _ hne, hufin, htu]
                have := hleft_u ⟨u.val - 1, by omega⟩ (by dsimp only; omega); omega
            · have hne : (⟨u.val + 1, by omega⟩ : Fin n) ≠ u := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              rw [Fin.lt_def, htrest _ hne, hufin, htu]; omega
            · have hval_v : (seq t (le_of_lt htL) ⟨u.val, by omega⟩).val = p - 1 + t := by
                rw [hufin, htu]
              have hne1 : seq t (le_of_lt htL) ⟨u.val, by omega⟩ ≠ u := fun heq => by
                have := congrArg Fin.val heq; omega
              have hne2 : (⟨(seq t (le_of_lt htL) ⟨u.val, by omega⟩).val + 1, hj_lt⟩ : Fin n) ≠ u := fun heq => by
                have := congrArg Fin.val heq; dsimp only at this; omega
              rw [htrest _ hne1, htrest _ hne2]
              have hplat_at : ∀ x : Fin n, p ≤ x.val → x.val ≤ r_end → h x = h ⟨p, by omega⟩ := by
                intro x hx1 hx2
                have h1 : h x ≤ h (platSet.max' hplat_ne) := h.monotone hx2
                rw [hr_eq] at h1
                exact le_antisymm h1 (h.monotone hx1)
              exact (hplat_at _ (by omega) (by have := min_le_left r_end (h ⟨u.val + 1, hu1_lt⟩).val; omega)).trans
                  (hplat_at _ (by dsimp only; omega) (by dsimp only; have := min_le_left r_end (h ⟨u.val + 1, hu1_lt⟩).val; omega)).symm
            · rw [hufin, h0u, htu]; omega
            · rw [hufin, h2u, htu]; omega
            · intro w hne
              have hne' : w ≠ u := fun h => hne (congrArg Fin.val h)
              exact ⟨(h0rest w hne').trans (htrest w hne').symm,
                (h2rest w hne').trans (htrest w hne').symm⟩
          have hseq_0 : F (seq 0 (Nat.zero_le L)) = 0 := by
            by_cases hind0 : IsIndecomposable (seq 0 (Nat.zero_le L))
            · apply hbase _ hind0
              · intro w hw
                exact (hseq_spec 0 (Nat.zero_le L)).2 w (fun heq => by subst heq; omega)
              · rcases hstart with rfl | hlt
                · exact Or.inl rfl
                · right
                  rw [(hseq_spec 0 (Nat.zero_le L)).2 ⟨p, by omega⟩ (fun heq => by
                    have := congrArg Fin.val heq; dsimp only at this; omega)]
                  by_cases hpu : u.val = p - 1
                  · have hfin : (⟨p - 1, by omega⟩ : Fin n) = u := Fin.ext hpu.symm
                    rw [hfin, Fin.lt_def, (hseq_spec 0 (Nat.zero_le L)).1]
                    have : p < (h ⟨p, by omega⟩).val := hind ⟨p, by omega⟩ hp; omega
                  · rw [(hseq_spec 0 (Nat.zero_le L)).2 ⟨p - 1, by omega⟩ (fun heq => by
                      have := congrArg Fin.val heq; dsimp only at this; omega)]
                    exact hlt
              · intro w hw
                by_cases hwu : w = u
                · subst hwu; have := (hseq_spec 0 (Nat.zero_le L)).1; omega
                · rw [(hseq_spec 0 (Nat.zero_le L)).2 w hwu] at hw
                  exact hwu (hu_uniq w hw)
            · exact hdecomp _ hind0
          have hseq_end : F (seq L le_rfl) = 0 := by
            have hindL : IsIndecomposable (seq L le_rfl) := by
              intro w hw
              by_cases hwu : w = u
              · subst hwu; rw [Fin.lt_def, (hseq_spec L le_rfl).1]; omega
              · rw [(hseq_spec L le_rfl).2 w hwu]; exact hind w hw
            apply hbase _ hindL
            · intro w hw
              exact (hseq_spec L le_rfl).2 w (fun heq => by subst heq; omega)
            · rcases hstart with rfl | hlt
              · exact Or.inl rfl
              · right
                rw [(hseq_spec L le_rfl).2 ⟨p, by omega⟩ (fun heq => by
                  have := congrArg Fin.val heq; dsimp only at this; omega)]
                by_cases hpu : u.val = p - 1
                · have hfin : (⟨p - 1, by omega⟩ : Fin n) = u := Fin.ext hpu.symm
                  rw [hfin, Fin.lt_def, (hseq_spec L le_rfl).1]; omega
                · rw [(hseq_spec L le_rfl).2 ⟨p - 1, by omega⟩ (fun heq => by
                    have := congrArg Fin.val heq; dsimp only at this; omega)]
                  exact hlt
            · intro w hw
              by_cases hwu : w = u
              · subst hwu; have := (hseq_spec L le_rfl).1; omega
              · rw [(hseq_spec L le_rfl).2 w hwu] at hw
                exact hwu (hu_uniq w hw)
          have hseq_1 : seq 1 hL_pos = h := by
            ext w
            by_cases hwu : w = u
            · subst hwu; rw [(hseq_spec 1 hL_pos).1, hu_val]; omega
            · rw [(hseq_spec 1 hL_pos).2 w hwu]
          rw [← hseq_1]
          exact chain_vanish F L hL_pos seq hseq_mod hseq_0 hseq_end 1 hL_pos
        · -- `c ≥ 2`: plateau `q1 .. q2 < p` of value `p`. Clear `q1` via outer IH, then apply Type 2!
          have hc_ge2 : 2 ≤ Sp.card := by omega
          have hSp_ne : Sp.Nonempty := Finset.card_pos.mp (by omega)
          let q1Fin : Fin n := Sp.min' hSp_ne
          let q1 : ℕ := q1Fin.val
          have hq1_mem : q1Fin ∈ Sp := Finset.min'_mem Sp hSp_ne
          have hq1_val : (h q1Fin).val = p := (Finset.mem_filter.mp hq1_mem).2
          have hq1_lt_p : q1 < p := hSp_lt q1Fin hq1_mem
          have hex_other : ∃ w ∈ Sp, w ≠ q1Fin := by
            by_contra hno
            push Not at hno
            have hsub : Sp ⊆ {q1Fin} := fun w hw => Finset.mem_singleton.mpr (hno w hw)
            have := Finset.card_le_card hsub
            simp at this; omega
          obtain ⟨w2, hw2_mem, hw2_ne⟩ := hex_other
          have hq1_lt_w2 : q1Fin < w2 := lt_of_le_of_ne (Finset.min'_le Sp w2 hw2_mem) hw2_ne.symm
          have hw2_lt_p : w2.val < p := hSp_lt w2 hw2_mem
          have hq1_1_lt_p : q1 + 1 < p := by
            have : q1 < w2.val := hq1_lt_w2; omega
          have hq1_plat : h ⟨q1, by omega⟩ = h ⟨q1 + 1, by omega⟩ := by
            have hfin0 : (⟨q1, by omega⟩ : Fin n) = q1Fin := Fin.ext rfl
            rw [hfin0]
            have hle1 : h q1Fin ≤ h ⟨q1 + 1, by omega⟩ := h.monotone (by simp [Fin.le_def, q1])
            have hle2 : h ⟨q1 + 1, by omega⟩ ≤ h w2 := h.monotone (by show q1 + 1 ≤ w2.val; have : q1 < w2.val := hq1_lt_w2; omega)
            have hw2_eq : h w2 = h q1Fin := Fin.ext ((Finset.mem_filter.mp hw2_mem).2.trans hq1_val.symm)
            rw [hw2_eq] at hle2
            exact le_antisymm hle1 hle2
          have hq1_start : q1 = 0 ∨ h ⟨q1 - 1, by omega⟩ < h ⟨q1, by omega⟩ := by
            by_cases h0 : q1 = 0
            · exact Or.inl h0
            · right
              have hfin0 : (⟨q1, by omega⟩ : Fin n) = q1Fin := Fin.ext rfl
              rw [hfin0]
              have hle : h ⟨q1 - 1, by omega⟩ ≤ h q1Fin := h.monotone (by show q1 - 1 ≤ q1; omega)
              have hne : h ⟨q1 - 1, by omega⟩ ≠ h q1Fin := fun heq => by
                have hmem : (⟨q1 - 1, by omega⟩ : Fin n) ∈ Sp :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Fin.val heq).trans hq1_val⟩
                have hmin := Finset.min'_le Sp ⟨q1 - 1, by omega⟩ hmem
                have : q1 ≤ q1 - 1 := hmin; omega
              exact lt_of_le_of_ne hle hne
          -- Apply outer IH `ihp` at `q1 < p`.
          apply ihp q1 hq1_lt_p (by omega) h hind hq1_plat
            (by have hfin0 : (⟨q1, by omega⟩ : Fin n) = q1Fin := Fin.ext rfl; rw [hfin0, hq1_val]; exact hp)
            hq1_start
          intro g hg_ind hg_agree hg_start hg_noim
          have hg_q1 : (g ⟨q1, by omega⟩).val = p := by
            rw [hg_agree ⟨q1, by omega⟩ le_rfl]
            exact hq1_val
          have hg_q1_1 : (g ⟨q1 + 1, by omega⟩).val = p := by
            rw [hg_agree ⟨q1 + 1, by omega⟩ (by dsimp only; omega), ← hq1_plat]
            exact hq1_val
          have hg_left : ∀ w : Fin n, w.val < q1 → (g w).val < p := by
            intro w hw
            rcases hg_start with h0 | hlt
            · omega
            · have hle : (g w).val ≤ (g ⟨q1 - 1, by omega⟩).val :=
                g.monotone (by show w.val ≤ q1 - 1; omega)
              have hltv : (g ⟨q1 - 1, by omega⟩).val < (g ⟨q1, by omega⟩).val := hlt
              omega
          let pm1 : Fin n := ⟨p - 1, by omega⟩
          let g1 : HessenbergFn n := setEntry g q1 (by omega) pm1 (by dsimp [pm1]; omega)
            (fun w hw => by have := hg_left w hw; show (g w).val ≤ p - 1; omega)
            (fun w hw => by
              have hle : (g ⟨q1 + 1, by omega⟩).val ≤ (g w).val := g.monotone (by show q1 + 1 ≤ w.val; omega)
              show p - 1 ≤ (g w).val; omega)
          let g0 : HessenbergFn n := setPair g q1 (by omega) pm1 (by dsimp [pm1]; omega)
            (fun w hw => by have := hg_left w hw; show (g w).val ≤ p - 1; omega)
            (fun w hw => by
              have hle : (g ⟨q1 + 1, by omega⟩).val ≤ (g w).val := g.monotone (by show q1 + 1 ≤ w.val; omega)
              show p - 1 ≤ (g w).val; omega)
          have hT2_g : IsType2Triple g0 g1 g := by
            refine ⟨q1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [setEntry_ne _ _ _ _ _ _ _ ⟨q1 + 1, by omega⟩ (by dsimp only; omega),
                setEntry_at, hg_q1_1]; dsimp [pm1]; omega
            · intro w
              by_cases hw : w.val = q1
              · have hfin : w = ⟨q1, by omega⟩ := Fin.ext hw
                rw [hfin, setEntry_at]; dsimp [pm1]; omega
              · rw [setEntry_ne _ _ _ _ _ _ _ w hw]; exact hg_noim w
            · rw [setPair_at0, setEntry_at]
            · rw [setPair_at1, setEntry_at]
            · rw [setEntry_ne _ _ _ _ _ _ _ ⟨q1 + 1, by omega⟩ (by dsimp only; omega)]
              exact Fin.ext (hg_q1.trans hg_q1_1.symm)
            · rw [setEntry_ne _ _ _ _ _ _ _ ⟨q1 + 1, by omega⟩ (by dsimp only; omega)]
            · intro w h1 h2
              rw [setPair_ne _ _ _ _ _ _ _ w h1 h2, setEntry_ne _ _ _ _ _ _ _ w h1]
              exact ⟨rfl, rfl⟩
          have hmod_g := hT2 g0 g1 g hT2_g
          have hSp_g : Finset.univ.filter (fun u : Fin n => (g u).val = p) = Sp := by
            ext u
            simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hu : q1 ≤ u.val
            · rw [hg_agree u hu]
            · have h1 := hg_left u (by omega)
              have h2 : (h u).val < p := by
                rcases hq1_start with h0 | hlt
                · omega
                · have hle : (h u).val ≤ (h ⟨q1 - 1, by omega⟩).val :=
                    h.monotone (by show u.val ≤ q1 - 1; omega)
                  have hltv : (h ⟨q1 - 1, by omega⟩).val < (h ⟨q1, by omega⟩).val := hlt
                  have hfin0 : (⟨q1, by omega⟩ : Fin n) = q1Fin := Fin.ext rfl
                  rw [hfin0, hq1_val] at hltv; omega
              omega
          have hcnt_g1 : (Finset.univ.filter (fun u : Fin n => (g1 u).val = p)).card < c := by
            rw [← hcnt, ← hSp_g]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨⟨q1, by omega⟩, by simp [hg_q1], ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, g1, setEntry_at]
              dsimp [pm1]; omega
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              by_cases huq : u.val = q1
              · have hfin : u = ⟨q1, by omega⟩ := Fin.ext huq
                rw [hfin, setEntry_at] at hu; dsimp [pm1] at hu; omega
              · rwa [setEntry_ne _ _ _ _ _ _ _ u huq] at hu
          have hcnt_g0 : (Finset.univ.filter (fun u : Fin n => (g0 u).val = p)).card < c := by
            rw [← hcnt, ← hSp_g]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨⟨q1, by omega⟩, by simp [hg_q1], ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, g0, setPair_at0]
              dsimp [pm1]; omega
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              by_cases huq : u.val = q1 ∨ u.val = q1 + 1
              · rcases huq with h1 | h2
                · have hfin : u = ⟨q1, by omega⟩ := Fin.ext h1
                  rw [hfin, setPair_at0] at hu; dsimp [pm1] at hu; omega
                · have hfin : u = ⟨q1 + 1, by omega⟩ := Fin.ext h2
                  rw [hfin, setPair_at1] at hu; dsimp [pm1] at hu; omega
              · push Not at huq
                rwa [setPair_ne _ _ _ _ _ _ _ u huq.1 huq.2] at hu
          have hFg1 : F g1 = 0 := by
            by_cases hind1 : IsIndecomposable g1
            · apply ihc _ hcnt_g1 g1 rfl hind1
              · rw [setEntry_ne _ _ _ _ _ _ _ ⟨p, by omega⟩ (by dsimp only; omega),
                  setEntry_ne _ _ _ _ _ _ _ ⟨p + 1, hp⟩ (by dsimp only; omega),
                  hg_agree _ (by dsimp only; omega), hg_agree _ (by dsimp only; omega), hplat]
              · rw [setEntry_ne _ _ _ _ _ _ _ ⟨p, by omega⟩ (by dsimp only; omega),
                  hg_agree _ (by dsimp only; omega)]; exact hlt_n
              · rcases hstart with rfl | hlt
                · exact Or.inl rfl
                · right
                  rw [setEntry_ne _ _ _ _ _ _ _ ⟨p - 1, by omega⟩ (by dsimp only; omega),
                    setEntry_ne _ _ _ _ _ _ _ ⟨p, by omega⟩ (by dsimp only; omega),
                    hg_agree _ (by dsimp only; omega), hg_agree _ (by dsimp only; omega)]
                  exact hlt
              · intro g' hg'1 hg'2 hg'3 hg'4
                exact hbase g' hg'1 (fun u hu => (hg'2 u hu).trans
                  ((setEntry_ne _ _ _ _ _ _ _ u (by omega)).trans (hg_agree u (by omega)))) hg'3 hg'4
            · exact hdecomp g1 hind1
          have hFg0 : F g0 = 0 := by
            by_cases hind0 : IsIndecomposable g0
            · apply ihc _ hcnt_g0 g0 rfl hind0
              · rw [setPair_ne _ _ _ _ _ _ _ ⟨p, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
                  setPair_ne _ _ _ _ _ _ _ ⟨p + 1, hp⟩ (by dsimp only; omega) (by dsimp only; omega),
                  hg_agree _ (by dsimp only; omega), hg_agree _ (by dsimp only; omega), hplat]
              · rw [setPair_ne _ _ _ _ _ _ _ ⟨p, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
                  hg_agree _ (by dsimp only; omega)]; exact hlt_n
              · rcases hstart with rfl | hlt
                · exact Or.inl rfl
                · right
                  by_cases hq1p : q1 + 1 = p - 1
                  · rw [setPair_ne _ _ _ _ _ _ _ ⟨p, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
                      hg_agree _ (by dsimp only; omega)]
                    have hfin : (⟨p - 1, by omega⟩ : Fin n) = ⟨q1 + 1, by omega⟩ := Fin.ext hq1p.symm
                    rw [hfin, setPair_at1, Fin.lt_def]; dsimp [pm1]
                    have : p < (h ⟨p, by omega⟩).val := hind ⟨p, by omega⟩ hp; omega
                  · rw [setPair_ne _ _ _ _ _ _ _ ⟨p - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
                      setPair_ne _ _ _ _ _ _ _ ⟨p, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
                      hg_agree _ (by dsimp only; omega), hg_agree _ (by dsimp only; omega)]
                    exact hlt
              · intro g' hg'1 hg'2 hg'3 hg'4
                exact hbase g' hg'1 (fun u hu => (hg'2 u hu).trans
                  ((setPair_ne _ _ _ _ _ _ _ u (by omega) (by omega)).trans (hg_agree u (by omega)))) hg'3 hg'4
            · exact hdecomp g0 hind0
          rw [hFg1, hFg0, mul_zero, mul_zero, zero_add] at hmod_g
          exact hmod_g.symm

/-! ## Abreu-Nigro Modular-Law Uniqueness Theorem -/

/-- Lexicographic induction measure for an indecomposable Hessenberg function on `Fin n`:
encodes `(r, j, cnt)` as a single natural number, where `r = #{u | h u < n - 1}`,
`j = h (r - 1)` (if `r > 0`), and `cnt = #{u | h u = j}`. -/
def hessMeasure {n : ℕ} (h : HessenbergFn n) : ℕ :=
  let r := (Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n)).card
  if hr : 0 < r then
    let j := (h ⟨r - 1, by
      have hle : r ≤ n := by simpa using Finset.card_le_univ (Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n))
      omega⟩).val
    let cnt := (Finset.univ.filter (fun u : Fin n => (h u).val = j)).card
    r * (n + 1) * (n + 1) + j * (n + 1) + cnt
  else 0

lemma hessMeasure_eq {n : ℕ} (h : HessenbergFn n) {r : ℕ}
    (hr_eq : (Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n)).card = r)
    (hr_pos : 0 < r) (hr_le : r ≤ n) :
    hessMeasure h =
      r * (n + 1) * (n + 1) +
        (h ⟨r - 1, by omega⟩).val * (n + 1) +
        (Finset.univ.filter (fun u : Fin n => (h u).val = (h ⟨r - 1, by omega⟩).val)).card := by
  unfold hessMeasure
  dsimp only
  have hr_pos' : 0 < (Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n)).card := hr_eq ▸ hr_pos
  rw [dite_eq_left hr_pos']
  have hfin : (⟨(Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n)).card - 1, by
      have hle : (Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n)).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n))
      omega⟩ : Fin n) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  simp only [hfin]
  rw [hr_eq]

lemma hessMeasure_eq_zero {n : ℕ} (h : HessenbergFn n)
    (hr_eq : (Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n)).card = 0) :
    hessMeasure h = 0 := by
  unfold hessMeasure
  dsimp only
  rw [dite_eq_right (by omega)]

/-- **Abreu-Nigro Modular-Law Uniqueness Theorem (2021, Theorem 1.1)**, proved completely from
first principles:
any function `F : HessenbergFn n → Polynomial ℤ` satisfying the Type 1 and Type 2 modular laws
and vanishing on all disjoint unions of contiguous cliques vanishes identically! -/
theorem abreu_nigro_uniqueness :
    ∀ (n : ℕ) (F : HessenbergFn n → Polynomial ℤ),
      (∀ h0 h1 h2 : HessenbergFn n, IsType1Triple h0 h1 h2 →
        (1 + Polynomial.X) * F h1 = Polynomial.X * F h0 + F h2) →
      (∀ h0 h1 h2 : HessenbergFn n, IsType2Triple h0 h1 h2 →
        (1 + Polynomial.X) * F h1 = Polynomial.X * F h0 + F h2) →
      (∀ h : HessenbergFn n, IsCliqueUnion h → F h = 0) →
      ∀ h : HessenbergFn n, F h = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro F hT1 hT2 hClique
    -- Step 1: Vanishing on all decomposable Hessenberg functions via `ihn`.
    have hdecomp : ∀ g : HessenbergFn n, ¬ IsIndecomposable g → F g = 0 := by
      intro g hnot
      unfold IsIndecomposable at hnot
      push Not at hnot
      obtain ⟨cFin, hc, hle⟩ := hnot
      have hfix : (g cFin).val = cFin.val := le_antisymm hle (g.ge_self cFin)
      obtain ⟨gL, gR, rfl⟩ := split_decomposable g cFin.val hc hfix
      -- First clear `hsum _ gL' gR'` whenever `gR'` is a clique union (induction at `c + 1 < n`).
      have hleft_cl : ∀ (hR' : HessenbergFn (n - (cFin.val + 1))), IsCliqueUnion hR' →
          ∀ hL' : HessenbergFn (cFin.val + 1), F (hsum (cFin.val + 1) (le_of_lt hc) hL' hR') = 0 := by
        intro hR' hR'c
        exact ihn (cFin.val + 1) hc
          (fun hL' => F (hsum (cFin.val + 1) (le_of_lt hc) hL' hR'))
          (fun _ _ _ ht => hT1 _ _ _ (hsum_type1_left _ _ hR' ht))
          (fun _ _ _ ht => hT2 _ _ _ (hsum_type2_left _ _ hR' ht))
          (fun hL' hL'c => hClique _ (hsum_isCliqueUnion _ _ hL'c hR'c))
      -- Next clear `hsum _ gL hR'` for arbitrary `hR'` (induction at `n - (c + 1) < n`).
      exact ihn (n - (cFin.val + 1)) (by omega)
        (fun hR' => F (hsum (cFin.val + 1) (le_of_lt hc) gL hR'))
        (fun _ _ _ ht => hT1 _ _ _ (hsum_type1_right _ _ gL ht))
        (fun _ _ _ ht => hT2 _ _ _ (hsum_type2_right _ _ gL ht))
        (fun hR' hR'c => hleft_cl hR' hR'c gL)
        gR
    -- Step 2: Vanishing on all indecomposable Hessenberg functions by strong induction on `hessMeasure h`.
    have hind_all : ∀ h : HessenbergFn n, IsIndecomposable h → F h = 0 := by
      intro h
      induction hm : hessMeasure h using Nat.strong_induction_on generalizing h with
      | ind M ihM =>
        intro hind
        set Slt := Finset.univ.filter (fun u : Fin n => (h u).val + 1 < n)
        set r := Slt.card
        have hr_le_n : r ≤ n := by simpa using Finset.card_le_univ Slt
        by_cases hr0 : r = 0
        · -- `h` is the complete graph `K_n` (a single clique union!).
          apply hClique h
          intro u
          have hu_last : (h u).val + 1 = n := by
            have hnot : u ∉ Slt := by
              have hemp : Slt = ∅ := Finset.card_eq_zero.mp hr0
              rw [hemp]; exact Finset.notMem_empty u
            simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have := (h u).isLt; omega
          have hhu_last : (h (h u)).val + 1 = n := by
            have hnot : h u ∉ Slt := by
              have hemp : Slt = ∅ := Finset.card_eq_zero.mp hr0
              rw [hemp]; exact Finset.notMem_empty _
            simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have := (h (h u)).isLt; omega
          exact Fin.ext (by omega)
        · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          -- Since `h` is monotone and `h (n - 1) = n - 1`, `Slt = {u | u.val < r}` and `r < n`!
          have hn_pos : 0 < n := by omega
          have hlast_not : (⟨n - 1, by omega⟩ : Fin n) ∉ Slt := by
            simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
            have hg := h.ge_self ⟨n - 1, by omega⟩
            have hlt := (h ⟨n - 1, by omega⟩).isLt
            show ¬ ((h ⟨n - 1, by omega⟩).val + 1 < n)
            have : n - 1 ≤ (h ⟨n - 1, by omega⟩).val := hg
            omega
          have hr_lt_n : r < n := by
            have hss : Slt ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq => hlast_not (heq.symm ▸ Finset.mem_univ _)⟩
            simpa using Finset.card_lt_card hss
          have hSlt_eq : Slt = Finset.univ.filter (fun u : Fin n => u.val < r) := by
            have hcard_I : (Finset.univ.filter (fun u : Fin n => u.val < r)).card = r := by
              trans (Finset.range r).card
              · refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
                · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
                · intro a _ b _ heq; exact Fin.ext heq
                · intro x hx
                  have hx' := Finset.mem_range.mp hx
                  exact ⟨⟨x, by omega⟩, by simp [hx'], rfl⟩
              · exact Finset.card_range r
            apply Finset.eq_of_subset_of_card_le _ (by rw [hcard_I])
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            have hsub : Finset.univ.filter (fun a : Fin n => a.val ≤ u.val) ⊆ Slt := by
              intro a ha
              simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              have hle : (h a).val ≤ (h u).val := h.monotone (Finset.mem_filter.mp ha).2
              omega
            have hcard_le : (Finset.univ.filter (fun a : Fin n => a.val ≤ u.val)).card = u.val + 1 := by
              trans (Finset.range (u.val + 1)).card
              · refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
                · intro a ha; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)
                · intro a _ b _ heq; exact Fin.ext heq
                · intro x hx
                  have hx' := Finset.mem_range.mp hx
                  exact ⟨⟨x, by have := u.isLt; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
              · exact Finset.card_range _
            have := Finset.card_le_card hsub
            omega
          have hlt_iff : ∀ u : Fin n, (h u).val + 1 < n ↔ u.val < r := by
            intro u
            have := Finset.ext_iff.mp hSlt_eq u
            simpa [Slt] using this
          have hge_r : ∀ u : Fin n, r ≤ u.val → (h u).val = n - 1 := by
            intro u hu
            have hnot : ¬ (h u).val + 1 < n := mt (hlt_iff u).mp (by omega)
            have hlt := (h u).isLt; omega
          set j := (h ⟨r - 1, by omega⟩).val
          have hj_lt : j + 1 < n := (hlt_iff ⟨r - 1, by omega⟩).mpr (by dsimp only; omega)
          have hr1_lt_j : r - 1 < j := hind ⟨r - 1, by omega⟩ (by dsimp only; omega)
          set Sj := Finset.univ.filter (fun u : Fin n => (h u).val = j)
          set cnt := Sj.card
          have hM_eq : M = r * (n + 1) * (n + 1) + j * (n + 1) + cnt := by
            rw [← hm, hessMeasure_eq h rfl hr_pos hr_le_n]
          have hSj_sub : Sj ⊆ Slt := fun u hu => by
            simp only [Sj, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            omega
          have hcnt_le_r : cnt ≤ r := Finset.card_le_card hSj_sub
          have hcnt_pos : 0 < cnt :=
            Finset.card_pos.mpr ⟨⟨r - 1, by omega⟩, by simp [Sj, j]⟩
          have hSj_eq : Sj = Finset.univ.filter (fun u : Fin n => r - cnt ≤ u.val ∧ u.val < r) := by
            have hcard_I : (Finset.univ.filter (fun u : Fin n => r - cnt ≤ u.val ∧ u.val < r)).card = cnt := by
              trans (Finset.range cnt).card
              · refine Finset.card_bij (fun u _ => u.val - (r - cnt)) ?_ ?_ ?_
                · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  exact Finset.mem_range.mpr (by omega)
                · intro a ha b hb heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  exact Fin.ext (by omega)
                · intro x hx; have hx' := Finset.mem_range.mp hx
                  exact ⟨⟨r - cnt + x, by omega⟩,
                    by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
                    by dsimp only; omega⟩
              · exact Finset.card_range cnt
            apply Finset.eq_of_subset_of_card_le _ (by rw [hcard_I])
            intro u hu
            have hu_lt_r : u.val < r := (hlt_iff u).mp (by
              have := (Finset.mem_filter.mp hu).2; omega)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, hu_lt_r⟩
            by_contra hlt
            have hsub : Finset.univ.filter (fun a : Fin n => u.val ≤ a.val ∧ a.val < r) ⊆ Sj := by
              intro a ha
              simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hu ha ⊢
              have hle1 : (h u).val ≤ (h a).val := h.monotone ha.1
              have hle2 : (h a).val ≤ (h ⟨r - 1, by omega⟩).val :=
                h.monotone (by show a.val ≤ r - 1; omega)
              omega
            have hcard_int : (Finset.univ.filter (fun a : Fin n => u.val ≤ a.val ∧ a.val < r)).card = r - u.val := by
              trans (Finset.range (r - u.val)).card
              · refine Finset.card_bij (fun a _ => a.val - u.val) ?_ ?_ ?_
                · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                  exact Finset.mem_range.mpr (by omega)
                · intro a ha b hb heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  exact Fin.ext (by omega)
                · intro x hx; have hx' := Finset.mem_range.mp hx
                  exact ⟨⟨u.val + x, by omega⟩,
                    by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
                    by dsimp only; omega⟩
              · exact Finset.card_range _
            have := Finset.card_le_card hsub
            omega
          have hj_iff : ∀ u : Fin n, (h u).val = j ↔ r - cnt ≤ u.val ∧ u.val < r := by
            intro u
            have := Finset.ext_iff.mp hSj_eq u
            simpa [Sj] using this
          by_cases hcnt1 : cnt = 1
          · -- `cnt = 1`: Type 1 chain at `i = r - 1` from `a = max (r - 1) (h (r - 2))` to `n - 1`.
            let a : ℕ := if h2 : 2 ≤ r then max (r - 1) (h ⟨r - 2, by omega⟩).val else r - 1
            have ha_ge : r - 1 ≤ a := by dsimp only [a]; split_ifs <;> omega
            have ha_lt_j : a < j := by
              dsimp only [a]
              split_ifs with h2
              · have hle : (h ⟨r - 2, by omega⟩).val ≤ j :=
                  h.monotone (by show r - 2 ≤ r - 1; omega)
                have hne : (h ⟨r - 2, by omega⟩).val ≠ j := by
                  intro heq; have := (hj_iff ⟨r - 2, by omega⟩).mp heq; dsimp only at this; omega
                omega
              · exact hr1_lt_j
            have hleft_r1 : ∀ w : Fin n, w.val < r - 1 → (h w).val ≤ a := by
              intro w hw
              have h2 : 2 ≤ r := by omega
              have hle : (h w).val ≤ (h ⟨r - 2, by omega⟩).val :=
                h.monotone (by show w.val ≤ r - 2; omega)
              dsimp only [a]; rw [dite_eq_left h2]; omega
            let L : ℕ := (n - 1) - a
            have hL_pos : 0 < L := by omega
            have hseq_valid : ∀ t : ℕ, (ht : t ≤ L) →
                ∃ g : HessenbergFn n,
                  (g ⟨r - 1, by omega⟩).val = a + t ∧ (∀ w : Fin n, w.val ≠ r - 1 → g w = h w) := by
              intro t ht
              let v : Fin n := ⟨a + t, by omega⟩
              refine ⟨setEntry h (r - 1) (by omega) v (by dsimp [v]; omega)
                (fun w hw => by have := hleft_r1 w hw; show (h w).val ≤ v.val; dsimp [v]; omega)
                (fun w hw => by
                  have := hge_r w (by omega); show v.val ≤ (h w).val; dsimp [v]; omega), ?_, ?_⟩
              · rw [setEntry_at]
              · intro w hne; exact setEntry_ne _ _ _ _ _ _ _ w hne
            let seq : ∀ t : ℕ, t ≤ L → HessenbergFn n := fun t ht => Classical.choose (hseq_valid t ht)
            have hseq_spec : ∀ t (ht : t ≤ L),
                (seq t ht ⟨r - 1, by omega⟩).val = a + t ∧
                  (∀ w : Fin n, w.val ≠ r - 1 → seq t ht w = h w) :=
              fun t ht => Classical.choose_spec (hseq_valid t ht)
            have hseq_mod : ∀ t : ℕ, 0 < t → (ht : t < L) →
                (1 + Polynomial.X) * F (seq t (le_of_lt ht)) =
                  Polynomial.X * F (seq (t - 1) (by omega)) + F (seq (t + 1) (Nat.succ_le_of_lt ht)) := by
              intro t ht0 htL
              apply hT1
              have htu := (hseq_spec t (le_of_lt htL)).1
              have htrest := (hseq_spec t (le_of_lt htL)).2
              have h0u := (hseq_spec (t - 1) (by omega)).1
              have h0rest := (hseq_spec (t - 1) (by omega)).2
              have h2u := (hseq_spec (t + 1) (Nat.succ_le_of_lt htL)).1
              have h2rest := (hseq_spec (t + 1) (Nat.succ_le_of_lt htL)).2
              have hj_lt' : (seq t (le_of_lt htL) ⟨r - 1, by omega⟩).val + 1 < n := by omega
              refine ⟨r - 1, by omega, ?_, ?_, ⟨hj_lt', ?_, ?_, ?_, ?_⟩⟩
              · by_cases hr1 : r - 1 = 0
                · exact Or.inl hr1
                · right
                  rw [Fin.lt_def, htrest ⟨r - 1 - 1, by omega⟩ (by dsimp only; omega), htu]
                  have := hleft_r1 ⟨r - 1 - 1, by omega⟩ (by dsimp only; omega); omega
              · rw [Fin.lt_def, htu, htrest ⟨r - 1 + 1, by omega⟩ (by dsimp only; omega),
                  hge_r ⟨r - 1 + 1, by omega⟩ (by dsimp only; omega)]; omega
              · ext
                rw [htrest _ (by omega), htrest ⟨_, hj_lt'⟩ (by dsimp only; omega),
                  hge_r _ (by omega), hge_r ⟨_, hj_lt'⟩ (by dsimp only; omega)]
              · omega
              · omega
              · intro w hne
                exact ⟨(h0rest w hne).trans (htrest w hne).symm,
                  (h2rest w hne).trans (htrest w hne).symm⟩
            have hseq_0 : F (seq 0 (Nat.zero_le L)) = 0 := by
              by_cases hind0 : IsIndecomposable (seq 0 (Nat.zero_le L))
              · apply ihM (hessMeasure (seq 0 (Nat.zero_le L))) ?_ _ rfl hind0
                have hS0 : Finset.univ.filter (fun u : Fin n => (seq 0 (Nat.zero_le L) u).val + 1 < n) = Slt := by
                  ext u
                  simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hu : u.val = r - 1
                  · have hfin : u = ⟨r - 1, by omega⟩ := Fin.ext hu
                    rw [hfin, (hseq_spec 0 (Nat.zero_le L)).1]; omega
                  · rw [(hseq_spec 0 (Nat.zero_le L)).2 u hu]
                have hcard0 : (Finset.univ.filter (fun u : Fin n => (seq 0 (Nat.zero_le L) u).val + 1 < n)).card = r :=
                  congrArg Finset.card hS0
                rw [hessMeasure_eq (seq 0 (Nat.zero_le L)) hcard0 hr_pos hr_le_n]
                have hval0 : (seq 0 (Nat.zero_le L) ⟨r - 1, by omega⟩).val = a := by
                  rw [(hseq_spec 0 (Nat.zero_le L)).1]; omega
                rw [hM_eq, hval0]
                have hcnt0 : (Finset.univ.filter (fun u : Fin n =>
                    (seq 0 (Nat.zero_le L) u).val = a)).card ≤ n := by
                  simpa using Finset.card_le_univ (Finset.univ.filter (fun u : Fin n =>
                    (seq 0 (Nat.zero_le L) u).val = a))
                have : a + 1 ≤ j := ha_lt_j
                nlinarith
              · exact hdecomp _ hind0
            have hseq_end : F (seq L le_rfl) = 0 := by
              have hindL : IsIndecomposable (seq L le_rfl) := by
                intro w hw
                by_cases hwu : w.val = r - 1
                · have hfin : w = ⟨r - 1, by omega⟩ := Fin.ext hwu
                  rw [hfin, Fin.lt_def, (hseq_spec L le_rfl).1]; dsimp only; omega
                · rw [(hseq_spec L le_rfl).2 w hwu]; exact hind w hw
              apply ihM (hessMeasure (seq L le_rfl)) ?_ _ rfl hindL
              have hSL : Finset.univ.filter (fun u : Fin n => (seq L le_rfl u).val + 1 < n) =
                  Slt.erase ⟨r - 1, by omega⟩ := by
                ext u
                simp only [Slt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
                by_cases hu : u.val = r - 1
                · have hfin : u = ⟨r - 1, by omega⟩ := Fin.ext hu
                  rw [hfin, (hseq_spec L le_rfl).1]
                  simp [show ¬ (a + L + 1 < n) by omega]
                · rw [(hseq_spec L le_rfl).2 u hu]
                  have hne : u ≠ ⟨r - 1, by omega⟩ := fun h => hu (congrArg Fin.val h)
                  simp [hne]
              have hr_mem_Slt : (⟨r - 1, by omega⟩ : Fin n) ∈ Slt := by
                rw [hSlt_eq]; simp; omega
              have hcardL : (Finset.univ.filter (fun u : Fin n => (seq L le_rfl u).val + 1 < n)).card = r - 1 := by
                rw [hSL, Finset.card_erase_of_mem hr_mem_Slt]
              by_cases hr1 : 0 < r - 1
              · rw [hessMeasure_eq (seq L le_rfl) hcardL hr1 (by omega), hM_eq]
                have hjL : (seq L le_rfl ⟨r - 1 - 1, by omega⟩).val < n := (seq L le_rfl _).isLt
                have hcntL : (Finset.univ.filter (fun u : Fin n =>
                    (seq L le_rfl u).val = (seq L le_rfl ⟨r - 1 - 1, by omega⟩).val)).card ≤ n := by
                  simpa using Finset.card_le_univ (Finset.univ.filter (fun u : Fin n =>
                    (seq L le_rfl u).val = (seq L le_rfl ⟨r - 1 - 1, by omega⟩).val))
                have hrm1 : (r - 1) + 1 = r := by omega
                have hstep : (r - 1) * (n + 1) * (n + 1) + (n + 1) * (n + 1) = r * (n + 1) * (n + 1) := by
                  conv_rhs => rw [← hrm1]
                  ring
                nlinarith
              · rw [hessMeasure_eq_zero (seq L le_rfl) (by omega), hM_eq]
                have hpos_m : 0 < r * (n + 1) * (n + 1) :=
                  Nat.mul_pos (Nat.mul_pos hr_pos (Nat.succ_pos n)) (Nat.succ_pos n)
                omega
            have hseq_j : seq (j - a) (by omega) = h := by
              ext w
              by_cases hwu : w.val = r - 1
              · have hfin : w = ⟨r - 1, by omega⟩ := Fin.ext hwu
                rw [hfin, (hseq_spec (j - a) (by omega)).1]; omega
              · rw [(hseq_spec (j - a) (by omega)).2 w hwu]
            rw [← hseq_j]
            exact chain_vanish F L hL_pos seq hseq_mod hseq_0 hseq_end (j - a) (by omega)
          · -- `cnt ≥ 2`: plateau `p := r - cnt .. r - 1` of value `j < n - 1`.
            have hcnt_ge2 : 2 ≤ cnt := by omega
            set p := r - cnt
            have hp_lt : p + 1 < n := by omega
            have hp_eq : (h ⟨p, by omega⟩).val = j := (hj_iff ⟨p, by omega⟩).mpr (by dsimp only; omega)
            have hp1_eq : (h ⟨p + 1, hp_lt⟩).val = j := (hj_iff ⟨p + 1, hp_lt⟩).mpr (by dsimp only; omega)
            have hp_plat : h ⟨p, by omega⟩ = h ⟨p + 1, hp_lt⟩ := Fin.ext (hp_eq.trans hp1_eq.symm)
            have hp_start : p = 0 ∨ h ⟨p - 1, by omega⟩ < h ⟨p, by omega⟩ := by
              by_cases hp0 : p = 0
              · exact Or.inl hp0
              · right
                have hle : (h ⟨p - 1, by omega⟩).val ≤ j :=
                  hp_eq ▸ h.monotone (by show p - 1 ≤ p; omega)
                have hne : (h ⟨p - 1, by omega⟩).val ≠ j := by
                  intro heq; have := (hj_iff ⟨p - 1, by omega⟩).mp heq; dsimp only at this; omega
                rw [Fin.lt_def, hp_eq]; omega
            apply clear_preimage F hT1 hT2 hdecomp p hp_lt h hind hp_plat (by omega) hp_start
            intro g hg_ind hg_agree hg_start hg_noim
            have hg_p : (g ⟨p, by omega⟩).val = j := by rw [hg_agree _ le_rfl, hp_eq]
            have hg_p1 : (g ⟨p + 1, hp_lt⟩).val = j := by rw [hg_agree _ (by dsimp only; omega), hp1_eq]
            have hg_left : ∀ w : Fin n, w.val < p → (g w).val < j := by
              intro w hw
              rcases hg_start with h0 | hlt
              · omega
              · have hle : (g w).val ≤ (g ⟨p - 1, by omega⟩).val :=
                  g.monotone (by show w.val ≤ p - 1; omega)
                have hltv : (g ⟨p - 1, by omega⟩).val < (g ⟨p, by omega⟩).val := hlt
                omega
            let jm1 : Fin n := ⟨j - 1, by omega⟩
            let g1 : HessenbergFn n := setEntry g p (by omega) jm1 (by dsimp [jm1]; omega)
              (fun w hw => by have := hg_left w hw; show (g w).val ≤ j - 1; omega)
              (fun w hw => by
                have hle : (g ⟨p + 1, hp_lt⟩).val ≤ (g w).val := g.monotone (by show p + 1 ≤ w.val; omega)
                show j - 1 ≤ (g w).val; omega)
            let g0 : HessenbergFn n := setPair g p hp_lt jm1 (by dsimp [jm1]; omega)
              (fun w hw => by have := hg_left w hw; show (g w).val ≤ j - 1; omega)
              (fun w hw => by
                have hle : (g ⟨p + 1, hp_lt⟩).val ≤ (g w).val := g.monotone (by show p + 1 ≤ w.val; omega)
                show j - 1 ≤ (g w).val; omega)
            have hT2_g : IsType2Triple g0 g1 g := by
              refine ⟨p, hp_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [setEntry_ne _ _ _ _ _ _ _ ⟨p + 1, hp_lt⟩ (by dsimp only; omega),
                  setEntry_at, hg_p1]; dsimp [jm1]; omega
              · intro w
                by_cases hw : w.val = p
                · have hfin : w = ⟨p, by omega⟩ := Fin.ext hw
                  rw [hfin, setEntry_at]; dsimp [jm1]; omega
                · rw [setEntry_ne _ _ _ _ _ _ _ w hw]; exact hg_noim w
              · rw [setPair_at0, setEntry_at]
              · rw [setPair_at1, setEntry_at]
              · rw [setEntry_ne _ _ _ _ _ _ _ ⟨p + 1, hp_lt⟩ (by dsimp only; omega)]
                exact Fin.ext (hg_p.trans hg_p1.symm)
              · rw [setEntry_ne _ _ _ _ _ _ _ ⟨p + 1, hp_lt⟩ (by dsimp only; omega)]
              · intro w h1 h2
                rw [setPair_ne _ _ _ _ _ _ _ w h1 h2, setEntry_ne _ _ _ _ _ _ _ w h1]
                exact ⟨rfl, rfl⟩
            have hmod_g := hT2 g0 g1 g hT2_g
            have hS_g1 : Finset.univ.filter (fun u : Fin n => (g1 u).val + 1 < n) = Slt := by
              ext u; simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hu : u.val = p
              · have hfin : u = ⟨p, by omega⟩ := Fin.ext hu
                rw [hfin, setEntry_at]; dsimp [jm1]; omega
              · rw [setEntry_ne _ _ _ _ _ _ _ u hu]
                by_cases hup : p ≤ u.val
                · rw [hg_agree u hup]
                · have := hg_left u (by omega)
                  have := (hlt_iff u).mpr (by omega)
                  omega
            have hS_g0 : Finset.univ.filter (fun u : Fin n => (g0 u).val + 1 < n) = Slt := by
              ext u; simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hu : u.val = p ∨ u.val = p + 1
              · rcases hu with h1 | h2
                · have hfin : u = ⟨p, by omega⟩ := Fin.ext h1
                  rw [hfin, setPair_at0]; dsimp [jm1]; omega
                · have hfin : u = ⟨p + 1, hp_lt⟩ := Fin.ext h2
                  rw [hfin, setPair_at1]; dsimp [jm1]; omega
              · push Not at hu
                rw [setPair_ne _ _ _ _ _ _ _ u hu.1 hu.2]
                by_cases hup : p ≤ u.val
                · rw [hg_agree u hup]
                · have := hg_left u (by omega)
                  have := (hlt_iff u).mpr (by omega)
                  omega
            have hFg1 : F g1 = 0 := by
              by_cases hind1 : IsIndecomposable g1
              · apply ihM (hessMeasure g1) ?_ g1 rfl hind1
                have hcard1 : (Finset.univ.filter (fun u : Fin n => (g1 u).val + 1 < n)).card = r :=
                  congrArg Finset.card hS_g1
                rw [hessMeasure_eq g1 hcard1 hr_pos hr_le_n, hM_eq]
                have hval1 : (g1 ⟨r - 1, by omega⟩).val = j := by
                  rw [setEntry_ne _ _ _ _ _ _ _ ⟨r - 1, by omega⟩ (by dsimp only; omega),
                    hg_agree _ (by dsimp only; omega)]
                rw [hval1]
                have hcnt1_lt : (Finset.univ.filter (fun u : Fin n => (g1 u).val = j)).card < cnt := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_of_subset]
                  · refine ⟨⟨p, by omega⟩, by simp [Sj, hp_eq], ?_⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g1, setEntry_at]
                    dsimp [jm1]; omega
                  · intro u hu
                    simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                    by_cases hup : u.val = p
                    · have hfin : u = ⟨p, by omega⟩ := Fin.ext hup
                      rw [hfin, setEntry_at] at hu; dsimp [jm1] at hu; omega
                    · rw [setEntry_ne _ _ _ _ _ _ _ u hup] at hu
                      by_cases hge : p ≤ u.val
                      · rwa [hg_agree u hge] at hu
                      · have := hg_left u (by omega); omega
                omega
              · exact hdecomp g1 hind1
            have hFg0 : F g0 = 0 := by
              by_cases hind0 : IsIndecomposable g0
              · apply ihM (hessMeasure g0) ?_ g0 rfl hind0
                have hcard0 : (Finset.univ.filter (fun u : Fin n => (g0 u).val + 1 < n)).card = r :=
                  congrArg Finset.card hS_g0
                rw [hessMeasure_eq g0 hcard0 hr_pos hr_le_n, hM_eq]
                by_cases hcnt2 : cnt = 2
                · have hval0 : (g0 ⟨r - 1, by omega⟩).val = j - 1 := by
                    have hfin : (⟨r - 1, by omega⟩ : Fin n) = ⟨p + 1, hp_lt⟩ := Fin.ext (by dsimp only; omega)
                    rw [hfin, setPair_at1]
                  rw [hval0]
                  have hcnt0_le : (Finset.univ.filter (fun u : Fin n => (g0 u).val = j - 1)).card ≤ n := by
                    simpa using Finset.card_le_univ (Finset.univ.filter (fun u : Fin n => (g0 u).val = j - 1))
                  have hj_pos : 1 ≤ j := by omega
                  have : (j - 1) + 1 = j := by omega
                  nlinarith
                · have hval0 : (g0 ⟨r - 1, by omega⟩).val = j := by
                    rw [setPair_ne _ _ _ _ _ _ _ ⟨r - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
                      hg_agree _ (by dsimp only; omega)]
                  rw [hval0]
                  have hcnt0_lt : (Finset.univ.filter (fun u : Fin n => (g0 u).val = j)).card < cnt := by
                    apply Finset.card_lt_card
                    rw [Finset.ssubset_iff_of_subset]
                    · refine ⟨⟨p, by omega⟩, by simp [Sj, hp_eq], ?_⟩
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g0, setPair_at0]
                      dsimp [jm1]; omega
                    · intro u hu
                      simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                      by_cases hup : u.val = p ∨ u.val = p + 1
                      · rcases hup with h1 | h2
                        · have hfin : u = ⟨p, by omega⟩ := Fin.ext h1
                          rw [hfin, setPair_at0] at hu; dsimp [jm1] at hu; omega
                        · have hfin : u = ⟨p + 1, hp_lt⟩ := Fin.ext h2
                          rw [hfin, setPair_at1] at hu; dsimp [jm1] at hu; omega
                      · push Not at hup
                        rw [setPair_ne _ _ _ _ _ _ _ u hup.1 hup.2] at hu
                        by_cases hge : p ≤ u.val
                        · rwa [hg_agree u hge] at hu
                        · have := hg_left u (by omega); omega
                  omega
              · exact hdecomp g0 hind0
            rw [hFg1, hFg0, mul_zero, mul_zero, zero_add] at hmod_g
            exact hmod_g.symm
    intro h
    by_cases hind : IsIndecomposable h
    · exact hind_all h hind
    · exact hdecomp h hind

end

end DAdderioDyck
