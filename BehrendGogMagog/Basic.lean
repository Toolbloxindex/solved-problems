module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

namespace BehrendGogMagog

/-!
# Basic Combinatorial Definitions for Gog and Magog Pentagons

This module defines the parameter domain, cutoff vector, alternating sign matrices (ASMs),
Gog trapezoids and pentagons, Magog trapezoids and pentagons, and proves:
1. Equivalence of Gangl's original `(n, l, r)` domain and width `(n, k, l)` coordinates.
2. Bijection between order-`n` ASMs and full Gog triangles, restricting to `(n, k)`-Gog trapezoids,
   `(n, k, l+1)`-Gog pentagons, and reflected terminal-bounded Gog trapezoids via anti-diagonal
   reflection (`gogPentagonEquivReflected`).
3. Prefix-1 filling bijection between `(n, k, n+k-2-l)`-Magog pentagons and
   `FilledMagogTrapezoid n k l` (`magogPentagonEquivFilled`).
-/

/-! ## Parameter Domain and Cutoff Vector -/

/-- Gangl's original admissible domain for Conjecture 6.6 (eq. (1.1) of paper.tex). -/
def OrigDomain (n : ℕ) (l r : ℤ) : Prop :=
  1 ≤ l ∧ l ≤ (n : ℤ) - 2 ∧ (n : ℤ) - 2 < r ∧ r ≤ 2 * (n : ℤ) - 3 ∧
  l + r < 2 * (n : ℤ) - 2 ∧ r - l > (n : ℤ) - 3

/-- Width-coordinate admissible domain (eq. (1.2) of paper.tex). -/
def WidthDomain (n k l : ℕ) : Prop :=
  1 ≤ l ∧ l ≤ k ∧ k + l + 1 ≤ n

theorem origDomain_iff_widthDomain (n : ℕ) (l r : ℤ) :
    OrigDomain n l r ↔
      ∃ k l' : ℕ, (l' : ℤ) = l ∧ (n : ℤ) + (k : ℤ) - 2 = r ∧ WidthDomain n k l' := by
  constructor
  · rintro ⟨hl1, hln, hnr, hr2, hlr, hrl⟩
    refine ⟨(r + 2 - n).toNat, l.toNat, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨k, l', rfl, rfl, hl1, hlk, hn⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Cutoff vector `f = (f_1, ..., f_k)` in 0-based coordinates `i : Fin k` (eq. (2.1)). -/
def cutoffVec (k l : ℕ) (i : Fin k) : ℕ :=
  if i.val + 1 ≤ k - l then 0 else i.val + l + 2 - k

lemma cutoffVec_eq_zero {k l : ℕ} {i : Fin k} (h : i.val + 1 ≤ k - l) :
    cutoffVec k l i = 0 := by
  simp [cutoffVec, h]

lemma cutoffVec_eq_pos {k l : ℕ} {i : Fin k} (h : k - l < i.val + 1) :
    cutoffVec k l i = i.val + l + 2 - k := by
  simp [cutoffVec, Nat.not_le.mpr h]

lemma cutoffVec_le {k l : ℕ} (i : Fin k) :
    cutoffVec k l i ≤ l + 1 := by
  unfold cutoffVec
  split_ifs <;> omega

lemma cutoffVec_zero (k : ℕ) (i : Fin k) : cutoffVec k 0 i = 0 := by
  have hi : i.val + 1 ≤ k := i.isLt
  simp [cutoffVec, hi]

lemma cutoffVec_last {k l : ℕ} (hk : 1 ≤ k) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    cutoffVec k l ⟨k - 1, by omega⟩ = l + 1 := by
  unfold cutoffVec
  have hnot : ¬ (k - 1 + 1 ≤ k - l) := by omega
  simp [hnot]
  omega

lemma cutoffVec_prefix {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (i : Fin (k - 1)) :
    cutoffVec k l ⟨i.val, by omega⟩ = cutoffVec (k - 1) (l - 1) i := by
  unfold cutoffVec
  simp only
  have h1 : (i.val + 1 ≤ k - l) ↔ (i.val + 1 ≤ (k - 1) - (l - 1)) := by omega
  by_cases ha : i.val + 1 ≤ k - l
  · simp [ha, h1.mp ha]
  · have hb : ¬ (i.val + 1 ≤ (k - 1) - (l - 1)) := fun h => ha (h1.mpr h)
    simp [ha, hb]
    omega

/-! ## Alternating Sign Matrices (ASMs) -/

/-- An alternating sign matrix of order `n`, defined via entries in `{-1, 0, 1}` with all
row and column prefix sums in `{0, 1}` and total row and column sums equal to `1`. -/
@[ext]
structure ASM (n : ℕ) where
  entry : Fin n → Fin n → ℤ
  entry_mem : ∀ i j, entry i j = -1 ∨ entry i j = 0 ∨ entry i j = 1
  row_prefix : ∀ i k : Fin n,
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val), entry i j) = 0 ∨
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val), entry i j) = 1
  row_sum : ∀ i : Fin n, (∑ j : Fin n, entry i j) = 1
  col_prefix : ∀ j k : Fin n,
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k.val), entry i j) = 0 ∨
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k.val), entry i j) = 1
  col_sum : ∀ j : Fin n, (∑ i : Fin n, entry i j) = 1

instance (n : ℕ) : DecidableEq (ASM n) := fun A B =>
  decidable_of_iff (A.entry = B.entry) ⟨ASM.ext, congrArg ASM.entry⟩

/-- Helper encoding `{-1, 0, 1}` into `Fin 3`. -/
def intToFin3 (x : ℤ) : Fin 3 :=
  if x = -1 then 0 else if x = 0 then 1 else 2

def fin3ToInt (t : Fin 3) : ℤ :=
  match t.val with
  | 0 => -1
  | 1 => 0
  | _ => 1

lemma fin3ToInt_intToFin3 {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    fin3ToInt (intToFin3 x) = x := by
  rcases hx with rfl | rfl | rfl <;> rfl

lemma intToFin3_fin3ToInt (t : Fin 3) : intToFin3 (fin3ToInt t) = t := by
  fin_cases t <;> rfl

/-- `ASM n` is finite, embedded into `(Fin n → Fin n → Fin 3)`. -/
instance instFintypeASM (n : ℕ) : Fintype (ASM n) := by
  let P : (Fin n → Fin n → Fin 3) → Prop := fun M =>
    (∀ i k : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val), fin3ToInt (M i j)) = 0 ∨
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val), fin3ToInt (M i j)) = 1) ∧
    (∀ i : Fin n, (∑ j : Fin n, fin3ToInt (M i j)) = 1) ∧
    (∀ j k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k.val), fin3ToInt (M i j)) = 0 ∨
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k.val), fin3ToInt (M i j)) = 1) ∧
    (∀ j : Fin n, (∑ i : Fin n, fin3ToInt (M i j)) = 1)
  haveI : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  refine Fintype.ofEquiv { M : Fin n → Fin n → Fin 3 // P M } ?_
  refine
    { toFun := fun x =>
        { entry := fun i j => fin3ToInt (x.1 i j)
          entry_mem := fun i j => by
            cases hM : x.1 i j with
            | mk v hv =>
              have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
              rcases this with rfl | rfl | rfl <;> simp [fin3ToInt]
          row_prefix := x.2.1
          row_sum := x.2.2.1
          col_prefix := x.2.2.2.1
          col_sum := x.2.2.2.2 }
      invFun := fun A =>
        ⟨fun i j => intToFin3 (A.entry i j), by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i k
            have h := A.row_prefix i k
            convert h using 2 <;>
              exact Finset.sum_congr rfl fun j _ => fin3ToInt_intToFin3 (A.entry_mem i j)
          · intro i
            have h := A.row_sum i
            convert h using 1
            exact Finset.sum_congr rfl fun j _ => fin3ToInt_intToFin3 (A.entry_mem i j)
          · intro j k
            have h := A.col_prefix j k
            convert h using 2 <;>
              exact Finset.sum_congr rfl fun i _ => fin3ToInt_intToFin3 (A.entry_mem i j)
          · intro j
            have h := A.col_sum j
            convert h using 1
            exact Finset.sum_congr rfl fun i _ => fin3ToInt_intToFin3 (A.entry_mem i j)⟩
      left_inv := fun x => Subtype.ext (funext fun i => funext fun j => intToFin3_fin3ToInt (x.1 i j))
      right_inv := fun A => ASM.ext (funext fun i => funext fun j => fin3ToInt_intToFin3 (A.entry_mem i j)) }

/-- Suffix sum in column `c` from row `i` down to `n - 1`. -/
def asmColSuffix {n : ℕ} (A : ASM n) (i c : Fin n) : ℤ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin n => i.val ≤ t.val), A.entry t c

lemma asmColSuffix_zero_or_one {n : ℕ} (A : ASM n) (i c : Fin n) :
    asmColSuffix A i c = 0 ∨ asmColSuffix A i c = 1 := by
  by_cases hi : i.val = 0
  · have hfilt : Finset.univ.filter (fun t : Fin n => i.val ≤ t.val) = Finset.univ := by
      ext t; simp [hi]
    right
    unfold asmColSuffix
    rw [hfilt]
    exact A.col_sum c
  · let k : Fin n := ⟨i.val - 1, by omega⟩
    have hkval : k.val = i.val - 1 := rfl
    have hdisj : Disjoint
        (Finset.univ.filter (fun t : Fin n => t.val ≤ k.val))
        (Finset.univ.filter (fun t : Fin n => i.val ≤ t.val)) := by
      rw [Finset.disjoint_filter]
      intro t _ h1 h2; omega
    have hunion :
        (Finset.univ.filter (fun t : Fin n => t.val ≤ k.val)) ∪
        (Finset.univ.filter (fun t : Fin n => i.val ≤ t.val)) = Finset.univ := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum : (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val ≤ k.val), A.entry t c) +
        asmColSuffix A i c = 1 := by
      unfold asmColSuffix
      rw [← Finset.sum_union hdisj, hunion, A.col_sum c]
    rcases A.col_prefix c k with h0 | h1
    · right; omega
    · left; omega

lemma asmColSuffix_sum_row {n : ℕ} (A : ASM n) (i : Fin n) :
    (∑ c : Fin n, asmColSuffix A i c) = (n - i.val : ℤ) := by
  unfold asmColSuffix
  rw [Finset.sum_comm]
  have h1 : ∀ t : Fin n, (∑ c : Fin n, A.entry t c) = 1 := A.row_sum
  simp_rw [h1]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun t : Fin n => i.val ≤ t.val)).card = n - i.val := by
    have : (Finset.univ.filter (fun t : Fin n => i.val ≤ t.val)).image Fin.val =
        Finset.Ico i.val n := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨ht, t.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Nat.card_Ico]
  rw [hcard]
  have hi : i.val ≤ n := le_of_lt i.isLt
  omega

lemma asmColSuffix_step {n : ℕ} (A : ASM n) (i : Fin n) (hi : i.val + 1 < n) (c : Fin n) :
    asmColSuffix A i c - asmColSuffix A ⟨i.val + 1, hi⟩ c = A.entry i c := by
  unfold asmColSuffix
  have hfilt : Finset.univ.filter (fun t : Fin n => i.val ≤ t.val) =
      insert i (Finset.univ.filter (fun t : Fin n => i.val + 1 ≤ t.val)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun t : Fin n => i.val + 1 ≤ t.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, Finset.sum_insert hnotmem]
  ring

lemma asmColSuffix_last {n : ℕ} (A : ASM n) (hn : 0 < n) (c : Fin n) :
    asmColSuffix A ⟨n - 1, by omega⟩ c = A.entry ⟨n - 1, by omega⟩ c := by
  unfold asmColSuffix
  have hfilt : Finset.univ.filter (fun t : Fin n => n - 1 ≤ t.val) = {⟨n - 1, by omega⟩} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_singleton]

/-- Anti-diagonal reflection of an ASM: `(i, j) ↦ (n - 1 - j, n - 1 - i)`. -/
def asmAntiDiag {n : ℕ} (A : ASM n) : ASM n where
  entry i j := A.entry (Fin.rev j) (Fin.rev i)
  entry_mem i j := A.entry_mem (Fin.rev j) (Fin.rev i)
  row_prefix i k := by
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val),
        A.entry (Fin.rev j) (Fin.rev i)) = asmColSuffix A (Fin.rev k) (Fin.rev i) := by
      unfold asmColSuffix
      refine Finset.sum_bij (fun j _ => Fin.rev j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h; exact Fin.rev_injective h
      · intro t ht
        refine ⟨Fin.rev t, ?_, Fin.rev_rev t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at ht ⊢
        omega
      · intro j _; rfl
    rw [hsum]
    exact asmColSuffix_zero_or_one A (Fin.rev k) (Fin.rev i)
  row_sum i := by
    rw [← A.col_sum (Fin.rev i)]
    exact Equiv.sum_comp Fin.revPerm (fun t => A.entry t (Fin.rev i))
  col_prefix j k := by
    have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k.val),
        A.entry (Fin.rev j) (Fin.rev i)) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin n => (Fin.rev k).val ≤ c.val),
          A.entry (Fin.rev j) c := by
      refine Finset.sum_bij (fun i _ => Fin.rev i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
        omega
      · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
      · intro c hc
        refine ⟨Fin.rev c, ?_, Fin.rev_rev c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hc ⊢
        omega
      · intro i _; rfl
    rw [hsum]
    by_cases hk : (Fin.rev k).val = 0
    · have hfilt : Finset.univ.filter (fun c : Fin n => (Fin.rev k).val ≤ c.val) = Finset.univ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      right; rw [hfilt, A.row_sum (Fin.rev j)]
    · let m : Fin n := ⟨(Fin.rev k).val - 1, by omega⟩
      have hmval : m.val = (Fin.rev k).val - 1 := rfl
      have hdisj : Disjoint
          (Finset.univ.filter (fun c : Fin n => c.val ≤ m.val))
          (Finset.univ.filter (fun c : Fin n => (Fin.rev k).val ≤ c.val)) := by
        rw [Finset.disjoint_filter]; intro c _ h1 h2; omega
      have hunion :
          (Finset.univ.filter (fun c : Fin n => c.val ≤ m.val)) ∪
          (Finset.univ.filter (fun c : Fin n => (Fin.rev k).val ≤ c.val)) = Finset.univ := by
        ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have htot : (∑ c ∈ Finset.univ.filter (fun c : Fin n => c.val ≤ m.val), A.entry (Fin.rev j) c) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin n => (Fin.rev k).val ≤ c.val), A.entry (Fin.rev j) c) = 1 := by
        rw [← Finset.sum_union hdisj, hunion, A.row_sum (Fin.rev j)]
      rcases A.row_prefix (Fin.rev j) m with h0 | h1
      · right; omega
      · left; omega
  col_sum j := by
    rw [← A.row_sum (Fin.rev j)]
    exact Equiv.sum_comp Fin.revPerm (fun t => A.entry (Fin.rev j) t)

lemma asmAntiDiag_involutive {n : ℕ} (A : ASM n) : asmAntiDiag (asmAntiDiag A) = A := by
  ext i j
  simp [asmAntiDiag]

/-- Restricted ASMs with upper-right zeros `a_{i,j} = 0` for `j - i > k`. -/
abbrev ASMUpperRight (n k : ℕ) :=
  { A : ASM n // ∀ i j : Fin n, i.val + k < j.val → A.entry i j = 0 }

/-- ASMs corresponding to `(n, k, l+1)`-Gog pentagons: upper-right zeros `j - i > k`
and upper-left zeros `i + j <= l + 1` (in 0-based: `i + j + 1 <= l`). -/
abbrev ASMCorner (n k l : ℕ) :=
  { A : ASM n //
      (∀ i j : Fin n, i.val + k < j.val → A.entry i j = 0) ∧
      (∀ i j : Fin n, i.val + j.val + 1 ≤ l → A.entry i j = 0) }

/-- Reflected ASMs: upper-right zeros `j - i > k` and lower-right zeros
`i + j >= 2n + 1 - l` (in 0-based: `2*n <= i + j + l + 1`). -/
abbrev ASMReflected (n k l : ℕ) :=
  { A : ASM n //
      (∀ i j : Fin n, i.val + k < j.val → A.entry i j = 0) ∧
      (∀ i j : Fin n, 2 * n ≤ i.val + j.val + l + 1 → A.entry i j = 0) }

/-- Anti-diagonal reflection gives a bijection `ASMCorner n k l ≃ ASMReflected n k l`. -/
def asmCornerEquivReflected (n k l : ℕ) : ASMCorner n k l ≃ ASMReflected n k l where
  toFun A :=
    ⟨asmAntiDiag A.1,
      fun i j h => A.2.1 (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega),
      fun i j h => A.2.2 (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega)⟩
  invFun B :=
    ⟨asmAntiDiag B.1,
      fun i j h => B.2.1 (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega),
      fun i j h => B.2.2 (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega)⟩
  left_inv A := Subtype.ext (asmAntiDiag_involutive A.1)
  right_inv B := Subtype.ext (asmAntiDiag_involutive B.1)

/-! ## Gog Trapezoids and Gog Pentagons -/

/-- Valid cells `(i, j)` of an `(n, k)`-Gog trapezoid in 0-based indices (`i + j < n`). -/
abbrev GogCell (n k : ℕ) := { p : Fin n × Fin k // p.1.val + p.2.val < n }

/-- Helper constructor for `GogCell n k` from natural numbers. -/
abbrev mkGogCell {n k : ℕ} (i j : ℕ) (hi : i < n) (hj : j < k) (hij : i + j < n) : GogCell n k :=
  ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩

lemma gogCell_ext {n k : ℕ} {c₁ c₂ : GogCell n k}
    (h1 : c₁.1.1.val = c₂.1.1.val) (h2 : c₁.1.2.val = c₂.1.2.val) : c₁ = c₂ := by
  apply Subtype.ext
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- An `(n, k)`-Gog trapezoid (Gangl Def. 6.1, paper.tex Section 1).
Rows are strictly increasing, columns and lower-left-to-upper-right diagonals are weakly
increasing, entries lie in `1..n`, and the rightmost column obeys `g_{i,k} <= i + k - 1`. -/
@[ext]
structure GogTrapezoid (n k : ℕ) where
  entry : GogCell n k → ℕ
  pos : ∀ c, 1 ≤ entry c
  le_n : ∀ c, entry c ≤ n
  row_lt : ∀ (i j : ℕ) (hi : i < n) (hj1 : j + 1 < k) (h1 : i + j < n) (h2 : i + (j + 1) < n),
    entry (mkGogCell i j hi (Nat.lt_of_succ_lt hj1) h1) < entry (mkGogCell i (j + 1) hi hj1 h2)
  col_le : ∀ (i j : ℕ) (hi1 : i + 1 < n) (hj : j < k) (h1 : i + j < n) (h2 : (i + 1) + j < n),
    entry (mkGogCell i j (Nat.lt_of_succ_lt hi1) hj h1) ≤ entry (mkGogCell (i + 1) j hi1 hj h2)
  diag_le : ∀ (i j : ℕ) (hi1 : i + 1 < n) (hj1 : j + 1 < k) (h1 : (i + 1) + j < n) (h2 : i + (j + 1) < n),
    entry (mkGogCell (i + 1) j hi1 (Nat.lt_of_succ_lt hj1) h1) ≤ entry (mkGogCell i (j + 1) (Nat.lt_of_succ_lt hi1) hj1 h2)
  right_cap : ∀ (i : ℕ) (hi : i < n) (hk : 0 < k) (h : i + (k - 1) < n),
    entry (mkGogCell i (k - 1) hi (Nat.sub_lt hk Nat.one_pos) h) ≤ i + k

instance (n k : ℕ) : DecidableEq (GogTrapezoid n k) := fun g₁ g₂ =>
  decidable_of_iff (g₁.entry = g₂.entry) ⟨GogTrapezoid.ext, congrArg GogTrapezoid.entry⟩

/-- Every cell of an `(n, k)`-Gog trapezoid (with `k <= n`) obeys `entry (i, j) <= i + j + 1`. -/
lemma gogTrapezoid_le_add_one {n k : ℕ} (hk : k ≤ n) (g : GogTrapezoid n k) :
    ∀ c : GogCell n k, g.entry c ≤ c.1.1.val + c.1.2.val + 1 := by
  intro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  simp only
  suffices hgen : ∀ (i j : ℕ) (hi : i < n) (hj : j < k) (hij : i + j < n),
      g.entry (mkGogCell i j hi hj hij) ≤ i + j + 1 from hgen i j hi hj hij
  intro i
  induction i with
  | zero =>
    intro j hi hj hij
    have hk0 : 0 < k := by omega
    have hrow : ∀ (m j : ℕ) (hj : j < k) (hij : 0 + j < n),
        m = k - 1 - j →
        g.entry (mkGogCell 0 j hi hj hij) + m ≤
          g.entry (mkGogCell 0 (k - 1) hi (by omega) (by omega)) := by
      intro m
      induction m with
      | zero =>
        intro j hj hij hm
        have hjeq : j = k - 1 := by omega
        subst hjeq; simp
      | succ m ih =>
        intro j hj hij hm
        have hlt := g.row_lt 0 j hi (by omega) hij (by omega)
        have hstep := ih (j + 1) (by omega) (by omega) (by omega)
        omega
    have h1 := hrow (k - 1 - j) j hj hij rfl
    have h2 := g.right_cap 0 hi hk0 (by omega)
    omega
  | succ i ih =>
    intro j hi hj hij
    by_cases hj1 : j + 1 < k
    · have hdiag := g.diag_le i j hi hj1 hij (by omega)
      have hstep := ih (j + 1) (by omega) hj1 (by omega)
      omega
    · have hjeq : j = k - 1 := by omega
      have hcap := g.right_cap (i + 1) hi (by omega) (by omega)
      have hcell : mkGogCell (i + 1) j hi hj hij = mkGogCell (i + 1) (k - 1) hi (by omega) (by omega) :=
        gogCell_ext rfl hjeq
      rw [hcell]
      omega

/-- Every cell of an `(n, k)`-Gog trapezoid satisfies `j + 1 <= entry (i, j)`. -/
lemma gogTrapezoid_ge_col_add_one {n k : ℕ} (g : GogTrapezoid n k) :
    ∀ c : GogCell n k, c.1.2.val + 1 ≤ g.entry c := by
  intro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  simp only
  suffices hgen : ∀ (j : ℕ) (hj : j < k) (hij : i + j < n),
      j + 1 ≤ g.entry (mkGogCell i j hi hj hij) from hgen j hj hij
  intro j
  induction j with
  | zero =>
    intro hj hij
    exact g.pos (mkGogCell i 0 hi hj hij)
  | succ j ih =>
    intro hj hij
    have hprev := ih (by omega) (by omega)
    have hlt := g.row_lt i j hi hj (by omega) hij
    omega

instance instFintypeGogTrapezoid (n k : ℕ) : Fintype (GogTrapezoid n k) := by
  let P : (GogCell n k → Fin (n + 1)) → Prop := fun f =>
    (∀ c, 1 ≤ (f c).val) ∧
    (∀ (i j : Fin n) (hj1 : j.val + 1 < k) (h1 : i.val + j.val < n) (h2 : i.val + (j.val + 1) < n),
      (f (mkGogCell i.val j.val i.isLt (by omega) h1)).val <
      (f (mkGogCell i.val (j.val + 1) i.isLt hj1 h2)).val) ∧
    (∀ (i : Fin n) (hi1 : i.val + 1 < n) (j : Fin k) (h1 : i.val + j.val < n) (h2 : (i.val + 1) + j.val < n),
      (f (mkGogCell i.val j.val i.isLt j.isLt h1)).val ≤
      (f (mkGogCell (i.val + 1) j.val hi1 j.isLt h2)).val) ∧
    (∀ (i : Fin n) (hi1 : i.val + 1 < n) (j : Fin k) (hj1 : j.val + 1 < k)
      (h1 : (i.val + 1) + j.val < n) (h2 : i.val + (j.val + 1) < n),
      (f (mkGogCell (i.val + 1) j.val hi1 j.isLt h1)).val ≤
      (f (mkGogCell i.val (j.val + 1) i.isLt hj1 h2)).val) ∧
    (∀ (i : Fin n) (hk : 0 < k) (h : i.val + (k - 1) < n),
      (f (mkGogCell i.val (k - 1) i.isLt (by omega) h)).val ≤ i.val + k)
  haveI : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
  refine Fintype.ofEquiv { f : GogCell n k → Fin (n + 1) // P f } ?_
  refine
    { toFun := fun x =>
        { entry := fun c => (x.1 c).val
          pos := x.2.1
          le_n := fun c => Nat.lt_succ_iff.mp (x.1 c).isLt
          row_lt := fun i j hi hj1 ha hb => x.2.2.1 ⟨i, hi⟩ ⟨j, by omega⟩ hj1 ha hb
          col_le := fun i j hi1 hj ha hb => x.2.2.2.1 ⟨i, by omega⟩ hi1 ⟨j, hj⟩ ha hb
          diag_le := fun i j hi1 hj1 ha hb => x.2.2.2.2.1 ⟨i, by omega⟩ hi1 ⟨j, by omega⟩ hj1 ha hb
          right_cap := fun i hi hk h => x.2.2.2.2.2 ⟨i, hi⟩ hk h }
      invFun := fun g =>
        ⟨fun c => ⟨g.entry c, Nat.lt_succ_of_le (g.le_n c)⟩,
          g.pos,
          fun i j hj1 ha hb => g.row_lt i.val j.val i.isLt hj1 ha hb,
          fun i hi1 j ha hb => g.col_le i.val j.val hi1 j.isLt ha hb,
          fun i hi1 j hj1 ha hb => g.diag_le i.val j.val hi1 hj1 ha hb,
          fun i hk h => g.right_cap i.val i.isLt hk h⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => Fin.ext rfl)
      right_inv := fun _ => GogTrapezoid.ext (funext fun _ => rfl) }

/-- An `(n, k, L)`-Gog pentagon (Gangl Def. 6.5): an `(n, k)`-Gog trapezoid satisfying
`g_{i, j} = j` for every retained cell with `i + j <= L + 1` (0-based: `i + j + 1 <= L`). -/
abbrev GogPentagon (n k L : ℕ) :=
  { g : GogTrapezoid n k // ∀ c : GogCell n k, c.1.1.val + c.1.2.val + 1 ≤ L → g.entry c = c.1.2.val + 1 }

/-- Terminal-bounded reflected `(n, k)`-Gog trapezoids (eq. (2.3)):
`g_{n+1-j, j} <= n - l + j - 1` for `1 <= j <= l`. -/
abbrev ReflectedGogTrapezoid (n k l : ℕ) :=
  { g : GogTrapezoid n k //
      ∀ (j : Fin k), j.val < l → ∀ (hi : n - 1 - j.val < n) (hij : (n - 1 - j.val) + j.val < n),
        g.entry (mkGogCell (n - 1 - j.val) j.val hi j.isLt hij) ≤ n - l + j.val }

/-- A full Gog triangle of order `n` is an `(n, n)`-Gog trapezoid. -/
abbrev GogTriangle (n : ℕ) := GogTrapezoid n n

/-! ## ASM to Gog Triangle and Pentagon Bijections -/

/-- The finite set of columns (0-based) in row `i` of an ASM with suffix sum 1. -/
def asmGogRowSet {n : ℕ} (A : ASM n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun c : Fin n => asmColSuffix A i c = 1)

lemma asmGogRowSet_card {n : ℕ} (A : ASM n) (i : Fin n) :
    (asmGogRowSet A i).card = n - i.val := by
  have hsum := asmColSuffix_sum_row A i
  have h01 : ∀ c : Fin n, asmColSuffix A i c = if c ∈ asmGogRowSet A i then 1 else 0 := by
    intro c
    unfold asmGogRowSet
    rcases asmColSuffix_zero_or_one A i c with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum2 : (∑ c : Fin n, asmColSuffix A i c) = ((asmGogRowSet A i).card : ℤ) := by
    simp_rw [h01, Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun c : Fin n => c ∈ asmGogRowSet A i) = asmGogRowSet A i := by
      ext c; simp
    rw [hfilt]
  omega

/-- Row-`i` prefix count of `asmGogRowSet` up to column `c` vs row `i+1`. -/
lemma asmGogRowSet_interlace_count {n : ℕ} (A : ASM n) (i : Fin n) (hi : i.val + 1 < n) (c : Fin n) :
    ((asmGogRowSet A ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val)).card ≤
      ((asmGogRowSet A i).filter (fun x : Fin n => x.val ≤ c.val)).card ∧
    ((asmGogRowSet A i).filter (fun x : Fin n => x.val ≤ c.val)).card ≤
      ((asmGogRowSet A ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val)).card + 1 := by
  have hdiff : ∀ x : Fin n,
      (if x ∈ asmGogRowSet A i then (1 : ℤ) else 0) -
      (if x ∈ asmGogRowSet A ⟨i.val + 1, hi⟩ then (1 : ℤ) else 0) = A.entry i x := by
    intro x
    have hstep := asmColSuffix_step A i hi x
    have h1 : (if x ∈ asmGogRowSet A i then (1 : ℤ) else 0) = asmColSuffix A i x := by
      unfold asmGogRowSet
      rcases asmColSuffix_zero_or_one A i x with h | h <;> simp [h]
    have h2 : (if x ∈ asmGogRowSet A ⟨i.val + 1, hi⟩ then (1 : ℤ) else 0) =
        asmColSuffix A ⟨i.val + 1, hi⟩ x := by
      unfold asmGogRowSet
      rcases asmColSuffix_zero_or_one A ⟨i.val + 1, hi⟩ x with h | h <;> simp [h]
    rw [h1, h2, hstep]
  have hsum :
      (((asmGogRowSet A i).filter (fun x : Fin n => x.val ≤ c.val)).card : ℤ) -
      (((asmGogRowSet A ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val)).card : ℤ) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n => x.val ≤ c.val), A.entry i x := by
    simp_rw [← hdiff, Finset.sum_sub_distrib, Finset.sum_boole]
    have hf1 : (Finset.univ.filter (fun x : Fin n => x.val ≤ c.val)).filter
        (fun x => x ∈ asmGogRowSet A i) =
        (asmGogRowSet A i).filter (fun x : Fin n => x.val ≤ c.val) := by
      ext x; simp [and_comm]
    have hf2 : (Finset.univ.filter (fun x : Fin n => x.val ≤ c.val)).filter
        (fun x => x ∈ asmGogRowSet A ⟨i.val + 1, hi⟩) =
        (asmGogRowSet A ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val) := by
      ext x; simp [and_comm]
    rw [hf1, hf2]
  rcases A.row_prefix i c with h0 | h1 <;> omega

/-- Helper: `orderEmbOfFin` maps index `j` to the `(j+1)`-st smallest element. -/
lemma card_filter_le_orderEmbOfFin {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (j : Fin m) :
    (S.filter (fun x : Fin n => x.val ≤ (S.orderEmbOfFin hS j).val)).card = j.val + 1 := by
  let e := S.orderEmbOfFin hS
  have heq : S.filter (fun x : Fin n => x.val ≤ (e j).val) =
      (Finset.univ.filter (fun t : Fin m => t.val ≤ j.val)).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxS, hle⟩
      have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxS
      rcases hmem with ⟨t, rfl⟩
      refine ⟨t, ?_, rfl⟩
      have hle' : e t ≤ e j := hle
      exact Fin.le_iff_val_le_val.mp (e.le_iff_le.mp hle')
    · rintro ⟨t, htle, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem S hS t, ?_⟩
      exact Fin.le_iff_val_le_val.mp (e.monotone (Fin.le_iff_val_le_val.mpr htle))
  rw [heq, Finset.card_image_of_injective _ e.injective]
  have him : (Finset.univ.filter (fun t : Fin m => t.val ≤ j.val)).image Fin.val =
      Finset.range (j.val + 1) := by
    ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; omega
    · intro ha
      refine ⟨⟨a, by omega⟩, ?_, rfl⟩
      simp only; omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]

/-- Forward map: order-`n` ASM to full Gog triangle. -/
def asmToGogTriangle {n : ℕ} (A : ASM n) : GogTriangle n where
  entry c := ((asmGogRowSet A c.1.1).orderEmbOfFin (asmGogRowSet_card A c.1.1)
    ⟨c.1.2.val, by have := c.2; omega⟩).val + 1
  pos c := Nat.succ_pos _
  le_n c := Nat.succ_le_of_lt ((asmGogRowSet A c.1.1).orderEmbOfFin
    (asmGogRowSet_card A c.1.1) ⟨c.1.2.val, by have := c.2; omega⟩).isLt
  row_lt i j hi hj1 h1 h2 := by
    simp only [mkGogCell]
    apply Nat.succ_lt_succ
    exact (asmGogRowSet A ⟨i, hi⟩).orderEmbOfFin (asmGogRowSet_card A ⟨i, hi⟩)
      |>.strictMono (show (⟨j, by omega⟩ : Fin (n - i)) < ⟨j + 1, by omega⟩ by
        simp [Fin.lt_def])
  col_le i j hi1 hj h1 h2 := by
    simp only [mkGogCell]
    apply Nat.succ_le_succ
    let r : Fin n := ⟨i, by omega⟩
    let r1 : Fin n := ⟨i + 1, hi1⟩
    set x := (asmGogRowSet A r).orderEmbOfFin (asmGogRowSet_card A r) ⟨j, by show j < n - i; omega⟩
    set y := (asmGogRowSet A r1).orderEmbOfFin (asmGogRowSet_card A r1) ⟨j, by show j < n - (i + 1); omega⟩
    change x.val ≤ y.val
    by_contra hlt
    push Not at hlt
    have hcount_y : ((asmGogRowSet A r1).filter (fun z : Fin n => z.val ≤ y.val)).card = j + 1 :=
      card_filter_le_orderEmbOfFin (asmGogRowSet A r1) (asmGogRowSet_card A r1)
        ⟨j, by show j < n - (i + 1); omega⟩
    have hcount_x : ((asmGogRowSet A r).filter (fun z : Fin n => z.val ≤ x.val)).card = j + 1 :=
      card_filter_le_orderEmbOfFin (asmGogRowSet A r) (asmGogRowSet_card A r)
        ⟨j, by show j < n - i; omega⟩
    have hsub : (asmGogRowSet A r).filter (fun z : Fin n => z.val ≤ y.val) ⊂
        (asmGogRowSet A r).filter (fun z : Fin n => z.val ≤ x.val) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
      · have hxmem : x ∈ (asmGogRowSet A r).filter (fun z : Fin n => z.val ≤ x.val) := by
          simp [x, Finset.orderEmbOfFin_mem]
        rw [← heq] at hxmem
        simp only [Finset.mem_filter] at hxmem
        omega
    have hlt_card := Finset.card_lt_card hsub
    have hinter : ((asmGogRowSet A r1).filter (fun z : Fin n => z.val ≤ y.val)).card ≤
        ((asmGogRowSet A r).filter (fun z : Fin n => z.val ≤ y.val)).card :=
      (asmGogRowSet_interlace_count A r hi1 y).1
    omega
  diag_le i j hi1 hj1 h1 h2 := by
    simp only [mkGogCell]
    apply Nat.succ_le_succ
    let r : Fin n := ⟨i, by omega⟩
    let r1 : Fin n := ⟨i + 1, hi1⟩
    set y := (asmGogRowSet A r1).orderEmbOfFin (asmGogRowSet_card A r1) ⟨j, by show j < n - (i + 1); omega⟩
    set x := (asmGogRowSet A r).orderEmbOfFin (asmGogRowSet_card A r) ⟨j + 1, by show j + 1 < n - i; omega⟩
    change y.val ≤ x.val
    by_contra hlt
    push Not at hlt
    have hcount_y : ((asmGogRowSet A r1).filter (fun z : Fin n => z.val ≤ y.val)).card = j + 1 :=
      card_filter_le_orderEmbOfFin (asmGogRowSet A r1) (asmGogRowSet_card A r1)
        ⟨j, by show j < n - (i + 1); omega⟩
    have hcount_x : ((asmGogRowSet A r).filter (fun z : Fin n => z.val ≤ x.val)).card = j + 2 :=
      card_filter_le_orderEmbOfFin (asmGogRowSet A r) (asmGogRowSet_card A r)
        ⟨j + 1, by show j + 1 < n - i; omega⟩
    have hsub : (asmGogRowSet A r1).filter (fun z : Fin n => z.val ≤ x.val) ⊂
        (asmGogRowSet A r1).filter (fun z : Fin n => z.val ≤ y.val) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
      · have hymem : y ∈ (asmGogRowSet A r1).filter (fun z : Fin n => z.val ≤ y.val) := by
          simp [y, Finset.orderEmbOfFin_mem]
        rw [← heq] at hymem
        simp only [Finset.mem_filter] at hymem
        omega
    have hlt_card := Finset.card_lt_card hsub
    have hinter : ((asmGogRowSet A r).filter (fun z : Fin n => z.val ≤ x.val)).card ≤
        ((asmGogRowSet A r1).filter (fun z : Fin n => z.val ≤ x.val)).card + 1 :=
      (asmGogRowSet_interlace_count A r hi1 x).2
    omega
  right_cap i hi hn h := by
    simp only [mkGogCell]
    have hlt := ((asmGogRowSet A ⟨i, hi⟩).orderEmbOfFin (asmGogRowSet_card A ⟨i, hi⟩)
      ⟨n - 1, by simp only; omega⟩).isLt
    omega

/-- Helper extracting the 0-based column value of cell `(i, j)` in a full Gog triangle. -/
def gogRowElem {n : ℕ} (g : GogTriangle n) (i : Fin n) (j : Fin (n - i.val)) : Fin n :=
  ⟨g.entry (mkGogCell i.val j.val i.isLt (by omega) (by omega)) - 1,
    by have hp := g.pos (mkGogCell i.val j.val i.isLt (by omega) (by omega))
       have hl := g.le_n (mkGogCell i.val j.val i.isLt (by omega) (by omega))
       omega⟩

/-- The set of columns (0-based) appearing in row `i` of a full Gog triangle `g`. -/
def gogRowSet {n : ℕ} (g : GogTriangle n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.image (gogRowElem g i)

lemma gogRowElem_strictMono {n : ℕ} (g : GogTriangle n) (i : Fin n) :
    StrictMono (gogRowElem g i) := by
  intro a b hab
  simp only [Fin.lt_def, gogRowElem] at hab ⊢
  suffices hstep : ∀ (d a : ℕ) (ha : a + d + 1 < n - i.val),
      g.entry (mkGogCell i.val a i.isLt (by omega) (by omega)) <
      g.entry (mkGogCell i.val (a + d + 1) i.isLt (by omega) (by omega)) by
    have hlt := hstep (b.val - a.val - 1) a.val (by omega)
    have hcell : mkGogCell (k := n) i.val (a.val + (b.val - a.val - 1) + 1) i.isLt (by omega) (by omega) =
        mkGogCell (k := n) i.val b.val i.isLt (by omega) (by omega) := by
      refine gogCell_ext rfl ?_; simp only; omega
    rw [hcell] at hlt
    have hpa := g.pos (mkGogCell i.val a.val i.isLt (by omega) (by omega))
    omega
  intro d
  induction d with
  | zero =>
    intro a ha
    exact g.row_lt i.val a i.isLt (by omega) (by omega) (by omega)
  | succ d ih =>
    intro a ha
    have h1 := ih a (by omega)
    have h2 := g.row_lt i.val (a + d + 1) i.isLt (by omega) (by omega) (by omega)
    exact lt_trans h1 h2

lemma gogRowSet_card {n : ℕ} (g : GogTriangle n) (i : Fin n) :
    (gogRowSet g i).card = n - i.val := by
  unfold gogRowSet
  rw [Finset.card_image_of_injective _ (gogRowElem_strictMono g i).injective, Finset.card_fin]

lemma gogRowSet_zero {n : ℕ} (g : GogTriangle n) (hn : 0 < n) :
    gogRowSet g ⟨0, hn⟩ = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [gogRowSet_card, Fintype.card_fin]
  simp

/-- Indicator of membership in `gogRowSet g i` as an integer `0` or `1`. -/
def gogInd {n : ℕ} (g : GogTriangle n) (i c : Fin n) : ℤ :=
  if c ∈ gogRowSet g i then 1 else 0

lemma gogRowSet_prefix_interlace {n : ℕ} (g : GogTriangle n) (i : Fin n) (hi : i.val + 1 < n)
    (c : Fin n) :
    ((gogRowSet g ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val)).card ≤
      ((gogRowSet g i).filter (fun x : Fin n => x.val ≤ c.val)).card ∧
    ((gogRowSet g i).filter (fun x : Fin n => x.val ≤ c.val)).card ≤
      ((gogRowSet g ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val)).card + 1 := by
  let f := gogRowElem g i
  let f' := gogRowElem g ⟨i.val + 1, hi⟩
  have hf_inj := (gogRowElem_strictMono g i).injective
  have hf'_inj := (gogRowElem_strictMono g ⟨i.val + 1, hi⟩).injective
  have hcard1 : ((gogRowSet g i).filter (fun x : Fin n => x.val ≤ c.val)).card =
      (Finset.univ.filter (fun j : Fin (n - i.val) => (f j).val ≤ c.val)).card := by
    have heq : (gogRowSet g i).filter (fun x : Fin n => x.val ≤ c.val) =
        (Finset.univ.filter (fun j : Fin (n - i.val) => (f j).val ≤ c.val)).image f := by
      ext x; simp only [gogRowSet, f, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hle⟩; exact ⟨j, hle, rfl⟩
      · rintro ⟨j, hle, rfl⟩; exact ⟨⟨j, rfl⟩, hle⟩
    rw [heq, Finset.card_image_of_injective _ hf_inj]
  have hcard2 : ((gogRowSet g ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val)).card =
      (Finset.univ.filter (fun j : Fin (n - (i.val + 1)) => (f' j).val ≤ c.val)).card := by
    have heq : (gogRowSet g ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ c.val) =
        (Finset.univ.filter (fun j : Fin (n - (i.val + 1)) => (f' j).val ≤ c.val)).image f' := by
      ext x; simp only [gogRowSet, f', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hle⟩; exact ⟨j, hle, rfl⟩
      · rintro ⟨j, hle, rfl⟩; exact ⟨⟨j, rfl⟩, hle⟩
    rw [heq, Finset.card_image_of_injective _ hf'_inj]
  rw [hcard1, hcard2]
  constructor
  · refine Finset.card_le_card_of_injOn
      (fun j : Fin (n - (i.val + 1)) => (⟨j.val, by omega⟩ : Fin (n - i.val))) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hcol := g.col_le i.val j.val hi (by omega) (by omega) (by omega)
      simp only [f, f', gogRowElem] at hj ⊢
      omega
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · let S := Finset.univ.filter (fun j : Fin (n - i.val) => (f j).val ≤ c.val)
    let S0 := S.filter (fun j : Fin (n - i.val) => j.val = 0)
    let Spos := S.filter (fun j : Fin (n - i.val) => 0 < j.val)
    have hsplit : S.card = S0.card + Spos.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [S0, Spos, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj; by_cases h0 : j.val = 0; exact Or.inl ⟨hj, h0⟩; exact Or.inr ⟨hj, by omega⟩
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hS0 : S0.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      simp only [S0, Finset.mem_filter] at ha hb
      exact Fin.ext (by omega)
    have hSpos : Spos.card ≤
        (Finset.univ.filter (fun j : Fin (n - (i.val + 1)) => (f' j).val ≤ c.val)).card := by
      refine Finset.card_le_card_of_injOn
        (fun j : Fin (n - i.val) =>
          (⟨if j.val = 0 then 0 else j.val - 1, by
            have hjlt : j.val < n - i.val := j.isLt
            split_ifs <;> omega⟩ : Fin (n - (i.val + 1))))
        ?_ ?_
      · intro j hj
        simp only [Spos, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hjpos : j.val ≠ 0 := by omega
        simp only [hjpos, ↓reduceIte]
        have hdiag := g.diag_le i.val (j.val - 1) hi (by omega) (by omega) (by omega)
        have hcell : mkGogCell (k := n) i.val (j.val - 1 + 1) i.isLt (by omega) (by omega) =
            mkGogCell (k := n) i.val j.val i.isLt (by omega) (by omega) := by
          refine gogCell_ext rfl ?_; simp only; omega
        rw [hcell] at hdiag
        simp only [f, f', gogRowElem] at hj ⊢
        omega
      · intro a ha b hb h
        simp only [Spos, Finset.mem_coe, Finset.mem_filter] at ha hb
        have hapos : a.val ≠ 0 := by omega
        have hbpos : b.val ≠ 0 := by omega
        have hv : (if a.val = 0 then 0 else a.val - 1) = (if b.val = 0 then 0 else b.val - 1) :=
          congrArg Fin.val h
        simp only [hapos, hbpos, ↓reduceIte] at hv
        exact Fin.ext (by omega)
    change S.card ≤ _
    omega

/-- Backward map: full Gog triangle to order-`n` ASM via successive row-indicator differences. -/
def gogTriangleToASM {n : ℕ} (g : GogTriangle n) : ASM n where
  entry i c :=
    if h : i.val + 1 < n then gogInd g i c - gogInd g ⟨i.val + 1, h⟩ c
    else gogInd g i c
  entry_mem i c := by
    split_ifs <;> unfold gogInd <;> split_ifs <;> simp
  row_prefix i k := by
    by_cases hi : i.val + 1 < n
    · have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val),
          (if h : i.val + 1 < n then gogInd g i j - gogInd g ⟨i.val + 1, h⟩ j else gogInd g i j)) =
          (((gogRowSet g i).filter (fun x : Fin n => x.val ≤ k.val)).card : ℤ) -
          (((gogRowSet g ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ k.val)).card : ℤ) := by
        simp only [hi, dite_true, Finset.sum_sub_distrib, gogInd, Finset.sum_boole]
        have hf1 : (Finset.univ.filter (fun j : Fin n => j.val ≤ k.val)).filter
            (fun j => j ∈ gogRowSet g i) =
            (gogRowSet g i).filter (fun x : Fin n => x.val ≤ k.val) := by ext x; simp [and_comm]
        have hf2 : (Finset.univ.filter (fun j : Fin n => j.val ≤ k.val)).filter
            (fun j => j ∈ gogRowSet g ⟨i.val + 1, hi⟩) =
            (gogRowSet g ⟨i.val + 1, hi⟩).filter (fun x : Fin n => x.val ≤ k.val) := by ext x; simp [and_comm]
        rw [hf1, hf2]
      rw [h1]
      have hinter := gogRowSet_prefix_interlace g i hi k
      omega
    · have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val),
          (if h : i.val + 1 < n then gogInd g i j - gogInd g ⟨i.val + 1, h⟩ j else gogInd g i j)) =
          (((gogRowSet g i).filter (fun x : Fin n => x.val ≤ k.val)).card : ℤ) := by
        simp only [hi, dite_false, gogInd, Finset.sum_boole]
        have hf1 : (Finset.univ.filter (fun j : Fin n => j.val ≤ k.val)).filter
            (fun j => j ∈ gogRowSet g i) =
            (gogRowSet g i).filter (fun x : Fin n => x.val ≤ k.val) := by ext x; simp [and_comm]
        rw [hf1]
      rw [h1]
      have hcard : (gogRowSet g i).card = 1 := by rw [gogRowSet_card]; omega
      have hle : ((gogRowSet g i).filter (fun x : Fin n => x.val ≤ k.val)).card ≤ 1 := by
        calc _ ≤ (gogRowSet g i).card := Finset.card_filter_le _ _
          _ = 1 := hcard
      omega
  row_sum i := by
    by_cases hi : i.val + 1 < n
    · simp only [hi, dite_true, Finset.sum_sub_distrib, gogInd, Finset.sum_boole]
      have hf1 : Finset.univ.filter (fun j : Fin n => j ∈ gogRowSet g i) = gogRowSet g i := by ext; simp
      have hf2 : Finset.univ.filter (fun j : Fin n => j ∈ gogRowSet g ⟨i.val + 1, hi⟩) =
          gogRowSet g ⟨i.val + 1, hi⟩ := by ext; simp
      rw [hf1, hf2, gogRowSet_card, gogRowSet_card]
      simp only
      omega
    · simp only [hi, dite_false, gogInd, Finset.sum_boole]
      have hf1 : Finset.univ.filter (fun j : Fin n => j ∈ gogRowSet g i) = gogRowSet g i := by ext; simp
      rw [hf1, gogRowSet_card]
      omega
  col_prefix j k := by
    have htele : ∀ m (hm : m < n),
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ m),
          if h : i.val + 1 < n then gogInd g i j - gogInd g ⟨i.val + 1, h⟩ j else gogInd g i j) =
        if h : m + 1 < n then 1 - gogInd g ⟨m + 1, h⟩ j else 1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hf : Finset.univ.filter (fun i : Fin n => i.val ≤ 0) = {⟨0, hm⟩} := by
          ext x; simp [Fin.ext_iff]
        rw [hf, Finset.sum_singleton]
        have h0 : gogInd g ⟨0, hm⟩ j = 1 := by simp [gogInd, gogRowSet_zero g hm]
        split_ifs <;> simp [h0]
      | succ m ih =>
        intro hm
        have hf : Finset.univ.filter (fun i : Fin n => i.val ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun i : Fin n => i.val ≤ m)) := by
          ext x; simp [Fin.ext_iff]; omega
        have hnm : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val ≤ m) := by simp
        rw [hf, Finset.sum_insert hnm, ih (by omega)]
        simp only [hm, dite_true]
        split_ifs <;> ring
    rw [htele k.val k.isLt]
    by_cases hk1 : k.val + 1 < n
    · simp only [hk1, dite_true, gogInd]; split_ifs <;> simp
    · simp [hk1]
  col_sum j := by
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
    have hfilt : Finset.univ = Finset.univ.filter (fun i : Fin n => i.val ≤ n - 1) := by
      ext i; simp; omega
    have htele : ∀ m (hm : m < n),
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ m),
          if h : i.val + 1 < n then gogInd g i j - gogInd g ⟨i.val + 1, h⟩ j else gogInd g i j) =
        if h : m + 1 < n then 1 - gogInd g ⟨m + 1, h⟩ j else 1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hf : Finset.univ.filter (fun i : Fin n => i.val ≤ 0) = {⟨0, hm⟩} := by
          ext x; simp [Fin.ext_iff]
        rw [hf, Finset.sum_singleton]
        have h0 : gogInd g ⟨0, hm⟩ j = 1 := by simp [gogInd, gogRowSet_zero g hm]
        split_ifs <;> simp [h0]
      | succ m ih =>
        intro hm
        have hf : Finset.univ.filter (fun i : Fin n => i.val ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun i : Fin n => i.val ≤ m)) := by
          ext x; simp [Fin.ext_iff]; omega
        have hnm : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val ≤ m) := by simp
        rw [hf, Finset.sum_insert hnm, ih (by omega)]
        simp only [hm, dite_true]
        split_ifs <;> ring
    rw [hfilt, htele (n - 1) (by omega)]
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp [hnot]

lemma gogRowSet_asmToGogTriangle {n : ℕ} (A : ASM n) (i : Fin n) :
    gogRowSet (asmToGogTriangle A) i = asmGogRowSet A i := by
  ext c
  simp only [gogRowSet, gogRowElem, asmToGogTriangle, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have hc : c = (asmGogRowSet A i).orderEmbOfFin (asmGogRowSet_card A i) j := by
      have hv := congrArg Fin.val hj
      exact Fin.ext (by simpa [Nat.add_sub_cancel] using hv.symm)
    rw [hc]
    exact Finset.orderEmbOfFin_mem _ _ j
  · intro hc
    have hmem : c ∈ Set.range ((asmGogRowSet A i).orderEmbOfFin (asmGogRowSet_card A i)) := by
      rw [Finset.range_orderEmbOfFin]; exact hc
    rcases hmem with ⟨j, rfl⟩
    refine ⟨j, Fin.ext ?_⟩
    simp only [Nat.add_sub_cancel]

lemma asmColSuffix_gogTriangleToASM {n : ℕ} (g : GogTriangle n) (i c : Fin n) :
    asmColSuffix (gogTriangleToASM g) i c = gogInd g i c := by
  suffices hgen : ∀ d (i : ℕ) (hi : i < n), d = n - 1 - i →
      asmColSuffix (gogTriangleToASM g) ⟨i, hi⟩ c = gogInd g ⟨i, hi⟩ c from
    hgen (n - 1 - i.val) i.val i.isLt rfl
  intro d
  induction d with
  | zero =>
    intro i hi hdi
    have hieq : i = n - 1 := by omega
    subst hieq
    rw [asmColSuffix_last (gogTriangleToASM g) (by omega) c]
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp [gogTriangleToASM, hnot]
  | succ d ih =>
    intro i hi hdi
    have hi1 : i + 1 < n := by omega
    have hstep := asmColSuffix_step (gogTriangleToASM g) ⟨i, hi⟩ hi1 c
    have hnext := ih (i + 1) hi1 (by omega)
    have hent : (gogTriangleToASM g).entry ⟨i, hi⟩ c =
        gogInd g ⟨i, hi⟩ c - gogInd g ⟨i + 1, hi1⟩ c := by
      simp [gogTriangleToASM, hi1]
    linarith

/-- Bijection between order-`n` ASMs and full Gog triangles. -/
def asmEquivGogTriangle (n : ℕ) : ASM n ≃ GogTriangle n where
  toFun := asmToGogTriangle
  invFun := gogTriangleToASM
  left_inv A := by
    ext i c
    by_cases hi : i.val + 1 < n
    · simp only [gogTriangleToASM, hi, dite_true, gogInd, gogRowSet_asmToGogTriangle]
      have h1 : (if c ∈ asmGogRowSet A i then (1 : ℤ) else 0) = asmColSuffix A i c := by
        unfold asmGogRowSet; rcases asmColSuffix_zero_or_one A i c with h | h <;> simp [h]
      have h2 : (if c ∈ asmGogRowSet A ⟨i.val + 1, hi⟩ then (1 : ℤ) else 0) =
          asmColSuffix A ⟨i.val + 1, hi⟩ c := by
        unfold asmGogRowSet; rcases asmColSuffix_zero_or_one A ⟨i.val + 1, hi⟩ c with h | h <;> simp [h]
      rw [h1, h2, asmColSuffix_step A i hi c]
    · simp only [gogTriangleToASM, hi, dite_false, gogInd, gogRowSet_asmToGogTriangle]
      have h1 : (if c ∈ asmGogRowSet A i then (1 : ℤ) else 0) = asmColSuffix A i c := by
        unfold asmGogRowSet; rcases asmColSuffix_zero_or_one A i c with h | h <;> simp [h]
      have hiEq : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [h1, hiEq, asmColSuffix_last A (by omega) c]
  right_inv g := by
    ext ⟨⟨i, j⟩, hij⟩
    have hij' : i.val + j.val < n := hij
    have hset : asmGogRowSet (gogTriangleToASM g) i = gogRowSet g i := by
      ext c
      simp only [asmGogRowSet, Finset.mem_filter, Finset.mem_univ, true_and,
        asmColSuffix_gogTriangleToASM, gogInd]
      split_ifs <;> simp_all
    have heq : gogRowElem g i =
        ⇑((asmGogRowSet (gogTriangleToASM g) i).orderEmbOfFin
          (asmGogRowSet_card (gogTriangleToASM g) i)) := by
      apply Finset.orderEmbOfFin_unique (asmGogRowSet_card (gogTriangleToASM g) i)
      · intro t; rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      · exact gogRowElem_strictMono g i
    have hval := congrArg (fun fn => (fn ⟨j.val, by omega⟩).val + 1) heq
    have hcell : mkGogCell i.val j.val i.isLt j.isLt hij = ⟨(i, j), hij⟩ := gogCell_ext rfl rfl
    have hpos := g.pos ⟨(i, j), hij⟩
    simp only [asmToGogTriangle, ← hval, gogRowElem, hcell]
    omega

/-! ### Restriction of `asmEquivGogTriangle` to Trapezoids, Pentagons, and Reflected Trapezoids -/

/-- Upper-right zeros in `A` (`j - i > k`) correspond to `g_{i, j} = i + j - 1` for `j > k`
(0-based: `j >= k`, `entry (i, j) = i + j + 1`). -/
lemma asmUpperRight_iff_gogTail {n k : ℕ} (A : ASM n) :
    (∀ i j : Fin n, i.val + k < j.val → A.entry i j = 0) ↔
    (∀ c : GogCell n n, k ≤ c.1.2.val → (asmToGogTriangle A).entry c = c.1.1.val + c.1.2.val + 1) := by
  constructor
  · intro hA ⟨⟨i, j⟩, hij⟩ hjk
    simp only at hjk ⊢
    have hmem : ∀ c : Fin n, i.val + k ≤ c.val → c ∈ asmGogRowSet A i := by
      intro c hc
      simp only [asmGogRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpre : ∀ t : Fin n, t.val < i.val → A.entry t c = 0 := fun t ht => hA t c (by omega)
      have htot := A.col_sum c
      have hsplit : ∑ t : Fin n, A.entry t c =
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val), A.entry t c) +
          asmColSuffix A i c := by
        unfold asmColSuffix
        rw [← Finset.sum_union]
        · congr 1; ext t; simp; omega
        · rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val), A.entry t c = 0 :=
        Finset.sum_eq_zero fun t ht => hpre t (Finset.mem_filter.mp ht).2
      omega
    have hle : (asmToGogTriangle A).entry ⟨(i, j), hij⟩ ≤ i.val + j.val + 1 :=
      gogTrapezoid_le_add_one le_rfl (asmToGogTriangle A) ⟨(i, j), hij⟩
    have hij' : i.val + j.val < n := hij
    by_contra hne
    have hlt : (asmToGogTriangle A).entry ⟨(i, j), hij⟩ < i.val + j.val + 1 := by omega
    let x := (asmGogRowSet A i).orderEmbOfFin (asmGogRowSet_card A i) ⟨j.val, by omega⟩
    have hxlt : x.val < i.val + j.val := by
      simp only [asmToGogTriangle] at hlt; omega
    let S1 := (asmGogRowSet A i).filter (fun c : Fin n => c.val ≤ x.val)
    let S2 := Finset.univ.filter (fun c : Fin n => i.val + j.val ≤ c.val)
    have hS1 : S1.card = j.val + 1 :=
      card_filter_le_orderEmbOfFin (asmGogRowSet A i) (asmGogRowSet_card A i) ⟨j.val, by omega⟩
    have hS2_sub : S2 ⊆ asmGogRowSet A i := fun c hc => hmem c (by
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      omega
    have hS2_card : S2.card = n - (i.val + j.val) := by
      have him : S2.image Fin.val = Finset.Ico (i.val + j.val) n := by
        ext m; simp only [S2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨ht, t.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
    have hunion_sub : S1 ∪ S2 ⊆ asmGogRowSet A i := Finset.union_subset (Finset.filter_subset _ _) hS2_sub
    have hle_card := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, hS1, hS2_card, asmGogRowSet_card] at hle_card
    omega
  · intro hg i c hc
    have hi1 : i.val + 1 < n := by omega
    have hmem_i : c ∈ asmGogRowSet A i := by
      have heq := hg (mkGogCell i.val (c.val - i.val) i.isLt (by omega) (by omega))
        (by simp; omega)
      have hval : ((asmGogRowSet A i).orderEmbOfFin (asmGogRowSet_card A i)
          ⟨c.val - i.val, by omega⟩) = c := by
        ext
        dsimp only [asmToGogTriangle] at heq
        have hieq : (⟨i.val, i.isLt⟩ : Fin n) = i := rfl
        simp only [hieq] at heq
        omega
      rw [← hval]
      exact Finset.orderEmbOfFin_mem _ _ _
    have hmem_i1 : c ∈ asmGogRowSet A ⟨i.val + 1, hi1⟩ := by
      have heq := hg (mkGogCell (i.val + 1) (c.val - (i.val + 1)) hi1 (by omega) (by omega))
        (by simp; omega)
      have hval : ((asmGogRowSet A ⟨i.val + 1, hi1⟩).orderEmbOfFin
          (asmGogRowSet_card A ⟨i.val + 1, hi1⟩) ⟨c.val - (i.val + 1), by simp; omega⟩) = c := by
        ext
        dsimp only [asmToGogTriangle] at heq
        omega
      rw [← hval]
      exact Finset.orderEmbOfFin_mem _ _ _
    have hs1 : asmColSuffix A i c = 1 := (Finset.mem_filter.mp hmem_i).2
    have hs2 : asmColSuffix A ⟨i.val + 1, hi1⟩ c = 1 := (Finset.mem_filter.mp hmem_i1).2
    have hstep := asmColSuffix_step A i hi1 c
    omega

/-- Bijection between `(n, k)`-Gog trapezoids and `ASMUpperRight n k` (for `k <= n`). -/
def gogTrapezoidEquivASMUpperRight {n k : ℕ} (hk : k ≤ n) :
    GogTrapezoid n k ≃ ASMUpperRight n k where
  toFun g :=
    let gFull : GogTriangle n :=
      { entry := fun c =>
          if h : c.1.2.val < k then g.entry (mkGogCell c.1.1.val c.1.2.val c.1.1.isLt h c.2)
          else c.1.1.val + c.1.2.val + 1
        pos := fun c => by split_ifs; exact g.pos _; omega
        le_n := fun c => by split_ifs; exact g.le_n _; have := c.2; omega
        row_lt := fun i j hi hj1 h1 h2 => by
          split_ifs with hjk0 hjk hjk2
          · exact g.row_lt i j hi hjk h1 h2
          · simp only at hjk0 hjk ⊢
            have hjeq : j = k - 1 := by omega
            have hcap := g.right_cap i hi (by omega) (by omega)
            have hcell : mkGogCell i j hi hjk0 h1 = mkGogCell i (k - 1) hi (by omega) (by omega) :=
              gogCell_ext rfl hjeq
            rw [hcell]; omega
          · exfalso; simp only at hjk0 hjk2; omega
          · simp only at *; omega
        col_le := fun i j hi1 hj h1 h2 => by
          split_ifs with hjk
          · exact g.col_le i j hi1 hjk h1 h2
          · simp only at hjk ⊢; omega
        diag_le := fun i j hi1 hj1 h1 h2 => by
          split_ifs with hjk0 hjk hjk2
          · exact g.diag_le i j hi1 hjk h1 h2
          · simp only at hjk0 hjk ⊢
            have hjeq : j = k - 1 := by omega
            have hcap := g.right_cap (i + 1) hi1 (by omega) (by omega)
            have hcell : mkGogCell (i + 1) j hi1 hjk0 h1 =
                mkGogCell (i + 1) (k - 1) hi1 (by omega) (by omega) := gogCell_ext rfl hjeq
            rw [hcell]; omega
          · exfalso; simp only at hjk0 hjk2; omega
          · simp only at *; omega
        right_cap := fun i hi hn h => by
          split_ifs with hnk
          · simp only at hnk ⊢
            have hcap := g.right_cap i hi (by omega) (by omega)
            have hcell : mkGogCell i (n - 1) hi hnk h =
                mkGogCell i (k - 1) hi (by omega) (by omega) := gogCell_ext rfl (show n - 1 = k - 1 by omega)
            rw [hcell]; omega
          · simp only at hnk ⊢; omega }
    ⟨gogTriangleToASM gFull, by
      rw [asmUpperRight_iff_gogTail]
      intro c hjk
      have heq : asmToGogTriangle (gogTriangleToASM gFull) = gFull :=
        (asmEquivGogTriangle n).right_inv gFull
      rw [heq]
      have hnot : ¬ (c.1.2.val < k) := by omega
      simp [gFull, hnot]⟩
  invFun A :=
    { entry := fun c => (asmToGogTriangle A.1).entry (mkGogCell c.1.1.val c.1.2.val c.1.1.isLt (by omega) c.2)
      pos := fun c => (asmToGogTriangle A.1).pos _
      le_n := fun c => (asmToGogTriangle A.1).le_n _
      row_lt := fun i j hi hj1 h1 h2 => (asmToGogTriangle A.1).row_lt i j hi (by omega) h1 h2
      col_le := fun i j hi1 hj h1 h2 => (asmToGogTriangle A.1).col_le i j hi1 (by omega) h1 h2
      diag_le := fun i j hi1 hj1 h1 h2 => (asmToGogTriangle A.1).diag_le i j hi1 (by omega) h1 h2
      right_cap := fun i hi hk0 h => by
        have hle := gogTrapezoid_le_add_one le_rfl (asmToGogTriangle A.1)
          (mkGogCell i (k - 1) hi (by omega) h)
        simp only [mkGogCell] at hle ⊢
        omega }
  left_inv g := by
    ext ⟨⟨i, j⟩, hij⟩
    dsimp only
    have heq : ∀ gt : GogTriangle n, asmToGogTriangle (gogTriangleToASM gt) = gt :=
      (asmEquivGogTriangle n).right_inv
    rw [heq]
    simp only [j.isLt, dite_true]
  right_inv A := by
    apply Subtype.ext
    dsimp only
    have htail := (asmUpperRight_iff_gogTail A.1).mp A.2
    refine Eq.trans ?_ ((asmEquivGogTriangle n).left_inv A.1)
    change gogTriangleToASM _ = gogTriangleToASM (asmToGogTriangle A.1)
    congr 1
    ext ⟨⟨r, s⟩, hrs⟩
    dsimp only
    split_ifs with hs
    · congr 1
    · exact (htail ⟨(r, s), hrs⟩ (by simp only; omega)).symm

lemma gogTrapezoidEquivASMUpperRight_symm_entry {n k : ℕ} (hk : k ≤ n) (A : ASMUpperRight n k)
    (c : GogCell n k) :
    ((gogTrapezoidEquivASMUpperRight hk).symm A).entry c =
      ((asmGogRowSet A.1 c.1.1).orderEmbOfFin (asmGogRowSet_card A.1 c.1.1)
        ⟨c.1.2.val, by have := c.2; omega⟩).val + 1 := rfl

/-- Upper-left zeros (`i + j + 1 <= l`) in `A ∈ ASMUpperRight n k` correspond to the Gog
pentagon corner condition `g_{i, j} = j + 1` for `i + j <= l` (when `l <= k` and `k + l + 1 <= n`). -/
lemma asmCorner_iff_gogPentagon {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n)
    (A : ASMUpperRight n k) :
    (∀ i j : Fin n, i.val + j.val + 1 ≤ l → A.1.entry i j = 0) ↔
    (∀ c : GogCell n k, c.1.1.val + c.1.2.val + 1 ≤ l + 1 →
      ((gogTrapezoidEquivASMUpperRight (by omega)).symm A).entry c = c.1.2.val + 1) := by
  constructor
  · intro hA ⟨⟨i, j⟩, hij⟩ hcorner
    simp only at hcorner ⊢
    have hmem : ∀ c : Fin n, c.val ≤ j.val → c ∈ asmGogRowSet A.1 i := by
      intro c hc
      simp only [asmGogRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpre : ∀ t : Fin n, t.val < i.val → A.1.entry t c = 0 := fun t ht => hA t c (by omega)
      have htot := A.1.col_sum c
      have hsplit : ∑ t : Fin n, A.1.entry t c =
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val), A.1.entry t c) +
          asmColSuffix A.1 i c := by
        unfold asmColSuffix
        rw [← Finset.sum_union]
        · congr 1; ext t; simp; omega
        · rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val), A.1.entry t c = 0 :=
        Finset.sum_eq_zero fun t ht => hpre t (Finset.mem_filter.mp ht).2
      omega
    have hge := gogTrapezoid_ge_col_add_one ((gogTrapezoidEquivASMUpperRight (by omega)).symm A)
      ⟨(i, j), hij⟩
    simp only at hge
    have hij' : i.val + j.val < n := hij
    by_contra hne
    have hgt : j.val + 1 < ((gogTrapezoidEquivASMUpperRight (by omega)).symm A).entry ⟨(i, j), hij⟩ := by
      omega
    let x := (asmGogRowSet A.1 i).orderEmbOfFin (asmGogRowSet_card A.1 i) ⟨j.val, by omega⟩
    have hxgt : j.val < x.val := by
      rw [gogTrapezoidEquivASMUpperRight_symm_entry] at hgt
      exact Nat.lt_of_succ_lt_succ hgt
    let S1 := Finset.univ.filter (fun c : Fin n => c.val ≤ j.val)
    let S2 := (asmGogRowSet A.1 i).filter (fun c : Fin n => c.val ≤ x.val)
    have hS1_sub : S1 ⊂ S2 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun c hc => ?_, fun heq => ?_⟩
      · simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact ⟨hmem c hc, by omega⟩
      · have hxmem : x ∈ S2 := by simp [S2, x, Finset.orderEmbOfFin_mem]
        rw [← heq] at hxmem
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hxmem
        omega
    have hS1_card : S1.card = j.val + 1 := by
      have him : S1.image Fin.val = Finset.range (j.val + 1) := by
        ext m; simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨t, ht, rfl⟩; omega
        · intro hm; refine ⟨⟨m, by omega⟩, ?_, rfl⟩; simp only; omega
      rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
    have hS2_card : S2.card = j.val + 1 :=
      card_filter_le_orderEmbOfFin (asmGogRowSet A.1 i) (asmGogRowSet_card A.1 i) ⟨j.val, by omega⟩
    have hlt := Finset.card_lt_card hS1_sub
    omega
  · intro hg i c hc
    have hi1 : i.val + 1 < n := by omega
    have he1 := hg (mkGogCell i.val c.val i.isLt (by omega) (by omega)) (by simp; omega)
    have he2 := hg (mkGogCell (i.val + 1) c.val hi1 (by omega) (by omega)) (by simp; omega)
    rw [gogTrapezoidEquivASMUpperRight_symm_entry] at he1 he2
    have hm1 : c ∈ asmGogRowSet A.1 i := by
      have hv : (asmGogRowSet A.1 i).orderEmbOfFin (asmGogRowSet_card A.1 i) ⟨c.val, by omega⟩ = c := by
        ext; exact Nat.succ.inj he1
      rw [← hv]; exact Finset.orderEmbOfFin_mem _ _ _
    have hm2 : c ∈ asmGogRowSet A.1 ⟨i.val + 1, hi1⟩ := by
      have hv : (asmGogRowSet A.1 ⟨i.val + 1, hi1⟩).orderEmbOfFin
          (asmGogRowSet_card A.1 ⟨i.val + 1, hi1⟩) ⟨c.val, by simp; omega⟩ = c := by
        ext; exact Nat.succ.inj he2
      rw [← hv]; exact Finset.orderEmbOfFin_mem _ _ _
    have hs1 : asmColSuffix A.1 i c = 1 := (Finset.mem_filter.mp hm1).2
    have hs2 : asmColSuffix A.1 ⟨i.val + 1, hi1⟩ c = 1 := (Finset.mem_filter.mp hm2).2
    have hstep := asmColSuffix_step A.1 i hi1 c
    omega

/-- Lower-right zeros (`2*n <= i + j + l + 1`) in `A ∈ ASMUpperRight n k` correspond to
the terminal bounds `g_{n-1-j, j} <= n - l + j` for `j < l` (eq. (2.3)). -/
lemma asmReflected_iff_terminalBounds {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n)
    (A : ASMUpperRight n k) :
    (∀ i j : Fin n, 2 * n ≤ i.val + j.val + l + 1 → A.1.entry i j = 0) ↔
    (∀ (j : Fin k), j.val < l → ∀ (hi : n - 1 - j.val < n) (hij : (n - 1 - j.val) + j.val < n),
      ((gogTrapezoidEquivASMUpperRight (by omega)).symm A).entry
        (mkGogCell (n - 1 - j.val) j.val hi j.isLt hij) ≤ n - l + j.val) := by
  constructor
  · intro hA j hjl hi hij
    let r : Fin n := ⟨n - 1 - j.val, hi⟩
    let x := (asmGogRowSet A.1 r).orderEmbOfFin (asmGogRowSet_card A.1 r) ⟨j.val, by simp [r]; omega⟩
    have hxmem : x ∈ asmGogRowSet A.1 r := Finset.orderEmbOfFin_mem _ _ _
    have hxsuf : asmColSuffix A.1 r x = 1 := (Finset.mem_filter.mp hxmem).2
    by_contra hgt
    push Not at hgt
    have hxge : n - l + j.val ≤ x.val := by
      rw [gogTrapezoidEquivASMUpperRight_symm_entry] at hgt
      change n - l + j.val + 1 ≤ x.val + 1 at hgt
      omega
    have hzero : asmColSuffix A.1 r x = 0 := by
      unfold asmColSuffix
      refine Finset.sum_eq_zero fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r] at ht
      exact hA t x (by omega)
    omega
  · intro hg t c htc
    have hjl : n - 1 - t.val < l := by omega
    let j : Fin k := ⟨n - 1 - t.val, by omega⟩
    have hbound := hg j hjl (by simp [j]; omega) (by simp [j]; omega)
    rw [gogTrapezoidEquivASMUpperRight_symm_entry] at hbound
    have hteq : (⟨n - 1 - j.val, by simp [j]; omega⟩ : Fin n) = t := Fin.ext (by simp [j]; omega)
    have hnot_t : c ∉ asmGogRowSet A.1 t := by
      intro hc
      have hmem : c ∈ Set.range ((asmGogRowSet A.1 t).orderEmbOfFin (asmGogRowSet_card A.1 t)) := by
        rw [Finset.range_orderEmbOfFin]; exact hc
      rcases hmem with ⟨u, hu⟩
      have hule : u ≤ ⟨j.val, by simp [j]; omega⟩ := by
        have := u.isLt; exact Fin.le_iff_val_le_val.mpr (by simp [j]; omega)
      have hcle := ((asmGogRowSet A.1 t).orderEmbOfFin (asmGogRowSet_card A.1 t)).monotone hule
      rw [hu] at hcle
      have hbound' : ((asmGogRowSet A.1 t).orderEmbOfFin (asmGogRowSet_card A.1 t)
          ⟨j.val, by simp [j]; omega⟩).val + 1 ≤ n - l + j.val := by
        have hrw : ∀ (r : Fin n) (h : r = t) (hj' : j.val < n - r.val),
            ((asmGogRowSet A.1 r).orderEmbOfFin (asmGogRowSet_card A.1 r) ⟨j.val, hj'⟩).val =
            ((asmGogRowSet A.1 t).orderEmbOfFin (asmGogRowSet_card A.1 t) ⟨j.val, by subst h; exact hj'⟩).val := by
          intro r h hj'; subst h; rfl
        rw [← hrw ⟨n - 1 - j.val, by simp [j]; omega⟩ hteq (by simp [j]; omega)]
        exact hbound
      have hcval : c.val ≤ ((asmGogRowSet A.1 t).orderEmbOfFin (asmGogRowSet_card A.1 t)
          ⟨j.val, by simp [j]; omega⟩).val := Fin.le_iff_val_le_val.mp hcle
      have hjv : j.val = n - 1 - t.val := rfl
      omega
    have hs1 : asmColSuffix A.1 t c = 0 := by
      rcases asmColSuffix_zero_or_one A.1 t c with h0 | h1
      · exact h0
      · exfalso; exact hnot_t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    by_cases ht1 : t.val + 1 < n
    · let j' : Fin k := ⟨n - 1 - (t.val + 1), by omega⟩
      have hbound2 := hg j' (by simp [j']; omega) (by simp [j']; omega) (by simp [j']; omega)
      rw [gogTrapezoidEquivASMUpperRight_symm_entry] at hbound2
      have hteq' : (⟨n - 1 - j'.val, by simp [j']; omega⟩ : Fin n) = ⟨t.val + 1, ht1⟩ :=
        Fin.ext (by simp [j']; omega)
      have hnot_t1 : c ∉ asmGogRowSet A.1 ⟨t.val + 1, ht1⟩ := by
        intro hc
        have hmem : c ∈ Set.range ((asmGogRowSet A.1 ⟨t.val + 1, ht1⟩).orderEmbOfFin
            (asmGogRowSet_card A.1 ⟨t.val + 1, ht1⟩)) := by
          rw [Finset.range_orderEmbOfFin]; exact hc
        rcases hmem with ⟨u, hu⟩
        have hule : u ≤ ⟨j'.val, by simp [j']; omega⟩ := by
          have huLt : u.val < n - (t.val + 1) := u.isLt
          exact Fin.le_iff_val_le_val.mpr (by simp [j']; omega)
        have hcle := ((asmGogRowSet A.1 ⟨t.val + 1, ht1⟩).orderEmbOfFin
          (asmGogRowSet_card A.1 ⟨t.val + 1, ht1⟩)).monotone hule
        rw [hu] at hcle
        have hbound2' : ((asmGogRowSet A.1 ⟨t.val + 1, ht1⟩).orderEmbOfFin
            (asmGogRowSet_card A.1 ⟨t.val + 1, ht1⟩) ⟨j'.val, by simp [j']; omega⟩).val + 1 ≤
            n - l + j'.val := by
          have hrw : ∀ (r : Fin n) (h : r = ⟨t.val + 1, ht1⟩) (hj' : j'.val < n - r.val),
              ((asmGogRowSet A.1 r).orderEmbOfFin (asmGogRowSet_card A.1 r) ⟨j'.val, hj'⟩).val =
              ((asmGogRowSet A.1 ⟨t.val + 1, ht1⟩).orderEmbOfFin
                (asmGogRowSet_card A.1 ⟨t.val + 1, ht1⟩) ⟨j'.val, by subst h; exact hj'⟩).val := by
            intro r h hj'; subst h; rfl
          rw [← hrw ⟨n - 1 - j'.val, by simp [j']; omega⟩ hteq' (by simp [j']; omega)]
          exact hbound2
        have hcval := Fin.le_iff_val_le_val.mp hcle
        have hjv' : j'.val = n - 1 - (t.val + 1) := rfl
        omega
      have hs2 : asmColSuffix A.1 ⟨t.val + 1, ht1⟩ c = 0 := by
        rcases asmColSuffix_zero_or_one A.1 ⟨t.val + 1, ht1⟩ c with h0 | h1
        · exact h0
        · exfalso; exact hnot_t1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have hstep := asmColSuffix_step A.1 t ht1 c
      omega
    · have hteq2 : t = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hteq2] at hs1 ⊢
      rw [← asmColSuffix_last A.1 (by omega) c, hs1]

/-- **Gog-side Reflection Bijection (Section 2.1 of paper.tex):**
`(n, k, l+1)`-Gog pentagons are in bijection with terminal-bounded reflected `(n, k)`-Gog trapezoids. -/
def gogPentagonEquivReflected {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n) :
    GogPentagon n k (l + 1) ≃ ReflectedGogTrapezoid n k l := by
  have hkn : k ≤ n := by omega
  let e1 : GogPentagon n k (l + 1) ≃ ASMCorner n k l :=
    { toFun := fun g =>
        ⟨(gogTrapezoidEquivASMUpperRight hkn g.1).1,
         (gogTrapezoidEquivASMUpperRight hkn g.1).2,
         (asmCorner_iff_gogPentagon hlk hn (gogTrapezoidEquivASMUpperRight hkn g.1)).mpr (by
           have hsymm : (gogTrapezoidEquivASMUpperRight hkn).symm
               (gogTrapezoidEquivASMUpperRight hkn g.1) = g.1 :=
             (gogTrapezoidEquivASMUpperRight hkn).left_inv g.1
           simpa [hsymm] using g.2)⟩
      invFun := fun A =>
        ⟨(gogTrapezoidEquivASMUpperRight hkn).symm ⟨A.1, A.2.1⟩,
         (asmCorner_iff_gogPentagon hlk hn ⟨A.1, A.2.1⟩).mp A.2.2⟩
      left_inv := fun g => Subtype.ext ((gogTrapezoidEquivASMUpperRight hkn).left_inv g.1)
      right_inv := fun A => Subtype.ext (by
        dsimp only
        have h := (gogTrapezoidEquivASMUpperRight hkn).right_inv ⟨A.1, A.2.1⟩
        exact congrArg Subtype.val h) }
  let e2 : ASMReflected n k l ≃ ReflectedGogTrapezoid n k l :=
    { toFun := fun B =>
        ⟨(gogTrapezoidEquivASMUpperRight hkn).symm ⟨B.1, B.2.1⟩,
         (asmReflected_iff_terminalBounds hlk hn ⟨B.1, B.2.1⟩).mp B.2.2⟩
      invFun := fun g =>
        ⟨(gogTrapezoidEquivASMUpperRight hkn g.1).1,
         (gogTrapezoidEquivASMUpperRight hkn g.1).2,
         (asmReflected_iff_terminalBounds hlk hn (gogTrapezoidEquivASMUpperRight hkn g.1)).mpr (by
           have hsymm : (gogTrapezoidEquivASMUpperRight hkn).symm
               (gogTrapezoidEquivASMUpperRight hkn g.1) = g.1 :=
             (gogTrapezoidEquivASMUpperRight hkn).left_inv g.1
           simpa [hsymm] using g.2)⟩
      left_inv := fun B => Subtype.ext (by
        dsimp only
        have h := (gogTrapezoidEquivASMUpperRight hkn).right_inv ⟨B.1, B.2.1⟩
        exact congrArg Subtype.val h)
      right_inv := fun g => Subtype.ext ((gogTrapezoidEquivASMUpperRight hkn).left_inv g.1) }
  exact e1.trans ((asmCornerEquivReflected n k l).trans e2)

/-! ## Magog Trapezoids and Magog Pentagons -/

/-- Valid cells `(i, c)` of an `(n, k)`-Magog trapezoid in 0-based indices (`i + c < n`). -/
abbrev MagogCell (n k : ℕ) := { p : Fin k × Fin n // p.1.val + p.2.val < n }

/-- Helper constructor for `MagogCell n k`. -/
abbrev mkMagogCell {n k : ℕ} (i c : ℕ) (hi : i < k) (hc : c < n) (hic : i + c < n) : MagogCell n k :=
  ⟨(⟨i, hi⟩, ⟨c, hc⟩), hic⟩

/-- An `(n, k)`-Magog trapezoid (Gangl Def. 2.5, paper.tex Section 1). -/
@[ext]
structure MagogTrapezoid (n k : ℕ) where
  entry : MagogCell n k → ℕ
  pos : ∀ p, 1 ≤ entry p
  row_le : ∀ (i c : ℕ) (hi : i < k) (hc1 : c + 1 < n) (h1 : i + c < n) (h2 : i + (c + 1) < n),
    entry (mkMagogCell i c hi (by omega) h1) ≤ entry (mkMagogCell i (c + 1) hi hc1 h2)
  col_ge : ∀ (i c : ℕ) (hi1 : i + 1 < k) (hc : c < n) (h1 : i + c < n) (h2 : (i + 1) + c < n),
    entry (mkMagogCell (i + 1) c hi1 hc h2) ≤ entry (mkMagogCell i c (by omega) hc h1)
  top_le : ∀ (hk : 0 < k) (c : ℕ) (hc : c < n),
    entry (mkMagogCell 0 c hk hc (by omega)) ≤ c + 1

instance (n k : ℕ) : DecidableEq (MagogTrapezoid n k) := fun m₁ m₂ =>
  decidable_of_iff (m₁.entry = m₂.entry) ⟨MagogTrapezoid.ext, congrArg MagogTrapezoid.entry⟩

lemma magogTrapezoid_le_col_add_one {n k : ℕ} (m : MagogTrapezoid n k) :
    ∀ p : MagogCell n k, m.entry p ≤ p.1.2.val + 1 := by
  intro ⟨⟨⟨i, hi⟩, ⟨c, hc⟩⟩, hic⟩
  simp only
  suffices hgen : ∀ (i : ℕ) (hi : i < k) (hic : i + c < n),
      m.entry (mkMagogCell i c hi hc hic) ≤ c + 1 from hgen i hi hic
  intro i
  induction i with
  | zero =>
    intro hi _
    exact m.top_le hi c hc
  | succ i ih =>
    intro hi hic
    have hstep := m.col_ge i c hi hc (by omega) hic
    have hprev := ih (by omega) (by omega)
    omega

lemma magogTrapezoid_first_col_eq_one {n k : ℕ} (m : MagogTrapezoid n k)
    (i : Fin k) (h0 : 0 < n) (hi : i.val + 0 < n) :
    m.entry ⟨(i, ⟨0, h0⟩), hi⟩ = 1 := by
  have h1 := m.pos ⟨(i, ⟨0, h0⟩), hi⟩
  have h2 := magogTrapezoid_le_col_add_one m ⟨(i, ⟨0, h0⟩), hi⟩
  simp only at h2
  omega

instance instFintypeMagogTrapezoid (n k : ℕ) : Fintype (MagogTrapezoid n k) := by
  let P : (MagogCell n k → Fin (n + 1)) → Prop := fun f =>
    (∀ p, 1 ≤ (f p).val) ∧
    (∀ (i : Fin k) (c : Fin n) (hc1 : c.val + 1 < n) (h1 : i.val + c.val < n)
      (h2 : i.val + (c.val + 1) < n),
      (f (mkMagogCell i.val c.val i.isLt c.isLt h1)).val ≤
      (f (mkMagogCell i.val (c.val + 1) i.isLt hc1 h2)).val) ∧
    (∀ (i : Fin k) (hi1 : i.val + 1 < k) (c : Fin n) (h1 : i.val + c.val < n)
      (h2 : (i.val + 1) + c.val < n),
      (f (mkMagogCell (i.val + 1) c.val hi1 c.isLt h2)).val ≤
      (f (mkMagogCell i.val c.val i.isLt c.isLt h1)).val) ∧
    (∀ (hk : 0 < k) (c : Fin n),
      (f (mkMagogCell 0 c.val hk c.isLt (by omega))).val ≤ c.val + 1)
  haveI : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  refine Fintype.ofEquiv { f : MagogCell n k → Fin (n + 1) // P f } ?_
  refine
    { toFun := fun x =>
        { entry := fun p => (x.1 p).val
          pos := x.2.1
          row_le := fun i c hi hc1 ha hb => x.2.2.1 ⟨i, hi⟩ ⟨c, by omega⟩ hc1 ha hb
          col_ge := fun i c hi1 hc ha hb => x.2.2.2.1 ⟨i, by omega⟩ hi1 ⟨c, hc⟩ ha hb
          top_le := fun hk c hc => x.2.2.2.2 hk ⟨c, hc⟩ }
      invFun := fun m =>
        ⟨fun p => ⟨m.entry p, by
            have := magogTrapezoid_le_col_add_one m p
            have := p.1.2.isLt; omega⟩,
          m.pos,
          fun i c hc1 ha hb => m.row_le i.val c.val i.isLt hc1 ha hb,
          fun i hi1 c ha hb => m.col_ge i.val c.val hi1 c.isLt ha hb,
          fun hk c => m.top_le hk c.val c.isLt⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => Fin.ext rfl)
      right_inv := fun _ => MagogTrapezoid.ext (funext fun _ => rfl) }

/-- Retained cells of an `(n, k, d)`-Magog pentagon (Gangl Def. 2.6):
`i + c < n` and `n + i <= c + d`. -/
abbrev MagogPentagonCell (n k d : ℕ) :=
  { p : Fin k × Fin n // p.1.val + p.2.val < n ∧ n + p.1.val ≤ p.2.val + d }

/-- Helper constructor for `MagogPentagonCell n k d`. -/
abbrev mkMagogPentagonCell {n k d : ℕ} (i c : ℕ) (hi : i < k) (hc : c < n)
    (hic : i + c < n) (hd : n + i ≤ c + d) : MagogPentagonCell n k d :=
  ⟨(⟨i, hi⟩, ⟨c, hc⟩), hic, hd⟩

/-- An `(n, k, d)`-Magog pentagon (Gangl Def. 2.6, paper.tex Section 1). -/
@[ext]
structure MagogPentagon (n k d : ℕ) where
  entry : MagogPentagonCell n k d → ℕ
  pos : ∀ p, 1 ≤ entry p
  row_le : ∀ (i c : ℕ) (hi : i < k) (hc1 : c + 1 < n)
    (h1 : i + c < n) (hd1 : n + i ≤ c + d)
    (h2 : i + (c + 1) < n) (hd2 : n + i ≤ (c + 1) + d),
    entry (mkMagogPentagonCell i c hi (Nat.lt_of_succ_lt hc1) h1 hd1) ≤
    entry (mkMagogPentagonCell i (c + 1) hi hc1 h2 hd2)
  col_ge : ∀ (i c : ℕ) (hi1 : i + 1 < k) (hc : c < n)
    (h1 : i + c < n) (hd1 : n + i ≤ c + d)
    (h2 : (i + 1) + c < n) (hd2 : n + (i + 1) ≤ c + d),
    entry (mkMagogPentagonCell (i + 1) c hi1 hc h2 hd2) ≤
    entry (mkMagogPentagonCell i c (Nat.lt_of_succ_lt hi1) hc h1 hd1)
  top_le : ∀ (hk : 0 < k) (c : ℕ) (hc : c < n) (hd : n + 0 ≤ c + d),
    entry (mkMagogPentagonCell 0 c hk hc (Eq.mpr (congrArg (· < n) (Nat.zero_add c)) hc) hd) ≤ c + 1

instance (n k d : ℕ) : DecidableEq (MagogPentagon n k d) := fun m₁ m₂ =>
  decidable_of_iff (m₁.entry = m₂.entry) ⟨MagogPentagon.ext, congrArg MagogPentagon.entry⟩

lemma magogPentagon_le_col_add_one {n k d : ℕ} (m : MagogPentagon n k d) :
    ∀ p : MagogPentagonCell n k d, m.entry p ≤ p.1.2.val + 1 := by
  intro ⟨⟨⟨i, hi⟩, ⟨c, hc⟩⟩, hic, hd⟩
  simp only
  suffices hgen : ∀ (i : ℕ) (hi : i < k) (hic : i + c < n) (hd : n + i ≤ c + d),
      m.entry (mkMagogPentagonCell i c hi hc hic hd) ≤ c + 1 from hgen i hi hic hd
  intro i
  induction i with
  | zero =>
    intro hi _ hd
    exact m.top_le hi c hc hd
  | succ i ih =>
    intro hi hic hd
    have hstep := m.col_ge i c hi hc (by omega) (by omega) hic hd
    have hprev := ih (by omega) (by omega) (by omega)
    omega

instance instFintypeMagogPentagon (n k d : ℕ) : Fintype (MagogPentagon n k d) := by
  let P : (MagogPentagonCell n k d → Fin (n + 1)) → Prop := fun f =>
    (∀ p, 1 ≤ (f p).val) ∧
    (∀ (i : Fin k) (c : Fin n) (hc1 : c.val + 1 < n)
      (h1 : i.val + c.val < n) (hd1 : n + i.val ≤ c.val + d)
      (h2 : i.val + (c.val + 1) < n) (hd2 : n + i.val ≤ (c.val + 1) + d),
      (f (mkMagogPentagonCell i.val c.val i.isLt c.isLt h1 hd1)).val ≤
      (f (mkMagogPentagonCell i.val (c.val + 1) i.isLt hc1 h2 hd2)).val) ∧
    (∀ (i : Fin k) (hi1 : i.val + 1 < k) (c : Fin n)
      (h1 : i.val + c.val < n) (hd1 : n + i.val ≤ c.val + d)
      (h2 : (i.val + 1) + c.val < n) (hd2 : n + (i.val + 1) ≤ c.val + d),
      (f (mkMagogPentagonCell (i.val + 1) c.val hi1 c.isLt h2 hd2)).val ≤
      (f (mkMagogPentagonCell i.val c.val i.isLt c.isLt h1 hd1)).val) ∧
    (∀ (hk : 0 < k) (c : Fin n) (hd : n + 0 ≤ c.val + d),
      (f (mkMagogPentagonCell 0 c.val hk c.isLt (by omega) hd)).val ≤ c.val + 1)
  haveI : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  refine Fintype.ofEquiv { f : MagogPentagonCell n k d → Fin (n + 1) // P f } ?_
  refine
    { toFun := fun x =>
        { entry := fun p => (x.1 p).val
          pos := x.2.1
          row_le := fun i c hi hc1 ha hd1 hb hd2 => x.2.2.1 ⟨i, hi⟩ ⟨c, by omega⟩ hc1 ha hd1 hb hd2
          col_ge := fun i c hi1 hc ha hd1 hb hd2 => x.2.2.2.1 ⟨i, by omega⟩ hi1 ⟨c, hc⟩ ha hd1 hb hd2
          top_le := fun hk c hc hd => x.2.2.2.2 hk ⟨c, hc⟩ hd }
      invFun := fun m =>
        ⟨fun p => ⟨m.entry p, by
            have := magogPentagon_le_col_add_one m p
            have := p.1.2.isLt; omega⟩,
          m.pos,
          fun i c hc1 ha hd1 hb hd2 => m.row_le i.val c.val i.isLt hc1 ha hd1 hb hd2,
          fun i hi1 c ha hd1 hb hd2 => m.col_ge i.val c.val hi1 c.isLt ha hd1 hb hd2,
          fun hk c hd => m.top_le hk c.val c.isLt hd⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => Fin.ext rfl)
      right_inv := fun _ => MagogPentagon.ext (funext fun _ => rfl) }

/-- Filled `(n, k)`-Magog trapezoids with frozen initial ones `m_{i, c} = 1` for `c < f_i`. -/
abbrev FilledMagogTrapezoid (n k l : ℕ) :=
  { m : MagogTrapezoid n k // ∀ p : MagogCell n k, p.1.2.val < cutoffVec k l p.1.1 → m.entry p = 1 }

/-- **Magog-side Prefix-1 Filling Bijection (Section 2.2 of paper.tex):**
`(n, k, n + k - 2 - l)`-Magog pentagons are in bijection with `FilledMagogTrapezoid n k l`. -/
def magogPentagonEquivFilled {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n) :
    MagogPentagon n k (n + k - 2 - l) ≃ FilledMagogTrapezoid n k l where
  toFun P :=
    ⟨{ entry := fun p =>
         if h : n + p.1.1.val ≤ p.1.2.val + (n + k - 2 - l) then
           P.entry ⟨p.1, p.2, h⟩
         else 1
       pos := fun p => by split_ifs; exact P.pos _; exact le_rfl
       row_le := fun i c hi hc1 h1 h2 => by
         split_ifs with ha hb
         · exact P.row_le i c hi hc1 h1 ha h2 hb
         · simp only at ha hb; omega
         · exact P.pos _
         · exact le_rfl
       col_ge := fun i c hi1 hc h1 h2 => by
         split_ifs with hb ha
         · exact P.col_ge i c hi1 hc h1 ha h2 hb
         · simp only at ha hb; omega
         · exact P.pos _
         · exact le_rfl
       top_le := fun hk c hc => by
         split_ifs with ha
         · exact P.top_le hk c hc ha
         · omega },
     by
       intro p hp
       have hnot : ¬ (n + p.1.1.val ≤ p.1.2.val + (n + k - 2 - l)) := by
         unfold cutoffVec at hp
         split_ifs at hp <;> omega
       simp [hnot]⟩
  invFun M :=
    { entry := fun p => M.1.entry ⟨p.1, p.2.1⟩
      pos := fun p => M.1.pos _
      row_le := fun i c hi hc1 h1 _ h2 _ => M.1.row_le i c hi hc1 h1 h2
      col_ge := fun i c hi1 hc h1 _ h2 _ => M.1.col_ge i c hi1 hc h1 h2
      top_le := fun hk c hc _ => M.1.top_le hk c hc }
  left_inv P := by
    ext ⟨⟨i, c⟩, hic, hdiag⟩
    simp [hdiag]
  right_inv M := by
    apply Subtype.ext
    ext ⟨⟨i, c⟩, hic⟩
    dsimp only
    split_ifs with hdiag
    · rfl
    · by_cases hc0 : c.val = 0
      · have h0 : 0 < n := by omega
        have hcell : (⟨(i, c), hic⟩ : MagogCell n k) = ⟨(i, ⟨0, h0⟩), by simp; omega⟩ := by
          apply Subtype.ext; exact Prod.ext rfl (Fin.ext hc0)
        rw [hcell]
        exact (magogTrapezoid_first_col_eq_one M.1 i h0 (by simp; omega)).symm
      · have hlt : c.val < cutoffVec k l i := by
          unfold cutoffVec
          split_ifs <;> omega
        exact (M.2 ⟨(i, c), hic⟩ hlt).symm

end BehrendGogMagog
