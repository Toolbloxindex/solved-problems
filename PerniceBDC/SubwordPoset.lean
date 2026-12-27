module

public import PerniceBDC.Basic
public import PerniceBDC.Reconstruction
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic

/-!
# Automorphisms of the Subsequence Poset and Fixed-Blocklength Reduction

This file proves:
- Height (length) preservation of every order automorphism of `(List α, List.Sublist)` and of
  the truncated poset `(WordLe α n, List.Sublist)`.
- **Appending separation lemma (`exists_not_sublist_append_replicate`)** and **Upper-set
  characterization (`sublist_iff_upperSet_subset`)** for any alphabet `α` with `[Nontrivial α]`.
- Exact upper-set cardinality formula `card_upperSet_eq`:
  `|{x ∈ α^n : y <+ x}| = ∑_{j = |y|}^n C(n, j) (q - 1)^{n - j}`.
- **Theorem 2:** Complete classification of `IsSublistAut` on `List α` and `IsTruncSublistAut n`
  on `WordLe α n` for all `n ≥ 0` and all `[Nontrivial α]` (including the exact `n = 2`
  enlargement `Sym(α) ⋉ (Z/2Z)^{C(q, 2)}` for `q ≥ 3` and the collapse to `Sym(α) × Z/2Z`
  for all `n ≥ 3`).
-/

@[expose] public section

namespace PerniceBDC

open scoped BigOperators

/-- Order-automorphism predicate on the full subsequence poset `(List α, List.Sublist)`. -/
def IsSublistAut {α : Type*} (k : Equiv.Perm (List α)) : Prop :=
  ∀ x y : List α, List.Sublist x y ↔ List.Sublist (k x) (k y)

/-- Order-automorphism predicate on the truncated subsequence poset `(WordLe α n, List.Sublist)`. -/
def IsTruncSublistAut {α : Type*} (n : ℕ) (k : Equiv.Perm (WordLe α n)) : Prop :=
  ∀ x y : WordLe α n, List.Sublist x.1 y.1 ↔ List.Sublist (k x).1 (k y).1

lemma isSublistAut_symm {α : Type*} {k : Equiv.Perm (List α)} (hk : IsSublistAut k) :
    IsSublistAut k.symm := by
  intro x y
  have h := hk (k.symm x) (k.symm y)
  simpa using h.symm

lemma isSublistAut_mul {α : Type*} {k₁ k₂ : Equiv.Perm (List α)}
    (h1 : IsSublistAut k₁) (h2 : IsSublistAut k₂) : IsSublistAut (k₁ * k₂) := by
  intro x y
  exact (h2 x y).trans (h1 (k₂ x) (k₂ y))

lemma isTruncSublistAut_symm {α : Type*} {n : ℕ} {k : Equiv.Perm (WordLe α n)}
    (hk : IsTruncSublistAut n k) : IsTruncSublistAut n k.symm := by
  intro x y
  have h := hk (k.symm x) (k.symm y)
  simpa using h.symm

lemma isTruncSublistAut_mul {α : Type*} {n : ℕ} {k₁ k₂ : Equiv.Perm (WordLe α n)}
    (h1 : IsTruncSublistAut n k₁) (h2 : IsTruncSublistAut n k₂) :
    IsTruncSublistAut n (k₁ * k₂) := by
  intro x y
  exact (h2 x y).trans (h1 (k₂ x) (k₂ y))

lemma sublist_map_iff {α : Type*} (σ : Equiv.Perm α) (x y : List α) :
    List.Sublist (x.map σ) (y.map σ) ↔ List.Sublist x y := by
  constructor
  · intro h
    have h' := List.Sublist.map σ.symm h
    simpa [List.map_map] using h'
  · exact List.Sublist.map σ

lemma isSublistAut_qaryCanonical {α : Type*} (σ : Equiv.Perm α) (r : Bool) :
    IsSublistAut (qaryCanonical σ r) := by
  intro x y
  rw [qaryCanonical_apply, qaryCanonical_apply]
  cases r
  · simp [sublist_map_iff]
  · simp [List.reverse_sublist, sublist_map_iff]

/-- Restriction of a length-preserving permutation on `List α` to `WordLe α n`. -/
def restrictPermLe {α : Type*} (n : ℕ) (g : Equiv.Perm (List α))
    (hlen : ∀ x, (g x).length = x.length) : Equiv.Perm (WordLe α n) where
  toFun x := ⟨g x.1, by rw [hlen]; exact x.2⟩
  invFun x := ⟨g.symm x.1, by
    have := hlen (g.symm x.1)
    rw [g.apply_symm_apply] at this
    rw [← this]; exact x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)

/-- Canonical `q`-ary symmetry restricted to `WordLe α n`. -/
def qaryCanonicalLe {α : Type*} (n : ℕ) (σ : Equiv.Perm α) (r : Bool) :
    Equiv.Perm (WordLe α n) :=
  restrictPermLe n (qaryCanonical σ r) (qaryCanonical_length σ r)

lemma isTruncSublistAut_qaryCanonicalLe {α : Type*} (n : ℕ) (σ : Equiv.Perm α) (r : Bool) :
    IsTruncSublistAut n (qaryCanonicalLe n σ r) := by
  intro x y
  exact isSublistAut_qaryCanonical σ r x.1 y.1

/-! ### Length Preservation via Strict Sublist Chains -/

private lemma strict_chain_length_le {α : Type*} :
    ∀ (r : ℕ) (f : Fin (r + 1) → List α),
      (∀ i : Fin r, List.Sublist (f i.castSucc) (f i.succ) ∧ f i.castSucc ≠ f i.succ) →
      r ≤ (f (Fin.last r)).length := by
  intro r
  induction r with
  | zero => intro _ _; exact Nat.zero_le _
  | succ m ih =>
    intro f hf
    have hm : m ≤ (f (Fin.last m).castSucc).length := by
      refine ih (fun i => f i.castSucc) (fun i => ?_)
      exact hf i.castSucc
    have hstep := hf (Fin.last m)
    have hle : (f (Fin.last m).castSucc).length ≤ (f (Fin.last (m + 1))).length :=
      hstep.1.length_le
    have hne : (f (Fin.last m).castSucc).length ≠ (f (Fin.last (m + 1))).length := by
      intro heq
      exact hstep.2 (hstep.1.eq_of_length heq)
    omega

private lemma take_strict_chain {α : Type*} (x : List α) (i : Fin x.length) :
    List.Sublist (x.take i.1) (x.take (i.1 + 1)) ∧ x.take i.1 ≠ x.take (i.1 + 1) := by
  constructor
  · exact (List.take_prefix_take_left (Nat.le_succ i.1)).sublist
  · intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_take] at hlen
    omega

lemma isSublistAut_length {α : Type*} {k : Equiv.Perm (List α)}
    (hk : IsSublistAut k) (x : List α) : (k x).length = x.length := by
  have hge : ∀ (k' : Equiv.Perm (List α)), IsSublistAut k' → ∀ w : List α,
      w.length ≤ (k' w).length := by
    intro k' hk' w
    let f : Fin (w.length + 1) → List α := fun i => k' (w.take i.1)
    have hchain : ∀ i : Fin w.length,
        List.Sublist (f i.castSucc) (f i.succ) ∧ f i.castSucc ≠ f i.succ := by
      intro i
      rcases take_strict_chain w i with ⟨hsub, hne⟩
      exact ⟨(hk' _ _).mp hsub, fun h => hne (k'.injective h)⟩
    have hlen := strict_chain_length_le w.length f hchain
    simpa [f, List.take_length] using hlen
  have h1 := hge k hk x
  have h2 := hge k.symm (isSublistAut_symm hk) (k x)
  simp only [Equiv.symm_apply_apply] at h2
  omega

lemma isTruncSublistAut_length {α : Type*} {n : ℕ} {k : Equiv.Perm (WordLe α n)}
    (hk : IsTruncSublistAut n k) (x : WordLe α n) : (k x).1.length = x.1.length := by
  have htake_le : ∀ (w : WordLe α n) (j : ℕ), (w.1.take j).length ≤ n := by
    intro w j
    have := w.2
    rw [List.length_take]
    omega
  have hge : ∀ (k' : Equiv.Perm (WordLe α n)), IsTruncSublistAut n k' → ∀ w : WordLe α n,
      w.1.length ≤ (k' w).1.length := by
    intro k' hk' w
    let f : Fin (w.1.length + 1) → List α := fun i =>
      (k' ⟨w.1.take i.1, htake_le w i.1⟩).1
    have hchain : ∀ i : Fin w.1.length,
        List.Sublist (f i.castSucc) (f i.succ) ∧ f i.castSucc ≠ f i.succ := by
      intro i
      rcases take_strict_chain w.1 i with ⟨hsub, hne⟩
      constructor
      · exact (hk' ⟨w.1.take i.1, htake_le w i.1⟩ ⟨w.1.take (i.1 + 1), htake_le w (i.1 + 1)⟩).mp hsub
      · intro h
        have hsub' : (⟨w.1.take i.1, htake_le w i.1⟩ : WordLe α n) =
            ⟨w.1.take (i.1 + 1), htake_le w (i.1 + 1)⟩ :=
          k'.injective (Subtype.ext h)
        exact hne (congrArg Subtype.val hsub')
    have hlen := strict_chain_length_le w.1.length f hchain
    have hlast : (⟨w.1.take w.1.length, htake_le w w.1.length⟩ : WordLe α n) = w :=
      Subtype.ext List.take_length
    simpa [f, hlast] using hlen
  have h1 := hge k hk x
  have h2 := hge k.symm (isTruncSublistAut_symm hk) (k x)
  simp only [Equiv.symm_apply_apply] at h2
  omega

/-! ### Appending Separation Lemma and Upper-Set Characterization -/

lemma sublist_cons_same_iff {α : Type*} (a : α) (ys zs : List α) :
    List.Sublist (a :: ys) (a :: zs) ↔ List.Sublist ys zs := by
  constructor
  · intro h
    cases h with
    | cons _ h' => exact List.Sublist.trans (List.sublist_cons_self a ys) h'
    | cons_cons _ h' => exact h'
  · exact List.Sublist.cons_cons a

lemma sublist_cons_ne_iff {α : Type*} {a b : α} (hab : a ≠ b) (ys zs : List α) :
    List.Sublist (b :: ys) (a :: zs) ↔ List.Sublist (b :: ys) zs := by
  constructor
  · intro h
    cases h with
    | cons _ h' => exact h'
    | cons_cons _ _ => exact absurd rfl hab
  · exact List.Sublist.cons a

/-- **Appending Separation Lemma:** Over any nontrivial alphabet `α`, if `y` is not a
subsequence of `z`, then there is a symbol `c ∈ α` such that `y` is not a subsequence of
`z ++ c^t` for any `t : ℕ`. -/
theorem exists_not_sublist_append_replicate {α : Type*} [Nontrivial α]
    (y z : List α) (h : ¬ List.Sublist y z) :
    ∃ c : α, ∀ t : ℕ, ¬ List.Sublist y (z ++ List.replicate t c) := by
  induction z generalizing y with
  | nil =>
    cases y with
    | nil => exact absurd (List.nil_sublist []) h
    | cons b ys =>
      obtain ⟨c, hc⟩ := exists_ne b
      refine ⟨c, fun t hsub => ?_⟩
      simp only [List.nil_append] at hsub
      have hbmem : b ∈ List.replicate t c := hsub.subset (List.mem_cons_self)
      exact hc (List.eq_of_mem_replicate hbmem).symm
  | cons a zs ih =>
    cases y with
    | nil => exact absurd (List.nil_sublist _) h
    | cons b ys =>
      by_cases hab : a = b
      · subst hab
        have h' : ¬ List.Sublist ys zs := fun hs => h (List.Sublist.cons_cons a hs)
        rcases ih ys h' with ⟨c, hc⟩
        refine ⟨c, fun t hsub => ?_⟩
        rw [List.cons_append, sublist_cons_same_iff] at hsub
        exact hc t hsub
      · have h' : ¬ List.Sublist (b :: ys) zs := fun hs => h (List.Sublist.cons a hs)
        rcases ih (b :: ys) h' with ⟨c, hc⟩
        refine ⟨c, fun t hsub => ?_⟩
        rw [List.cons_append, sublist_cons_ne_iff hab] at hsub
        exact hc t hsub

/-- **Upper-Set Characterization:** Over any nontrivial alphabet `α` and for every `n : ℕ`,
two words `y, z ∈ α^{≤ n}` satisfy `y <+ z` if and only if every length-`n` supersequence
of `z` is also a supersequence of `y`. -/
theorem sublist_iff_upperSet_subset {α : Type*} [Nontrivial α] (n : ℕ) (y z : WordLe α n) :
    List.Sublist y.1 z.1 ↔ ∀ x : Word α n, List.Sublist z.1 x.1 → List.Sublist y.1 x.1 := by
  constructor
  · intro hyz x hzx
    exact List.Sublist.trans hyz hzx
  · intro hU
    by_contra hnot
    rcases exists_not_sublist_append_replicate y.1 z.1 hnot with ⟨c, hc⟩
    let x : Word α n := ⟨z.1 ++ List.replicate (n - z.1.length) c, by
      simp only [List.length_append, List.length_replicate]
      have := z.2
      omega⟩
    have hzx : List.Sublist z.1 x.1 := List.sublist_append_left z.1 _
    exact hc (n - z.1.length) (hU x hzx)

/-! ### Exact Upper-Set Cardinality Identity -/

/-- Closed-form binomial count `∑_{j = m}^n C(n, j) (q - 1)^{n - j}`. -/
def upperCount (q n m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc m n, Nat.choose n j * (q - 1) ^ (n - j)

private lemma upperCount_zero_right {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    upperCount q n 0 = q ^ n := by
  unfold upperCount
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext j; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]; omega
  rw [hIcc]
  have hbin := add_pow (1 : ℕ) (q - 1) n
  have hqeq : 1 + (q - 1) = q := by omega
  rw [hqeq] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Nat.mul_comm]

private lemma upperCount_succ_succ (q n m : ℕ) :
    upperCount q (n + 1) (m + 1) =
      upperCount q n m + (q - 1) * upperCount q n (m + 1) := by
  unfold upperCount
  have h1 : ∑ j ∈ Finset.Icc (m + 1) (n + 1),
      Nat.choose (n + 1) j * (q - 1) ^ (n + 1 - j) =
      (∑ j ∈ Finset.Icc (m + 1) (n + 1), Nat.choose n (j - 1) * (q - 1) ^ (n + 1 - j)) +
      (∑ j ∈ Finset.Icc (m + 1) (n + 1), Nat.choose n j * (q - 1) ^ (n + 1 - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := by
      simp only [Finset.mem_Icc] at hj; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.choose_succ_succ, Nat.succ_sub_one, add_mul]
  rw [h1]
  congr 1
  · -- Shift `j = k + 1` in first sum
    refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k + 1, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hsub : n + 1 - j = n - (j - 1) := by omega
      rw [hsub]
  · -- Drop `j = n + 1` (where `choose n (n + 1) = 0`) and pull out factor `(q - 1)`
    rw [Finset.mul_sum]
    by_cases hmn : m ≤ n
    · have hsplit : Finset.Icc (m + 1) (n + 1) = insert (n + 1) (Finset.Icc (m + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc (m + 1) n := by
        rw [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        zero_mul, zero_add]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      have hexp : n + 1 - j = (n - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · have hemp1 : Finset.Icc (m + 1) (n + 1) = ∅ := by
        ext j
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      have hemp2 : Finset.Icc (m + 1) n = ∅ := by
        ext j
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp1, hemp2]
      simp

/-- `Fintype` equivalence `Word α n ≃ (Fin n → α)`. -/
def wordEquivFinFun (α : Type*) (n : ℕ) : Word α n ≃ (Fin n → α) where
  toFun x := fun i => x.1.get (i.cast x.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv x := Subtype.ext
    (List.ext_getElem (List.length_ofFn.trans x.2.symm) fun _ h1 _ => List.getElem_ofFn h1)
  right_inv f := funext fun i => List.getElem_ofFn (i := i.1) (f := f) (List.length_ofFn.symm ▸ i.2)

instance instFintypeWord (α : Type*) [Fintype α] (n : ℕ) : Fintype (Word α n) :=
  Fintype.ofEquiv (Fin n → α) (wordEquivFinFun α n).symm

/-- Exact upper-set cardinality identity: for any finite nonempty alphabet `α` of size `q`,
the number of length-`n` words containing `y` as a subsequence depends only on `|y|` and equals
`∑_{j = |y|}^n C(n, j) (q - 1)^{n - j}`. -/
theorem card_upperSet_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (y : List α) :
    (Finset.univ.filter (fun x : Word α n => List.Sublist y x.1)).card =
      upperCount (Fintype.card α) n y.length := by
  induction n generalizing y with
  | zero =>
    cases y with
    | nil =>
      have huniv : Finset.univ.filter (fun x : Word α 0 => List.Sublist [] x.1) = Finset.univ := by
        ext x; simp
      rw [huniv, Finset.card_univ, Fintype.card_congr (wordEquivFinFun α 0)]
      simp [upperCount]
    | cons a ys =>
      have hemp : Finset.univ.filter (fun x : Word α 0 => List.Sublist (a :: ys) x.1) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hsub
        have hlen := hsub.length_le
        rw [x.2] at hlen
        simp at hlen
      rw [hemp, Finset.card_empty]
      simp [upperCount]
  | succ n ih =>
    cases y with
    | nil =>
      have huniv : Finset.univ.filter (fun x : Word α (n + 1) => List.Sublist [] x.1) = Finset.univ := by
        ext x; simp
      rw [huniv, Finset.card_univ, Fintype.card_congr (wordEquivFinFun α (n + 1)),
        Fintype.card_fun, Fintype.card_fin]
      exact (upperCount_zero_right Fintype.card_pos (n + 1)).symm
    | cons a ys =>
      -- Decompose `Word α (n + 1)` into `α × Word α n` via head/tail
      let e : Word α (n + 1) ≃ α × Word α n :=
        { toFun := fun x =>
            match hx : x.1 with
            | [] =>
              have h0 : 0 = n + 1 := by
                have := x.2; rw [hx] at this; exact this
              absurd h0 (Nat.zero_ne_add_one n)
            | b :: xs => (b, ⟨xs, by have := x.2; rw [hx, List.length_cons] at this; omega⟩)
          invFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
          left_inv := fun ⟨l, hl⟩ => by
            cases l with
            | nil => simp at hl
            | cons b xs => rfl
          right_inv := fun ⟨b, ⟨xs, hxs⟩⟩ => rfl }
      have hcard :
          (Finset.univ.filter (fun x : Word α (n + 1) => List.Sublist (a :: ys) x.1)).card =
          (Finset.univ.filter (fun p : α × Word α n => List.Sublist (a :: ys) (p.1 :: p.2.1))).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have heq : (e x).1 :: (e x).2.1 = x.1 := congrArg Subtype.val (e.left_inv x)
          rwa [heq]
        · intro x₁ _ x₂ _ h
          exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.right_inv p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
      have hterm : ∀ b : α,
          (∑ xs : Word α n, if List.Sublist (a :: ys) (b :: xs.1) then 1 else 0) =
          if b = a then upperCount (Fintype.card α) n ys.length
          else upperCount (Fintype.card α) n (ys.length + 1) := by
        intro b
        rw [← Finset.card_filter]
        by_cases hba : b = a
        · subst hba
          simp only [ite_true]
          have hf : Finset.univ.filter (fun xs : Word α n => List.Sublist (b :: ys) (b :: xs.1)) =
              Finset.univ.filter (fun xs : Word α n => List.Sublist ys xs.1) := by
            ext xs; simp
          rw [hf, ih ys]
        · simp only [hba, ite_false]
          have hf : Finset.univ.filter (fun xs : Word α n => List.Sublist (a :: ys) (b :: xs.1)) =
              Finset.univ.filter (fun xs : Word α n => List.Sublist (a :: ys) xs.1) := by
            ext xs; simp [sublist_cons_ne_iff hba]
          rw [hf, ih (a :: ys), List.length_cons]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hca : (Finset.univ.filter (fun b : α => b = a)).card = 1 := by
        have : Finset.univ.filter (fun b : α => b = a) = {a} := by ext b; simp
        rw [this, Finset.card_singleton]
      have hcne : (Finset.univ.filter (fun b : α => ¬ b = a)).card = Fintype.card α - 1 := by
        have : Finset.univ.filter (fun b : α => ¬ b = a) = Finset.univ.erase a := by
          ext b; simp [and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      rw [hca, hcne, one_mul, List.length_cons, upperCount_succ_succ]

/-! ### Classification of `IsTruncSublistAut` and `IsSublistAut` (Theorem 2) -/

private lemma isTruncSublistAut_del1Set_iff {α : Type*} {n : ℕ}
    {k : Equiv.Perm (WordLe α n)} (hk : IsTruncSublistAut n k)
    (x u : WordLe α n) :
    u.1 ∈ del1Set x.1 ↔ (k u).1 ∈ del1Set (k x).1 := by
  simp only [del1Set, Set.mem_ofPred_eq, isTruncSublistAut_length hk]
  exact and_congr_right fun _ => hk u x

/-- If `k ∈ Aut(α^{≤ n}, <+)` fixes every word of length at most `2`, then `k = 1`. -/
lemma isTruncSublistAut_eq_one_of_fix_le_two {α : Type*} {n : ℕ}
    {k : Equiv.Perm (WordLe α n)} (hk : IsTruncSublistAut n k)
    (hfix : ∀ x : WordLe α n, x.1.length ≤ 2 → k x = x) :
    k = 1 := by
  have hbyLen : ∀ m : ℕ, ∀ x : WordLe α n, x.1.length = m → k x = x := by
    intro m
    induction m with
    | zero => intro x hx; exact hfix x (by omega)
    | succ m ih =>
      intro x hx
      by_cases hm : m + 1 ≤ 2
      · exact hfix x (by omega)
      · apply Subtype.ext
        have hklen_x : (k x).1.length = m + 1 := by
          rw [isTruncSublistAut_length hk x, hx]
        refine del1Set_injective (isTruncSublistAut_length hk x) (by omega) ?_
        ext u
        constructor
        · intro hu
          have hulen : u.length ≤ n := by
            have h1 := hu.1
            have h2 := x.2
            omega
          let uLe : WordLe α n := ⟨u, hulen⟩
          have hu' : (k.symm uLe).1 ∈ del1Set x.1 := by
            have h := (isTruncSublistAut_del1Set_iff hk x (k.symm uLe)).mpr
            rw [Equiv.apply_symm_apply] at h
            exact h hu
          have hklen : (k.symm uLe).1.length = m := by
            have h1 := hu'.1
            omega
          have hfixu := ih (k.symm uLe) hklen
          have heq : (k.symm uLe).1 = u := by
            have h := congrArg Subtype.val hfixu
            rw [Equiv.apply_symm_apply] at h
            exact h.symm
          rwa [← heq]
        · intro hu
          have hulen : u.length ≤ n := by
            have h1 := hu.1; have h2 := x.2; omega
          let uLe : WordLe α n := ⟨u, hulen⟩
          have huLenEq : uLe.1.length = m := by
            change u.length = m
            have h1 := hu.1
            omega
          have hfixu : k uLe = uLe := ih uLe huLenEq
          have h := (isTruncSublistAut_del1Set_iff hk x uLe).mp hu
          rwa [hfixu] at h
  exact Equiv.ext fun x => hbyLen x.1.length x rfl

private lemma del1Set_pair {α : Type*} (a b : α) :
    del1Set [a, b] = {[b], [a]} := by
  rw [del1Set_cons, del1Set_singleton]
  ext u
  simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]

private lemma isTruncSublistAut_fix_len2_cases {α : Type*} {n : ℕ}
    {k : Equiv.Perm (WordLe α n)} (hk : IsTruncSublistAut n k) (hn : 2 ≤ n)
    (h1 : ∀ a : α, (k ⟨[a], by simp; omega⟩).1 = [a]) :
    (∀ a : α, (k ⟨[a, a], by simp; omega⟩).1 = [a, a]) ∧
    (∀ a b : α, (k ⟨[a, b], by simp; omega⟩).1 = [a, b] ∨
                (k ⟨[a, b], by simp; omega⟩).1 = [b, a]) := by
  have hpair : ∀ a b : α,
      del1Set (k ⟨[a, b], by simp; omega⟩).1 = {[b], [a]} := by
    intro a b
    let x : WordLe α n := ⟨[a, b], by simp; omega⟩
    have hxlen : (k x).1.length = 2 := by
      have := isTruncSublistAut_length hk x; simpa [x] using this
    ext u
    constructor
    · intro hu
      have hulen : u.length = 1 := by
        have h1 := hu.1
        rw [hxlen] at h1
        omega
      cases u with
      | nil => simp at hulen
      | cons c cs =>
        cases cs with
        | cons _ _ => simp at hulen
        | nil =>
          let cLe : WordLe α n := ⟨[c], by simp; omega⟩
          have hkc : k cLe = cLe := Subtype.ext (h1 c)
          have hpre : cLe.1 ∈ del1Set x.1 :=
            (isTruncSublistAut_del1Set_iff hk x cLe).mpr (by simpa [hkc, cLe] using hu)
          simpa [x, del1Set_pair, cLe] using hpre
    · intro hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · let bLe : WordLe α n := ⟨[b], by simp; omega⟩
        have hkb : k bLe = bLe := Subtype.ext (h1 b)
        have hpre : bLe.1 ∈ del1Set x.1 := by simp [x, del1Set_pair, bLe]
        simpa [hkb, bLe] using (isTruncSublistAut_del1Set_iff hk x bLe).mp hpre
      · let aLe : WordLe α n := ⟨[a], by simp; omega⟩
        have hka : k aLe = aLe := Subtype.ext (h1 a)
        have hpre : aLe.1 ∈ del1Set x.1 := by simp [x, del1Set_pair, aLe]
        simpa [hka, aLe] using (isTruncSublistAut_del1Set_iff hk x aLe).mp hpre
  constructor
  · intro a
    have hlen : (k ⟨[a, a], by simp; omega⟩).1.length = 2 := by
      have := isTruncSublistAut_length hk ⟨[a, a], by simp; omega⟩; simpa using this
    cases hw : (k ⟨[a, a], by simp; omega⟩).1 with
    | nil => simp [hw] at hlen
    | cons u₁ ur =>
      cases ur with
      | nil => simp [hw] at hlen
      | cons u₂ ur2 =>
        cases ur2 with
        | cons _ _ => simp [hw] at hlen
        | nil =>
          have hd := hpair a a
          rw [hw, del1Set_pair] at hd
          have hu1 : [u₁] ∈ ({[a], [a]} : Set (List α)) := by rw [← hd]; simp
          have hu2 : [u₂] ∈ ({[a], [a]} : Set (List α)) := by rw [← hd]; simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, and_true,
            or_self] at hu1 hu2
          rw [hu1, hu2]
  · intro a b
    have hlen : (k ⟨[a, b], by simp; omega⟩).1.length = 2 := by
      have := isTruncSublistAut_length hk ⟨[a, b], by simp; omega⟩; simpa using this
    cases hw : (k ⟨[a, b], by simp; omega⟩).1 with
    | nil => simp [hw] at hlen
    | cons u₁ ur =>
      cases ur with
      | nil => simp [hw] at hlen
      | cons u₂ ur2 =>
        cases ur2 with
        | cons _ _ => simp [hw] at hlen
        | nil =>
          have hd := hpair a b
          rw [hw, del1Set_pair] at hd
          by_cases hab : a = b
          · subst hab
            have hu1 : [u₁] ∈ ({[a], [a]} : Set (List α)) := by rw [← hd]; simp
            have hu2 : [u₂] ∈ ({[a], [a]} : Set (List α)) := by rw [← hd]; simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, and_true,
              or_self] at hu1 hu2
            left; rw [hu1, hu2]
          · have ha_mem : [a] ∈ ({[u₂], [u₁]} : Set (List α)) := by rw [hd]; simp
            have hb_mem : [b] ∈ ({[u₂], [u₁]} : Set (List α)) := by rw [hd]; simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq,
              and_true] at ha_mem hb_mem
            rcases ha_mem with rfl | rfl
            · rcases hb_mem with hba | rfl
              · exact absurd hba.symm hab
              · right; rfl
            · rcases hb_mem with rfl | hba
              · left; rfl
              · exact absurd hba.symm hab

/-- No 3-letter word can have 1-deletion set containing three words with pairwise distinct
first letters (since every word in `del1Set [u₁, u₂, u₃]` starts with `u₁` or `u₂`). -/
private lemma no_three_distinct_heads {α : Type*} (u : List α) (hu : u.length = 3)
    {x₁ x₂ x₃ y₁ y₂ y₃ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hm1 : [x₁, y₁] ∈ del1Set u) (hm2 : [x₂, y₂] ∈ del1Set u) (hm3 : [x₃, y₃] ∈ del1Set u) :
    False := by
  cases u with
  | nil => simp at hu
  | cons u₁ ur =>
    cases ur with
    | nil => simp at hu
    | cons u₂ ur2 =>
      cases ur2 with
      | nil => simp at hu
      | cons u₃ ur3 =>
        cases ur3 with
        | cons _ _ => simp at hu
        | nil =>
          have hhead : ∀ x y : α, [x, y] ∈ del1Set [u₁, u₂, u₃] → x = u₁ ∨ x = u₂ := by
            intro x y hm
            rw [del1Set_cons, del1Set_cons, del1Set_singleton] at hm
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
              List.cons.injEq, and_true] at hm
            rcases hm with ⟨rfl, _⟩ | ⟨_, (rfl | ⟨_, rfl, rfl⟩), ⟨rfl, _⟩⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
          rcases hhead x₁ y₁ hm1 with h1 | h1 <;>
          rcases hhead x₂ y₂ hm2 with h2 | h2 <;>
          rcases hhead x₃ y₃ hm3 with h3 | h3 <;>
          first
          | exact h12 (h1.trans h2.symm)
          | exact h13 (h1.trans h3.symm)
          | exact h23 (h2.trans h3.symm)

lemma truncAut_singleton_exists {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {k : Equiv.Perm (WordLe α n)} (hk : IsTruncSublistAut n k) (a : α) :
    ∃ b : α, (k ⟨[a], by simp; omega⟩).1 = [b] := by
  have hlen : (k ⟨[a], by simp; omega⟩).1.length = 1 := by
    have := isTruncSublistAut_length hk ⟨[a], by simp; omega⟩; simpa using this
  cases hw : (k ⟨[a], by simp; omega⟩).1 with
  | nil => simp [hw] at hlen
  | cons b bs =>
    cases bs with
    | cons _ _ => simp [hw] at hlen
    | nil => exact ⟨b, rfl⟩

/-- Extract the underlying alphabet permutation `σ : Equiv.Perm α` from any `k ∈ Aut(α^{≤ n}, <+)`
for `1 ≤ n`. -/
noncomputable def truncAutLetterPerm {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (k : Equiv.Perm (WordLe α n)) (hk : IsTruncSublistAut n k) : Equiv.Perm α where
  toFun a := Classical.choose (truncAut_singleton_exists hn hk a)
  invFun b := Classical.choose (truncAut_singleton_exists hn (isTruncSublistAut_symm hk) b)
  left_inv a := by
    let b := Classical.choose (truncAut_singleton_exists hn hk a)
    let c := Classical.choose (truncAut_singleton_exists hn (isTruncSublistAut_symm hk) b)
    have h1 : (k ⟨[a], by simp; omega⟩).1 = [b] :=
      Classical.choose_spec (truncAut_singleton_exists hn hk a)
    have h2 : (k.symm ⟨[b], by simp; omega⟩).1 = [c] :=
      Classical.choose_spec (truncAut_singleton_exists hn (isTruncSublistAut_symm hk) b)
    have heq : (⟨[b], by simp; omega⟩ : WordLe α n) = k ⟨[a], by simp; omega⟩ :=
      Subtype.ext h1.symm
    have h3 : (k.symm ⟨[b], by simp; omega⟩).1 = [a] := by
      rw [heq, Equiv.symm_apply_apply]
    have hc : [c] = [a] := h2.symm.trans h3
    simpa using hc
  right_inv b := by
    let a := Classical.choose (truncAut_singleton_exists hn (isTruncSublistAut_symm hk) b)
    let c := Classical.choose (truncAut_singleton_exists hn hk a)
    have h1 : (k.symm ⟨[b], by simp; omega⟩).1 = [a] :=
      Classical.choose_spec (truncAut_singleton_exists hn (isTruncSublistAut_symm hk) b)
    have h2 : (k ⟨[a], by simp; omega⟩).1 = [c] :=
      Classical.choose_spec (truncAut_singleton_exists hn hk a)
    have heq : (⟨[a], by simp; omega⟩ : WordLe α n) = k.symm ⟨[b], by simp; omega⟩ :=
      Subtype.ext h1.symm
    have h3 : (k ⟨[a], by simp; omega⟩).1 = [b] := by
      rw [heq, Equiv.apply_symm_apply]
    have hc : [c] = [b] := h2.symm.trans h3
    simpa using hc

lemma truncAutLetterPerm_spec {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {k : Equiv.Perm (WordLe α n)} (hk : IsTruncSublistAut n k) (a : α) :
    (k ⟨[a], by simp; omega⟩).1 = [truncAutLetterPerm hn k hk a] :=
  Classical.choose_spec (truncAut_singleton_exists hn hk a)

/-- **Theorem 2(b) (Binary `n ≥ 2`):** For `α = Bool` and EVERY `n ≥ 2`, every order
automorphism of `(WordLe Bool n, List.Sublist)` belongs to the Klein four-group `V_4`. -/
theorem isTruncSublistAut_bool_classification {n : ℕ} (hn : 2 ≤ n)
    {k : Equiv.Perm (WordLe Bool n)} (hk : IsTruncSublistAut n k) :
    ∃ f r : Bool, k = qaryCanonicalLe n (if f then boolFlip else 1) r := by
  let σ : Equiv.Perm Bool := truncAutLetterPerm (by omega) k hk
  have hσ : σ = 1 ∨ σ = boolFlip := by
    cases h0 : σ false with
    | false =>
      left
      ext b
      cases b with
      | false => exact h0
      | true =>
        cases h1 : σ true with
        | true => rfl
        | false =>
          have : true = false := σ.injective (h1.trans h0.symm)
          cases this
    | true =>
      right
      ext b
      cases b with
      | false => exact h0
      | true =>
        cases h1 : σ true with
        | false => rfl
        | true =>
          have : true = false := σ.injective (h1.trans h0.symm)
          cases this
  let f : Bool := σ false
  have hf_eq : σ = (if f then boolFlip else 1) := by
    rcases hσ with h | h
    · simp [f, h]
    · simp [f, h, boolFlip]
  let k₁ : Equiv.Perm (WordLe Bool n) := (qaryCanonicalLe n σ false).symm * k
  have hk₁ : IsTruncSublistAut n k₁ :=
    isTruncSublistAut_mul (isTruncSublistAut_symm (isTruncSublistAut_qaryCanonicalLe n σ false)) hk
  have hfix1 : ∀ a : Bool, (k₁ ⟨[a], by simp; omega⟩).1 = [a] := by
    intro a
    change (((k ⟨[a], by simp; omega⟩).1).map σ.symm) = [a]
    rw [truncAutLetterPerm_spec (by omega) hk a]
    simp [σ]
  have hcases := isTruncSublistAut_fix_len2_cases hk₁ hn hfix1
  rcases hcases.2 false true with h01 | h01
  · refine ⟨f, false, ?_⟩
    have hfix2 : ∀ x : WordLe Bool n, x.1.length ≤ 2 → k₁ x = x := by
      intro ⟨l, hl⟩ hl2
      cases l with
      | nil =>
        apply Subtype.ext
        have := isTruncSublistAut_length hk₁ ⟨[], hl⟩
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      | cons a lr =>
        cases lr with
        | nil => exact Subtype.ext (hfix1 a)
        | cons b lr2 =>
          cases lr2 with
          | cons _ _ => simp at hl2
          | nil =>
            apply Subtype.ext
            cases a <;> cases b
            · exact hcases.1 false
            · exact h01
            · rcases hcases.2 true false with h10 | h10
              · exact h10
              · exfalso
                have heq : (⟨[true, false], hl⟩ : WordLe Bool n) = ⟨[false, true], by simp; omega⟩ :=
                  k₁.injective (Subtype.ext (h10.trans h01.symm))
                have := congrArg Subtype.val heq
                simp at this
            · exact hcases.1 true
    have hk₁_one : k₁ = 1 := isTruncSublistAut_eq_one_of_fix_le_two hk₁ hfix2
    have hk_eq : k = qaryCanonicalLe n σ false := by
      calc k = qaryCanonicalLe n σ false * k₁ := by
            exact Equiv.ext fun x => by simp [k₁]
        _ = qaryCanonicalLe n σ false := by rw [hk₁_one, mul_one]
    simpa [hf_eq] using hk_eq
  · refine ⟨f, true, ?_⟩
    let k₂ : Equiv.Perm (WordLe Bool n) := (qaryCanonicalLe n 1 true).symm * k₁
    have hk₂ : IsTruncSublistAut n k₂ :=
      isTruncSublistAut_mul (isTruncSublistAut_symm (isTruncSublistAut_qaryCanonicalLe n 1 true)) hk₁
    have hrev_symm : ∀ w : WordLe Bool n, (k₂ w).1 = (k₁ w).1.reverse := by
      intro w
      change ((qaryCanonical (1 : Equiv.Perm Bool) true).symm (k₁ w).1) = (k₁ w).1.reverse
      rw [Equiv.symm_apply_eq]
      simp [qaryCanonical_apply]
    have hfix2 : ∀ x : WordLe Bool n, x.1.length ≤ 2 → k₂ x = x := by
      intro ⟨l, hl⟩ hl2
      cases l with
      | nil =>
        apply Subtype.ext
        have := isTruncSublistAut_length hk₂ ⟨[], hl⟩
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      | cons a lr =>
        cases lr with
        | nil =>
          apply Subtype.ext
          rw [hrev_symm, hfix1 a]; rfl
        | cons b lr2 =>
          cases lr2 with
          | cons _ _ => simp at hl2
          | nil =>
            apply Subtype.ext
            rw [hrev_symm]
            cases a <;> cases b
            · rw [hcases.1 false]; rfl
            · rw [h01]; rfl
            · rcases hcases.2 true false with h10 | h10
              · exfalso
                have heq : (⟨[true, false], hl⟩ : WordLe Bool n) = ⟨[false, true], by simp; omega⟩ :=
                  k₁.injective (Subtype.ext (h10.trans h01.symm))
                have := congrArg Subtype.val heq
                simp at this
              · rw [h10]; rfl
            · rw [hcases.1 true]; rfl
    have hk₂_one : k₂ = 1 := isTruncSublistAut_eq_one_of_fix_le_two hk₂ hfix2
    have hk_eq : k = qaryCanonicalLe n σ true := by
      have hmul : qaryCanonicalLe n 1 true * qaryCanonicalLe n σ false = qaryCanonicalLe n σ true := by
        exact Equiv.ext fun x => Subtype.ext (by
          simp [qaryCanonicalLe, restrictPermLe, qaryCanonical_apply])
      calc k = qaryCanonicalLe n σ false * k₁ := Equiv.ext fun x => by simp [k₁]
        _ = qaryCanonicalLe n σ false * (qaryCanonicalLe n 1 true * k₂) := by
            congr 1; exact Equiv.ext fun x => by simp [k₂]
        _ = qaryCanonicalLe n σ false * qaryCanonicalLe n 1 true := by rw [hk₂_one, mul_one]
        _ = qaryCanonicalLe n 1 true * qaryCanonicalLe n σ false :=
            Equiv.ext fun x => Subtype.ext (by
              simp [qaryCanonicalLe, restrictPermLe, qaryCanonical_apply, List.map_reverse])
        _ = qaryCanonicalLe n σ true := hmul
    simpa [hf_eq] using hk_eq

/-- **Theorem 2(b) (General `q`-ary, `n ≥ 3`):** For ANY nontrivial alphabet `α` and EVERY
`n ≥ 3`, every order automorphism of `(WordLe α n, List.Sublist)` is of the form
`qaryCanonicalLe n σ r` for a unique `(σ, r) ∈ Equiv.Perm α × Bool`. -/
theorem isTruncSublistAut_classification {α : Type*} [Nontrivial α] {n : ℕ} (hn : 3 ≤ n)
    {k : Equiv.Perm (WordLe α n)} (hk : IsTruncSublistAut n k) :
    ∃ (σ : Equiv.Perm α) (r : Bool), k = qaryCanonicalLe n σ r := by
  let σ : Equiv.Perm α := truncAutLetterPerm (by omega) k hk
  let k₁ : Equiv.Perm (WordLe α n) := (qaryCanonicalLe n σ false).symm * k
  have hk₁ : IsTruncSublistAut n k₁ :=
    isTruncSublistAut_mul (isTruncSublistAut_symm (isTruncSublistAut_qaryCanonicalLe n σ false)) hk
  have hfix1 : ∀ a : α, (k₁ ⟨[a], by simp; omega⟩).1 = [a] := by
    intro a
    change (((k ⟨[a], by simp; omega⟩).1).map σ.symm) = [a]
    rw [truncAutLetterPerm_spec (by omega) hk a]
    simp [σ]
  have hcases := isTruncSublistAut_fix_len2_cases hk₁ (by omega) hfix1
  -- Helper: if `a ≠ b`, then `[a, b]` is fixed iff `[b, a]` is fixed
  have hsymm_pair : ∀ a b : α, a ≠ b →
      ((k₁ ⟨[a, b], by simp; omega⟩).1 = [a, b] ↔ (k₁ ⟨[b, a], by simp; omega⟩).1 = [b, a]) := by
    intro a b hab
    constructor
    · intro h
      rcases hcases.2 b a with hba | hba
      · exact hba
      · exfalso
        have heq : (⟨[b, a], by simp; omega⟩ : WordLe α n) = ⟨[a, b], by simp; omega⟩ :=
          k₁.injective (Subtype.ext (hba.trans h.symm))
        have hval := congrArg Subtype.val heq
        simp only [List.cons.injEq, and_true] at hval
        exact hab hval.1.symm
    · intro h
      rcases hcases.2 a b with hab' | hab'
      · exact hab'
      · exfalso
        have heq : (⟨[a, b], by simp; omega⟩ : WordLe α n) = ⟨[b, a], by simp; omega⟩ :=
          k₁.injective (Subtype.ext (hab'.trans h.symm))
        have hval := congrArg Subtype.val heq
        simp only [List.cons.injEq, and_true] at hval
        exact hab hval.1
  -- Key 3-letter lemma: for pairwise distinct `a, b, c`, `[a, b]` flipped & `[a, c]` fixed is impossible
  have h3_impossible : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
      (k₁ ⟨[a, b], by simp; omega⟩).1 = [b, a] →
      (k₁ ⟨[a, c], by simp; omega⟩).1 = [a, c] → False := by
    intro a b c hab hac hbc hflip_ab hfix_ac
    rcases hcases.2 b c with hfix_bc | hflip_bc
    · -- `[b, c]` is fixed, so `[c, b]` is fixed; consider `w = [a, c, b]`
      have hfix_cb : (k₁ ⟨[c, b], by simp; omega⟩).1 = [c, b] :=
        (hsymm_pair b c hbc).mp hfix_bc
      let w : WordLe α n := ⟨[a, c, b], by simp; omega⟩
      have hlen : (k₁ w).1.length = 3 := by
        have := isTruncSublistAut_length hk₁ w; simpa [w] using this
      have hm_cb : [c, b] ∈ del1Set (k₁ w).1 := by
        have hpre : (⟨[c, b], by simp; omega⟩ : WordLe α n).1 ∈ del1Set w.1 := by
          simp [w, del1Set_cons]
        simpa [hfix_cb] using (isTruncSublistAut_del1Set_iff hk₁ w ⟨[c, b], by simp; omega⟩).mp hpre
      have hm_ba : [b, a] ∈ del1Set (k₁ w).1 := by
        have hpre : (⟨[a, b], by simp; omega⟩ : WordLe α n).1 ∈ del1Set w.1 := by
          simp [w, del1Set_cons]
        simpa [hflip_ab] using (isTruncSublistAut_del1Set_iff hk₁ w ⟨[a, b], by simp; omega⟩).mp hpre
      have hm_ac : [a, c] ∈ del1Set (k₁ w).1 := by
        have hpre : (⟨[a, c], by simp; omega⟩ : WordLe α n).1 ∈ del1Set w.1 := by
          simp [w, del1Set_cons]
        simpa [hfix_ac] using (isTruncSublistAut_del1Set_iff hk₁ w ⟨[a, c], by simp; omega⟩).mp hpre
      exact no_three_distinct_heads (k₁ w).1 hlen hbc.symm hac.symm hab.symm hm_cb hm_ba hm_ac
    · -- `[b, c]` is flipped (`[b, c] ↦ [c, b]`); consider `w = [a, b, c]`
      let w : WordLe α n := ⟨[a, b, c], by simp; omega⟩
      have hlen : (k₁ w).1.length = 3 := by
        have := isTruncSublistAut_length hk₁ w; simpa [w] using this
      have hm_cb : [c, b] ∈ del1Set (k₁ w).1 := by
        have hpre : (⟨[b, c], by simp; omega⟩ : WordLe α n).1 ∈ del1Set w.1 := by
          simp [w, del1Set_cons]
        simpa [hflip_bc] using (isTruncSublistAut_del1Set_iff hk₁ w ⟨[b, c], by simp; omega⟩).mp hpre
      have hm_ba : [b, a] ∈ del1Set (k₁ w).1 := by
        have hpre : (⟨[a, b], by simp; omega⟩ : WordLe α n).1 ∈ del1Set w.1 := by
          simp [w, del1Set_cons]
        simpa [hflip_ab] using (isTruncSublistAut_del1Set_iff hk₁ w ⟨[a, b], by simp; omega⟩).mp hpre
      have hm_ac : [a, c] ∈ del1Set (k₁ w).1 := by
        have hpre : (⟨[a, c], by simp; omega⟩ : WordLe α n).1 ∈ del1Set w.1 := by
          simp [w, del1Set_cons]
        simpa [hfix_ac] using (isTruncSublistAut_del1Set_iff hk₁ w ⟨[a, c], by simp; omega⟩).mp hpre
      exact no_three_distinct_heads (k₁ w).1 hlen hbc.symm hac.symm hab.symm hm_cb hm_ba hm_ac
  -- Global consistency: either ALL pairs are fixed, or ALL pairs are flipped
  have hall_or : (∀ a b : α, (k₁ ⟨[a, b], by simp; omega⟩).1 = [a, b]) ∨
                 (∀ a b : α, (k₁ ⟨[a, b], by simp; omega⟩).1 = [b, a]) := by
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨⟨a₁, b₁, hne1⟩, ⟨a₂, b₂, hne2⟩⟩
    have hab1 : a₁ ≠ b₁ := fun h => by subst h; exact hne1 (hcases.1 a₁)
    have hab2 : a₂ ≠ b₂ := fun h => by subst h; exact hne2 (hcases.1 a₂)
    have hflip1 : (k₁ ⟨[a₁, b₁], by simp; omega⟩).1 = [b₁, a₁] :=
      (hcases.2 a₁ b₁).resolve_left hne1
    have hfix2 : (k₁ ⟨[a₂, b₂], by simp; omega⟩).1 = [a₂, b₂] :=
      (hcases.2 a₂ b₂).resolve_right hne2
    have hfix2' : (k₁ ⟨[b₂, a₂], by simp; omega⟩).1 = [b₂, a₂] :=
      (hsymm_pair a₂ b₂ hab2).mp hfix2
    by_cases h12a : a₁ = a₂
    · subst h12a
      by_cases hb12 : b₁ = b₂
      · subst hb12; exact hne1 hfix2
      · exact h3_impossible a₁ b₁ b₂ hab1 hab2 hb12 hflip1 hfix2
    · by_cases h12b : a₁ = b₂
      · subst h12b
        by_cases hba : b₁ = a₂
        · subst hba; exact hne1 hfix2'
        · exact h3_impossible a₁ b₁ a₂ hab1 hab2.symm hba hflip1 hfix2'
      · -- `a₁ ≠ a₂` and `a₁ ≠ b₂`; test the bridge pair `(a₁, a₂)`
        rcases hcases.2 a₁ a₂ with hfix_bridge | hflip_bridge
        · by_cases hb1a2 : b₁ = a₂
          · subst hb1a2; exact hne1 hfix_bridge
          · exact h3_impossible a₁ b₁ a₂ hab1 h12a hb1a2 hflip1 hfix_bridge
        · have hflip_bridge' : (k₁ ⟨[a₂, a₁], by simp; omega⟩).1 = [a₁, a₂] := by
            rcases hcases.2 a₂ a₁ with h | h
            · have hfix_aa := (hsymm_pair a₁ a₂ h12a).mpr h
              rw [hflip_bridge] at hfix_aa
              simp only [List.cons.injEq, and_true] at hfix_aa
              exact absurd hfix_aa.1.symm h12a
            · exact h
          exact h3_impossible a₂ a₁ b₂ (Ne.symm h12a) hab2 h12b hflip_bridge' hfix2
  rcases hall_or with hall_fix | hall_flip
  · refine ⟨σ, false, ?_⟩
    have hfix2 : ∀ x : WordLe α n, x.1.length ≤ 2 → k₁ x = x := by
      intro ⟨l, hl⟩ hl2
      cases l with
      | nil =>
        apply Subtype.ext
        have := isTruncSublistAut_length hk₁ ⟨[], hl⟩
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      | cons a lr =>
        cases lr with
        | nil => exact Subtype.ext (hfix1 a)
        | cons b lr2 =>
          cases lr2 with
          | cons _ _ => simp at hl2
          | nil => exact Subtype.ext (hall_fix a b)
    have hk₁_one : k₁ = 1 := isTruncSublistAut_eq_one_of_fix_le_two hk₁ hfix2
    calc k = qaryCanonicalLe n σ false * k₁ := Equiv.ext fun x => by simp [k₁]
      _ = qaryCanonicalLe n σ false := by rw [hk₁_one, mul_one]
  · refine ⟨σ, true, ?_⟩
    let k₂ : Equiv.Perm (WordLe α n) := (qaryCanonicalLe n 1 true).symm * k₁
    have hk₂ : IsTruncSublistAut n k₂ :=
      isTruncSublistAut_mul (isTruncSublistAut_symm (isTruncSublistAut_qaryCanonicalLe n 1 true)) hk₁
    have hrev_symm : ∀ w : WordLe α n, (k₂ w).1 = (k₁ w).1.reverse := by
      intro w
      change ((qaryCanonical (1 : Equiv.Perm α) true).symm (k₁ w).1) = (k₁ w).1.reverse
      rw [Equiv.symm_apply_eq]
      simp [qaryCanonical_apply]
    have hfix2 : ∀ x : WordLe α n, x.1.length ≤ 2 → k₂ x = x := by
      intro ⟨l, hl⟩ hl2
      cases l with
      | nil =>
        apply Subtype.ext
        have := isTruncSublistAut_length hk₂ ⟨[], hl⟩
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      | cons a lr =>
        cases lr with
        | nil =>
          apply Subtype.ext
          rw [hrev_symm, hfix1 a]; rfl
        | cons b lr2 =>
          cases lr2 with
          | cons _ _ => simp at hl2
          | nil =>
            apply Subtype.ext
            rw [hrev_symm, hall_flip a b]; rfl
    have hk₂_one : k₂ = 1 := isTruncSublistAut_eq_one_of_fix_le_two hk₂ hfix2
    calc k = qaryCanonicalLe n σ false * k₁ := Equiv.ext fun x => by simp [k₁]
      _ = qaryCanonicalLe n σ false * (qaryCanonicalLe n 1 true * k₂) := by
          congr 1; exact Equiv.ext fun x => by simp [k₂]
      _ = qaryCanonicalLe n σ false * qaryCanonicalLe n 1 true := by rw [hk₂_one, mul_one]
      _ = qaryCanonicalLe n σ true :=
          Equiv.ext fun x => Subtype.ext (by
            simp [qaryCanonicalLe, restrictPermLe, qaryCanonical_apply, List.map_reverse])

/-- **Theorem 2(a) (Full subsequence poset):** For ANY nontrivial alphabet `α`, every order
automorphism of `(List α, List.Sublist)` equals `qaryCanonical σ r` for a unique
`(σ, r) ∈ Equiv.Perm α × Bool`. -/
theorem isSublistAut_classification {α : Type*} [Nontrivial α]
    {k : Equiv.Perm (List α)} (hk : IsSublistAut k) :
    ∃ (σ : Equiv.Perm α) (r : Bool), k = qaryCanonical σ r := by
  let k3 : Equiv.Perm (WordLe α 3) := restrictPermLe 3 k (isSublistAut_length hk)
  have hk3 : IsTruncSublistAut 3 k3 := fun x y => hk x.1 y.1
  rcases isTruncSublistAut_classification (le_refl 3) hk3 with ⟨σ, r, h3⟩
  refine ⟨σ, r, ?_⟩
  let k' : Equiv.Perm (List α) := (qaryCanonical σ r).symm * k
  have hk' : IsSublistAut k' :=
    isSublistAut_mul (isSublistAut_symm (isSublistAut_qaryCanonical σ r)) hk
  have hfix3 : ∀ x : List α, x.length ≤ 3 → k' x = x := by
    intro x hx
    have hkx : k x = qaryCanonical σ r x := by
      have := congrArg (fun f : Equiv.Perm (WordLe α 3) => (f ⟨x, hx⟩).1) h3
      exact this
    change (qaryCanonical σ r).symm (k x) = x
    rw [hkx, Equiv.symm_apply_apply]
  have hall : ∀ m : ℕ, ∀ x : List α, x.length = m → k' x = x := by
    intro m
    induction m with
    | zero => intro x hx; exact hfix3 x (by omega)
    | succ m ih =>
      intro x hx
      by_cases hm : m + 1 ≤ 3
      · exact hfix3 x (by omega)
      · have hk'len : (k' x).length = m + 1 := by
          rw [isSublistAut_length hk' x, hx]
        refine del1Set_injective (isSublistAut_length hk' x) (by omega) ?_
        ext u
        constructor
        · intro hu
          have hpre : k'.symm u ∈ del1Set x := by
            refine ⟨?_, (hk' (k'.symm u) x).mpr (by simpa using hu.2)⟩
            have h1 := isSublistAut_length (isSublistAut_symm hk') u
            have h2 := isSublistAut_length hk' x
            have h3' := hu.1
            omega
          have hfixu : k' (k'.symm u) = k'.symm u := ih (k'.symm u) (by have := hpre.1; omega)
          have hu_eq : k'.symm u = u := by simpa using hfixu.symm
          rwa [← hu_eq]
        · intro hu
          have hfixu : k' u = u := ih u (by have := hu.1; omega)
          refine ⟨?_, ?_⟩
          · have h2 := isSublistAut_length hk' x
            have h1 := hu.1
            omega
          · have := (hk' u x).mp hu.2
            rwa [hfixu] at this
  exact Equiv.ext fun x => by
    have hx := hall x.length x rfl
    change (qaryCanonical σ r).symm (k x) = x at hx
    exact (Equiv.symm_apply_eq (qaryCanonical σ r)).mp hx

/-- Uniqueness of `(σ, r)` for `qaryCanonicalRestrict n σ r` whenever `n ≥ 2` and `α` is nontrivial. -/
lemma qaryCanonicalRestrict_injective {α : Type*} [Nontrivial α] {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun p : Equiv.Perm α × Bool => qaryCanonicalRestrict n p.1 p.2) := by
  rintro ⟨σ₁, r₁⟩ ⟨σ₂, r₂⟩ heq
  -- Evaluate on constant words `a^n` to recover `σ₁ = σ₂`
  have hσ : σ₁ = σ₂ := by
    ext a
    let w : Word α n := ⟨List.replicate n a, List.length_replicate⟩
    have hw := congrArg (fun f : Equiv.Perm (Word α n) => (f w).1) heq
    have h1 : (qaryCanonicalRestrict n σ₁ r₁ w).1 = List.replicate n (σ₁ a) := by
      cases r₁ <;> simp [qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, w]
    have h2 : (qaryCanonicalRestrict n σ₂ r₂ w).1 = List.replicate n (σ₂ a) := by
      cases r₂ <;> simp [qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, w]
    rw [h1, h2] at hw
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [List.replicate_succ, List.replicate_succ] at hw
    injection hw
  subst hσ
  -- Evaluate on `a :: b^{n - 1}` (for distinct `a ≠ b`) to recover `r₁ = r₂`
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let w : Word α n := ⟨a :: List.replicate (n - 1) b, by simp; omega⟩
  have hw := congrArg (fun f : Equiv.Perm (Word α n) => (f w).1) heq
  cases r₁ <;> cases r₂
  · rfl
  · exfalso
    have h1 : (qaryCanonicalRestrict n σ₁ false w).1 = σ₁ a :: List.replicate (n - 1) (σ₁ b) := by
      simp [qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, w]
    have h2 : (qaryCanonicalRestrict n σ₁ true w).1 =
        List.replicate (n - 1) (σ₁ b) ++ [σ₁ a] := by
      simp [qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, w]
    rw [h1, h2] at hw
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    rw [hm, List.replicate_succ, List.cons_append] at hw
    injection hw with hfirst _
    exact hab (σ₁.injective hfirst)
  · exfalso
    have h1 : (qaryCanonicalRestrict n σ₁ true w).1 =
        List.replicate (n - 1) (σ₁ b) ++ [σ₁ a] := by
      simp [qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, w]
    have h2 : (qaryCanonicalRestrict n σ₁ false w).1 = σ₁ a :: List.replicate (n - 1) (σ₁ b) := by
      simp [qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, w]
    rw [h1, h2] at hw
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    rw [hm, List.replicate_succ, List.cons_append] at hw
    injection hw with hfirst _
    exact hab (σ₁.injective hfirst.symm)
  · rfl

lemma qaryCanonical_injective {α : Type*} [Nontrivial α] :
    Function.Injective (fun p : Equiv.Perm α × Bool => qaryCanonical p.1 p.2) := by
  rintro ⟨σ₁, r₁⟩ ⟨σ₂, r₂⟩ heq
  apply qaryCanonicalRestrict_injective (n := 2) (le_refl 2)
  exact Equiv.ext fun x => Subtype.ext (congrArg (fun f : Equiv.Perm (List α) => f x.1) heq)

lemma bdcCanonicalRestrict_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun p : Bool × Bool => bdcCanonicalRestrict n p.1 p.2) := by
  rintro ⟨f₁, r₁⟩ ⟨f₂, r₂⟩ heq
  have heq' : qaryCanonicalRestrict n (if f₁ then boolFlip else 1) r₁ =
      qaryCanonicalRestrict n (if f₂ then boolFlip else 1) r₂ := heq
  have h := @qaryCanonicalRestrict_injective Bool _ n hn
    (if f₁ then boolFlip else 1, r₁) (if f₂ then boolFlip else 1, r₂) heq'
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hf, rfl⟩
  have hfeq : f₁ = f₂ := by
    cases f₁ <;> cases f₂
    · rfl
    · exfalso
      have := congrArg (fun σ : Equiv.Perm Bool => σ false) hf
      simp [boolFlip] at this
    · exfalso
      have := congrArg (fun σ : Equiv.Perm Bool => σ false) hf
      simp [boolFlip] at this
    · rfl
  simp [hfeq]

lemma bdcCanonical_injective :
    Function.Injective (fun p : Bool × Bool => bdcCanonical p.1 p.2) := by
  rintro ⟨f₁, r₁⟩ ⟨f₂, r₂⟩ heq
  apply bdcCanonicalRestrict_injective (n := 2) (le_refl 2)
  exact Equiv.ext fun x => Subtype.ext (congrArg (fun f : Equiv.Perm (List Bool) => f x.1) heq)

end PerniceBDC
