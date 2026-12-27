module

public import PFRShear.CertData
public import PFRShear.Extremal
public import PFRShear.ChainLift
public import PFRShear.KLPenalty

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Soundness of Six-Variable Pair Certificates (`CERT3` and `CERT2`)
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators PFRShear.CertData

lemma FinLaw.pi_p {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (X : ∀ i, FinLaw (τ i)) (x : ∀ i, τ i) :
    (FinLaw.pi X).p x = ∏ i, (X i).p (x i) := rfl

lemma FinLaw.prod_p {α β : Type*} [Fintype α] [Fintype β]
    (X : FinLaw α) (Y : FinLaw β) (xy : α × β) :
    (X.prod Y).p xy = X.p xy.1 * Y.p xy.2 := rfl

lemma FinLaw.map_snd_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : FinLaw (α × β)) (f : β → γ) :
    (J.map (fun xy => (xy.1, f xy.2))).snd = J.snd.map f := by
  unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl

lemma FinLaw.pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (X : ∀ i, FinLaw (τ i)) (i : ι) :
    (FinLaw.pi X).map (fun z => z i) = X i := by
  classical
  ext x
  rw [FinLaw.map_p]
  let e : (∀ j : {j : ι // j ≠ i}, τ j.1) ≃ {z : ∀ j, τ j // z i = x} :=
    { toFun := fun f => ⟨fun j => if h : j = i then h ▸ x else f ⟨j, h⟩, by simp⟩
      invFun := fun z j => z.1 j.1
      left_inv := fun f => funext fun ⟨j, hj⟩ => by simp [hj]
      right_inv := fun ⟨z, hz⟩ => Subtype.ext (funext fun j => by
        by_cases h : j = i
        · subst h; simp [hz]
        · simp [h]) }
  have hsum : ∑ z ∈ Finset.univ.filter (fun z : ∀ j, τ j => z i = x), (FinLaw.pi X).p z =
      ∑ f : (∀ j : {j : ι // j ≠ i}, τ j.1), (FinLaw.pi X).p (e f).1 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun z : ∀ j, τ j => z i = x))
        (p := fun z : ∀ j, τ j => z i = x) (fun _ => by simp)]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [hsum]
  have hprod : ∀ f : (∀ j : {j : ι // j ≠ i}, τ j.1),
      (FinLaw.pi X).p (e f).1 = (X i).p x * ∏ j : {j : ι // j ≠ i}, (X j.1).p (f j) := by
    intro f
    rw [FinLaw.pi_p, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j : ι => j ≠ i) (fun _ => by simp)]
      refine Finset.prod_congr rfl (fun ⟨j, hj⟩ _ => by simp [e, hj])
  simp_rw [hprod, ← Finset.mul_sum]
  have h1 : ∑ f : (∀ j : {j : ι // j ≠ i}, τ j.1), ∏ j : {j : ι // j ≠ i}, (X j.1).p (f j) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun j _ => (X j.1).sum_eq_one)
  rw [h1, mul_one]

/-! ## Section 1: `BitTrie` and `RowTree` Linear Functional Algebra -/

section TrieAndTree

def BitTrie.allPred {α : Type} (P : α → Bool) : BitTrie α → Bool
  | .empty => true
  | .node v l r =>
    (match v with | some x => P x | none => true) &&
    BitTrie.allPred P l && BitTrie.allPred P r

lemma BitTrie.get_satisfies_of_allPred {α : Type} (P : α → Bool) :
    ∀ (d k : ℕ) (t : BitTrie α) (x : α),
      BitTrie.allPred P t = true → BitTrie.get d k t = some x → P x = true
  | _, _, .empty, _, _, hget => by simp [BitTrie.get] at hget
  | 0, _, .node v _ _, x, hall, hget => by
    simp only [BitTrie.get] at hget
    subst hget
    simp only [BitTrie.allPred, Bool.and_eq_true] at hall
    exact hall.1.1
  | d + 1, k, .node _ l r, x, hall, hget => by
    simp only [BitTrie.allPred, Bool.and_eq_true] at hall
    by_cases hke : k % 2 = 0
    · simp only [BitTrie.get, hke, beq_self_eq_true, ↓reduceIte] at hget
      exact BitTrie.get_satisfies_of_allPred P d (k / 2) l x hall.1.2 hget
    · simp only [BitTrie.get, hke, beq_iff_eq, ↓reduceIte] at hget
      exact BitTrie.get_satisfies_of_allPred P d (k / 2) r x hall.2 hget

theorem pairPerms6Trie_valid : BitTrie.allPred (isValidPairPerm 6) pairPerms6Trie = true := rfl

lemma BitTrie.getD_empty (d k : ℕ) : BitTrie.getD d k 0 .empty = 0 := by
  cases d <;> rfl

lemma BitTrie.getD_addAt : ∀ (d : ℕ) (k j : ℕ) (c : ℤ) (t : BitTrie ℤ),
    k < 2 ^ d → j < 2 ^ d →
    BitTrie.getD d j 0 (BitTrie.addAt d k c t) =
      if j = k then BitTrie.getD d j 0 t + c else BitTrie.getD d j 0 t
  | 0, k, j, c, t, hk, hj => by
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0; subst hj0
    cases t <;> simp [BitTrie.addAt, BitTrie.getD, BitTrie.get]
  | d + 1, k, j, c, t, hk, hj => by
    have hk2 : k / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hj2 : j / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    cases t with
    | empty =>
      by_cases hke : k % 2 = 0 <;> by_cases hje : j % 2 = 0
      · simp only [BitTrie.addAt, hke, beq_self_eq_true, ↓reduceIte, BitTrie.getD, BitTrie.get, hje]
        have ih := BitTrie.getD_addAt d (k / 2) (j / 2) c .empty hk2 hj2
        simp only [BitTrie.getD, BitTrie.get, Option.getD_none] at ih
        rw [ih]
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff]
      · have hne : j ≠ k := by omega
        simp [BitTrie.addAt, hke, hje, BitTrie.getD, BitTrie.get, hne]
      · have hne : j ≠ k := by omega
        simp [BitTrie.addAt, hke, hje, BitTrie.getD, BitTrie.get, hne]
      · simp only [BitTrie.addAt, hke, beq_iff_eq, ↓reduceIte, BitTrie.getD, BitTrie.get, hje]
        have ih := BitTrie.getD_addAt d (k / 2) (j / 2) c .empty hk2 hj2
        simp only [BitTrie.getD, BitTrie.get, Option.getD_none] at ih
        rw [ih]
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff]
    | node v l r =>
      by_cases hke : k % 2 = 0 <;> by_cases hje : j % 2 = 0
      · simp only [BitTrie.addAt, hke, beq_self_eq_true, ↓reduceIte, BitTrie.getD, BitTrie.get, hje]
        have ih := BitTrie.getD_addAt d (k / 2) (j / 2) c l hk2 hj2
        simp only [BitTrie.getD] at ih
        rw [ih]
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff]
      · have hne : j ≠ k := by omega
        simp [BitTrie.addAt, hke, hje, BitTrie.getD, BitTrie.get, hne]
      · have hne : j ≠ k := by omega
        simp [BitTrie.addAt, hke, hje, BitTrie.getD, BitTrie.get, hne]
      · simp only [BitTrie.addAt, hke, beq_iff_eq, ↓reduceIte, BitTrie.getD, BitTrie.get, hje]
        have ih := BitTrie.getD_addAt d (k / 2) (j / 2) c r hk2 hj2
        simp only [BitTrie.getD] at ih
        rw [ih]
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff]

lemma BitTrie.getD_merge : ∀ (d j : ℕ) (t₁ t₂ : BitTrie ℤ),
    BitTrie.getD d j 0 (BitTrie.merge d t₁ t₂) =
      BitTrie.getD d j 0 t₁ + BitTrie.getD d j 0 t₂
  | _, _, .empty, t₂ => by simp [BitTrie.merge, BitTrie.getD, BitTrie.get]
  | _, _, .node v l r, .empty => by simp [BitTrie.merge, BitTrie.getD, BitTrie.get]
  | 0, _, .node v₁ _ _, .node v₂ _ _ => by simp [BitTrie.merge, BitTrie.getD, BitTrie.get]
  | d + 1, j, .node _ l₁ r₁, .node _ l₂ r₂ => by
    by_cases hje : j % 2 = 0
    · simp only [BitTrie.merge, BitTrie.getD, BitTrie.get, hje, beq_self_eq_true, ↓reduceIte]
      exact BitTrie.getD_merge d (j / 2) l₁ l₂
    · simp only [BitTrie.merge, BitTrie.getD, BitTrie.get, hje, beq_iff_eq, ↓reduceIte]
      exact BitTrie.getD_merge d (j / 2) r₁ r₂

lemma BitTrie.getD_eq_zero_of_allZero : ∀ (d j : ℕ) (t : BitTrie ℤ),
    BitTrie.allZero d t = true → BitTrie.getD d j 0 t = 0
  | d, j, .empty, _ => BitTrie.getD_empty d j
  | 0, _, .node v _ _, h => by
    simp only [BitTrie.allZero, beq_iff_eq] at h
    simpa [BitTrie.getD, BitTrie.get] using h
  | d + 1, j, .node _ l r, h => by
    simp only [BitTrie.allZero, Bool.and_eq_true] at h
    by_cases hje : j % 2 = 0
    · simp only [BitTrie.getD, BitTrie.get, hje, beq_self_eq_true, ↓reduceIte]
      exact BitTrie.getD_eq_zero_of_allZero d (j / 2) l h.1
    · simp only [BitTrie.getD, BitTrie.get, hje, beq_iff_eq, ↓reduceIte]
      exact BitTrie.getD_eq_zero_of_allZero d (j / 2) r h.2

lemma BitTrie.getD_eq_zero_of_allZeroExceptAux :
    ∀ (d base shift s₁ s₂ j : ℕ) (t : BitTrie ℤ),
      j < 2 ^ d →
      BitTrie.allZeroExceptAux d base shift s₁ s₂ t = true →
      base + shift * j ≠ s₁ → base + shift * j ≠ s₂ →
      BitTrie.getD d j 0 t = 0
  | d, _, _, _, _, j, .empty, _, _, _, _ => BitTrie.getD_empty d j
  | 0, base, shift, s₁, s₂, j, .node v _ _, hj, h, h1, h2 => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [mul_zero, add_zero] at h1 h2
    simp only [BitTrie.allZeroExceptAux, Bool.or_eq_true, beq_iff_eq] at h
    have hfalse : ¬ (base = s₁ ∨ base = s₂) := by tauto
    simp only [hfalse, ↓reduceIte] at h
    simpa [BitTrie.getD, BitTrie.get] using h
  | d + 1, base, shift, s₁, s₂, j, .node _ l r, hj, h, h1, h2 => by
    have hj2 : j / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    simp only [BitTrie.allZeroExceptAux, Bool.and_eq_true] at h
    by_cases hje : j % 2 = 0
    · simp only [BitTrie.getD, BitTrie.get, hje, beq_self_eq_true, ↓reduceIte]
      have hj_eq : j = 2 * (j / 2) := by omega
      have heq : base + 2 * shift * (j / 2) = base + shift * j := by
        calc base + 2 * shift * (j / 2) = base + shift * (2 * (j / 2)) := by ring
          _ = base + shift * j := by rw [← hj_eq]
      exact BitTrie.getD_eq_zero_of_allZeroExceptAux d base (2 * shift) s₁ s₂ (j / 2) l hj2 h.1
        (by rwa [heq]) (by rwa [heq])
    · simp only [BitTrie.getD, BitTrie.get, hje, beq_iff_eq, ↓reduceIte]
      have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have heq : base + shift + 2 * shift * (j / 2) = base + shift * j := by
        calc base + shift + 2 * shift * (j / 2) = base + shift * (2 * (j / 2) + 1) := by ring
          _ = base + shift * j := by rw [← hj_eq]
      exact BitTrie.getD_eq_zero_of_allZeroExceptAux d (base + shift) (2 * shift) s₁ s₂ (j / 2) r
        hj2 h.2 (by rwa [heq]) (by rwa [heq])

lemma BitTrie.getD_eq_zero_of_allZeroExcept (d s₁ s₂ j : ℕ) (t : BitTrie ℤ)
    (hj : j < 2 ^ d) (h : BitTrie.allZeroExcept d s₁ s₂ t = true)
    (h1 : j ≠ s₁) (h2 : j ≠ s₂) :
    BitTrie.getD d j 0 t = 0 := by
  have := BitTrie.getD_eq_zero_of_allZeroExceptAux d 0 1 s₁ s₂ j t hj h
    (by simpa using h1) (by simpa using h2)
  exact this

/-- Linear functional evaluating a depth-`d` `BitTrie ℤ` against a real valuation `v`. -/
noncomputable def trieSum (v : ℕ → ℝ) (d : ℕ) (t : BitTrie ℤ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ d), (BitTrie.getD d k 0 t : ℝ) * v k

lemma trieSum_empty (v : ℕ → ℝ) (d : ℕ) : trieSum v d .empty = 0 := by
  simp [trieSum, BitTrie.getD_empty]

lemma trieSum_addAt (v : ℕ → ℝ) (d k : ℕ) (hk : k < 2 ^ d) (c : ℤ) (t : BitTrie ℤ) :
    trieSum v d (BitTrie.addAt d k c t) = trieSum v d t + (c : ℝ) * v k := by
  unfold trieSum
  have hterm : ∀ j ∈ Finset.range (2 ^ d),
      (BitTrie.getD d j 0 (BitTrie.addAt d k c t) : ℝ) * v j =
        (BitTrie.getD d j 0 t : ℝ) * v j + if j = k then (c : ℝ) * v j else 0 := by
    intro j hj
    rw [BitTrie.getD_addAt d k j c t hk (Finset.mem_range.mp hj)]
    split_ifs
    · push_cast; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hk]

lemma trieSum_merge (v : ℕ → ℝ) (d : ℕ) (t₁ t₂ : BitTrie ℤ) :
    trieSum v d (BitTrie.merge d t₁ t₂) = trieSum v d t₁ + trieSum v d t₂ := by
  unfold trieSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [BitTrie.getD_merge]
  push_cast; ring

lemma trieSum_eq_zero_of_allZero (v : ℕ → ℝ) (d : ℕ) (t : BitTrie ℤ)
    (h : BitTrie.allZero d t = true) : trieSum v d t = 0 := by
  unfold trieSum
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [BitTrie.getD_eq_zero_of_allZero d j t h]
  simp

lemma trieSum_allZeroExcept (v : ℕ → ℝ) (d s₁ s₂ : ℕ) (t : BitTrie ℤ)
    (hs₁ : s₁ < 2 ^ d) (hs₂ : s₂ < 2 ^ d) (hne : s₁ ≠ s₂)
    (h : BitTrie.allZeroExcept d s₁ s₂ t = true) :
    trieSum v d t = (BitTrie.getD d s₁ 0 t : ℝ) * v s₁ + (BitTrie.getD d s₂ 0 t : ℝ) * v s₂ := by
  unfold trieSum
  have hsub : ({s₁, s₂} : Finset ℕ) ⊆ Finset.range (2 ^ d) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
  · intro j hj hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [BitTrie.getD_eq_zero_of_allZeroExcept d s₁ s₂ j t (Finset.mem_range.mp hj) h hnot.1 hnot.2]
    simp

lemma listFoldOption_mono {α β : Type} (step : α → β → Option β) (Φ : β → ℝ)
    (hStep : ∀ x a a', step x a = some a' → Φ a ≤ Φ a') :
    ∀ (xs : List α) (a res : β), listFoldOption step xs a = some res → Φ a ≤ Φ res
  | [], a, res, h => by
    simp only [listFoldOption, Option.some.injEq] at h
    subst h; exact le_rfl
  | x :: xs, a, res, h => by
    simp only [listFoldOption] at h
    cases hst : step x a with
    | none => simp [hst] at h
    | some a' =>
      simp only [hst] at h
      exact (hStep x a a' hst).trans (listFoldOption_mono step Φ hStep xs a' res h)

lemma RowTree.reduceMerge_mono {α β : Type} (step : α → β → Option β)
    (empty : β) (merge : β → β → β) (Φ : β → ℝ)
    (hEmpty : Φ empty = 0)
    (hMerge : ∀ a b, Φ (merge a b) = Φ a + Φ b)
    (hStep : ∀ x a a', step x a = some a' → Φ a ≤ Φ a') :
    ∀ (tree : RowTree α) (res : β),
      RowTree.reduceMerge step empty merge tree = some res → 0 ≤ Φ res
  | .leaf xs, res, h => by
    have := listFoldOption_mono step Φ hStep xs empty res h
    rwa [hEmpty] at this
  | .branch l r, res, h => by
    simp only [RowTree.reduceMerge] at h
    cases hl : RowTree.reduceMerge step empty merge l with
    | none => simp [hl] at h
    | some al =>
      cases hr : RowTree.reduceMerge step empty merge r with
      | none => simp [hl, hr] at h
      | some ar =>
        simp only [hl, hr, Option.some.injEq] at h
        subst h
        rw [hMerge]
        exact add_nonneg
          (RowTree.reduceMerge_mono step empty merge Φ hEmpty hMerge hStep l al hl)
          (RowTree.reduceMerge_mono step empty merge Φ hEmpty hMerge hStep r ar hr)

lemma RowTree.all_iff_mem_toList {α : Type} (p : α → Bool) :
    ∀ (t : RowTree α), t.all p = true ↔ ∀ x ∈ t.toList, p x = true
  | .leaf xs => by simp [RowTree.all, RowTree.toList]
  | .branch l r => by
    simp only [RowTree.all, RowTree.toList, Bool.and_eq_true, List.mem_append]
    rw [RowTree.all_iff_mem_toList p l, RowTree.all_iff_mem_toList p r]
    exact ⟨fun ⟨hl, hr⟩ x hx => hx.elim (hl x) (hr x),
      fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩

lemma listNodup_iff_nodup : ∀ (l : List ℕ), listNodup l = true ↔ l.Nodup
  | [] => by simp [listNodup]
  | x :: xs => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    rw [listNodup_iff_nodup xs]
    have hc : xs.contains x = false ↔ x ∉ xs := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
    rw [hc]

end TrieAndTree

/-! ## Section 2: Six-Variable Pair Certificate Soundness (`CERT3` and `CERT2`) -/

section PairCertSoundness

/-- Base-`p` vector encoding as a function `Fin 6 → ZMod p`. -/
def vecF (p : ℕ) (x : ℕ) : Fin 6 → ZMod p :=
  fun i => (vecDigit p x i.1 : ZMod p)

/-- Row space of a list of base-`p` encoded vectors inside `Fin 6 → ZMod p`. -/
def rowSpace (p : ℕ) (s : List ℕ) : Submodule (ZMod p) (Fin 6 → ZMod p) :=
  Submodule.span (ZMod p) {v | ∃ x ∈ s, v = vecF p x}

lemma vecDigit_eq_div_mod (p : ℕ) (hp : p = 2 ∨ p = 3) (x i : ℕ) :
    vecDigit p x i = (x / p ^ i) % p := by
  rcases hp with rfl | rfl
  · simp only [vecDigit, beq_self_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  · simp [vecDigit]

lemma vecDigit_lt (p : ℕ) (hp : p = 2 ∨ p = 3) (x i : ℕ) : vecDigit p x i < p := by
  rw [vecDigit_eq_div_mod p hp]
  exact Nat.mod_lt _ (by omega)

lemma vecF_val (p : ℕ) (hp : p = 2 ∨ p = 3) (x : ℕ) (i : Fin 6) :
    (vecF p x i).val = vecDigit p x i.1 := by
  have : NeZero p := ⟨by omega⟩
  unfold vecF
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (vecDigit_lt p hp x i.1)]

private lemma base3_digit (d0 d1 d2 d3 d4 d5 : ℕ)
    (h0 : d0 < 3) (h1 : d1 < 3) (h2 : d2 < 3) (h3 : d3 < 3) (h4 : d4 < 3) (h5 : d5 < 3)
    (i : ℕ) (hi : i < 6) :
    (d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * d5))))) / 3 ^ i % 3 =
      match i with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | _ => d5 := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> norm_num <;> omega

private lemma base3_lt (d0 d1 d2 d3 d4 d5 : ℕ)
    (h0 : d0 < 3) (h1 : d1 < 3) (h2 : d2 < 3) (h3 : d3 < 3) (h4 : d4 < 3) (h5 : d5 < 3) :
    d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * d5)))) < 3 ^ 6 := by
  norm_num; omega

lemma vecDigit_vecAdd (p : ℕ) (hp : p = 2 ∨ p = 3) (x y i : ℕ) (hi : i < 6) :
    vecDigit p (vecAdd p 6 x y) i = (vecDigit p x i + vecDigit p y i) % p := by
  rcases hp with rfl | rfl
  · simp only [vecAdd, beq_self_eq_true, ↓reduceIte, vecDigit, Nat.shiftRight_eq_div_pow,
      Nat.and_one_is_mod]
    have hbit : ∀ n : ℕ, (n / 2 ^ i) % 2 = if n.testBit i then 1 else 0 := fun n => by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases h : (n / 2 ^ i) % 2 with
      | zero => simp
      | succ k =>
        have hlt : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hk : k = 0 := by omega
        subst hk; simp
    rw [hbit (Nat.xor x y), hbit x, hbit y, show Nat.xor x y = x ^^^ y from rfl, Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  · simp only [vecAdd, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.and_self, vecDigit, Nat.div_div_eq_div_mul]
    rw [base3_digit _ _ _ _ _ _
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) i hi]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> try omega
    all_goals norm_num

lemma vecF_vecAdd (p : ℕ) (hp : p = 2 ∨ p = 3) (x y : ℕ) :
    vecF p (vecAdd p 6 x y) = vecF p x + vecF p y := by
  ext i
  simp only [vecF, Pi.add_apply, vecDigit_vecAdd p hp x y i.1 i.2]
  rw [ZMod.natCast_mod, Nat.cast_add]

lemma vecF_vecScale (p : ℕ) (hp : p = 2 ∨ p = 3) (x c : ℕ) (hc : c = 1 ∨ c = p - 1) :
    vecF p (vecScale p 6 x c) = (c : ZMod p) • vecF p x := by
  rcases hc with rfl | rfl
  · simp [vecScale]
  · rcases hp with rfl | rfl
    · simp [vecScale]
    · simp only [vecScale, show (3 - 1 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      rw [vecF_vecAdd 3 (Or.inr rfl)]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change vecF 3 x i + vecF 3 x i = (2 : ZMod 3) * vecF 3 x i
      ring

lemma vecF_eq_zero_iff (p : ℕ) (hp : p = 2 ∨ p = 3) (x : ℕ) (hx : x < p ^ 6) :
    vecF p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hd : ∀ i < 6, (x / p ^ i) % p = 0 := by
      intro i hi
      have h1 := congrFun h ⟨i, hi⟩
      simp only [Pi.zero_apply] at h1
      have h2 := congrArg ZMod.val h1
      rw [vecF_val p hp x ⟨i, hi⟩, vecDigit_eq_div_mod p hp] at h2
      have : NeZero p := ⟨by omega⟩
      simpa using h2
    have h0 := hd 0 (by omega)
    have h1 := hd 1 (by omega)
    have h2 := hd 2 (by omega)
    have h3 := hd 3 (by omega)
    have h4 := hd 4 (by omega)
    have h5 := hd 5 (by omega)
    rcases hp with rfl | rfl <;> omega
  · rintro rfl
    ext i
    simp [vecF, vecDigit_eq_div_mod p hp]

lemma vecAdd_lt (p : ℕ) (hp : p = 2 ∨ p = 3) (x y : ℕ) (hx : x < p ^ 6) (hy : y < p ^ 6) :
    vecAdd p 6 x y < p ^ 6 := by
  rcases hp with rfl | rfl
  · simp only [vecAdd, beq_self_eq_true, ↓reduceIte]
    exact Nat.xor_lt_two_pow hx hy
  · simp only [vecAdd, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.and_self, Nat.div_div_eq_div_mul]
    exact base3_lt _ _ _ _ _ _
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))

lemma vecScale_lt (p : ℕ) (hp : p = 2 ∨ p = 3) (x c : ℕ) (hx : x < p ^ 6) :
    vecScale p 6 x c < p ^ 6 := by
  unfold vecScale
  split_ifs
  · exact hx
  · exact vecAdd_lt p hp x x hx hx

lemma vecPiv_spec (p : ℕ) (hp : p = 2 ∨ p = 3) (x : ℕ) (hx0 : x ≠ 0) (hx : x < p ^ 6) :
    vecPiv p 6 x < 6 ∧ vecDigit p x (vecPiv p 6 x) ≠ 0 := by
  have hgo : ∀ (k i : ℕ), i + k = 6 → (x / p ^ i) ≠ 0 →
      vecPiv.go p 6 k i (x / p ^ i) < 6 ∧ vecDigit p x (vecPiv.go p 6 k i (x / p ^ i)) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro i hik hne
      have hi6 : i = 6 := by omega
      subst hi6
      have : x / p ^ 6 = 0 := Nat.div_eq_of_lt hx
      exact (hne this).elim
    | succ k ih =>
      intro i hik hne
      simp only [vecPiv.go]
      by_cases hmod : (x / p ^ i) % p = 0
      · simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdiv : (x / p ^ i) / p = x / p ^ (i + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        rw [hdiv]
        have hne' : x / p ^ (i + 1) ≠ 0 := by
          intro hz
          have hq : x / p ^ i = p * ((x / p ^ i) / p) + (x / p ^ i) % p := (Nat.div_add_mod _ _).symm
          rw [hdiv, hz, hmod] at hq
          omega
        exact ih (i + 1) (by omega) hne'
      · simp only [bne_iff_ne, ne_eq, hmod, not_false_eq_true, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        rwa [vecDigit_eq_div_mod p hp]
  have h0 : x / p ^ 0 ≠ 0 := by simpa using hx0
  simpa [vecPiv] using hgo 6 0 rfl h0

/-- RREF pivot invariant for `pivs : List (ℕ × ℕ)` over `ZMod p` (`p ∈ {2, 3}`, `n = 6`). -/
def IsRrefPivots (p : ℕ) (pivs : List (ℕ × ℕ)) : Prop :=
  (pivs.map Prod.fst).Nodup ∧
  (∀ kv ∈ pivs, kv.1 < 6 ∧ kv.2 < p ^ 6 ∧ ∀ h : kv.1 < 6, vecF p kv.2 ⟨kv.1, h⟩ = 1) ∧
  (∀ kv₁ ∈ pivs, ∀ kv₂ ∈ pivs, kv₁.1 ≠ kv₂.1 →
    ∀ h2 : kv₂.1 < 6, vecF p kv₁.2 ⟨kv₂.1, h2⟩ = 0)

lemma rowSpace_subset_of_mem {p : ℕ} {s : List ℕ} {x : ℕ} (hx : x ∈ s) :
    vecF p x ∈ rowSpace p s :=
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma rowSpace_mono {p : ℕ} {s t : List ℕ} (h : ∀ x ∈ s, vecF p x ∈ rowSpace p t) :
    rowSpace p s ≤ rowSpace p t := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨x, hx, rfl⟩
  exact h x hx

lemma rowSpace_append {p : ℕ} (s t : List ℕ) :
    rowSpace p (s ++ t) = rowSpace p s ⊔ rowSpace p t := by
  unfold rowSpace
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  exact ⟨fun ⟨x, hx, hv⟩ => hx.elim (fun h => Or.inl ⟨x, h, hv⟩) (fun h => Or.inr ⟨x, h, hv⟩),
    fun h => h.elim (fun ⟨x, hx, hv⟩ => ⟨x, Or.inl hx, hv⟩) (fun ⟨x, hx, hv⟩ => ⟨x, Or.inr hx, hv⟩)⟩

lemma reduceVec_spec (p : ℕ) (hp : p = 2 ∨ p = 3) :
    ∀ (pivs : List (ℕ × ℕ)) (x : ℕ),
      IsRrefPivots p pivs → x < p ^ 6 →
      reduceVec p 6 x pivs < p ^ 6 ∧
      vecF p (reduceVec p 6 x pivs) - vecF p x ∈ rowSpace p (pivs.map Prod.snd) ∧
      (∀ kv ∈ pivs, ∀ hlt : kv.1 < 6, vecF p (reduceVec p 6 x pivs) ⟨kv.1, hlt⟩ = 0)
  | [], x, _, hx => by
    refine ⟨hx, ?_, fun _ h => by simp at h⟩
    simp [reduceVec]
  | (k, y) :: rest, x, hpiv, hx => by
    have hk6 : k < 6 := (hpiv.2.1 (k, y) (List.mem_cons_self ..)).1
    have hy6 : y < p ^ 6 := (hpiv.2.1 (k, y) (List.mem_cons_self ..)).2.1
    have hyk : vecF p y ⟨k, hk6⟩ = 1 := (hpiv.2.1 (k, y) (List.mem_cons_self ..)).2.2 hk6
    have hrest : IsRrefPivots p rest := by
      refine ⟨(List.nodup_cons.mp hpiv.1).2,
        fun kv hkv => hpiv.2.1 kv (List.mem_cons_of_mem _ hkv),
        fun kv₁ h₁ kv₂ h₂ hne hlt2 => hpiv.2.2 kv₁ (List.mem_cons_of_mem _ h₁) kv₂ (List.mem_cons_of_mem _ h₂) hne hlt2⟩
    have hrest_k : ∀ kv ∈ rest, vecF p kv.2 ⟨k, hk6⟩ = 0 := by
      intro kv hkv
      have hne : kv.1 ≠ k := by
        intro heq
        have hmem : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨kv, hkv, heq⟩
        exact (List.nodup_cons.mp hpiv.1).1 hmem
      exact hpiv.2.2 kv (List.mem_cons_of_mem _ hkv) (k, y) (List.mem_cons_self ..) hne hk6
    set a := vecDigit p x k
    set x' := if a == 0 then x else vecAdd p 6 x (vecScale p 6 y (p - a))
    have hx'lt : x' < p ^ 6 := by
      dsimp only [x']
      split_ifs
      · exact hx
      · exact vecAdd_lt p hp x _ hx (vecScale_lt p hp y (p - a) hy6)
    have hx'diff : vecF p x' - vecF p x ∈ rowSpace p (y :: rest.map Prod.snd) := by
      dsimp only [x']
      split_ifs with ha0
      · simp
      · have ha_ne : a ≠ 0 := by simpa using ha0
        have ha_lt : a < p := vecDigit_lt p hp x k
        have hpa : p - a = 1 ∨ p - a = p - 1 := by omega
        rw [vecF_vecAdd p hp, vecF_vecScale p hp y (p - a) hpa, add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (rowSpace_subset_of_mem (List.mem_cons_self ..))
    have hx'k : vecF p x' ⟨k, hk6⟩ = 0 := by
      dsimp only [x']
      split_ifs with ha0
      · have ha_eq : a = 0 := by simpa using ha0
        simp [vecF, a] at ha_eq ⊢; rw [ha_eq]; simp
      · have ha_ne : a ≠ 0 := by simpa using ha0
        have ha_lt : a < p := vecDigit_lt p hp x k
        have hpa : p - a = 1 ∨ p - a = p - 1 := by omega
        rw [vecF_vecAdd p hp, vecF_vecScale p hp y (p - a) hpa]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyk, mul_one]
        change (a : ZMod p) + ((p - a : ℕ) : ZMod p) = 0
        rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt ha_lt)]
        exact ZMod.natCast_self p
    obtain ⟨hlt, hdiff, hzeros⟩ := reduceVec_spec p hp rest x' hrest hx'lt
    refine ⟨hlt, ?_, ?_⟩
    · have hsub : rowSpace p (rest.map Prod.snd) ≤ rowSpace p (y :: rest.map Prod.snd) :=
        rowSpace_mono (fun z hz => rowSpace_subset_of_mem (List.mem_cons_of_mem _ hz))
      have h1 : vecF p (reduceVec p 6 x' rest) - vecF p x =
          (vecF p (reduceVec p 6 x' rest) - vecF p x') + (vecF p x' - vecF p x) := by abel
      change vecF p (reduceVec p 6 x' rest) - vecF p x ∈ rowSpace p (y :: rest.map Prod.snd)
      rw [h1]
      exact Submodule.add_mem _ (hsub hdiff) hx'diff
    · intro kv hkv hlt_kv
      rcases List.mem_cons.mp hkv with rfl | hkv'
      · -- kv = (k, y): since every row in rest has 0 in column k, adding elements of rowSpace rest keeps col k = 0
        have hzero_span : ∀ v ∈ rowSpace p (rest.map Prod.snd), v ⟨k, hlt_kv⟩ = 0 := by
          intro v hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨z, hz, rfl⟩
            obtain ⟨kv', hkv', rfl⟩ := List.mem_map.mp hz
            exact hrest_k kv' hkv'
          · rfl
          · intro u w _ _ hu hw; simp [hu, hw]
          · intro c u _ hu; simp [hu]
        have hd0 := hzero_span _ hdiff
        simp only [Pi.sub_apply, hx'k, sub_zero] at hd0
        exact hd0
      · exact hzeros kv hkv' hlt_kv

lemma elimCol_spec (p : ℕ) (hp : p = 2 ∨ p = 3) (k x : ℕ) (hk : k < 6) (hx : x < p ^ 6)
    (hxk : vecF p x ⟨k, hk⟩ = 1) :
    ∀ (pivs : List (ℕ × ℕ)),
      IsRrefPivots p pivs →
      (∀ kv ∈ pivs, kv.1 ≠ k) →
      (∀ kv ∈ pivs, ∀ hlt : kv.1 < 6, vecF p x ⟨kv.1, hlt⟩ = 0) →
      IsRrefPivots p (elimCol p 6 k x pivs) ∧
      (∀ kv ∈ elimCol p 6 k x pivs, kv.1 ≠ k ∧ vecF p kv.2 ⟨k, hk⟩ = 0) ∧
      rowSpace p (x :: (elimCol p 6 k x pivs).map Prod.snd) =
        rowSpace p (x :: pivs.map Prod.snd)
  | [], _, _, _ => ⟨⟨List.nodup_nil, by simp [elimCol], by simp [elimCol]⟩, by simp [elimCol], rfl⟩
  | (i, y) :: rest, hpiv, hne_k, hx_zeros => by
    have hi6 : i < 6 := (hpiv.2.1 (i, y) (List.mem_cons_self ..)).1
    have hy6 : y < p ^ 6 := (hpiv.2.1 (i, y) (List.mem_cons_self ..)).2.1
    have hyi : vecF p y ⟨i, hi6⟩ = 1 := (hpiv.2.1 (i, y) (List.mem_cons_self ..)).2.2 hi6
    have hik : i ≠ k := hne_k (i, y) (List.mem_cons_self ..)
    have hxi : vecF p x ⟨i, hi6⟩ = 0 := hx_zeros (i, y) (List.mem_cons_self ..) hi6
    have hrest : IsRrefPivots p rest :=
      ⟨(List.nodup_cons.mp hpiv.1).2,
       fun kv hkv => hpiv.2.1 kv (List.mem_cons_of_mem _ hkv),
       fun kv₁ h₁ kv₂ h₂ hne hlt2 => hpiv.2.2 kv₁ (List.mem_cons_of_mem _ h₁) kv₂ (List.mem_cons_of_mem _ h₂) hne hlt2⟩
    obtain ⟨hrest_piv, hrest_k, hrest_span⟩ := elimCol_spec p hp k x hk hx hxk rest hrest
      (fun kv hkv => hne_k kv (List.mem_cons_of_mem _ hkv))
      (fun kv hkv hlt => hx_zeros kv (List.mem_cons_of_mem _ hkv) hlt)
    set a := vecDigit p y k
    set y' := if a == 0 then y else vecAdd p 6 y (vecScale p 6 x (p - a))
    have hy'lt : y' < p ^ 6 := by
      dsimp only [y']
      split_ifs
      · exact hy6
      · exact vecAdd_lt p hp y _ hy6 (vecScale_lt p hp x (p - a) hx)
    have hy'eq : ∃ c : ZMod p, vecF p y' = vecF p y + c • vecF p x := by
      dsimp only [y']
      split_ifs with ha0
      · exact ⟨0, by simp⟩
      · have ha_ne : a ≠ 0 := by simpa using ha0
        have ha_lt : a < p := vecDigit_lt p hp y k
        have hpa : p - a = 1 ∨ p - a = p - 1 := by omega
        exact ⟨((p - a : ℕ) : ZMod p), by rw [vecF_vecAdd p hp, vecF_vecScale p hp x (p - a) hpa]⟩
    have hy'k : vecF p y' ⟨k, hk⟩ = 0 := by
      dsimp only [y']
      split_ifs with ha0
      · have ha_eq : a = 0 := by simpa using ha0
        simp [vecF, a] at ha_eq ⊢; rw [ha_eq]; simp
      · have ha_ne : a ≠ 0 := by simpa using ha0
        have ha_lt : a < p := vecDigit_lt p hp y k
        have hpa : p - a = 1 ∨ p - a = p - 1 := by omega
        rw [vecF_vecAdd p hp, vecF_vecScale p hp x (p - a) hpa]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxk, mul_one]
        change (a : ZMod p) + ((p - a : ℕ) : ZMod p) = 0
        rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt ha_lt)]
        exact ZMod.natCast_self p
    have hmap_fst : ∀ l : List (ℕ × ℕ), (elimCol p 6 k x l).map Prod.fst = l.map Prod.fst := by
      intro l
      induction l with
      | nil => rfl
      | cons kv tl ihtl => simp [elimCol, ihtl]
    have hmem_elim : ∀ kv ∈ elimCol p 6 k x rest,
        ∃ y0, (kv.1, y0) ∈ rest ∧ ∃ c : ZMod p, vecF p kv.2 = vecF p y0 + c • vecF p x := by
      have hgen : ∀ (l : List (ℕ × ℕ)) (kv : ℕ × ℕ), kv ∈ elimCol p 6 k x l →
          ∃ y0, (kv.1, y0) ∈ l ∧ ∃ c : ZMod p, vecF p kv.2 = vecF p y0 + c • vecF p x := by
        intro l
        induction l with
        | nil => intro kv hkv; simp [elimCol] at hkv
        | cons hd tl ihtl =>
          intro kv hkv
          simp only [elimCol, List.mem_cons] at hkv
          rcases hkv with rfl | hkv'
          · refine ⟨hd.2, List.mem_cons_self .., ?_⟩
            by_cases ha0 : (vecDigit p hd.2 k == 0) = true
            · exact ⟨0, by simp [ha0]⟩
            · have ha_ne : vecDigit p hd.2 k ≠ 0 := by simpa using ha0
              have ha_lt : vecDigit p hd.2 k < p := vecDigit_lt p hp hd.2 k
              have hpa : p - vecDigit p hd.2 k = 1 ∨ p - vecDigit p hd.2 k = p - 1 := by omega
              refine ⟨((p - vecDigit p hd.2 k : ℕ) : ZMod p), ?_⟩
              simp only [ha0, Bool.false_eq_true, ↓reduceIte]
              rw [vecF_vecAdd p hp, vecF_vecScale p hp x _ hpa]
          · obtain ⟨y0, hy0, c, hc⟩ := ihtl kv hkv'
            exact ⟨y0, List.mem_cons_of_mem _ hy0, c, hc⟩
      exact hgen rest
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp only [elimCol, List.map_cons, List.nodup_cons, hmap_fst]
        exact List.nodup_cons.mp hpiv.1
      · intro kv hkv
        simp only [elimCol, List.mem_cons] at hkv
        rcases hkv with rfl | hkv'
        · refine ⟨hi6, hy'lt, fun _ => ?_⟩
          obtain ⟨c, hc⟩ := hy'eq
          rw [hc]
          simp [hyi, hxi]
        · exact hrest_piv.2.1 kv hkv'
      · intro kv₁ h₁ kv₂ h₂ hne hlt2
        simp only [elimCol, List.mem_cons] at h₁ h₂
        rcases h₁ with rfl | h₁' <;> rcases h₂ with rfl | h₂'
        · exact (hne rfl).elim
        · obtain ⟨y0, hy0, _⟩ := hmem_elim kv₂ h₂'
          obtain ⟨c, hc⟩ := hy'eq
          have hx2 : vecF p x ⟨kv₂.1, hlt2⟩ = 0 :=
            hx_zeros (kv₂.1, y0) (List.mem_cons_of_mem _ hy0) hlt2
          have hy2 : vecF p y ⟨kv₂.1, hlt2⟩ = 0 :=
            hpiv.2.2 (i, y) (List.mem_cons_self ..) (kv₂.1, y0) (List.mem_cons_of_mem _ hy0) hne hlt2
          rw [hc]
          simp [hy2, hx2]
        · obtain ⟨y0, hy0, c, hc⟩ := hmem_elim kv₁ h₁'
          have hy0i : vecF p y0 ⟨i, hlt2⟩ = 0 :=
            hpiv.2.2 (kv₁.1, y0) (List.mem_cons_of_mem _ hy0) (i, y) (List.mem_cons_self ..) hne hlt2
          rw [hc]
          simp [hy0i, hxi]
        · exact hrest_piv.2.2 kv₁ h₁' kv₂ h₂' hne hlt2
    · intro kv hkv
      simp only [elimCol, List.mem_cons] at hkv
      rcases hkv with rfl | hkv'
      · exact ⟨hik, hy'k⟩
      · exact hrest_k kv hkv'
    · simp only [elimCol, List.map_cons]
      have hlhs : rowSpace p (x :: y' :: (elimCol p 6 k x rest).map Prod.snd) =
          rowSpace p [y'] ⊔ rowSpace p (x :: (elimCol p 6 k x rest).map Prod.snd) := by
        have h1 : x :: y' :: (elimCol p 6 k x rest).map Prod.snd =
            [x] ++ ([y'] ++ (elimCol p 6 k x rest).map Prod.snd) := rfl
        have h2 : x :: (elimCol p 6 k x rest).map Prod.snd =
            [x] ++ (elimCol p 6 k x rest).map Prod.snd := rfl
        rw [h1, h2, rowSpace_append, rowSpace_append, rowSpace_append, sup_left_comm]
      have hrhs : rowSpace p (x :: y :: rest.map Prod.snd) =
          rowSpace p [y] ⊔ rowSpace p (x :: rest.map Prod.snd) := by
        have h1 : x :: y :: rest.map Prod.snd = [x] ++ ([y] ++ rest.map Prod.snd) := rfl
        have h2 : x :: rest.map Prod.snd = [x] ++ rest.map Prod.snd := rfl
        rw [h1, h2, rowSpace_append, rowSpace_append, rowSpace_append, sup_left_comm]
      rw [hlhs, hrhs, hrest_span]
      obtain ⟨c, hc⟩ := hy'eq
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        refine Submodule.span_le.mpr (by
          rintro _ ⟨z, hz, rfl⟩
          rw [List.mem_singleton.mp hz, hc]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (rowSpace_subset_of_mem (List.mem_singleton_self y)))
            (Submodule.smul_mem _ c (Submodule.mem_sup_right (rowSpace_subset_of_mem (List.mem_cons_self ..)))))
      · refine sup_le ?_ le_sup_right
        refine Submodule.span_le.mpr (by
          rintro _ ⟨z, hz, rfl⟩
          rw [List.mem_singleton.mp hz]
          have hy_eq : vecF p y = vecF p y' - c • vecF p x := by rw [hc]; abel
          rw [hy_eq]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left (rowSpace_subset_of_mem (List.mem_singleton_self y')))
            (Submodule.smul_mem _ c (Submodule.mem_sup_right (rowSpace_subset_of_mem (List.mem_cons_self ..)))))

lemma insertPivot_mem_iff (k x : ℕ) : ∀ (pivs : List (ℕ × ℕ)) (kv : ℕ × ℕ),
    kv ∈ insertPivot k x pivs ↔ kv = (k, x) ∨ kv ∈ pivs
  | [], kv => by simp [insertPivot]
  | (i, y) :: rest, kv => by
    simp only [insertPivot]
    split_ifs
    · simp [List.mem_cons]
    · simp only [List.mem_cons, insertPivot_mem_iff k x rest kv]; tauto

lemma insertPivot_map_fst_nodup (k x : ℕ) : ∀ (pivs : List (ℕ × ℕ)),
    (pivs.map Prod.fst).Nodup → (∀ kv ∈ pivs, kv.1 ≠ k) →
    ((insertPivot k x pivs).map Prod.fst).Nodup
  | [], _, _ => by simp [insertPivot]
  | (i, y) :: rest, hnd, hne => by
    simp only [insertPivot]
    split_ifs
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, List.nodup_cons.mp hnd⟩
      rcases List.mem_cons.mp hm with heq | hm'
      · exact hne (i, y) (List.mem_cons_self ..) heq.symm
      · obtain ⟨kv, hkv, hkv1⟩ := List.mem_map.mp hm'
        exact hne kv (List.mem_cons_of_mem _ hkv) hkv1
    · simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨fun hm => ?_, insertPivot_map_fst_nodup k x rest hnd.2
        (fun kv hkv => hne kv (List.mem_cons_of_mem _ hkv))⟩
      obtain ⟨kv, hkv, hkv1⟩ := List.mem_map.mp hm
      rcases (insertPivot_mem_iff k x rest kv).mp hkv with rfl | hkv'
      · exact hne (i, y) (List.mem_cons_self ..) hkv1.symm
      · exact hnd.1 (List.mem_map.mpr ⟨kv, hkv', hkv1⟩)

lemma rowSpace_insertPivot (p k x : ℕ) (pivs : List (ℕ × ℕ)) :
    rowSpace p ((insertPivot k x pivs).map Prod.snd) = rowSpace p (x :: pivs.map Prod.snd) := by
  apply le_antisymm
  · refine rowSpace_mono (fun z hz => ?_)
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hz
    rcases (insertPivot_mem_iff k x pivs kv).mp hkv with rfl | hkv'
    · exact rowSpace_subset_of_mem (List.mem_cons_self ..)
    · exact rowSpace_subset_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨kv, hkv', rfl⟩))
  · refine rowSpace_mono (fun z hz => ?_)
    rcases List.mem_cons.mp hz with hzx | hz'
    · rw [hzx]
      exact rowSpace_subset_of_mem (List.mem_map.mpr ⟨(k, x), (insertPivot_mem_iff k x pivs (k, x)).mpr (Or.inl rfl), rfl⟩)
    · obtain ⟨kv, hkv, hkv_eq⟩ := List.mem_map.mp hz'
      rw [← hkv_eq]
      exact rowSpace_subset_of_mem (List.mem_map.mpr ⟨kv, (insertPivot_mem_iff k x pivs kv).mpr (Or.inr hkv), rfl⟩)

lemma rrefPivots_spec (p : ℕ) (hp : p = 2 ∨ p = 3) (rows : List ℕ) (pivs : List (ℕ × ℕ))
    (h : rrefPivots p 6 rows = some pivs) :
    IsRrefPivots p pivs ∧ rowSpace p (pivs.map Prod.snd) = rowSpace p rows := by
  have hgo : ∀ (rs : List ℕ) (acc res : List (ℕ × ℕ)),
      IsRrefPivots p acc →
      rrefPivots.go p 6 (powNat p 6) rs acc = some res →
      IsRrefPivots p res ∧ rowSpace p (res.map Prod.snd) = rowSpace p (rs ++ acc.map Prod.snd) := by
    intro rs
    induction rs with
    | nil =>
      intro acc res hacc hres
      simp only [rrefPivots.go, Option.some.injEq] at hres
      subst hres
      exact ⟨hacc, rfl⟩
    | cons r rest ih =>
      intro acc res hacc hres
      simp only [rrefPivots.go] at hres
      by_cases hbad : (r == 0 || r ≥ powNat p 6) = true
      · simp [hbad] at hres
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hres
        have hr_lt : r < p ^ 6 := by
          have hp6 : powNat p 6 = p ^ 6 := by rcases hp with rfl | rfl <;> rfl
          simp only [Bool.or_eq_true, beq_iff_eq, not_or, hp6] at hbad
          have hge := hbad.2
          simp only [decide_eq_true_eq] at hge
          omega
        set x := reduceVec p 6 r acc
        obtain ⟨hx_lt, hx_diff, hx_zeros⟩ := reduceVec_spec p hp acc r hacc hr_lt
        by_cases hx0 : (x == 0) = true
        · simp only [hx0, ↓reduceIte] at hres
          have hx_eq0 : x = 0 := by simpa using hx0
          obtain ⟨hres_piv, hres_sp⟩ := ih acc res hacc hres
          refine ⟨hres_piv, ?_⟩
          rw [hres_sp]
          have hr_mem : vecF p r ∈ rowSpace p (acc.map Prod.snd) := by
            change vecF p x - vecF p r ∈ rowSpace p (acc.map Prod.snd) at hx_diff
            rw [hx_eq0] at hx_diff
            have hxF0 : vecF p 0 = 0 := (vecF_eq_zero_iff p hp 0 (by rcases hp with rfl | rfl <;> norm_num)).mpr rfl
            rw [hxF0, zero_sub] at hx_diff
            simpa using Submodule.neg_mem _ hx_diff
          apply le_antisymm
          · exact rowSpace_mono (fun z hz => rowSpace_subset_of_mem (List.mem_cons_of_mem _ hz))
          · refine rowSpace_mono (fun z hz => ?_)
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact (rowSpace_mono (fun u hu => rowSpace_subset_of_mem (List.mem_append_right _ hu))) hr_mem
            · exact rowSpace_subset_of_mem hz'
        · simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hres
          have hx_ne : x ≠ 0 := by simpa using hx0
          obtain ⟨hk_lt, hxk_ne⟩ := vecPiv_spec p hp x hx_ne hx_lt
          set k := vecPiv p 6 x
          set d := vecDigit p x k
          set x₁ := vecScale p 6 x d
          have hd_lt : d < p := vecDigit_lt p hp x k
          have hd_cases : d = 1 ∨ d = p - 1 := by omega
          have hx₁_lt : x₁ < p ^ 6 := vecScale_lt p hp x d hx_lt
          have hx₁_F : vecF p x₁ = (d : ZMod p) • vecF p x := vecF_vecScale p hp x d hd_cases
          have hx₁_k : vecF p x₁ ⟨k, hk_lt⟩ = 1 := by
            rw [hx₁_F]
            simp only [Pi.smul_apply, smul_eq_mul]
            change (d : ZMod p) * (d : ZMod p) = 1
            rcases hp with rfl | rfl <;> rcases hd_cases with hd1 | hd1 <;> rw [hd1] <;> decide
          have hk_fresh : ∀ kv ∈ acc, kv.1 ≠ k := by
            intro kv hkv heq
            have h0 := hx_zeros kv hkv (by omega)
            have h1 : vecF p x ⟨k, hk_lt⟩ = 0 := by convert h0 using 2; exact Fin.ext heq.symm
            have h2 := congrArg ZMod.val h1
            rw [vecF_val p hp x ⟨k, hk_lt⟩] at h2
            have : NeZero p := ⟨by omega⟩
            simp only [ZMod.val_zero] at h2
            exact hxk_ne h2
          have hx₁_zeros : ∀ kv ∈ acc, ∀ hlt : kv.1 < 6, vecF p x₁ ⟨kv.1, hlt⟩ = 0 := by
            intro kv hkv hlt
            rw [hx₁_F]
            have hz : vecF p x ⟨kv.1, hlt⟩ = 0 := hx_zeros kv hkv hlt
            simp [hz]
          obtain ⟨helim_piv, helim_k, helim_sp⟩ :=
            elimCol_spec p hp k x₁ hk_lt hx₁_lt hx₁_k acc hacc hk_fresh hx₁_zeros
          set acc' := insertPivot k x₁ (elimCol p 6 k x₁ acc)
          have hacc'_piv : IsRrefPivots p acc' := by
            refine ⟨insertPivot_map_fst_nodup k x₁ _ helim_piv.1 (fun kv hkv => (helim_k kv hkv).1),
              ?_, ?_⟩
            · intro kv hkv
              rcases (insertPivot_mem_iff k x₁ _ kv).mp hkv with rfl | hkv'
              · exact ⟨hk_lt, hx₁_lt, fun _ => hx₁_k⟩
              · exact helim_piv.2.1 kv hkv'
            · intro kv₁ h₁ kv₂ h₂ hne hlt2
              rcases (insertPivot_mem_iff k x₁ _ kv₁).mp h₁ with rfl | h₁' <;>
                rcases (insertPivot_mem_iff k x₁ _ kv₂).mp h₂ with rfl | h₂'
              · exact (hne rfl).elim
              · have hmap_fst : ∀ l : List (ℕ × ℕ), (elimCol p 6 k x₁ l).map Prod.fst = l.map Prod.fst := by
                  intro l; induction l with | nil => rfl | cons _ _ ih => simp [elimCol, ih]
                have hmem_fst : kv₂.1 ∈ acc.map Prod.fst := by
                  rw [← hmap_fst acc]
                  exact List.mem_map.mpr ⟨kv₂, h₂', rfl⟩
                obtain ⟨kv₂', hkv₂', hkv₂'_eq⟩ := List.mem_map.mp hmem_fst
                convert hx₁_zeros kv₂' hkv₂' (by omega) using 2
                exact Fin.ext hkv₂'_eq.symm
              · exact (helim_k kv₁ h₁').2
              · exact helim_piv.2.2 kv₁ h₁' kv₂ h₂' hne hlt2
          obtain ⟨hres_piv, hres_sp⟩ := ih acc' res hacc'_piv hres
          refine ⟨hres_piv, ?_⟩
          rw [hres_sp, rowSpace_append, rowSpace_insertPivot, helim_sp]
          -- Show rowSpace(x₁ :: acc) = rowSpace(r :: acc)
          have hrx : rowSpace p (x₁ :: acc.map Prod.snd) = rowSpace p (r :: acc.map Prod.snd) := by
            have h1 : rowSpace p (x₁ :: acc.map Prod.snd) = rowSpace p [x₁] ⊔ rowSpace p (acc.map Prod.snd) := by
              change rowSpace p ([x₁] ++ acc.map Prod.snd) = _; exact rowSpace_append _ _
            have h2 : rowSpace p (r :: acc.map Prod.snd) = rowSpace p [r] ⊔ rowSpace p (acc.map Prod.snd) := by
              change rowSpace p ([r] ++ acc.map Prod.snd) = _; exact rowSpace_append _ _
            rw [h1, h2]
            have hd_inv : (d : ZMod p) * (d : ZMod p) = 1 := by
              rcases hp with rfl | rfl <;> rcases hd_cases with hd1 | hd1 <;> rw [hd1] <;> decide
            apply le_antisymm
            · refine sup_le (Submodule.span_le.mpr (by
                rintro _ ⟨z, hz, rfl⟩
                rw [List.mem_singleton.mp hz]
                have hx_eq : vecF p x = vecF p r + (vecF p x - vecF p r) := by abel
                rw [hx₁_F, hx_eq]
                exact Submodule.smul_mem _ _ (Submodule.add_mem _
                  (Submodule.mem_sup_left (rowSpace_subset_of_mem (List.mem_singleton_self r)))
                  (Submodule.mem_sup_right hx_diff)))) le_sup_right
            · refine sup_le (Submodule.span_le.mpr (by
                rintro _ ⟨z, hz, rfl⟩
                rw [List.mem_singleton.mp hz]
                have hr_eq : vecF p r = (d : ZMod p) • vecF p x₁ - (vecF p x - vecF p r) := by
                  rw [hx₁_F, smul_smul, hd_inv, one_smul]; abel
                rw [hr_eq]
                exact Submodule.sub_mem _
                  (Submodule.smul_mem _ _ (Submodule.mem_sup_left (rowSpace_subset_of_mem (List.mem_singleton_self x₁))))
                  (Submodule.mem_sup_right hx_diff))) le_sup_right
          rw [hrx]
          change rowSpace p rest ⊔ rowSpace p ([r] ++ acc.map Prod.snd) =
            rowSpace p ([r] ++ (rest ++ acc.map Prod.snd))
          rw [rowSpace_append, rowSpace_append, rowSpace_append, sup_left_comm]
  have hinit : IsRrefPivots p [] := ⟨List.nodup_nil, by simp, by simp⟩
  have ⟨hpiv, hsp⟩ := hgo rows [] pivs hinit h
  simpa using And.intro hpiv hsp

lemma rref_linearIndependent (p : ℕ) (hp : p = 2 ∨ p = 3) (pivs : List (ℕ × ℕ))
    (hpiv : IsRrefPivots p pivs) :
    letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
    LinearIndependent (ZMod p) (fun j : Fin pivs.length => vecF p (pivs.get j).2) := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j₀
  have hj₀_mem : pivs.get j₀ ∈ pivs := List.get_mem pivs j₀
  have hk_lt : (pivs.get j₀).1 < 6 := (hpiv.2.1 _ hj₀_mem).1
  have hval := congrFun hg ⟨(pivs.get j₀).1, hk_lt⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hterm : ∀ j : Fin pivs.length,
      g j * vecF p (pivs.get j).2 ⟨(pivs.get j₀).1, hk_lt⟩ = if j = j₀ then g j₀ else 0 := by
    intro j
    by_cases hjj : j = j₀
    · subst hjj
      rw [(hpiv.2.1 _ hj₀_mem).2.2 hk_lt, mul_one]
      simp
    · have hne : (pivs.get j).1 ≠ (pivs.get j₀).1 := by
        intro heq
        have hnd := hpiv.1
        rw [List.nodup_iff_injective_get] at hnd
        have hget : (pivs.map Prod.fst).get (j.cast (by simp)) =
            (pivs.map Prod.fst).get (j₀.cast (by simp)) := by
          simpa using heq
        have := hnd hget
        exact hjj (Fin.ext (by simpa using congrArg Fin.val this))
      rw [hpiv.2.2 _ (List.get_mem pivs j) _ hj₀_mem hne hk_lt, mul_zero]
      simp [hjj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
  exact hval

lemma rref_spec (p : ℕ) (hp : p = 2 ∨ p = 3) (rows s : List ℕ) (h : rref p 6 rows = some s) :
    letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
    rowSpace p s = rowSpace p rows ∧
    Module.finrank (ZMod p) (rowSpace p s) = s.length ∧
    LinearIndependent (ZMod p) (fun j : Fin s.length => vecF p (s.get j)) := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  unfold rref at h
  cases hpv : rrefPivots p 6 rows with
  | none => simp [hpv] at h
  | some pivs =>
    simp only [hpv, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hpiv, hsp⟩ := rrefPivots_spec p hp rows pivs hpv
    have hli : LinearIndependent (ZMod p) (fun j : Fin (pivs.map Prod.snd).length =>
        vecF p ((pivs.map Prod.snd).get j)) := by
      have hli0 := rref_linearIndependent p hp pivs hpiv
      have hlen : (pivs.map Prod.snd).length = pivs.length := List.length_map _
      have heq : (fun j : Fin (pivs.map Prod.snd).length => vecF p ((pivs.map Prod.snd).get j)) =
          (fun j : Fin pivs.length => vecF p (pivs.get j).2) ∘ (finCongr hlen) := by
        funext j; simp
      rw [heq]
      exact hli0.comp _ (finCongr hlen).injective
    have hspan_range : Submodule.span (ZMod p)
        (Set.range (fun j : Fin (pivs.map Prod.snd).length => vecF p ((pivs.map Prod.snd).get j))) =
        rowSpace p (pivs.map Prod.snd) := by
      unfold rowSpace
      congr 1
      ext v
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨(pivs.map Prod.snd).get j, List.get_mem _ j, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
        exact ⟨j, rfl⟩
    have hrank : Module.finrank (ZMod p) (rowSpace p (pivs.map Prod.snd)) = (pivs.map Prod.snd).length := by
      rw [← hspan_range, finrank_span_eq_card hli, Fintype.card_fin]
    exact ⟨hsp, hrank, hli⟩

lemma spaceCheck_spec (p : ℕ) (hp : p = 2 ∨ p = 3) (rows s : List ℕ)
    (h : spaceCheck p 6 rows = some s) :
    letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
    rref p 6 rows = some s ∧ rowSpace p s = rowSpace p rows ∧
    Module.finrank (ZMod p) (rowSpace p s) = s.length ∧ s.length = rows.length := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  unfold spaceCheck at h
  cases hr : rref p 6 rows with
  | none => simp [hr] at h
  | some s' =>
    simp only [hr] at h
    by_cases hlen : (s'.length == rows.length) = true
    · simp only [hlen, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨hsp, hrank, _⟩ := rref_spec p hp rows s' hr
      exact ⟨rfl, hsp, hrank, by simpa using hlen⟩
    · simp [hlen] at h

/-! ### Permutation Equiv & Base-`p` Digit Permutations -/

lemma sum_digits_div_mod (p : ℕ) (hp : 2 ≤ p) :
    ∀ (n : ℕ) (c : Fin n → ℕ), (∀ i, c i < p) → ∀ (k : Fin n),
      ((∑ i : Fin n, c i * p ^ i.1) / p ^ k.1) % p = c k
  | 0, _, _, k => Fin.elim0 k
  | n + 1, c, hc, k => by
    rw [Fin.sum_univ_succ]
    have hpow : ∀ i : Fin n, c i.succ * p ^ i.succ.1 = p * (c i.succ * p ^ i.1) := by
      intro i; simp [pow_succ]; ring
    simp_rw [hpow, ← Finset.mul_sum]
    set rest := ∑ i : Fin n, c i.succ * p ^ i.1
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
    · intro j
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Fin.val_zero, pow_zero]
      have hdiv : (c 0 * 1 + p * rest) / p = rest := by
        rw [mul_one, add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (hc 0), add_zero]
      rw [hdiv]
      exact sum_digits_div_mod p hp n (fun i => c i.succ) (fun i => hc i.succ) j

/-- Extract the `Fin 6 ≃ Fin 6` permutation from a valid 6-coordinate pair permutation. -/
noncomputable def pairPermEquiv (perm : List ℕ) (h : isValidPairPerm 6 perm = true) : Fin 6 ≃ Fin 6 := by
  have hlen : perm.length = 6 := by
    simp only [isValidPairPerm, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1
  have hnd : perm.Nodup := by
    simp only [isValidPairPerm, Bool.and_eq_true] at h
    exact (listNodup_iff_nodup perm).mp h.1.1.2
  have hlt : ∀ j : Fin 6, perm.get (j.cast hlen.symm) < 6 := by
    intro j
    simp only [isValidPairPerm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.2 _ (List.get_mem perm _)
  let f : Fin 6 → Fin 6 := fun j => ⟨perm.get (j.cast hlen.symm), hlt j⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hget : perm.get (a.cast hlen.symm) = perm.get (b.cast hlen.symm) :=
      congrArg Fin.val hab
    rw [List.nodup_iff_injective_get] at hnd
    exact Fin.ext (by simpa using congrArg Fin.val (hnd hget))
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)

lemma pairPermEquiv_val (perm : List ℕ) (h : isValidPairPerm 6 perm = true) (j : Fin 6) :
    (pairPermEquiv perm h j).1 = perm[j.1]'(by
      simp only [isValidPairPerm, Bool.and_eq_true, beq_iff_eq] at h; omega) := by
  simp [pairPermEquiv]

/-- Every valid 6-coordinate pair permutation either preserves `{0,1,2}` and `{3,4,5}` or swaps them. -/
lemma pairPermEquiv_block (perm : List ℕ) (h : isValidPairPerm 6 perm = true) :
    ∃ swap : Bool, ∀ j : Fin 6,
      ((pairPermEquiv perm h j).1 < 3) ↔ (if swap then ¬(j.1 < 3) else j.1 < 3) := by
  have hblock := h
  simp only [isValidPairPerm, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hblock
  have hlen : perm.length = 6 := hblock.1.1.1
  rcases hblock.2 with ⟨htake, hdrop⟩ | ⟨htake, hdrop⟩
  · refine ⟨false, fun j => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, pairPermEquiv_val]
    by_cases hj : j.1 < 3
    · have hmem : perm[j.1]'(by omega) ∈ perm.take 3 := by
        have : j.1 < (perm.take 3).length := by simp [hlen]; omega
        have heq : (perm.take 3)[j.1]'this = perm[j.1]'(by omega) := List.getElem_take
        rw [← heq]; exact List.getElem_mem this
      exact ⟨fun _ => hj, fun _ => htake _ hmem⟩
    · have hmem : perm[j.1]'(by omega) ∈ perm.drop 3 := by
        have : j.1 - 3 < (perm.drop 3).length := by simp [hlen]; omega
        have heq : (perm.drop 3)[j.1 - 3]'this = perm[j.1]'(by omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← heq]; exact List.getElem_mem this
      have hge := hdrop _ hmem
      exact ⟨fun hlt => by omega, fun hlt => (hj hlt).elim⟩
  · refine ⟨true, fun j => ?_⟩
    simp only [↓reduceIte, pairPermEquiv_val]
    by_cases hj : j.1 < 3
    · have hmem : perm[j.1]'(by omega) ∈ perm.take 3 := by
        have : j.1 < (perm.take 3).length := by simp [hlen]; omega
        have heq : (perm.take 3)[j.1]'this = perm[j.1]'(by omega) := List.getElem_take
        rw [← heq]; exact List.getElem_mem this
      have hge := htake _ hmem
      exact ⟨fun hlt => by omega, fun hnot => (hnot hj).elim⟩
    · have hmem : perm[j.1]'(by omega) ∈ perm.drop 3 := by
        have : j.1 - 3 < (perm.drop 3).length := by simp [hlen]; omega
        have heq : (perm.drop 3)[j.1 - 3]'this = perm[j.1]'(by omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← heq]; exact List.getElem_mem this
      have hlt := hdrop _ hmem
      exact ⟨fun _ => hj, fun _ => hlt⟩

lemma vecPerm_eq_sum (p : ℕ) (hp : p = 2 ∨ p = 3) (perm : List ℕ)
    (hperm : isValidPairPerm 6 perm = true) (x : ℕ) :
    vecPerm p perm x = ∑ j : Fin 6, vecDigit p x j.1 * p ^ (pairPermEquiv perm hperm j).1 := by
  have hlen : perm.length = 6 := by
    simp only [isValidPairPerm, Bool.and_eq_true, beq_iff_eq] at hperm
    exact hperm.1.1.1
  have hgo : ∀ (l : List ℕ) (k acc : ℕ),
      vecPerm.go p l (x / p ^ k) acc =
        acc + ∑ j : Fin l.length, ((x / p ^ (k + j.1)) % p) * p ^ (l.get j) := by
    intro l
    induction l with
    | nil => intro k acc; simp [vecPerm.go]
    | cons d rest ih =>
      intro k acc
      simp only [vecPerm.go]
      by_cases h0 : x / p ^ k = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        symm
        rw [add_eq_left]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hj0 : x / p ^ (k + j.1) = 0 := by
          rw [pow_add, ← Nat.div_div_eq_div_mul, h0, Nat.zero_div]
        simp [hj0]
      · simp only [beq_iff_eq, h0, ↓reduceIte]
        have hdiv : (x / p ^ k) / p = x / p ^ (k + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        rw [hdiv, ih (k + 1)]
        have hsum_succ : ∑ j : Fin (d :: rest).length, x / p ^ (k + j.1) % p * p ^ (d :: rest).get j =
            x / p ^ k % p * p ^ d + ∑ j : Fin rest.length, x / p ^ (k + 1 + j.1) % p * p ^ rest.get j := by
          have h1 := Fin.sum_univ_succ (n := rest.length)
            (fun j : Fin (rest.length + 1) => x / p ^ (k + j.1) % p * p ^ (d :: rest)[j.1])
          simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
            Fin.val_zero, add_zero, Fin.val_succ] at h1 ⊢
          change (∑ j : Fin (rest.length + 1), x / p ^ (k + j.1) % p * p ^ (d :: rest)[j.1]) = _
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have : k + (j.1 + 1) = k + 1 + j.1 := by omega
          rw [this]
        rw [hsum_succ]
        have hterm : (if (x / p ^ k) % p = 0 then acc else acc + (x / p ^ k) % p * p ^ d) =
            acc + (x / p ^ k) % p * p ^ d := by
          split_ifs with hm
          · simp [hm]
          · rfl
        rw [hterm, add_assoc]
  have h0 := hgo perm 0 0
  simp only [pow_zero, Nat.div_one, zero_add] at h0
  rw [vecPerm, h0]
  refine Fintype.sum_equiv (finCongr hlen) _ _ (fun j => ?_)
  simp only [vecDigit_eq_div_mod p hp, List.get_eq_getElem, finCongr_apply, Fin.val_cast,
    pairPermEquiv_val]

lemma vecF_vecPerm (p : ℕ) (hp : p = 2 ∨ p = 3) (perm : List ℕ)
    (hperm : isValidPairPerm 6 perm = true) (x : ℕ) (l : Fin 6) :
    vecF p (vecPerm p perm x) l = vecF p x ((pairPermEquiv perm hperm).symm l) := by
  let e := pairPermEquiv perm hperm
  have hsum : vecPerm p perm x = ∑ i : Fin 6, vecDigit p x (e.symm i).1 * p ^ i.1 := by
    rw [vecPerm_eq_sum p hp perm hperm x]
    exact Fintype.sum_equiv e _ _ (fun j => by simp [e])
  have hdig : vecDigit p (vecPerm p perm x) l.1 = vecDigit p x (e.symm l).1 := by
    rw [vecDigit_eq_div_mod p hp, hsum]
    exact sum_digits_div_mod p (by omega) 6 (fun i => vecDigit p x (e.symm i).1)
      (fun i => vecDigit_lt p hp x _) l
  simp [vecF, hdig, e]

/-! ### Evaluating `Fin 6 → ZMod p` Linear Forms on `p`-Torsion Groups -/

section TorsionEval

variable {G : Type*} [AddCommGroup G]

lemma zmod_nsmul_add {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (a b : ZMod p) (g : G) :
    (a + b).val • g = a.val • g + b.val • g := by
  have : NeZero p := ⟨by omega⟩
  rw [ZMod.val_add]
  have hmod : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
    (Nat.div_add_mod _ _).symm
  have hsm : (a.val + b.val) • g = ((a.val + b.val) % p) • g := by
    conv_lhs => rw [hmod]
    rw [add_nsmul, mul_nsmul, ht g, smul_zero, zero_add]
  rw [← hsm, add_nsmul]

lemma zmod_nsmul_mul {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (a b : ZMod p) (g : G) :
    (a * b).val • g = a.val • (b.val • g) := by
  have : NeZero p := ⟨by omega⟩
  rw [ZMod.val_mul]
  have hmod : a.val * b.val = p * ((a.val * b.val) / p) + (a.val * b.val) % p :=
    (Nat.div_add_mod _ _).symm
  have hsm : (a.val * b.val) • g = ((a.val * b.val) % p) • g := by
    conv_lhs => rw [hmod]
    rw [add_nsmul, mul_nsmul, ht g, smul_zero, zero_add]
  rw [← hsm, mul_comm, mul_nsmul]

lemma zmod_nsmul_neg {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (a : ZMod p) (g : G) :
    (-a).val • g = -(a.val • g) := by
  have h := zmod_nsmul_add hp ht (-a) a g
  have : NeZero p := ⟨by omega⟩
  rw [neg_add_cancel, ZMod.val_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Evaluate any coordinate vector `w : Fin 6 → ZMod p` on a 6-tuple `z : Fin 6 → G`. -/
def evalZVec {p : ℕ} (w : Fin 6 → ZMod p) (z : Fin 6 → G) : G :=
  ∑ i : Fin 6, (w i).val • z i

lemma evalZVec_zero {p : ℕ} (hp : p = 2 ∨ p = 3) (z : Fin 6 → G) :
    evalZVec (0 : Fin 6 → ZMod p) z = 0 := by
  have : NeZero p := ⟨by omega⟩
  simp [evalZVec]

lemma evalZVec_add {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (u v : Fin 6 → ZMod p) (z : Fin 6 → G) :
    evalZVec (u + v) z = evalZVec u z + evalZVec v z := by
  unfold evalZVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => zmod_nsmul_add hp ht (u i) (v i) (z i))

lemma evalZVec_smul {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (c : ZMod p) (u : Fin 6 → ZMod p) (z : Fin 6 → G) :
    evalZVec (c • u) z = c.val • evalZVec u z := by
  unfold evalZVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => zmod_nsmul_mul hp ht c (u i) (z i))

lemma evalZVec_neg {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (u : Fin 6 → ZMod p) (z : Fin 6 → G) :
    evalZVec (-u) z = -evalZVec u z := by
  unfold evalZVec
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => zmod_nsmul_neg hp ht (u i) (z i))

lemma evalZVec_sub {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (u v : Fin 6 → ZMod p) (z : Fin 6 → G) :
    evalZVec (u - v) z = evalZVec u z - evalZVec v z := by
  rw [sub_eq_add_neg, evalZVec_add hp ht, evalZVec_neg hp ht, sub_eq_add_neg]

lemma evalZVec_sum {ι : Type*} {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (s : Finset ι) (f : ι → Fin 6 → ZMod p) (z : Fin 6 → G) :
    evalZVec (∑ j ∈ s, f j) z = ∑ j ∈ s, evalZVec (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalZVec_zero hp]
  | insert a t ha ih => rw [Finset.sum_insert ha, evalZVec_add hp ht, ih, Finset.sum_insert ha]

/-- Evaluate a list of encoded vectors `s : List ℕ` as a tuple `Fin s.length → G`. -/
def evalSpace (p : ℕ) (s : List ℕ) (z : Fin 6 → G) : Fin s.length → G :=
  fun j => evalZVec (vecF p (s.get j)) z

/-- Any vector `w ∈ rowSpace p s` is a deterministic function of `evalSpace p s z`. -/
lemma exists_fn_of_mem_rowSpace {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (s : List ℕ) (w : Fin 6 → ZMod p) (hw : w ∈ rowSpace p s) :
    ∃ f : (Fin s.length → G) → G, ∀ z : Fin 6 → G, evalZVec w z = f (evalSpace p s z) := by
  have : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  have hspan : rowSpace p s = Submodule.span (ZMod p) (Set.range (fun j : Fin s.length => vecF p (s.get j))) := by
    unfold rowSpace; congr 1; ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨s.get j, List.get_mem _ j, rfl⟩
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  refine ⟨fun u => ∑ j : Fin s.length, (c j).val • u j, fun z => ?_⟩
  rw [evalZVec_sum hp ht]
  refine Finset.sum_congr rfl (fun j _ => evalZVec_smul hp ht (c j) _ z)

/-- Equal row spaces have mutually deterministic evaluations, hence identical Shannon entropy. -/
lemma shannonH_evalSpace_eq_of_rowSpace_eq [Fintype G] {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (Ω : FinLaw (Fin 6 → G)) (s t : List ℕ) (h : rowSpace p s = rowSpace p t) :
    shannonH (Ω.map (evalSpace p s)) = shannonH (Ω.map (evalSpace p t)) := by
  have hft : ∀ j : Fin t.length,
      ∃ f : (Fin s.length → G) → G, ∀ z, evalZVec (vecF p (t.get j)) z = f (evalSpace p s z) := by
    intro j
    apply exists_fn_of_mem_rowSpace hp ht s
    rw [h]
    exact rowSpace_subset_of_mem (List.get_mem t j)
  have hfs : ∀ j : Fin s.length,
      ∃ f : (Fin t.length → G) → G, ∀ z, evalZVec (vecF p (s.get j)) z = f (evalSpace p t z) := by
    intro j
    apply exists_fn_of_mem_rowSpace hp ht t
    rw [← h]
    exact rowSpace_subset_of_mem (List.get_mem s j)
  choose ft hft using hft
  choose fs hfs using hfs
  exact shannonH_map_eq_of_bij Ω (evalSpace p s) (evalSpace p t)
    (fun u j => ft j u) (fun v j => fs j v)
    (fun z => funext fun j => (hft j z).symm)
    (fun z => funext fun j => (hfs j z).symm)

/-- Conditional entropy of `evalZVec w` given `evalSpace p s` equals `H(s ++ [x]) - H(s)` when `w = vecF p x`. -/
lemma shannonH_evalSpace_cons [Fintype G] {p : ℕ} (Ω : FinLaw (Fin 6 → G)) (s : List ℕ) (x : ℕ) :
    shannonH (Ω.map (fun z => (evalZVec (vecF p x) z, evalSpace p s z))) =
      shannonH (Ω.map (evalSpace p (s ++ [x]))) := by
  let fwd : G × (Fin s.length → G) → Fin (s ++ [x]).length → G := fun p0 j =>
    if h : j.1 < s.length then p0.2 ⟨j.1, h⟩ else p0.1
  let bwd : (Fin (s ++ [x]).length → G) → G × (Fin s.length → G) := fun u =>
    (u ⟨s.length, by simp⟩, fun j => u ⟨j.1, by simp⟩)
  refine shannonH_map_eq_of_bij Ω _ _ fwd bwd (fun z => ?_) (fun z => ?_)
  · funext j
    dsimp only [fwd, evalSpace]
    split_ifs with hlt
    · simp [List.getElem_append_left hlt]
    · have hj : j.1 = s.length := by have := j.2; simp at this; omega
      simp [hj]
  · refine Prod.ext ?_ (funext fun j => ?_)
    · simp [bwd, evalSpace]
    · simp [bwd, evalSpace, List.getElem_append_left j.2]

/-- If `evalSpace p s` and `evalSpace p t` determine each other, `condGapSign` is preserved. -/
lemma condGapSign_evalSpace_eq_of_rowSpace_eq [Fintype G] {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    (F : AdmissiblePenalty G) (eps : Bool) (Ω : FinLaw (Fin 6 → G))
    (w : Fin 6 → ZMod p) (s t : List ℕ) (h : rowSpace p s = rowSpace p t) :
    condGapSign F (fun _ => eps) (Ω.map (fun z => (evalZVec w z, evalSpace p s z))) =
    condGapSign F (fun _ => eps) (Ω.map (fun z => (evalZVec w z, evalSpace p t z))) := by
  have hft : ∀ j : Fin t.length,
      ∃ f : (Fin s.length → G) → G, ∀ z, evalZVec (vecF p (t.get j)) z = f (evalSpace p s z) :=
    fun j => exists_fn_of_mem_rowSpace hp ht s _ (h ▸ rowSpace_subset_of_mem (List.get_mem t j))
  have hfs : ∀ j : Fin s.length,
      ∃ f : (Fin t.length → G) → G, ∀ z, evalZVec (vecF p (s.get j)) z = f (evalSpace p t z) :=
    fun j => exists_fn_of_mem_rowSpace hp ht t _ (h.symm ▸ rowSpace_subset_of_mem (List.get_mem s j))
  choose ft hft using hft
  choose fs hfs using hfs
  let Fmap : (Fin s.length → G) → (Fin t.length → G) := fun u j => ft j u
  let Gmap : (Fin t.length → G) → (Fin s.length → G) := fun v j => fs j v
  have hFG : ∀ z, Fmap (evalSpace p s z) = evalSpace p t z :=
    fun z => funext fun j => (hft j z).symm
  have hGF : ∀ z, Gmap (evalSpace p t z) = evalSpace p s z :=
    fun z => funext fun j => (hfs j z).symm
  let Js := Ω.map (fun z => (evalZVec w z, evalSpace p s z))
  let Jt := Ω.map (fun z => (evalZVec w z, evalSpace p t z))
  -- Compare via the pair (evalSpace p s z, evalSpace p t z) on the fiber
  have hsnd_s : ∀ u : Fin s.length → G, 0 < Js.snd.p u → Gmap (Fmap u) = u := by
    intro u hu
    have hmem : ∃ z, Ω.p z > 0 ∧ evalSpace p s z = u := by
      classical
      have hJs : Js.snd = Ω.map (evalSpace p s) := by unfold Js FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hJs, FinLaw.map_p] at hu
      by_contra hall; push Not at hall
      have h0 : ∑ z ∈ Finset.univ.filter (fun z => evalSpace p s z = u), Ω.p z = 0 :=
        Finset.sum_eq_zero (fun z hz => by
          rcases eq_or_lt_of_le (Ω.nonneg z) with h0 | hpos
          · exact h0.symm
          · exact (hall z hpos (Finset.mem_filter.mp hz).2).elim)
      linarith
    obtain ⟨z, _, rfl⟩ := hmem
    rw [hFG, hGF]
  have hsnd_t : ∀ v : Fin t.length → G, 0 < Jt.snd.p v → Fmap (Gmap v) = v := by
    intro v hv
    have hmem : ∃ z, Ω.p z > 0 ∧ evalSpace p t z = v := by
      classical
      have hJt : Jt.snd = Ω.map (evalSpace p t) := by unfold Jt FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hJt, FinLaw.map_p] at hv
      by_contra hall; push Not at hall
      have h0 : ∑ z ∈ Finset.univ.filter (fun z => evalSpace p t z = v), Ω.p z = 0 :=
        Finset.sum_eq_zero (fun z hz => by
          rcases eq_or_lt_of_le (Ω.nonneg z) with h0 | hpos
          · exact h0.symm
          · exact (hall z hpos (Finset.mem_filter.mp hz).2).elim)
      linarith
    obtain ⟨z, _, rfl⟩ := hmem
    rw [hGF, hFG]
  -- Bijection on positive-probability supports of Js.snd and Jt.snd
  classical
  have hJt_eq : Jt = Js.map (fun xu => (xu.1, Fmap xu.2)) := by
    unfold Js Jt; rw [FinLaw.map_comp]; congr 1; funext z; exact Prod.ext rfl (hFG z).symm
  have hJs_eq : Js = Jt.map (fun xv => (xv.1, Gmap xv.2)) := by
    unfold Js Jt; rw [FinLaw.map_comp]; congr 1; funext z; exact Prod.ext rfl (hGF z).symm
  have hp_match : ∀ u, 0 < Js.snd.p u → Jt.snd.p (Fmap u) = Js.snd.p u ∧ Jt.condSnd (Fmap u) = Js.condSnd u := by
    intro u hu
    have hJt_snd : Jt.snd = Js.snd.map Fmap := by
      rw [hJt_eq]; exact FinLaw.map_snd_comp Js Fmap
    have hpv : Jt.snd.p (Fmap u) = Js.snd.p u := by
      rw [hJt_snd, FinLaw.map_p]
      refine Finset.sum_eq_single u (fun u' hu' hne => ?_) (fun hnot => ?_)
      · by_cases h0 : Js.snd.p u' = 0
        · exact h0
        · exfalso
          have hpos' : 0 < Js.snd.p u' := lt_of_le_of_ne (Js.snd.nonneg u') (Ne.symm h0)
          have hfeq : Fmap u' = Fmap u := (Finset.mem_filter.mp hu').2
          have := congrArg Gmap hfeq
          rw [hsnd_s u' hpos', hsnd_s u hu] at this
          exact hne this
      · exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
    refine ⟨hpv, ?_⟩
    have hvpos : 0 < Jt.snd.p (Fmap u) := by rwa [hpv]
    ext g
    rw [Jt.condSnd_p_of_pos hvpos, Js.condSnd_p_of_pos hu, hpv]
    congr 1
    rw [hJt_eq, FinLaw.map_p]
    refine Finset.sum_eq_single (g, u) (fun p' hp' hne => ?_) (fun hnot => ?_)
    · have hfeq := (Finset.mem_filter.mp hp').2
      simp only [Prod.mk.injEq] at hfeq
      by_cases h0 : Js.p p' = 0
      · exact h0
      · exfalso
        have hpos_s : 0 < Js.snd.p p'.2 := by
          rw [FinLaw.snd_p]
          exact lt_of_lt_of_le (lt_of_le_of_ne (Js.nonneg p') (Ne.symm h0))
            (Finset.single_le_sum (fun x _ => Js.nonneg (x, p'.2)) (Finset.mem_univ p'.1))
        have hu' := congrArg Gmap hfeq.2
        rw [hsnd_s p'.2 hpos_s, hsnd_s u hu] at hu'
        exact hne (Prod.ext hfeq.1 hu')
    · exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  unfold condGapSign
  change ∑ u, Js.snd.p u * gapSign F eps (Js.condSnd u) = ∑ v, Jt.snd.p v * gapSign F eps (Jt.condSnd v)
  have hsum_s : ∑ u, Js.snd.p u * gapSign F eps (Js.condSnd u) =
      ∑ u ∈ Finset.univ.filter (fun u => 0 < Js.snd.p u), Js.snd.p u * gapSign F eps (Js.condSnd u) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with hpos
    · rfl
    · have h0 : Js.snd.p u = 0 := le_antisymm (not_lt.mp hpos) (Js.snd.nonneg u)
      simp [h0]
  have hsum_t : ∑ v, Jt.snd.p v * gapSign F eps (Jt.condSnd v) =
      ∑ v ∈ Finset.univ.filter (fun v => 0 < Jt.snd.p v), Jt.snd.p v * gapSign F eps (Jt.condSnd v) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with hpos
    · rfl
    · have h0 : Jt.snd.p v = 0 := le_antisymm (not_lt.mp hpos) (Jt.snd.nonneg v)
      simp [h0]
  rw [hsum_s, hsum_t]
  refine Finset.sum_nbij Fmap ?_ ?_ ?_ ?_
  · intro u hu
    have hpos := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp_match u hpos).1.symm ▸ hpos⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have := congrArg Gmap heq
    rwa [hsnd_s u₁ (Finset.mem_filter.mp hu₁).2, hsnd_s u₂ (Finset.mem_filter.mp hu₂).2] at this
  · intro v hv
    have hvpos := (Finset.mem_filter.mp hv).2
    have hupos : 0 < Js.snd.p (Gmap v) := by
      have hJs_snd : Js.snd = Jt.snd.map Gmap := by
        rw [hJs_eq]; exact FinLaw.map_snd_comp Jt Gmap
      rw [hJs_snd, FinLaw.map_p]
      exact lt_of_lt_of_le hvpos (Finset.single_le_sum (fun x _ => Jt.snd.nonneg x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩))
    exact ⟨Gmap v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupos⟩, hsnd_t v hvpos⟩
  · intro u hu
    have hpos := (Finset.mem_filter.mp hu).2
    obtain ⟨hpv, hcond⟩ := hp_match u hpos
    rw [hpv, hcond]

/-- Negating the first coordinate swaps `eps = true` and `eps = false` in `condGapSign`. -/
lemma condGapSign_neg_fst [Fintype G] {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (eps : Bool) (J : FinLaw (G × γ)) :
    condGapSign F (fun _ => eps) (J.map (fun xc => (-xc.1, xc.2))) =
      condGapSign F (fun _ => !eps) J := by
  let eProd : G × γ ≃ G × γ :=
    { toFun := fun xc => (-xc.1, xc.2)
      invFun := fun xc => (-xc.1, xc.2)
      left_inv := fun ⟨x, c⟩ => by simp
      right_inv := fun ⟨x, c⟩ => by simp }
  have hsnd : (J.map eProd).snd = J.snd := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  unfold condGapSign
  change ∑ c : γ, (J.map eProd).snd.p c * gapSign F eps ((J.map eProd).condSnd c) = _
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [hsnd]
  rcases eq_or_lt_of_le (J.snd.nonneg c) with h0 | hpos
  · simp [← h0]
  · congr 1
    have hpos' : 0 < (J.map eProd).snd.p c := by rwa [hsnd]
    have hcond : (J.map eProd).condSnd c = (J.condSnd c).neg := by
      ext x
      rw [(J.map eProd).condSnd_p_of_pos hpos', hsnd, FinLaw.neg_p, J.condSnd_p_of_pos hpos,
        FinLaw.map_p_of_equiv]
      rfl
    rw [hcond]
    cases eps <;> simp [gapSign, FinLaw.neg_neg]

end TorsionEval

/-! ### Pair-Certificate Semantic Valuation on `ExtremalCtx` -/

section PairSemantics

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Coordinate law for assignment `a : Bool` (`true`: `(X,X,X,Y,Y,Y)`, `false`: `(Y,Y,Y,X,X,X)`). -/
def pairCoordLaw {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (a : Bool) (i : Fin 6) : FinLaw G :=
  if a = decide (i.1 < 3) then ctx.X else ctx.Y

/-- Joint 6-tuple law `Z_a` for assignment `a : Bool`. -/
def pairZLaw {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (a : Bool) : FinLaw (Fin 6 → G) :=
  FinLaw.pi (pairCoordLaw ctx a)

/-- Assignment-averaged normalized entropy `E(s) = (H(s Z_false) + H(s Z_true))/2 - dim(s) * h`. -/
noncomputable def pairSemE (p : ℕ) {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s : List ℕ) : ℝ :=
  (shannonH ((pairZLaw ctx false).map (evalSpace p s)) +
   shannonH ((pairZLaw ctx true).map (evalSpace p s))) / 2 -
    (s.length : ℝ) * ctx.h

/-- Fixed-sign max conditional gap for `(w | s)` under assignment `a`. -/
noncomputable def pairMaxFixedGap (p : ℕ) {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (a : Bool) (s : List ℕ) (w : Fin 6 → ZMod p) : ℝ :=
  let J := (pairZLaw ctx a).map (fun z => (evalZVec w z, evalSpace p s z))
  max (condGapSign F (fun _ => true) J) (condGapSign F (fun _ => false) J)

/-- Assignment-averaged gap deficit `Q(s, w)` for a vector `w` over `s`. -/
noncomputable def pairSemQVec (p : ℕ) {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s : List ℕ) (w : Fin 6 → ZMod p) : ℝ :=
  ctx.gStar - (pairMaxFixedGap p ctx false s w + pairMaxFixedGap p ctx true s w) / 2

open Classical in
/-- Pick an arbitrary representative `w` in `rowSpace p t \ rowSpace p s` for a flag `(s, t)`. -/
noncomputable def pairSemQ (p : ℕ) {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s t : List ℕ) : ℝ :=
  if h : ∃ x ∈ t, vecF p x ∉ rowSpace p s then
    pairSemQVec p ctx s (vecF p (Classical.choose h))
  else 0

lemma pairMaxFixedGap_le_condGapSym (p : ℕ) {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) (a : Bool) (s : List ℕ) (w : Fin 6 → ZMod p) :
    pairMaxFixedGap p ctx a s w ≤
      condGapSym F ((pairZLaw ctx a).map (fun z => (evalZVec w z, evalSpace p s z))) :=
  max_le (condGapSign_le_condGapSym F _ _) (condGapSign_le_condGapSym F _ _)

lemma pairMaxFixedGap_invar_coset {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (a : Bool) (s s' : List ℕ) (hs : rowSpace p s = rowSpace p s')
    (w w' : Fin 6 → ZMod p) (c : ZMod p) (hc : c = 1 ∨ c = -1)
    (hdiff : w' - c • w ∈ rowSpace p s) :
    pairMaxFixedGap p ctx a s' w' = pairMaxFixedGap p ctx a s w := by
  -- First replace s' by s
  unfold pairMaxFixedGap; dsimp only
  rw [condGapSign_evalSpace_eq_of_rowSpace_eq hp ht F true _ w' s' s hs.symm,
      condGapSign_evalSpace_eq_of_rowSpace_eq hp ht F false _ w' s' s hs.symm]
  -- Write w' = c • w + u with u ∈ rowSpace p s, so evalZVec u z = f(evalSpace p s z)
  obtain ⟨f, hf⟩ := exists_fn_of_mem_rowSpace hp ht s (w' - c • w) hdiff
  have hw'_eq : ∀ z, evalZVec w' z = evalZVec (c • w) z + f (evalSpace p s z) := by
    intro z
    rw [← hf z, ← evalZVec_add hp ht]
    congr 1; abel
  have htr : ∀ eps : Bool,
      condGapSign F (fun _ => eps) ((pairZLaw ctx a).map (fun z => (evalZVec w' z, evalSpace p s z))) =
      condGapSign F (fun _ => eps) ((pairZLaw ctx a).map (fun z => (evalZVec (c • w) z, evalSpace p s z))) := by
    intro eps
    have hrew : (pairZLaw ctx a).map (fun z => (evalZVec w' z, evalSpace p s z)) =
        ((pairZLaw ctx a).map (fun z => (evalZVec (c • w) z, evalSpace p s z))).map
          (fun xc => (xc.1 + f xc.2, xc.2)) := by
      rw [FinLaw.map_comp]; congr 1; funext z; exact Prod.ext (hw'_eq z) rfl
    rw [hrew, condGapSign_translate_cond]
  rw [htr true, htr false]
  rcases hc with rfl | rfl
  · simp
  · have hneg_map : (pairZLaw ctx a).map (fun z => (evalZVec ((-1 : ZMod p) • w) z, evalSpace p s z)) =
        ((pairZLaw ctx a).map (fun z => (evalZVec w z, evalSpace p s z))).map (fun xc => (-xc.1, xc.2)) := by
      rw [FinLaw.map_comp]; congr 1; funext z
      refine Prod.ext ?_ rfl
      change evalZVec ((-1 : ZMod p) • w) z = -evalZVec w z
      rw [neg_one_smul, evalZVec_neg hp ht]
    rw [hneg_map, condGapSign_neg_fst, condGapSign_neg_fst]
    simp [max_comm]

/-- For a flag `(s, t)` (`s ⊆ t`, `dim t = dim s + 1`), `pairSemQ` matches `pairSemQVec` for ANY
    vector `w ∈ rowSpace p t \ rowSpace p s`. -/
lemma pairSemQ_eq_vec {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s t : List ℕ) (hst : rowSpace p s ≤ rowSpace p t)
    (hdim : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p t) = Module.finrank (ZMod p) (rowSpace p s) + 1)
    (w : Fin 6 → ZMod p) (hw_in : w ∈ rowSpace p t) (hw_not : w ∉ rowSpace p s) :
    pairSemQ p ctx s t = pairSemQVec p ctx s w := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  have hex : ∃ x ∈ t, vecF p x ∉ rowSpace p s := by
    by_contra hall; push Not at hall
    have hle : rowSpace p t ≤ rowSpace p s := rowSpace_mono hall
    have heq := le_antisymm hst hle
    rw [heq] at hdim; omega
  unfold pairSemQ
  simp only [hex, ↓reduceDIte]
  set x₀ := Classical.choose hex
  have hx₀_mem : x₀ ∈ t := (Classical.choose_spec hex).1
  have hx₀_not : vecF p x₀ ∉ rowSpace p s := (Classical.choose_spec hex).2
  -- Show rowSpace p s ⊔ ZMod p ∙ w = rowSpace p t
  have hspan_w : rowSpace p s ⊔ Submodule.span (ZMod p) {w} = rowSpace p t := by
    have hle : rowSpace p s ⊔ Submodule.span (ZMod p) {w} ≤ rowSpace p t :=
      sup_le hst (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hw_in)
    have hstrict : rowSpace p s < rowSpace p s ⊔ Submodule.span (ZMod p) {w} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have : w ∈ rowSpace p s := by
        rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
      exact hw_not this
    have hlt := Submodule.finrank_lt_finrank_of_lt hstrict
    have hle_r := Submodule.finrank_mono hle
    have hfin_eq : Module.finrank (ZMod p) (rowSpace p s ⊔ Submodule.span (ZMod p) {w} : Submodule (ZMod p) (Fin 6 → ZMod p)) =
        Module.finrank (ZMod p) (rowSpace p t) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  have hx₀_in : vecF p x₀ ∈ rowSpace p s ⊔ Submodule.span (ZMod p) {w} := by
    rw [hspan_w]; exact rowSpace_subset_of_mem hx₀_mem
  rw [Submodule.mem_sup] at hx₀_in
  obtain ⟨u, hu, v, hv, huv⟩ := hx₀_in
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    simp only [zero_smul, add_zero] at huv
    exact hx₀_not (huv ▸ hu)
  have hc_cases : c = 1 ∨ c = -1 := by
    rcases hp with rfl | rfl
    · fin_cases c
      · exact (hc0 rfl).elim
      · exact Or.inl rfl
    · fin_cases c
      · exact (hc0 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hdiff : vecF p x₀ - c • w ∈ rowSpace p s := by
    rw [← huv, add_sub_cancel_right]; exact hu
  unfold pairSemQVec
  rw [pairMaxFixedGap_invar_coset hp ht ctx false s s rfl w (vecF p x₀) c hc_cases hdiff,
      pairMaxFixedGap_invar_coset hp ht ctx true s s rfl w (vecF p x₀) c hc_cases hdiff]

/-- Action of a valid 6-coordinate pair permutation on `pairZLaw`:
    preserves `pairZLaw ctx a` or swaps `a` to `!a`. -/
lemma pairZLaw_map_perm {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (perm : List ℕ) (hperm : isValidPairPerm 6 perm = true) :
    ∃ swap : Bool, ∀ a : Bool,
      (pairZLaw ctx a).map (fun z : Fin 6 → G => z ∘ (pairPermEquiv perm hperm)) =
        pairZLaw ctx (xor a swap) := by
  let e := pairPermEquiv perm hperm
  obtain ⟨swap, hswap⟩ := pairPermEquiv_block perm hperm
  refine ⟨swap, fun a => ?_⟩
  let ePi : (Fin 6 → G) ≃ (Fin 6 → G) := Equiv.piCongrLeft' (fun _ => G) e.symm
  have hfun : (fun z : Fin 6 → G => z ∘ e) = ePi := by
    funext z j; simp [ePi, e]
  rw [hfun]
  ext z
  rw [FinLaw.map_p_of_equiv]
  unfold pairZLaw
  rw [FinLaw.pi_p, FinLaw.pi_p]
  refine (Fintype.prod_equiv e _ _ (fun j => ?_)).symm
  have hcoord : pairCoordLaw ctx a (e j) = pairCoordLaw ctx (xor a swap) j := by
    unfold pairCoordLaw
    have hiff := hswap j
    dsimp only [e]
    cases a <;> cases swap <;> simp only [Bool.xor_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte] at hiff ⊢ <;>
      by_cases hj : j.1 < 3 <;> simp [hj, hiff]
  have hval : ePi.symm z (e j) = z j := by
    simp [ePi, e]
  rw [hcoord, hval]

lemma pairSemE_perm {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (perm : List ℕ) (hperm : isValidPairPerm 6 perm = true)
    (s ps : List ℕ) (hr : rref p 6 (s.map (vecPerm p perm)) = some ps)
    (hrank_s : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p s) = s.length) :
    pairSemE p ctx ps = pairSemE p ctx s := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  let e := pairPermEquiv perm hperm
  obtain ⟨hsp_ps, hrank_ps, _⟩ := rref_spec p hp _ ps hr
  -- Coordinate permutation induces a linear equivalence on Fin 6 → ZMod p mapping rowSpace s to rowSpace ps
  let L : (Fin 6 → ZMod p) ≃ₗ[ZMod p] (Fin 6 → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) e.symm
  have hL_vec : ∀ x, L (vecF p x) = vecF p (vecPerm p perm x) := by
    intro x; ext l; exact (vecF_vecPerm p hp perm hperm x l).symm
  have hmap_sp : (rowSpace p s).map L.toLinearMap = rowSpace p ps := by
    rw [hsp_ps]
    unfold rowSpace
    rw [Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨vecPerm p perm x, ⟨x, hx, rfl⟩, (hL_vec x)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨vecF p x, ⟨x, hx, rfl⟩, hL_vec x⟩
  have hlen_eq : ps.length = s.length := by
    have hr1 : Module.finrank (ZMod p) ((rowSpace p s).map L.toLinearMap) =
        Module.finrank (ZMod p) (rowSpace p s) := L.finrank_map_eq (rowSpace p s)
    rw [hmap_sp, hrank_ps, hrank_s] at hr1
    exact hr1
  have heval_perm : ∀ a : Bool,
      shannonH ((pairZLaw ctx a).map (evalSpace p ps)) =
      shannonH (((pairZLaw ctx a).map (fun z => z ∘ e)).map (evalSpace p s)) := by
    intro a
    rw [shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ ps (s.map (vecPerm p perm)) hsp_ps]
    rw [FinLaw.map_comp]
    have hmap_eq : (evalSpace p (s.map (vecPerm p perm))) =
        (fun u : Fin s.length → G => fun j : Fin (s.map (vecPerm p perm)).length => u (j.cast (List.length_map _))) ∘
          (evalSpace p s ∘ fun z : Fin 6 → G => z ∘ e) := by
      funext z j
      simp only [Function.comp_apply, evalSpace, evalZVec, List.get_eq_getElem, List.getElem_map]
      refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
      rw [vecF_vecPerm p hp perm hperm]
      simp [e]
    rw [hmap_eq, ← FinLaw.map_comp]
    exact shannonH_map_eq_self_of_bij _ _ (fun v j => v (j.cast (List.length_map _).symm))
      (fun u => funext fun j => rfl)
  obtain ⟨swap, hswap⟩ := pairZLaw_map_perm ctx perm hperm
  unfold pairSemE
  rw [heval_perm false, heval_perm true, hswap false, hswap true, hlen_eq]
  cases swap <;> simp [add_comm]

lemma pairSemQ_perm {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (perm : List ℕ) (hperm : isValidPairPerm 6 perm = true)
    (s t ps pt : List ℕ)
    (hrs : rref p 6 (s.map (vecPerm p perm)) = some ps)
    (hrt : rref p 6 (t.map (vecPerm p perm)) = some pt)
    (hrank_s : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p s) = s.length)
    (hrank_t : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p t) = t.length)
    (hst : rowSpace p s ≤ rowSpace p t) (hdim : t.length = s.length + 1) :
    pairSemQ p ctx ps pt = pairSemQ p ctx s t := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  let e := pairPermEquiv perm hperm
  obtain ⟨hsp_ps, hrank_ps, _⟩ := rref_spec p hp _ ps hrs
  obtain ⟨hsp_pt, hrank_pt, _⟩ := rref_spec p hp _ pt hrt
  let L : (Fin 6 → ZMod p) ≃ₗ[ZMod p] (Fin 6 → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) e.symm
  have hL_vec : ∀ x, L (vecF p x) = vecF p (vecPerm p perm x) := by
    intro x; ext l; exact (vecF_vecPerm p hp perm hperm x l).symm
  have hmap_sp : ∀ r pr, rref p 6 (r.map (vecPerm p perm)) = some pr →
      (rowSpace p r).map L.toLinearMap = rowSpace p pr := by
    intro r pr hrr
    rw [(rref_spec p hp _ pr hrr).1]
    unfold rowSpace; rw [Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨vecPerm p perm x, ⟨x, hx, rfl⟩, hL_vec x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨vecF p x, ⟨x, hx, rfl⟩, hL_vec x⟩
  have hps_map := hmap_sp s ps hrs
  have hpt_map := hmap_sp t pt hrt
  have hpst : rowSpace p ps ≤ rowSpace p pt := by
    rw [← hps_map, ← hpt_map]; exact Submodule.map_mono hst
  have hdim_p : Module.finrank (ZMod p) (rowSpace p pt) =
      Module.finrank (ZMod p) (rowSpace p ps) + 1 := by
    rw [← hps_map, ← hpt_map, L.finrank_map_eq, L.finrank_map_eq, hrank_t, hrank_s, hdim]
  -- Pick x ∈ t with vecF p x ∉ rowSpace p s
  have hex : ∃ x ∈ t, vecF p x ∉ rowSpace p s := by
    by_contra hall; push Not at hall
    have heq := le_antisymm hst (rowSpace_mono hall)
    have hr := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) heq
    rw [hrank_s, hrank_t] at hr; omega
  obtain ⟨x, hx_mem, hx_not⟩ := hex
  have hpx_in : vecF p (vecPerm p perm x) ∈ rowSpace p pt := by
    rw [← hL_vec x, ← hpt_map]; exact Submodule.mem_map_of_mem (rowSpace_subset_of_mem hx_mem)
  have hpx_not : vecF p (vecPerm p perm x) ∉ rowSpace p ps := by
    intro hm
    rw [← hL_vec x, ← hps_map] at hm
    obtain ⟨u, hu, huv⟩ := hm
    exact hx_not (L.injective huv ▸ hu)
  rw [pairSemQ_eq_vec hp ht ctx ps pt hpst hdim_p (vecF p (vecPerm p perm x)) hpx_in hpx_not,
      pairSemQ_eq_vec hp ht ctx s t hst (by rw [hrank_t, hrank_s, hdim]) (vecF p x)
        (rowSpace_subset_of_mem hx_mem) hx_not]
  -- Relate pairMaxFixedGap on (ps, vecPerm x) to (s, x) under z ↦ z ∘ e
  obtain ⟨swap, hswap⟩ := pairZLaw_map_perm ctx perm hperm
  have hgap_eq : ∀ a : Bool,
      pairMaxFixedGap p ctx a ps (vecF p (vecPerm p perm x)) =
      pairMaxFixedGap p ctx (xor a swap) s (vecF p x) := by
    intro a
    unfold pairMaxFixedGap; dsimp only
    rw [condGapSign_evalSpace_eq_of_rowSpace_eq hp ht F true _ _ ps (s.map (vecPerm p perm)) hsp_ps,
        condGapSign_evalSpace_eq_of_rowSpace_eq hp ht F false _ _ ps (s.map (vecPerm p perm)) hsp_ps]
    have hrel : ∀ eps : Bool,
        condGapSign F (fun _ => eps)
          ((pairZLaw ctx a).map (fun z => (evalZVec (vecF p (vecPerm p perm x)) z,
            evalSpace p (s.map (vecPerm p perm)) z))) =
        condGapSign F (fun _ => eps)
          ((pairZLaw ctx (xor a swap)).map (fun z => (evalZVec (vecF p x) z, evalSpace p s z))) := by
      intro eps
      rw [← hswap a, FinLaw.map_comp]
      let eqS : (Fin s.length → G) ≃ (Fin (s.map (vecPerm p perm)).length → G) :=
        Equiv.piCongrLeft' (fun _ => G) (finCongr (List.length_map _).symm)
      have hmap : (pairZLaw ctx a).map (fun z => (evalZVec (vecF p (vecPerm p perm x)) z,
            evalSpace p (s.map (vecPerm p perm)) z)) =
          ((pairZLaw ctx a).map (fun z => (evalZVec (vecF p x) (z ∘ e), evalSpace p s (z ∘ e)))).map
            (fun xu => (xu.1, eqS xu.2)) := by
        rw [FinLaw.map_comp]; congr 1; funext z
        refine Prod.ext ?_ (funext fun j => ?_)
        · simp only [evalZVec, Function.comp_apply]
          refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
          rw [vecF_vecPerm p hp perm hperm]; simp [e]
        · simp only [evalSpace, eqS, Equiv.piCongrLeft'_apply, evalZVec, Function.comp_apply,
            List.get_eq_getElem, List.getElem_map]
          refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
          rw [vecF_vecPerm p hp perm hperm]; simp [e]
      rw [hmap, condGapSign_map_snd_equiv]
      rfl
    rw [hrel true, hrel false]
  unfold pairSemQVec
  rw [hgap_eq false, hgap_eq true]
  cases swap <;> simp [add_comm]

/-- Helper: `pairZLaw ctx a` decomposes across complementary coordinate subsets `S` and `Sᶜ`. -/
lemma pairZLaw_indep_support {p : ℕ} (hp : p = 2 ∨ p = 3)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (a : Bool) (s t : List ℕ)
    (hdisj : (spaceSupportMask p 6 s &&& spaceSupportMask p 6 t) = 0) :
    (pairZLaw ctx a).map (fun z => (evalSpace p s z, evalSpace p t z)) =
      ((pairZLaw ctx a).map (evalSpace p s)).prod ((pairZLaw ctx a).map (evalSpace p t)) := by
  classical
  -- Show any vector x with bit k unset in vecSupportMask has vecDigit p x k = 0
  have hmask_digit : ∀ (x k : ℕ), k < 6 → ((vecSupportMask p 6 x >>> k) &&& 1) = 0 →
      vecDigit p x k = 0 := by
    intro x k hk h0
    rcases hp with rfl | rfl
    · simp only [vecSupportMask, beq_self_eq_true, ↓reduceIte] at h0
      simpa [vecDigit] using h0
    · simp only [vecSupportMask, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte] at h0
      have hgo : ∀ (m : ℕ) (i acc : ℕ),
          (vecSupportMask.go 3 m (2 ^ i) (x / 3 ^ i) acc).testBit k =
            (acc.testBit k || (decide (i ≤ k ∧ k < i + m) && decide ((x / 3 ^ k) % 3 ≠ 0))) := by
        intro m
        induction m with
        | zero => intro i acc; simp [vecSupportMask.go, show ¬(i ≤ k ∧ k < i) by omega]
        | succ m ih =>
          intro i acc
          simp only [vecSupportMask.go]
          have hpow : 2 ^ i * 2 = 2 ^ (i + 1) := by ring
          have hdiv : (x / 3 ^ i) / 3 = x / 3 ^ (i + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ]
          rw [hpow, hdiv, ih (i + 1)]
          by_cases hki : k = i
          · subst hki
            simp only [show ¬(k + 1 ≤ k ∧ k < k + 1 + m) by omega, decide_false, Bool.false_and,
              Bool.or_false, show k ≤ k ∧ k < k + (m + 1) by omega]
            split_ifs with hm
            · rw [Nat.testBit_or, Nat.testBit_two_pow_self]
              have hm' : (x / 3 ^ k) % 3 ≠ 0 := by simpa using hm
              simp [hm']
            · have hm' : (x / 3 ^ k) % 3 = 0 := by simpa using hm
              simp [hm']
          · have hbit_ne : (2 ^ i).testBit k = false := by
              rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hki)
            have hrange : (i + 1 ≤ k ∧ k < i + 1 + m) ↔ (i ≤ k ∧ k < i + (m + 1)) := by omega
            simp only [hrange]
            split_ifs
            · rw [Nat.testBit_or, hbit_ne, Bool.or_false]
            · rfl
      have htb : (vecSupportMask.go 3 6 (2 ^ 0) (x / 3 ^ 0) 0).testBit k = false := by
        have htb0 : ((vecSupportMask.go 3 6 1 x 0 >>> k) &&& 1) = 0 := h0
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at htb0
        simp [htb0]
      rw [hgo 6 0 0] at htb
      simp only [Nat.zero_testBit, Bool.false_or, Nat.zero_le, true_and, hk, decide_true,
        Bool.true_and, decide_eq_false_iff_not, not_not] at htb
      rwa [vecDigit_eq_div_mod 3 (Or.inr rfl)]
  have hfold_or : ∀ (l : List ℕ) (acc x : ℕ), x ∈ l → ∀ (k : ℕ),
      (vecSupportMask p 6 x).testBit k = true →
      (l.foldl (fun a y => a ||| vecSupportMask p 6 y) acc).testBit k = true := by
    intro l
    induction l with
    | nil => intro _ _ hx; simp at hx
    | cons y rest ih =>
      intro acc x hx k hbit
      simp only [List.foldl_cons]
      have hmono : ∀ (r : List ℕ) (a : ℕ), a.testBit k = true →
          (r.foldl (fun u v => u ||| vecSupportMask p 6 v) a).testBit k = true := by
        intro r; induction r with
        | nil => intro a ha; exact ha
        | cons z zs ihz => intro a ha; simp only [List.foldl_cons]; exact ihz _ (by rw [Nat.testBit_or, ha]; rfl)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hmono rest (acc ||| vecSupportMask p 6 x) (by rw [Nat.testBit_or, hbit, Bool.or_true])
      · exact ih _ x hx' k hbit
  -- Let P : Fin 6 → Prop be the bit set of spaceSupportMask p 6 s
  let P : Fin 6 → Bool := fun i => (spaceSupportMask p 6 s).testBit i.1
  have hPs : ∀ z₁ z₂ : Fin 6 → G, (∀ i, P i = true → z₁ i = z₂ i) →
      evalSpace p s z₁ = evalSpace p s z₂ := by
    intro z₁ z₂ hagree
    funext j
    simp only [evalSpace, evalZVec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hPi : P i = true
    · rw [hagree i hPi]
    · have hbit0 : (vecSupportMask p 6 (s.get j)).testBit i.1 = false := by
        by_contra htrue
        have htb : (vecSupportMask p 6 (s.get j)).testBit i.1 = true := by
          cases h : (vecSupportMask p 6 (s.get j)).testBit i.1 <;> simp_all
        exact hPi (hfold_or s 0 (s.get j) (List.get_mem s j) i.1 htb)
      have hshift0 : ((vecSupportMask p 6 (s.get j) >>> i.1) &&& 1) = 0 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hbit0
        have hlt := Nat.mod_lt (vecSupportMask p 6 (s.get j) / 2 ^ i.1) (by norm_num : 0 < 2)
        omega
      have hd0 := hmask_digit (s.get j) i.1 i.2 hshift0
      have : NeZero p := ⟨by omega⟩
      simp only [List.get_eq_getElem] at hd0
      simp [vecF, hd0]
  have hPt : ∀ z₁ z₂ : Fin 6 → G, (∀ i, P i = false → z₁ i = z₂ i) →
      evalSpace p t z₁ = evalSpace p t z₂ := by
    intro z₁ z₂ hagree
    funext j
    simp only [evalSpace, evalZVec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hPi : P i = false
    · rw [hagree i hPi]
    · have hPtrue : (spaceSupportMask p 6 s).testBit i.1 = true := by
        cases h : P i <;> simp_all [P]
      have ht_bit0 : (spaceSupportMask p 6 t).testBit i.1 = false := by
        have hand := congrArg (fun n => n.testBit i.1) hdisj
        rw [Nat.testBit_and, hPtrue, Bool.true_and, Nat.zero_testBit] at hand
        exact hand
      have hbit0 : (vecSupportMask p 6 (t.get j)).testBit i.1 = false := by
        by_contra htrue
        have htb : (vecSupportMask p 6 (t.get j)).testBit i.1 = true := by
          cases h : (vecSupportMask p 6 (t.get j)).testBit i.1 <;> simp_all
        have hcontra := hfold_or t 0 (t.get j) (List.get_mem t j) i.1 htb
        unfold spaceSupportMask at ht_bit0
        rw [ht_bit0] at hcontra
        exact Bool.false_ne_true hcontra
      have hshift0 : ((vecSupportMask p 6 (t.get j) >>> i.1) &&& 1) = 0 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hbit0
        have hlt := Nat.mod_lt (vecSupportMask p 6 (t.get j) / 2 ^ i.1) (by norm_num : 0 < 2)
        omega
      have hd0 := hmask_digit (t.get j) i.1 i.2 hshift0
      have : NeZero p := ⟨by omega⟩
      simp only [List.get_eq_getElem] at hd0
      simp [vecF, hd0]
  -- Now use the coordinate split Fin 6 ≃ {i // P i = true} ⊕ {i // P i = false}
  let eSplit : (Fin 6 → G) ≃ ({i : Fin 6 // P i = true} → G) × ({i : Fin 6 // P i = false} → G) :=
    { toFun := fun z => (fun i => z i.1, fun i => z i.1)
      invFun := fun fg i => if h : P i = true then fg.1 ⟨i, h⟩ else fg.2 ⟨i, by cases hP : P i <;> simp_all⟩
      left_inv := fun z => funext fun i => by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [hi]) }
  let L₁ : FinLaw ({i : Fin 6 // P i = true} → G) := FinLaw.pi (fun i => pairCoordLaw ctx a i.1)
  let L₂ : FinLaw ({i : Fin 6 // P i = false} → G) := FinLaw.pi (fun i => pairCoordLaw ctx a i.1)
  have hZ_eq : (pairZLaw ctx a).map eSplit = L₁.prod L₂ := by
    ext ⟨f, g⟩
    rw [FinLaw.map_p_of_equiv, FinLaw.prod_p]
    unfold pairZLaw L₁ L₂
    rw [FinLaw.pi_p, FinLaw.pi_p, FinLaw.pi_p]
    have hpart : (∏ i : Fin 6, (pairCoordLaw ctx a i).p (eSplit.symm (f, g) i)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin 6 => P i = true),
          (pairCoordLaw ctx a i).p (eSplit.symm (f, g) i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin 6 => ¬P i = true),
          (pairCoordLaw ctx a i).p (eSplit.symm (f, g) i)) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hpart]
    congr 1
    · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin 6 => P i = true))
        (p := fun i : Fin 6 => P i = true) (fun i => by simp)]
      refine Finset.prod_congr rfl (fun ⟨i, hi⟩ _ => ?_)
      simp [eSplit, hi]
    · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin 6 => ¬P i = true))
        (p := fun i : Fin 6 => P i = false) (fun i => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true])]
      refine Finset.prod_congr rfl (fun ⟨i, hi⟩ _ => ?_)
      simp [eSplit, hi]
  -- Now evalSpace p s factors through fst ∘ eSplit, and evalSpace p t factors through snd ∘ eSplit!
  let fs : ({i : Fin 6 // P i = true} → G) → (Fin s.length → G) :=
    fun f => evalSpace p s (eSplit.symm (f, fun _ => 0))
  let ft : ({i : Fin 6 // P i = false} → G) → (Fin t.length → G) :=
    fun g => evalSpace p t (eSplit.symm (fun _ => 0, g))
  have hfs_eq : ∀ z, evalSpace p s z = fs (eSplit z).1 := fun z =>
    hPs z _ (fun i hPi => by dsimp only [eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; simp [hPi])
  have hft_eq : ∀ z, evalSpace p t z = ft (eSplit z).2 := fun z =>
    hPt z _ (fun i hPi => by dsimp only [eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; simp [hPi])
  have hpair_eq : (pairZLaw ctx a).map (fun z => (evalSpace p s z, evalSpace p t z)) =
      (L₁.prod L₂).map (fun fg => (fs fg.1, ft fg.2)) := by
    rw [← hZ_eq, FinLaw.map_comp]
    congr 1; funext z; exact Prod.ext (hfs_eq z) (hft_eq z)
  have hs_eq : (pairZLaw ctx a).map (evalSpace p s) = L₁.map fs := by
    have h1 : (pairZLaw ctx a).map (evalSpace p s) = ((pairZLaw ctx a).map eSplit).map (fun fg => fs fg.1) := by
      rw [FinLaw.map_comp]; congr 1; funext z; exact hfs_eq z
    rw [h1, hZ_eq]
    change (L₁.prod L₂).map (fs ∘ Prod.fst) = L₁.map fs
    rw [← FinLaw.map_comp]
    exact congrArg (fun L => L.map fs) (FinLaw.prod_fst L₁ L₂)
  have ht_eq : (pairZLaw ctx a).map (evalSpace p t) = L₂.map ft := by
    have h1 : (pairZLaw ctx a).map (evalSpace p t) = ((pairZLaw ctx a).map eSplit).map (fun fg => ft fg.2) := by
      rw [FinLaw.map_comp]; congr 1; funext z; exact hft_eq z
    rw [h1, hZ_eq]
    change (L₁.prod L₂).map (ft ∘ Prod.snd) = L₂.map ft
    rw [← FinLaw.map_comp]
    exact congrArg (fun L => L.map ft) (FinLaw.prod_snd L₁ L₂)
  rw [hpair_eq, hs_eq, ht_eq]
  ext ⟨u, v⟩
  rw [FinLaw.prod_p, FinLaw.map_p, FinLaw.map_p, FinLaw.map_p, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hfilt : Finset.univ.filter (fun fg : ({i : Fin 6 // P i = true} → G) × ({i : Fin 6 // P i = false} → G) =>
      (fs fg.1, ft fg.2) = (u, v)) =
      (Finset.univ.filter (fun f => fs f = u)) ×ˢ (Finset.univ.filter (fun g => ft g = v)) := by
    ext ⟨f, g⟩; simp [Prod.mk.injEq]
  rw [hfilt]
  refine Finset.sum_congr rfl (fun fg _ => FinLaw.prod_p L₁ L₂ fg)

lemma shannonH_evalSpace_indep {p : ℕ} (hp : p = 2 ∨ p = 3) (_ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (a : Bool) (s t : List ℕ)
    (hdisj : (spaceSupportMask p 6 s &&& spaceSupportMask p 6 t) = 0) :
    shannonH ((pairZLaw ctx a).map (evalSpace p (s ++ t))) =
      shannonH ((pairZLaw ctx a).map (evalSpace p s)) +
      shannonH ((pairZLaw ctx a).map (evalSpace p t)) := by
  let fwd : (Fin s.length → G) × (Fin t.length → G) → Fin (s ++ t).length → G := fun uv j =>
    if h : j.1 < s.length then uv.1 ⟨j.1, h⟩ else uv.2 ⟨j.1 - s.length, by
      have := j.2; simp at this; omega⟩
  let bwd : (Fin (s ++ t).length → G) → (Fin s.length → G) × (Fin t.length → G) := fun w =>
    (fun j => w ⟨j.1, by simp; omega⟩, fun j => w ⟨s.length + j.1, by simp⟩)
  have hbij : shannonH ((pairZLaw ctx a).map (evalSpace p (s ++ t))) =
      shannonH ((pairZLaw ctx a).map (fun z => (evalSpace p s z, evalSpace p t z))) := by
    symm
    refine shannonH_map_eq_of_bij (pairZLaw ctx a) _ _ fwd bwd (fun z => ?_) (fun z => ?_)
    · funext j
      dsimp only [fwd, evalSpace]
      split_ifs with hlt
      · simp [List.getElem_append_left hlt]
      · simp [List.getElem_append_right (by omega : s.length ≤ j.1)]
    · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · simp [bwd, evalSpace, List.getElem_append_left j.2]
      · simp [bwd, evalSpace, List.getElem_append_right (Nat.le_add_right s.length j.1)]
  rw [hbij, pairZLaw_indep_support hp ctx a s t hdisj, shannonH_prod]

/-- Averaged entropy of `[1]` (a single unit vector) equals `ctx.h`, so `pairSemE p ctx [1] = 0`. -/
lemma pairSemE_unit_singleton {p : ℕ} (hp : p = 2 ∨ p = 3)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (i : Fin 6) :
    pairSemE p ctx [powNat p i.1] = 0 := by
  have hp_pos : 0 < p := by omega
  have heval_i : ∀ z : Fin 6 → G, evalZVec (vecF p (powNat p i.1)) z = z i := by
    intro z
    unfold evalZVec
    have hterm : ∀ j : Fin 6, (vecF p (powNat p i.1) j).val • z j = if j = i then z i else 0 := by
      intro j
      rw [vecF_val p hp, vecDigit_eq_div_mod p hp, powNat]
      by_cases hji : j = i
      · subst hji; rw [Nat.div_self (by positivity), Nat.mod_eq_of_lt (by omega), one_smul]; simp
      · have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
        by_cases hlt : i.1 < j.1
        · have hltp : p ^ i.1 < p ^ j.1 := Nat.pow_lt_pow_right (by omega) hlt
          rw [Nat.div_eq_of_lt hltp, Nat.zero_mod, zero_smul]; simp [hji]
        · have hgt : j.1 < i.1 := by omega
          have hsub : p ^ i.1 = p ^ j.1 * p ^ (i.1 - j.1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          rw [hsub, Nat.mul_div_cancel_left _ (by positivity)]
          have hpos : 1 ≤ i.1 - j.1 := by omega
          have hdvd : p ∣ p ^ (i.1 - j.1) := dvd_pow_self p (by omega)
          rw [Nat.mod_eq_zero_of_dvd hdvd, zero_smul]; simp [hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlaw : ∀ a : Bool, shannonH ((pairZLaw ctx a).map (evalSpace p [powNat p i.1])) =
      shannonH (pairCoordLaw ctx a i) := by
    intro a
    have hbij : shannonH ((pairZLaw ctx a).map (evalSpace p [powNat p i.1])) =
        shannonH ((pairZLaw ctx a).map (fun z => z i)) := by
      refine shannonH_map_eq_of_bij (pairZLaw ctx a) _ _ (fun u => u 0) (fun g _ => g)
        (fun z => by simp [evalSpace, heval_i])
        (fun z => funext fun j => by fin_cases j; simp [evalSpace, heval_i])
    rw [hbij]
    have hproj : (pairZLaw ctx a).map (fun z : Fin 6 → G => z i) = pairCoordLaw ctx a i := by
      unfold pairZLaw; exact FinLaw.pi_eval (pairCoordLaw ctx a) i
    rw [hproj]
  unfold pairSemE ExtremalCtx.h
  rw [hlaw false, hlaw true]
  simp only [List.length_singleton, Nat.cast_one, one_mul, pairCoordLaw]
  by_cases hi : i.1 < 3
  · simp [hi]; ring
  · simp [hi]

/-- `pairSemE p ctx [] = 0`. -/
lemma pairSemE_nil (p : ℕ) {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    pairSemE p ctx [] = 0 := by
  unfold pairSemE
  have h0 : ∀ a : Bool, shannonH ((pairZLaw ctx a).map (evalSpace p [])) = 0 := fun a => by
    let u0 : Fin ([] : List ℕ).length → G := fun j => Fin.elim0 j
    have huniv : (Finset.univ : Finset (Fin ([] : List ℕ).length → G)) = {u0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext j; exact Fin.elim0 j
    have hp1 : ((pairZLaw ctx a).map (evalSpace p [])).p u0 = 1 := by
      have hs := ((pairZLaw ctx a).map (evalSpace p [])).sum_eq_one
      rw [huniv, Finset.sum_singleton] at hs
      exact hs
    unfold shannonH
    rw [huniv, Finset.sum_singleton, hp1]
    simp [eta]
  rw [h0 false, h0 true]
  simp

/-- `pairSemE p ctx [1 + p^3] = ctx.D`. -/
lemma pairSemE_one {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    pairSemE p ctx [1 + powNat p 3] = ctx.D := by
  have heval : ∀ z : Fin 6 → G, evalZVec (vecF p (1 + powNat p 3)) z = z 0 + z 3 := by
    intro z
    have hsum : 1 + powNat p 3 = vecAdd p 6 (powNat p 0) (powNat p 3) := by
      rcases hp with rfl | rfl <;> rfl
    rw [hsum, vecF_vecAdd p hp, evalZVec_add hp ht]
    have h0 : evalZVec (vecF p (powNat p 0)) z = z 0 := by
      unfold evalZVec
      have ht0 : ∀ j : Fin 6, (vecF p (powNat p 0) j).val • z j = if j = 0 then z 0 else 0 := by
        intro j; rw [vecF_val p hp, vecDigit_eq_div_mod p hp]
        fin_cases j <;> rcases hp with rfl | rfl <;> simp [powNat]
      simp only [ht0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h3 : evalZVec (vecF p (powNat p 3)) z = z 3 := by
      unfold evalZVec
      have ht3 : ∀ j : Fin 6, (vecF p (powNat p 3) j).val • z j = if j = 3 then z 3 else 0 := by
        intro j; rw [vecF_val p hp, vecDigit_eq_div_mod p hp]
        fin_cases j <;> rcases hp with rfl | rfl <;> simp [powNat]
      simp only [ht3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h0, h3]
  have hlaw : ∀ a : Bool, shannonH ((pairZLaw ctx a).map (evalSpace p [1 + powNat p 3])) =
      shannonH (ctx.X.convAdd ctx.Y) := by
    intro a
    have hbij : shannonH ((pairZLaw ctx a).map (evalSpace p [1 + powNat p 3])) =
        shannonH ((pairZLaw ctx a).map (fun z => z 0 + z 3)) :=
      shannonH_map_eq_of_bij (pairZLaw ctx a) _ _ (fun u => u 0) (fun g _ => g)
        (fun z => by simp [evalSpace, heval])
        (fun z => funext fun j => by fin_cases j; simp [evalSpace, heval])
    rw [hbij]
    -- (z 0, z 3) has law (pairCoordLaw a 0).prod (pairCoordLaw a 3)
    have h03 : (pairZLaw ctx a).map (fun z : Fin 6 → G => (z 0, z 3)) =
        (pairCoordLaw ctx a 0).prod (pairCoordLaw ctx a 3) := by
      classical
      have hdisj : (spaceSupportMask p 6 [powNat p 0] &&& spaceSupportMask p 6 [powNat p 3]) = 0 := by
        rcases hp with rfl | rfl <;> rfl
      have hind := pairZLaw_indep_support hp ctx a [powNat p 0] [powNat p 3] hdisj
      have h0e : ∀ z : Fin 6 → G, evalSpace p [powNat p 0] z 0 = z 0 := fun z => by
        simp only [evalSpace, evalZVec, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
        have ht0 : ∀ j : Fin 6, (vecF p (powNat p 0) j).val • z j = if j = 0 then z 0 else 0 := by
          intro j; rw [vecF_val p hp, vecDigit_eq_div_mod p hp]
          fin_cases j <;> rcases hp with rfl | rfl <;> norm_num [powNat]
        simp only [ht0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h3e : ∀ z : Fin 6 → G, evalSpace p [powNat p 3] z 0 = z 3 := fun z => by
        simp only [evalSpace, evalZVec, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
        have ht3 : ∀ j : Fin 6, (vecF p (powNat p 3) j).val • z j = if j = 3 then z 3 else 0 := by
          intro j; rw [vecF_val p hp, vecDigit_eq_div_mod p hp]
          fin_cases j <;> rcases hp with rfl | rfl <;> norm_num [powNat]
        simp only [ht3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmap : (pairZLaw ctx a).map (fun z => (z 0, z 3)) =
          ((pairZLaw ctx a).map (fun z => (evalSpace p [powNat p 0] z, evalSpace p [powNat p 3] z))).map
            (fun uv => (uv.1 0, uv.2 0)) := by
        rw [FinLaw.map_comp]; congr 1; funext z; exact Prod.ext (h0e z).symm (h3e z).symm
      rw [hmap, hind]
      have hL0 : ((pairZLaw ctx a).map (evalSpace p [powNat p 0])).map (fun u => u 0) = pairCoordLaw ctx a 0 := by
        rw [FinLaw.map_comp]
        have hfn : (fun u : Fin [powNat p 0].length → G => u 0) ∘ evalSpace p [powNat p 0] = fun z => z 0 :=
          funext h0e
        rw [hfn]; exact FinLaw.pi_eval (pairCoordLaw ctx a) 0
      have hL3 : ((pairZLaw ctx a).map (evalSpace p [powNat p 3])).map (fun u => u 0) = pairCoordLaw ctx a 3 := by
        rw [FinLaw.map_comp]
        have hfn : (fun u : Fin [powNat p 3].length → G => u 0) ∘ evalSpace p [powNat p 3] = fun z => z 3 :=
          funext h3e
        rw [hfn]; exact FinLaw.pi_eval (pairCoordLaw ctx a) 3
      rw [← hL0, ← hL3]
      ext ⟨x, y⟩
      rw [FinLaw.prod_p, FinLaw.map_p, FinLaw.map_p, FinLaw.map_p, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hf : Finset.univ.filter (fun uv : (Fin [powNat p 0].length → G) × (Fin [powNat p 3].length → G) => (uv.1 0, uv.2 0) = (x, y)) =
          (Finset.univ.filter (fun u : Fin [powNat p 0].length → G => u 0 = x)) ×ˢ
          (Finset.univ.filter (fun v : Fin [powNat p 3].length → G => v 0 = y)) := by
        ext ⟨u, v⟩; simp [Prod.mk.injEq]
      rw [hf]
      refine Finset.sum_congr rfl (fun uv _ => FinLaw.prod_p _ _ uv)
    have hadd : (pairZLaw ctx a).map (fun z => z 0 + z 3) =
        (pairCoordLaw ctx a 0).convAdd (pairCoordLaw ctx a 3) := by
      unfold FinLaw.convAdd
      rw [← h03, FinLaw.map_comp]; rfl
    rw [hadd]
    cases a
    · simp only [pairCoordLaw, show (0 : Fin 6).1 < 3 by decide, decide_true,
        show ¬((3 : Fin 6).1 < 3) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [FinLaw.convAdd_comm]
    · simp only [pairCoordLaw, show (0 : Fin 6).1 < 3 by decide, decide_true,
        show ¬((3 : Fin 6).1 < 3) by decide, decide_false, Bool.true_eq_false, ↓reduceIte]
  unfold pairSemE ExtremalCtx.D ExtremalCtx.h ruzsaSum
  rw [hlaw false, hlaw true]
  simp only [List.length_singleton, Nat.cast_one, one_mul]
  ring

/-- `pairSemQ p ctx [] [1] = 0`. -/
lemma pairSemQ_gap {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    pairSemQ p ctx [] [1] = 0 := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  have h1_not : vecF p 1 ∉ rowSpace p [] := by
    have hnil : rowSpace p [] = ⊥ := by unfold rowSpace; simp
    rw [hnil, Submodule.mem_bot]
    intro h0
    have := (vecF_eq_zero_iff p hp 1 (by rcases hp with rfl | rfl <;> norm_num)).mp h0
    omega
  have hr1 : rref p 6 [1] = some [1] := by rcases hp with rfl | rfl <;> rfl
  have hr0 : rref p 6 [] = some [] := by rcases hp with rfl | rfl <;> rfl
  have hdim : Module.finrank (ZMod p) (rowSpace p [1]) = Module.finrank (ZMod p) (rowSpace p []) + 1 := by
    rw [(rref_spec p hp [1] [1] hr1).2.1, (rref_spec p hp [] [] hr0).2.1]; rfl
  rw [pairSemQ_eq_vec hp ht ctx [] [1] (rowSpace_mono (by simp)) hdim (vecF p 1)
    (rowSpace_subset_of_mem (List.mem_singleton_self 1)) h1_not]
  have heval1 : ∀ z : Fin 6 → G, evalZVec (vecF p 1) z = z 0 := fun z => by
    unfold evalZVec
    have ht0 : ∀ j : Fin 6, (vecF p 1 j).val • z j = if j = 0 then z 0 else 0 := by
      intro j; rw [vecF_val p hp, vecDigit_eq_div_mod p hp]
      fin_cases j <;> rcases hp with rfl | rfl <;> simp
    simp only [ht0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmg : ∀ a : Bool, pairMaxFixedGap p ctx a [] (vecF p 1) = gapSym F (pairCoordLaw ctx a 0) := by
    intro a
    unfold pairMaxFixedGap gapSym
    dsimp only
    have hconst : ∀ eps : Bool,
        condGapSign F (fun _ => eps) ((pairZLaw ctx a).map (fun z => (evalZVec (vecF p 1) z, evalSpace p [] z))) =
          gapSign F eps (pairCoordLaw ctx a 0) := by
      intro eps
      let J := (pairZLaw ctx a).map (fun z => (evalZVec (vecF p 1) z, evalSpace p [] z))
      let u0 : Fin ([] : List ℕ).length → G := fun j => Fin.elim0 j
      have huniv : (Finset.univ : Finset (Fin ([] : List ℕ).length → G)) = {u0} := by
        ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext j; exact Fin.elim0 j
      have hsnd1 : J.snd.p u0 = 1 := by
        have hs := J.snd.sum_eq_one
        rw [huniv, Finset.sum_singleton] at hs
        exact hs
      have hcond : J.condSnd u0 = pairCoordLaw ctx a 0 := by
        have hpos : 0 < J.snd.p u0 := by rw [hsnd1]; norm_num
        ext g
        rw [J.condSnd_p_of_pos hpos, hsnd1, div_one]
        have hfst : J.p (g, u0) = J.fst.p g := by
          rw [FinLaw.fst_p, huniv, Finset.sum_singleton]
        rw [hfst]
        have hJfst : J.fst = pairCoordLaw ctx a 0 := by
          unfold J FinLaw.fst
          rw [FinLaw.map_comp]
          have hfn : (Prod.fst ∘ fun z : Fin 6 → G => (evalZVec (vecF p 1) z, evalSpace p [] z)) =
              fun z => z 0 := funext heval1
          rw [hfn]
          exact FinLaw.pi_eval (pairCoordLaw ctx a) 0
        rw [hJfst]
      unfold condGapSign
      change ∑ u : Fin ([] : List ℕ).length → G, J.snd.p u * gapSign F eps (J.condSnd u) = _
      rw [huniv, Finset.sum_singleton, hsnd1, one_mul, hcond]
    rw [hconst true, hconst false]
    simp [gapSign]
  unfold pairSemQVec ExtremalCtx.gStar
  rw [hmg false, hmg true]
  simp only [pairCoordLaw, show (0 : Fin 6).1 < 3 by decide, decide_true, Bool.false_eq_true, ↓reduceIte]
  ring

/-- `sh` (strong submodularity): `E(t) + E(r) - E(s) - E(u) = (I_false + I_true)/2 ≥ 0`. -/
lemma pair_sh_eq_condMutInfo {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s t r u : List ℕ) (x y : ℕ)
    (htr : spaceCheck p 6 (s ++ [x]) = some t)
    (hrr : spaceCheck p 6 (s ++ [y]) = some r)
    (hur : spaceCheck p 6 (s ++ [x, y]) = some u) :
    pairSemE p ctx t + pairSemE p ctx r - pairSemE p ctx s - pairSemE p ctx u =
      (condMutInfo ((pairZLaw ctx false).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))) +
       condMutInfo ((pairZLaw ctx true).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z)))) / 2 := by
  obtain ⟨_, hsp_t, _, hlen_t⟩ := spaceCheck_spec p hp _ t htr
  obtain ⟨_, hsp_r, _, hlen_r⟩ := spaceCheck_spec p hp _ r hrr
  obtain ⟨_, hsp_u, _, hlen_u⟩ := spaceCheck_spec p hp _ u hur
  have hI : ∀ a : Bool,
      condMutInfo ((pairZLaw ctx a).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))) =
        shannonH ((pairZLaw ctx a).map (evalSpace p t)) +
        shannonH ((pairZLaw ctx a).map (evalSpace p r)) -
        shannonH ((pairZLaw ctx a).map (evalSpace p s)) -
        shannonH ((pairZLaw ctx a).map (evalSpace p u)) := by
    intro a
    unfold condMutInfo
    have h1 : ((pairZLaw ctx a).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))).map
        (fun p0 => (p0.1.1, p0.2)) =
        (pairZLaw ctx a).map (fun z => (evalZVec (vecF p x) z, evalSpace p s z)) := by
      rw [FinLaw.map_comp]; rfl
    have h2 : ((pairZLaw ctx a).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))).map
        (fun p0 => (p0.1.2, p0.2)) =
        (pairZLaw ctx a).map (fun z => (evalZVec (vecF p y) z, evalSpace p s z)) := by
      rw [FinLaw.map_comp]; rfl
    have h3 : ((pairZLaw ctx a).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))).map
        Prod.snd = (pairZLaw ctx a).map (evalSpace p s) := by
      rw [FinLaw.map_comp]; rfl
    have h4 : shannonH ((pairZLaw ctx a).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))) =
        shannonH ((pairZLaw ctx a).map (evalSpace p (s ++ [x, y]))) := by
      let fwd : (G × G) × (Fin s.length → G) → Fin (s ++ [x, y]).length → G := fun p0 j =>
        if h : j.1 < s.length then p0.2 ⟨j.1, h⟩
        else if j.1 = s.length then p0.1.1 else p0.1.2
      let bwd : (Fin (s ++ [x, y]).length → G) → (G × G) × (Fin s.length → G) := fun w =>
        ((w ⟨s.length, by simp⟩, w ⟨s.length + 1, by simp⟩), fun j => w ⟨j.1, by simp; omega⟩)
      refine shannonH_map_eq_of_bij (pairZLaw ctx a) _ _ fwd bwd (fun z => ?_) (fun z => ?_)
      · funext j; dsimp only [fwd, evalSpace]
        split_ifs with hlt heq
        · simp [List.getElem_append_left hlt]
        · simp [heq]
        · have hj : j.1 = s.length + 1 := by have := j.2; simp at this; omega
          simp [hj]
      · refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => ?_)
        · simp [bwd, evalSpace]
        · simp [bwd, evalSpace, List.getElem_append_right (Nat.le_add_right s.length 1)]
        · simp [bwd, evalSpace, List.getElem_append_left j.2]
    rw [h1, h2, h3, h4, shannonH_evalSpace_cons, shannonH_evalSpace_cons,
      ← shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ t _ hsp_t,
      ← shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ r _ hsp_r,
      ← shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ u _ hsp_u]
    ring
  unfold pairSemE
  rw [hI false, hI true]
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen_t hlen_r hlen_u
  have hlen_tR : (t.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hlen_t
  have hlen_rR : (r.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hlen_r
  have hlen_uR : (u.length : ℝ) = (s.length : ℝ) + 2 := by exact_mod_cast hlen_u
  rw [hlen_tR, hlen_rR, hlen_uR]
  ring

/-- `cond` (both signs): `|Q(s, t) - Q(r, u)| ≤ E(t) + E(r) - E(s) - E(u)`. -/
lemma pair_cond_ineq {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s t r u : List ℕ) (x y : ℕ)
    (hrank_s : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p s) = s.length)
    (htr : spaceCheck p 6 (s ++ [x]) = some t)
    (hrr : spaceCheck p 6 (s ++ [y]) = some r)
    (hur : spaceCheck p 6 (s ++ [x, y]) = some u) :
    |pairSemQ p ctx s t - pairSemQ p ctx r u| ≤
      pairSemE p ctx t + pairSemE p ctx r - pairSemE p ctx s - pairSemE p ctx u := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  obtain ⟨_, hsp_t, hrank_t, hlen_t⟩ := spaceCheck_spec p hp _ t htr
  obtain ⟨_, hsp_r, hrank_r, hlen_r⟩ := spaceCheck_spec p hp _ r hrr
  obtain ⟨_, hsp_u, hrank_u, hlen_u⟩ := spaceCheck_spec p hp _ u hur
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen_t hlen_r hlen_u
  have hst : rowSpace p s ≤ rowSpace p t := by
    rw [hsp_t, rowSpace_append]; exact le_sup_left
  have hru : rowSpace p r ≤ rowSpace p u := by
    rw [hsp_r, hsp_u]
    exact rowSpace_mono (fun z hz => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl
      · exact rowSpace_subset_of_mem (List.mem_append_left _ hz)
      · exact rowSpace_subset_of_mem (List.mem_append_right _ (by simp)))
  have hx_not_s : vecF p x ∉ rowSpace p s := by
    intro hm
    have heq : rowSpace p t = rowSpace p s := by
      rw [hsp_t, rowSpace_append]
      exact sup_eq_left.mpr (rowSpace_mono (fun z hz => by
        rw [List.mem_singleton.mp hz]; exact hm))
    have hr := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) heq
    rw [hrank_t, hrank_s] at hr; omega
  have hx_not_r : vecF p x ∉ rowSpace p r := by
    intro hm
    have heq : rowSpace p u = rowSpace p r := by
      refine le_antisymm ?_ hru
      rw [hsp_u]
      refine rowSpace_mono (fun z hz => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hzx | hzy
      · rw [hsp_r]; exact rowSpace_subset_of_mem (List.mem_append_left _ hz)
      · rw [hzx]; exact hm
      · rw [hzy, hsp_r]; exact rowSpace_subset_of_mem (List.mem_append_right _ (List.mem_singleton_self y))
    have hr := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) heq
    rw [hrank_u, hrank_r] at hr; omega
  have hQst : pairSemQ p ctx s t = pairSemQVec p ctx s (vecF p x) :=
    pairSemQ_eq_vec hp ht ctx s t hst (by rw [hrank_t, hrank_s, hlen_t]) (vecF p x)
      (by rw [hsp_t]; exact rowSpace_subset_of_mem (by simp)) hx_not_s
  have hQru : pairSemQ p ctx r u = pairSemQVec p ctx r (vecF p x) :=
    pairSemQ_eq_vec hp ht ctx r u hru (by rw [hrank_u, hrank_r, hlen_u, hlen_r]) (vecF p x)
      (by rw [hsp_u]; exact rowSpace_subset_of_mem (by simp)) hx_not_r
  rw [hQst, hQru, pair_sh_eq_condMutInfo hp ht ctx s t r u x y htr hrr hur]
  have hper : ∀ a : Bool,
      |pairMaxFixedGap p ctx a r (vecF p x) - pairMaxFixedGap p ctx a s (vecF p x)| ≤
        condMutInfo ((pairZLaw ctx a).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))) := by
    intro a
    let J := (pairZLaw ctx a).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))
    have hstep : ∀ eps : Bool,
        |condGapSign F (fun _ => eps) ((pairZLaw ctx a).map (fun z => (evalZVec (vecF p x) z, evalSpace p r z))) -
         condGapSign F (fun _ => eps) ((pairZLaw ctx a).map (fun z => (evalZVec (vecF p x) z, evalSpace p s z)))| ≤
          condMutInfo J := by
      intro eps
      rw [condGapSign_evalSpace_eq_of_rowSpace_eq hp ht F eps _ _ r (s ++ [y]) hsp_r]
      have hadm := condGapSign_admissible_cond F (fun _ => eps) J
      have hJ1 : J.map (fun t0 => (t0.1.1, t0.2)) =
          (pairZLaw ctx a).map (fun z => (evalZVec (vecF p x) z, evalSpace p s z)) := by
        unfold J; rw [FinLaw.map_comp]; rfl
      have hJ2 : condGapSign F (fun _ => eps) (J.map (fun t0 => (t0.1.1, (t0.1.2, t0.2)))) =
          condGapSign F (fun _ => eps) ((pairZLaw ctx a).map (fun z => (evalZVec (vecF p x) z, evalSpace p (s ++ [y]) z))) := by
        let eYS : G × (Fin s.length → G) ≃ (Fin (s ++ [y]).length → G) :=
          { toFun := fun p0 j => if h : j.1 < s.length then p0.2 ⟨j.1, h⟩ else p0.1
            invFun := fun u => (u ⟨s.length, by simp⟩, fun j => u ⟨j.1, by simp⟩)
            left_inv := fun ⟨g, f⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2])
            right_inv := fun u => funext fun j => by
              dsimp only
              split_ifs with hlt
              · rfl
              · have hj : j.1 = s.length := by have := j.2; simp at this; omega
                congr 1; exact Fin.ext hj.symm }
        have hrew : (pairZLaw ctx a).map (fun z => (evalZVec (vecF p x) z, evalSpace p (s ++ [y]) z)) =
            (J.map (fun t0 => (t0.1.1, (t0.1.2, t0.2)))).map (fun xu => (xu.1, eYS xu.2)) := by
          unfold J; rw [FinLaw.map_comp, FinLaw.map_comp]; congr 1; funext z
          refine Prod.ext rfl (funext fun j => ?_)
          dsimp only [eYS, Equiv.coe_fn_mk, evalSpace, Function.comp_apply]
          split_ifs with hlt
          · simp [List.getElem_append_left hlt]
          · have hj : j.1 = s.length := by have := j.2; simp at this; omega
            simp [hj]
        rw [hrew, condGapSign_map_snd_equiv]
        rfl
      rw [hJ1, hJ2] at hadm
      exact hadm
    have hmax_abs : ∀ a₁ b₁ a₂ b₂ M : ℝ, |a₁ - a₂| ≤ M → |b₁ - b₂| ≤ M →
        |max a₁ b₁ - max a₂ b₂| ≤ M := by
      intro a₁ b₁ a₂ b₂ M ha hb
      rw [abs_le] at ha hb ⊢
      constructor
      · have h1 : a₂ ≤ a₁ + M := by linarith
        have h2 : b₂ ≤ b₁ + M := by linarith
        have h3 : max a₂ b₂ ≤ max a₁ b₁ + M := max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])
        linarith
      · have h3 : max a₁ b₁ ≤ max a₂ b₂ + M := max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
        linarith
    exact hmax_abs _ _ _ _ _ (hstep true) (hstep false)
  unfold pairSemQVec
  have hdiff : ctx.gStar - (pairMaxFixedGap p ctx false s (vecF p x) + pairMaxFixedGap p ctx true s (vecF p x)) / 2 -
      (ctx.gStar - (pairMaxFixedGap p ctx false r (vecF p x) + pairMaxFixedGap p ctx true r (vecF p x)) / 2) =
      ((pairMaxFixedGap p ctx false r (vecF p x) - pairMaxFixedGap p ctx false s (vecF p x)) +
       (pairMaxFixedGap p ctx true r (vecF p x) - pairMaxFixedGap p ctx true s (vecF p x))) / 2 := by ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add (hper false) (hper true))) (by norm_num)

/-- `dist` inequality: for disjoint-support flags `(s, t)` (`t = s + x`) and `(r, u)` (`u = r + y`)
    and `z ∈ {1, p - 1}` with `j = s + r + (x + z y)`:
    `b * (2 E(j) - E(s) - E(t) - E(r) - E(u) - 2 D) + Q(s, t) + Q(r, u) ≥ 0`. -/
lemma pair_dist_ineq {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s t r u j : List ℕ) (x y z : ℕ) (hz : z = 1 ∨ z = p - 1)
    (hrank_s : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p s) = s.length)
    (hrank_r : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p r) = r.length)
    (htr : spaceCheck p 6 (s ++ [x]) = some t)
    (hur : spaceCheck p 6 (r ++ [y]) = some u)
    (hjr : spaceCheck p 6 (s ++ r ++ [vecAdd p 6 x (vecScale p 6 y z)]) = some j)
    (hdisj : (spaceSupportMask p 6 t &&& spaceSupportMask p 6 u) = 0) :
    0 ≤ b * (2 * pairSemE p ctx j - pairSemE p ctx s - pairSemE p ctx t -
          pairSemE p ctx r - pairSemE p ctx u - 2 * ctx.D) +
        pairSemQ p ctx s t + pairSemQ p ctx r u := by
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  obtain ⟨_, hsp_t, hrank_t, hlen_t⟩ := spaceCheck_spec p hp _ t htr
  obtain ⟨_, hsp_u, hrank_u, hlen_u⟩ := spaceCheck_spec p hp _ u hur
  obtain ⟨_, hsp_j, _, hlen_j⟩ := spaceCheck_spec p hp _ j hjr
  simp only [List.length_append, List.length_singleton] at hlen_t hlen_u hlen_j
  -- Show pairSemQ s t = pairSemQVec s (vecF x) and pairSemQ r u = pairSemQVec r (vecF y)
  have hst : rowSpace p s ≤ rowSpace p t := by rw [hsp_t, rowSpace_append]; exact le_sup_left
  have hru : rowSpace p r ≤ rowSpace p u := by rw [hsp_u, rowSpace_append]; exact le_sup_left
  have hx_not : vecF p x ∉ rowSpace p s := by
    intro hm
    have heq : rowSpace p t = rowSpace p s := by
      rw [hsp_t, rowSpace_append]
      exact sup_eq_left.mpr (rowSpace_mono (fun w hw => by rw [List.mem_singleton.mp hw]; exact hm))
    have h1 := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) heq
    rw [hrank_t, hrank_s] at h1; omega
  have hy_not : vecF p y ∉ rowSpace p r := by
    intro hm
    have heq : rowSpace p u = rowSpace p r := by
      rw [hsp_u, rowSpace_append]
      exact sup_eq_left.mpr (rowSpace_mono (fun w hw => by rw [List.mem_singleton.mp hw]; exact hm))
    have h1 := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) heq
    rw [hrank_u, hrank_r] at h1; omega
  have hQst : pairSemQ p ctx s t = pairSemQVec p ctx s (vecF p x) :=
    pairSemQ_eq_vec hp ht ctx s t hst (by rw [hrank_t, hrank_s, hlen_t]) (vecF p x)
      (by rw [hsp_t]; exact rowSpace_subset_of_mem (by simp)) hx_not
  have hQru : pairSemQ p ctx r u = pairSemQVec p ctx r (vecF p y) :=
    pairSemQ_eq_vec hp ht ctx r u hru (by rw [hrank_u, hrank_r, hlen_u]) (vecF p y)
      (by rw [hsp_u]; exact rowSpace_subset_of_mem (by simp)) hy_not
  -- For each assignment a, (s, x) and (r, y) are independent since t and u have disjoint supports!
  have hper : ∀ a : Bool,
      ctx.D - ((ctx.gStar - pairMaxFixedGap p ctx a s (vecF p x)) +
               (ctx.gStar - pairMaxFixedGap p ctx a r (vecF p y))) / (2 * b) ≤
        shannonH ((pairZLaw ctx a).map (evalSpace p j)) -
          (shannonH ((pairZLaw ctx a).map (evalSpace p s)) +
           shannonH ((pairZLaw ctx a).map (evalSpace p t)) +
           shannonH ((pairZLaw ctx a).map (evalSpace p r)) +
           shannonH ((pairZLaw ctx a).map (evalSpace p u))) / 2 := by
    intro a
    classical
    let J₁ : FinLaw (G × (Fin s.length → G)) :=
      (pairZLaw ctx a).map (fun w => (evalZVec (vecF p x) w, evalSpace p s w))
    let J₂_raw : FinLaw (G × (Fin r.length → G)) :=
      (pairZLaw ctx a).map (fun w => (evalZVec (vecF p y) w, evalSpace p r w))
    let J₂ : FinLaw (G × (Fin r.length → G)) :=
      (pairZLaw ctx a).map (fun w => (evalZVec ((z : ZMod p) • vecF p y) w, evalSpace p r w))
    have hq₁ : ctx.gStar - (ctx.gStar - pairMaxFixedGap p ctx a s (vecF p x)) ≤ condGapSym F J₁ := by
      have := pairMaxFixedGap_le_condGapSym p ctx a s (vecF p x); linarith
    have hq₂ : ctx.gStar - (ctx.gStar - pairMaxFixedGap p ctx a r (vecF p y)) ≤ condGapSym F J₂ := by
      have hsame : condGapSym F J₂ = condGapSym F J₂_raw := by
        rcases hz with rfl | rfl
        · have : J₂ = J₂_raw := by unfold J₂ J₂_raw; congr 1; funext w; simp
          rw [this]
        · have hz_neg : ((p - 1 : ℕ) : ZMod p) = -1 := by
            rcases hp with rfl | rfl
            · exact (rfl : ((2 - 1 : ℕ) : ZMod 2) = -1)
            · exact (rfl : ((3 - 1 : ℕ) : ZMod 3) = -1)
          have hJ2_neg : J₂ = J₂_raw.map (fun xu => (-xu.1, xu.2)) := by
            unfold J₂ J₂_raw; rw [FinLaw.map_comp]; congr 1; funext w
            refine Prod.ext ?_ rfl
            change evalZVec (((p - 1 : ℕ) : ZMod p) • vecF p y) w = -evalZVec (vecF p y) w
            rw [hz_neg, neg_one_smul, evalZVec_neg hp ht]
          rw [hJ2_neg]
          unfold condGapSym
          let eNeg : G × (Fin r.length → G) ≃ G × (Fin r.length → G) :=
            { toFun := fun xu => (-xu.1, xu.2), invFun := fun xu => (-xu.1, xu.2),
              left_inv := fun ⟨_, _⟩ => by simp, right_inv := fun ⟨_, _⟩ => by simp }
          have hsnd : (J₂_raw.map eNeg).snd = J₂_raw.snd := by
            unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
          change ∑ c, (J₂_raw.map eNeg).snd.p c * gapSym F ((J₂_raw.map eNeg).condSnd c) = _
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [hsnd]
          rcases eq_or_lt_of_le (J₂_raw.snd.nonneg c) with h0 | hpos
          · simp [← h0]
          · congr 1
            have hcond : (J₂_raw.map eNeg).condSnd c = (J₂_raw.condSnd c).neg := by
              have hpos' : 0 < (J₂_raw.map eNeg).snd.p c := by rwa [hsnd]
              ext g
              rw [(J₂_raw.map eNeg).condSnd_p_of_pos hpos', hsnd, FinLaw.neg_p,
                J₂_raw.condSnd_p_of_pos hpos, FinLaw.map_p_of_equiv]
              rfl
            rw [hcond, gapSym_neg]
      rw [hsame]
      have := pairMaxFixedGap_le_condGapSym p ctx a r (vecF p y); linarith
    have htrial := ctx.trial_indep_cond_pair_sum J₁ J₂ hq₁ hq₂
    -- Express the RHS sum of ruzsaSum via conditional entropies using independence of (J₁, J₂)
    -- Since t = s + [x] and u = r + [y] have disjoint supports, (evalSpace t, evalSpace u) are independent!
    have hind_tu := pairZLaw_indep_support hp ctx a t u hdisj
    -- Factor J₁ through evalSpace p t and J₂ through evalSpace p u!
    obtain ⟨fx, hfx⟩ := exists_fn_of_mem_rowSpace hp ht t (vecF p x)
      (by rw [hsp_t]; exact rowSpace_subset_of_mem (by simp))
    obtain ⟨fs_fn, hfs_fn⟩ : ∃ f : (Fin t.length → G) → (Fin s.length → G),
        ∀ w, evalSpace p s w = f (evalSpace p t w) := by
      have h_each : ∀ k : Fin s.length, ∃ f : (Fin t.length → G) → G,
          ∀ w, evalZVec (vecF p (s.get k)) w = f (evalSpace p t w) :=
        fun k => exists_fn_of_mem_rowSpace hp ht t _ (hst (rowSpace_subset_of_mem (List.get_mem s k)))
      choose f hf using h_each
      exact ⟨fun v k => f k v, fun w => funext fun k => hf k w⟩
    obtain ⟨fy, hfy⟩ := exists_fn_of_mem_rowSpace hp ht u ((z : ZMod p) • vecF p y)
      (Submodule.smul_mem _ _ (by rw [hsp_u]; exact rowSpace_subset_of_mem (by simp)))
    obtain ⟨fr_fn, hfr_fn⟩ : ∃ f : (Fin u.length → G) → (Fin r.length → G),
        ∀ w, evalSpace p r w = f (evalSpace p u w) := by
      have h_each : ∀ k : Fin r.length, ∃ f : (Fin u.length → G) → G,
          ∀ w, evalZVec (vecF p (r.get k)) w = f (evalSpace p u w) :=
        fun k => exists_fn_of_mem_rowSpace hp ht u _ (hru (rowSpace_subset_of_mem (List.get_mem r k)))
      choose f hf using h_each
      exact ⟨fun v k => f k v, fun w => funext fun k => hf k w⟩
    -- Joint law of (J₁, J₂) is J₁.prod J₂!
    let Joint : FinLaw ((G × (Fin s.length → G)) × (G × (Fin r.length → G))) :=
      (pairZLaw ctx a).map (fun w => ((evalZVec (vecF p x) w, evalSpace p s w),
                                      (evalZVec ((z : ZMod p) • vecF p y) w, evalSpace p r w)))
    have hJoint_eq : Joint = J₁.prod J₂ := by
      let φ₁ : (Fin t.length → G) → G × (Fin s.length → G) := fun v => (fx v, fs_fn v)
      let φ₂ : (Fin u.length → G) → G × (Fin r.length → G) := fun v => (fy v, fr_fn v)
      have hJ_map : Joint = ((pairZLaw ctx a).map (fun w => (evalSpace p t w, evalSpace p u w))).map
          (fun pq => (φ₁ pq.1, φ₂ pq.2)) := by
        unfold Joint; rw [FinLaw.map_comp]; congr 1; funext w
        exact Prod.ext (Prod.ext (hfx w) (hfs_fn w)) (Prod.ext (hfy w) (hfr_fn w))
      have hJ1_map : J₁ = ((pairZLaw ctx a).map (evalSpace p t)).map φ₁ := by
        unfold J₁; rw [FinLaw.map_comp]; congr 1; funext w; exact Prod.ext (hfx w) (hfs_fn w)
      have hJ2_map : J₂ = ((pairZLaw ctx a).map (evalSpace p u)).map φ₂ := by
        unfold J₂; rw [FinLaw.map_comp]; congr 1; funext w; exact Prod.ext (hfy w) (hfr_fn w)
      rw [hJ_map, hind_tu, hJ1_map, hJ2_map]
      ext ⟨p₁, p₂⟩
      rw [FinLaw.prod_p, FinLaw.map_p, FinLaw.map_p, FinLaw.map_p, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hf : Finset.univ.filter (fun pq : (Fin t.length → G) × (Fin u.length → G) =>
          (φ₁ pq.1, φ₂ pq.2) = (p₁, p₂)) =
          (Finset.univ.filter (fun v₁ => φ₁ v₁ = p₁)) ×ˢ (Finset.univ.filter (fun v₂ => φ₂ v₂ = p₂)) := by
        ext ⟨v₁, v₂⟩; simp [Prod.mk.injEq]
      rw [hf]
      refine Finset.sum_congr rfl (fun pq _ => FinLaw.prod_p _ _ pq)
    -- Compute ∑ c₁, ∑ c₂, p₁ c₁ * p₂ c₂ * ruzsaSum (J₁|c₁) (J₂|c₂)
    let SumCond : FinLaw (G × ((Fin s.length → G) × (Fin r.length → G))) :=
      Joint.map (fun q => (q.1.1 + q.2.1, (q.1.2, q.2.2)))
    have hSC_snd : SumCond.snd = J₁.snd.prod J₂.snd := by
      ext ⟨c₁, c₂⟩
      have h1 : SumCond.snd.p (c₁, c₂) =
          ((J₁.prod J₂).map (fun q => (q.1.2, q.2.2))).p (c₁, c₂) := by
        unfold FinLaw.snd
        rw [show SumCond = (J₁.prod J₂).map (fun q => (q.1.1 + q.2.1, (q.1.2, q.2.2))) by rw [← hJoint_eq]]
        rw [FinLaw.map_comp]; rfl
      rw [h1, FinLaw.prod_p, FinLaw.snd_p, FinLaw.snd_p, FinLaw.map_p, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hf : Finset.univ.filter (fun q : (G × (Fin s.length → G)) × (G × (Fin r.length → G)) =>
          (q.1.2, q.2.2) = (c₁, c₂)) =
          (Finset.univ ×ˢ Finset.univ).image (fun xy : G × G => ((xy.1, c₁), (xy.2, c₂))) := by
        ext ⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image,
          Finset.mem_product]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(x₁, x₂), ⟨rfl, h1.symm⟩, ⟨rfl, h2.symm⟩⟩,
          fun ⟨⟨_, _⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1.symm, h2.symm⟩⟩
      rw [hf, Finset.sum_image]
      · refine Finset.sum_congr rfl (fun xy _ => FinLaw.prod_p J₁ J₂ _)
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1.1 heq.2.1
    have hSC_cond : ∀ c₁ c₂, 0 < J₁.snd.p c₁ → 0 < J₂.snd.p c₂ →
        SumCond.condSnd (c₁, c₂) = (J₁.condSnd c₁).convAdd (J₂.condSnd c₂) := by
      intro c₁ c₂ h1 h2
      have hpos : 0 < SumCond.snd.p (c₁, c₂) := by rw [hSC_snd, FinLaw.prod_p]; exact mul_pos h1 h2
      ext g
      rw [SumCond.condSnd_p_of_pos hpos, hSC_snd, FinLaw.prod_p]
      have hSCp : SumCond.p (g, (c₁, c₂)) =
          ∑ x₁ : G, ∑ x₂ : G, if x₁ + x₂ = g then J₁.p (x₁, c₁) * J₂.p (x₂, c₂) else 0 := by
        rw [show SumCond = (J₁.prod J₂).map (fun q => (q.1.1 + q.2.1, (q.1.2, q.2.2))) by rw [← hJoint_eq]]
        rw [FinLaw.map_p]
        have hf : Finset.univ.filter (fun q : (G × (Fin s.length → G)) × (G × (Fin r.length → G)) =>
            (q.1.1 + q.2.1, (q.1.2, q.2.2)) = (g, (c₁, c₂))) =
            ((Finset.univ ×ˢ Finset.univ).filter (fun xy : G × G => xy.1 + xy.2 = g)).image
              (fun xy => ((xy.1, c₁), (xy.2, c₂))) := by
          ext ⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image,
            Finset.mem_product]
          constructor
          · rintro ⟨hadd, ha1, ha2⟩
            exact ⟨(x₁, x₂), hadd, ⟨rfl, ha1.symm⟩, ⟨rfl, ha2.symm⟩⟩
          · rintro ⟨⟨x₁', x₂'⟩, hadd, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
            exact ⟨hadd, rfl, rfl⟩
        rw [hf, Finset.sum_image]
        · rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
          split_ifs
          · exact FinLaw.prod_p J₁ J₂ _
          · rfl
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1.1 heq.2.1
      rw [hSCp]
      have hconv_rw : (((J₁.condSnd c₁).prod (J₂.condSnd c₂)).map (fun p0 : G × G => p0.1 + p0.2)).p g =
          ∑ x₁ : G, ∑ x₂ : G, if x₁ + x₂ = g then (J₁.condSnd c₁).p x₁ * (J₂.condSnd c₂).p x₂ else 0 := by
        rw [FinLaw.map_p, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
        split_ifs
        · exact FinLaw.prod_p _ _ _
        · rfl
      change (∑ x₁, ∑ x₂, if x₁ + x₂ = g then J₁.p (x₁, c₁) * J₂.p (x₂, c₂) else 0) /
          (J₁.snd.p c₁ * J₂.snd.p c₂) =
        (((J₁.condSnd c₁).prod (J₂.condSnd c₂)).map (fun p0 : G × G => p0.1 + p0.2)).p g
      rw [hconv_rw, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      split_ifs
      · rw [J₁.condSnd_p_of_pos h1, J₂.condSnd_p_of_pos h2, div_mul_div_comm]
      · simp
    have hsum_ruzsa : ∑ c₁, ∑ c₂, J₁.snd.p c₁ * J₂.snd.p c₂ * ruzsaSum (J₁.condSnd c₁) (J₂.condSnd c₂) =
        condH SumCond - (condH J₁ + condH J₂) / 2 := by
      unfold ruzsaSum
      have hsplit : ∀ c₁ c₂,
          J₁.snd.p c₁ * J₂.snd.p c₂ *
            (shannonH ((J₁.condSnd c₁).convAdd (J₂.condSnd c₂)) -
             (shannonH (J₁.condSnd c₁) + shannonH (J₂.condSnd c₂)) / 2) =
          J₁.snd.p c₁ * J₂.snd.p c₂ * shannonH ((J₁.condSnd c₁).convAdd (J₂.condSnd c₂)) -
          (1 / 2) * (J₂.snd.p c₂ * (J₁.snd.p c₁ * shannonH (J₁.condSnd c₁))) -
          (1 / 2) * (J₁.snd.p c₁ * (J₂.snd.p c₂ * shannonH (J₂.condSnd c₂))) := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hA : ∑ c₁, ∑ c₂, J₁.snd.p c₁ * J₂.snd.p c₂ * shannonH ((J₁.condSnd c₁).convAdd (J₂.condSnd c₂)) =
          condH SumCond := by
        unfold condH
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun c₁ _ => Finset.sum_congr rfl (fun c₂ _ => ?_))
        rw [hSC_snd, FinLaw.prod_p]
        rcases eq_or_lt_of_le (J₁.snd.nonneg c₁) with h0 | h1
        · simp [← h0]
        · rcases eq_or_lt_of_le (J₂.snd.nonneg c₂) with h0 | h2
          · simp [← h0]
          · rw [hSC_cond c₁ c₂ h1 h2]
      have hB : ∑ c₁, ∑ c₂, J₂.snd.p c₂ * (J₁.snd.p c₁ * shannonH (J₁.condSnd c₁)) = condH J₁ := by
        simp_rw [← Finset.sum_mul, J₂.snd.sum_eq_one, one_mul]; rfl
      have hC : ∑ c₁, J₁.snd.p c₁ * ∑ c₂, J₂.snd.p c₂ * shannonH (J₂.condSnd c₂) = condH J₂ := by
        rw [← Finset.sum_mul, J₁.snd.sum_eq_one, one_mul]; rfl
      rw [hA, hB, hC]; ring
    -- Now rewrite condH SumCond, condH J₁, condH J₂ in terms of shannonH of j, s, t, r, u!
    have hH_J1 : condH J₁ = shannonH ((pairZLaw ctx a).map (evalSpace p t)) -
        shannonH ((pairZLaw ctx a).map (evalSpace p s)) := by
      rw [condH_eq_sub, shannonH_evalSpace_cons, ← shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ t _ hsp_t]
      have hsnd1 : J₁.snd = (pairZLaw ctx a).map (evalSpace p s) := by
        unfold J₁ FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd1]
    have hH_J2 : condH J₂ = shannonH ((pairZLaw ctx a).map (evalSpace p u)) -
        shannonH ((pairZLaw ctx a).map (evalSpace p r)) := by
      rw [condH_eq_sub]
      have hJ2H : shannonH J₂ = shannonH J₂_raw := by
        rcases hz with rfl | rfl
        · congr 1; unfold J₂ J₂_raw; congr 1; funext w; simp
        · have hz_neg : ((p - 1 : ℕ) : ZMod p) = -1 := by
            rcases hp with rfl | rfl
            · exact (rfl : ((2 - 1 : ℕ) : ZMod 2) = -1)
            · exact (rfl : ((3 - 1 : ℕ) : ZMod 3) = -1)
          have hmap : J₂ = J₂_raw.map (fun xu => (-xu.1, xu.2)) := by
            unfold J₂ J₂_raw; rw [FinLaw.map_comp]; congr 1; funext w
            refine Prod.ext ?_ rfl
            change evalZVec (((p - 1 : ℕ) : ZMod p) • vecF p y) w = -evalZVec (vecF p y) w
            rw [hz_neg, neg_one_smul, evalZVec_neg hp ht]
          rw [hmap]
          exact shannonH_map_eq_self_of_bij J₂_raw (fun xu => (-xu.1, xu.2)) (fun xu => (-xu.1, xu.2))
            (fun ⟨_, _⟩ => by simp)
      rw [hJ2H, shannonH_evalSpace_cons, ← shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ u _ hsp_u]
      have hsnd2 : J₂.snd = (pairZLaw ctx a).map (evalSpace p r) := by
        unfold J₂ FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd2]
    have hH_SC : condH SumCond = shannonH ((pairZLaw ctx a).map (evalSpace p j)) -
        shannonH ((pairZLaw ctx a).map (evalSpace p s)) -
        shannonH ((pairZLaw ctx a).map (evalSpace p r)) := by
      rw [condH_eq_sub, hSC_snd, shannonH_prod]
      have hsnd1 : J₁.snd = (pairZLaw ctx a).map (evalSpace p s) := by
        unfold J₁ FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have hsnd2 : J₂.snd = (pairZLaw ctx a).map (evalSpace p r) := by
        unfold J₂ FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd1, hsnd2]
      have hSumH : shannonH SumCond = shannonH ((pairZLaw ctx a).map (evalSpace p j)) := by
        rw [shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ j _ hsp_j]
        have hSC_map : SumCond = (pairZLaw ctx a).map (fun w =>
            (evalZVec (vecF p (vecAdd p 6 x (vecScale p 6 y z))) w,
             (evalSpace p s w, evalSpace p r w))) := by
          unfold SumCond Joint; rw [FinLaw.map_comp]; congr 1; funext w
          refine Prod.ext ?_ rfl
          change evalZVec (vecF p x) w + evalZVec ((z : ZMod p) • vecF p y) w =
            evalZVec (vecF p (vecAdd p 6 x (vecScale p 6 y z))) w
          rw [vecF_vecAdd p hp, vecF_vecScale p hp y z hz, evalZVec_add hp ht]
        rw [hSC_map]
        let fwd : G × ((Fin s.length → G) × (Fin r.length → G)) →
            Fin (s ++ r ++ [vecAdd p 6 x (vecScale p 6 y z)]).length → G := fun p0 k =>
          if h1 : k.1 < s.length then p0.2.1 ⟨k.1, h1⟩
          else if h2 : k.1 < s.length + r.length then p0.2.2 ⟨k.1 - s.length, by omega⟩
          else p0.1
        let bwd : (Fin (s ++ r ++ [vecAdd p 6 x (vecScale p 6 y z)]).length → G) →
            G × ((Fin s.length → G) × (Fin r.length → G)) := fun v =>
          (v ⟨s.length + r.length, by simp⟩,
           (fun k => v ⟨k.1, by simp; omega⟩,
            fun k => v ⟨s.length + k.1, by simp⟩))
        refine shannonH_map_eq_of_bij (pairZLaw ctx a) _ _ fwd bwd (fun w => ?_) (fun w => ?_)
        · funext k; dsimp only [fwd, evalSpace]
          split_ifs with h1 h2
          · simp [h1]
          · simp only [List.get_eq_getElem]
            rw [List.getElem_append_left (by simp; omega : k.1 < (s ++ r).length),
                List.getElem_append_right (by omega : s.length ≤ k.1)]
          · have hk : k.1 = s.length + r.length := by have := k.2; simp at this; omega
            simp [hk]
        · refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
          · simp [bwd, evalSpace]
          · simp [bwd, evalSpace, k.2]
          · simp [bwd, evalSpace]
      rw [hSumH]; ring
    rw [hsum_ruzsa, hH_SC, hH_J1, hH_J2] at htrial
    linarith
  have havg := add_le_add (hper false) (hper true)
  have hbpos : 0 < b := ctx.b_pos
  have hmul := mul_le_mul_of_nonneg_left havg (le_of_lt hbpos)
  rw [hQst, hQru]
  unfold pairSemE pairSemQVec
  have hlen_tR : (t.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hlen_t
  have hlen_uR : (u.length : ℝ) = (r.length : ℝ) + 1 := by exact_mod_cast hlen_u
  have hlen_jR : (j.length : ℝ) = (s.length : ℝ) + (r.length : ℝ) + 1 := by exact_mod_cast hlen_j
  rw [hlen_tR, hlen_uR, hlen_jR]
  have hdiv_cancel : b * (((ctx.gStar - pairMaxFixedGap p ctx false s (vecF p x)) +
      (ctx.gStar - pairMaxFixedGap p ctx false r (vecF p y))) / (2 * b) +
      ((ctx.gStar - pairMaxFixedGap p ctx true s (vecF p x)) +
       (ctx.gStar - pairMaxFixedGap p ctx true r (vecF p y))) / (2 * b)) =
      (ctx.gStar - (pairMaxFixedGap p ctx false s (vecF p x) + pairMaxFixedGap p ctx true s (vecF p x)) / 2) +
      (ctx.gStar - (pairMaxFixedGap p ctx false r (vecF p y) + pairMaxFixedGap p ctx true r (vecF p y)) / 2) := by
    field_simp [ne_of_gt hbpos]; ring
  linarith

/-- `move` inequality (both `flag = false` (`s = 0`) and `flag = true` (`s = b / (b + 1)`)):
    applies `endpoint_two_step` on the assignment- and swap-symmetrized joint law. -/
lemma pair_move_ineq {p : ℕ} (hp : p = 2 ∨ p = 3) (ht : IsTorsion p G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (s t vv rr u : List ℕ) (flag : Bool)
    (hrank_s : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p s) = s.length)
    (hrank_t : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p t) = t.length)
    (hrank_v : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p vv) = vv.length)
    (hrank_r : letI : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      Module.finrank (ZMod p) (rowSpace p rr) = rr.length)
    (hu_r : rref p 6 (vv ++ rr) = some u)
    (hdu : u.length = s.length + 2) (hdt : t.length = s.length + 1)
    (hdv : vv.length = s.length + 1) (hdr : rr.length = s.length + 1)
    (htv : rref p 6 (t ++ vv) = some u) (htrr : rref p 6 (t ++ rr) = some u)
    (hst_r : rref p 6 (s ++ t) = some t) (hsv_r : rref p 6 (s ++ vv) = some vv)
    (hsr_r : rref p 6 (s ++ rr) = some rr) :
    let sp : ℝ := if flag then b / (b + 1) else 0
    0 ≤ (2 + 2 * sp) * (pairSemE p ctx vv + pairSemE p ctx rr) -
        (3 + 4 * sp) * (pairSemE p ctx s + pairSemE p ctx u) +
        (2 + 4 * sp) * pairSemE p ctx t - (1 + sp) * ctx.D +
        (pairSemQ p ctx vv u + pairSemQ p ctx rr u) / (2 * b) +
        sp * (pairSemQ p ctx s vv + pairSemQ p ctx s rr) / (2 * b) := by
  intro sp
  let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  obtain ⟨hsp_u_vr, hrank_u, _⟩ := rref_spec p hp (vv ++ rr) u hu_r
  have hsp_u_tv := (rref_spec p hp (t ++ vv) u htv).1
  have hsp_u_tr := (rref_spec p hp (t ++ rr) u htrr).1
  have hst : rowSpace p s ≤ rowSpace p t := by
    rw [(rref_spec p hp (s ++ t) t hst_r).1, rowSpace_append]; exact le_sup_left
  have hsv : rowSpace p s ≤ rowSpace p vv := by
    rw [(rref_spec p hp (s ++ vv) vv hsv_r).1, rowSpace_append]; exact le_sup_left
  have hsr : rowSpace p s ≤ rowSpace p rr := by
    rw [(rref_spec p hp (s ++ rr) rr hsr_r).1, rowSpace_append]; exact le_sup_left
  have hvu : rowSpace p vv ≤ rowSpace p u := by rw [hsp_u_vr, rowSpace_append]; exact le_sup_left
  have hru : rowSpace p rr ≤ rowSpace p u := by rw [hsp_u_vr, rowSpace_append]; exact le_sup_right
  have htu : rowSpace p t ≤ rowSpace p u := by rw [hsp_u_tv, rowSpace_append]; exact le_sup_left
  -- Extract v₁ ∈ vv \ s, r₁ ∈ rr \ s such that r₁ - v₁ ∈ t \ s!
  have pick_gen : ∀ w : List ℕ, rowSpace p s ≤ rowSpace p w →
      Module.finrank (ZMod p) (rowSpace p w) = Module.finrank (ZMod p) (rowSpace p s) + 1 →
      ∃ g : Fin 6 → ZMod p, g ∈ rowSpace p w ∧ g ∉ rowSpace p s ∧
        rowSpace p s ⊔ Submodule.span (ZMod p) {g} = rowSpace p w := by
    intro w hsw hdimw
    have hex : ∃ x ∈ w, vecF p x ∉ rowSpace p s := by
      by_contra hall; push Not at hall
      have heq := le_antisymm hsw (rowSpace_mono hall)
      rw [heq] at hdimw; omega
    obtain ⟨x, hx_mem, hx_not⟩ := hex
    refine ⟨vecF p x, rowSpace_subset_of_mem hx_mem, hx_not, ?_⟩
    have hle : rowSpace p s ⊔ Submodule.span (ZMod p) {vecF p x} ≤ rowSpace p w :=
      sup_le hsw (Submodule.span_singleton_le_iff_mem _ _ |>.mpr (rowSpace_subset_of_mem hx_mem))
    have hlt : rowSpace p s < rowSpace p s ⊔ Submodule.span (ZMod p) {vecF p x} :=
      lt_of_le_of_ne le_sup_left (fun heq => hx_not (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    have hr1 := Submodule.finrank_lt_finrank_of_lt hlt
    have hr2 := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  obtain ⟨v₀, hv₀_in, hv₀_not, hv₀_sp⟩ := pick_gen vv hsv (by rw [hrank_v, hrank_s, hdv])
  obtain ⟨r₀, hr₀_in, hr₀_not, hr₀_sp⟩ := pick_gen rr hsr (by rw [hrank_r, hrank_s, hdr])
  obtain ⟨t₀, ht₀_in, ht₀_not, ht₀_sp⟩ := pick_gen t hst (by rw [hrank_t, hrank_s, hdt])
  have ht₀_u : t₀ ∈ rowSpace p s ⊔ Submodule.span (ZMod p) {v₀} ⊔ Submodule.span (ZMod p) {r₀} := by
    have hu_eq : rowSpace p u = rowSpace p s ⊔ Submodule.span (ZMod p) {v₀} ⊔ Submodule.span (ZMod p) {r₀} := by
      rw [hsp_u_vr, rowSpace_append, ← hv₀_sp, ← hr₀_sp]
      calc rowSpace p s ⊔ Submodule.span (ZMod p) {v₀} ⊔ (rowSpace p s ⊔ Submodule.span (ZMod p) {r₀})
          = rowSpace p s ⊔ (rowSpace p s ⊔ Submodule.span (ZMod p) {v₀}) ⊔ Submodule.span (ZMod p) {r₀} := by
            ac_rfl
        _ = rowSpace p s ⊔ Submodule.span (ZMod p) {v₀} ⊔ Submodule.span (ZMod p) {r₀} := by
            rw [← sup_assoc, sup_idem]
    rw [← hu_eq]; exact htu ht₀_in
  rw [Submodule.mem_sup] at ht₀_u
  obtain ⟨sv, hsv_mem, sr, hsr_mem, hsum_t₀⟩ := ht₀_u
  rw [Submodule.mem_sup] at hsv_mem
  obtain ⟨w_s, hw_s, sv', hsv'_mem, rfl⟩ := hsv_mem
  rw [Submodule.mem_span_singleton] at hsv'_mem hsr_mem
  obtain ⟨c₁, rfl⟩ := hsv'_mem
  obtain ⟨c₂, rfl⟩ := hsr_mem
  have hc₁ : c₁ ≠ 0 := by
    intro h0; subst h0
    simp only [zero_smul, add_zero] at hsum_t₀
    have ht_le_r : rowSpace p t ≤ rowSpace p rr := by
      rw [← ht₀_sp, ← hr₀_sp]
      refine sup_le le_sup_left (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      rw [← hsum_t₀]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hw_s) (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self r₀)))
    have hu_eq_r : rowSpace p u = rowSpace p rr := by
      rw [hsp_u_tr, rowSpace_append]; exact sup_eq_right.mpr ht_le_r
    have hr := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) hu_eq_r
    rw [hrank_u, hrank_r] at hr; omega
  have hc₂ : c₂ ≠ 0 := by
    intro h0; subst h0
    simp only [zero_smul, add_zero] at hsum_t₀
    have ht_le_v : rowSpace p t ≤ rowSpace p vv := by
      rw [← ht₀_sp, ← hv₀_sp]
      refine sup_le le_sup_left (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      rw [← hsum_t₀]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hw_s) (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀)))
    have hu_eq_v : rowSpace p u = rowSpace p vv := by
      rw [hsp_u_tv, rowSpace_append]; exact sup_eq_right.mpr ht_le_v
    have hr := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) hu_eq_v
    rw [hrank_u, hrank_v] at hr; omega
  set v₁ : Fin 6 → ZMod p := (-c₁) • v₀
  set r₁ : Fin 6 → ZMod p := c₂ • r₀
  have hv₁_in : v₁ ∈ rowSpace p vv := Submodule.smul_mem _ _ hv₀_in
  have hv₁_not : v₁ ∉ rowSpace p s := fun hm =>
    hv₀_not (by have := Submodule.smul_mem _ (-c₁)⁻¹ hm; rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc₁), one_smul] at this)
  have hr₁_in : r₁ ∈ rowSpace p rr := Submodule.smul_mem _ _ hr₀_in
  have hr₁_not : r₁ ∉ rowSpace p s := fun hm =>
    hr₀_not (by have := Submodule.smul_mem _ c₂⁻¹ hm; rwa [smul_smul, inv_mul_cancel₀ hc₂, one_smul] at this)
  have hrv_eq : r₁ - v₁ = t₀ - w_s := by
    dsimp only [v₁, r₁]; rw [← hsum_t₀, neg_smul]; abel
  have hrv_in_t : r₁ - v₁ ∈ rowSpace p t := by rw [hrv_eq]; exact Submodule.sub_mem _ ht₀_in (hst hw_s)
  have hrv_not_s : r₁ - v₁ ∉ rowSpace p s := by
    rw [hrv_eq]; intro hm; exact ht₀_not (by simpa using Submodule.add_mem _ hm hw_s)
  have hrv_not_v : r₁ - v₁ ∉ rowSpace p vv := by
    intro hm
    have hr₁_in_v : r₁ ∈ rowSpace p vv := by simpa using Submodule.add_mem _ hm hv₁_in
    have hr_le_v : rowSpace p rr ≤ rowSpace p vv := by
      rw [← hr₀_sp]
      refine sup_le hsv (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      have := Submodule.smul_mem _ c₂⁻¹ hr₁_in_v
      rwa [smul_smul, inv_mul_cancel₀ hc₂, one_smul] at this
    have hu_eq_v : rowSpace p u = rowSpace p vv := by
      rw [hsp_u_vr, rowSpace_append]; exact sup_eq_left.mpr hr_le_v
    have hr := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) hu_eq_v
    rw [hrank_u, hrank_v] at hr; omega
  have hrv_not_r : r₁ - v₁ ∉ rowSpace p rr := by
    intro hm
    have hv₁_in_r : v₁ ∈ rowSpace p rr := by simpa using Submodule.sub_mem _ hr₁_in hm
    have hv_le_r : rowSpace p vv ≤ rowSpace p rr := by
      rw [← hv₀_sp]
      refine sup_le hsr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      have := Submodule.smul_mem _ (-c₁)⁻¹ hv₁_in_r
      rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc₁), one_smul] at this
    have hu_eq_r : rowSpace p u = rowSpace p rr := by
      rw [hsp_u_vr, rowSpace_append]; exact sup_eq_right.mpr hv_le_r
    have hr := congrArg (fun M : Submodule (ZMod p) (Fin 6 → ZMod p) => Module.finrank (ZMod p) M) hu_eq_r
    rw [hrank_u, hrank_r] at hr; omega
  -- Construct the symmetrized joint law J : FinLaw ((G × G) × (Bool × Bool × (Fin s.length → G)))
  -- Sampling (a, sw) uniformly on Bool × Bool, then z ~ pairZLaw ctx a,
  -- outputting ((if sw then r₁·z else v₁·z, if sw then v₁·z else r₁·z), (a, sw, evalSpace p s z))!
  -- Build the fibered joint law over (a, sw) ∈ Bool × Bool
  let fiberLaw (asw : Bool × Bool) : FinLaw ((G × G) × (Fin s.length → G)) :=
    (pairZLaw ctx asw.1).map (fun z =>
      ((if asw.2 then evalZVec r₁ z else evalZVec v₁ z,
        if asw.2 then evalZVec v₁ z else evalZVec r₁ z),
       evalSpace p s z))
  let J : FinLaw ((G × G) × (Bool × Bool × (Fin s.length → G))) :=
    { p := fun t0 => (1 / 4) * (fiberLaw (t0.2.1, t0.2.2.1)).p (t0.1, t0.2.2.2)
      nonneg := fun t0 => mul_nonneg (by norm_num) ((fiberLaw _).nonneg _)
      sum_eq_one := by
        have heq : (∑ t0 : (G × G) × (Bool × Bool × (Fin s.length → G)),
            (1 / 4 : ℝ) * (fiberLaw (t0.2.1, t0.2.2.1)).p (t0.1, t0.2.2.2)) =
            ∑ a : Bool, ∑ sw : Bool, (1 / 4 : ℝ) *
              ∑ q : (G × G) × (Fin s.length → G), (fiberLaw (a, sw)).p q := by
          calc ∑ t0 : (G × G) × (Bool × Bool × (Fin s.length → G)),
                (1 / 4 : ℝ) * (fiberLaw (t0.2.1, t0.2.2.1)).p (t0.1, t0.2.2.2)
              = ∑ xy : G × G, ∑ b : Bool × Bool × (Fin s.length → G),
                  (1 / 4 : ℝ) * (fiberLaw (b.1, b.2.1)).p (xy, b.2.2) := Fintype.sum_prod_type _
            _ = ∑ b : Bool × Bool × (Fin s.length → G), ∑ xy : G × G,
                  (1 / 4 : ℝ) * (fiberLaw (b.1, b.2.1)).p (xy, b.2.2) := Finset.sum_comm
            _ = ∑ a : Bool, ∑ sw : Bool, ∑ u : Fin s.length → G, ∑ xy : G × G,
                  (1 / 4 : ℝ) * (fiberLaw (a, sw)).p (xy, u) := by
                rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            _ = ∑ a : Bool, ∑ sw : Bool, (1 / 4 : ℝ) *
                  ∑ q : (G × G) × (Fin s.length → G), (fiberLaw (a, sw)).p q := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun sw _ => ?_
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
        rw [heq]
        simp_rw [(fiberLaw _).sum_eq_one]
        norm_num }
  -- Helper: conditioning on (a, sw, u) averages fiberLaw (a, sw) with weight 1/4!
  have hcondH_J : ∀ (proj : (G × G) × (Fin s.length → G) → G × (Fin s.length → G)),
      condH (J.map (fun t0 => ((proj (t0.1, t0.2.2.2)).1, (t0.2.1, t0.2.2.1, (proj (t0.1, t0.2.2.2)).2)))) =
        (∑ a : Bool, ∑ sw : Bool, condH ((fiberLaw (a, sw)).map proj)) / 4 := by
    intro proj
    let K := J.map (fun t0 => ((proj (t0.1, t0.2.2.2)).1, (t0.2.1, t0.2.2.1, (proj (t0.1, t0.2.2.2)).2)))
    have hKp : ∀ g a sw c, K.p (g, (a, sw, c)) = (1 / 4) * ((fiberLaw (a, sw)).map proj).p (g, c) := by
      intro g a sw c
      classical
      unfold K; rw [FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
      have hf : Finset.univ.filter (fun t0 : (G × G) × (Bool × Bool × (Fin s.length → G)) =>
          ((proj (t0.1, t0.2.2.2)).1, (t0.2.1, t0.2.2.1, (proj (t0.1, t0.2.2.2)).2)) = (g, (a, sw, c))) =
          (Finset.univ.filter (fun q : (G × G) × (Fin s.length → G) => proj q = (g, c))).image
            (fun q => (q.1, (a, sw, q.2))) := by
        ext ⟨xy, ⟨a', sw', u⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
        constructor
        · rintro ⟨hg, rfl, rfl, hc⟩
          exact ⟨(xy, u), Prod.ext hg hc, rfl, rfl, rfl, rfl⟩
        · rintro ⟨⟨xy', u'⟩, hp0, heq⟩
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨congrArg Prod.fst hp0, rfl, rfl, congrArg Prod.snd hp0⟩
      rw [hf, Finset.sum_image]
      · intro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2.2.2
    have hKsnd : ∀ a sw c, K.snd.p (a, sw, c) = (1 / 4) * ((fiberLaw (a, sw)).map proj).snd.p c := by
      intro a sw c
      rw [FinLaw.snd_p, FinLaw.snd_p, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => hKp g a sw c)
    have hKcond : ∀ a sw c, 0 < ((fiberLaw (a, sw)).map proj).snd.p c →
        K.condSnd (a, sw, c) = ((fiberLaw (a, sw)).map proj).condSnd c := by
      intro a sw c hpos
      have hpos' : 0 < K.snd.p (a, sw, c) := by rw [hKsnd]; linarith
      ext g
      rw [K.condSnd_p_of_pos hpos', ((fiberLaw (a, sw)).map proj).condSnd_p_of_pos hpos, hKp, hKsnd]
      exact mul_div_mul_left _ _ (by norm_num)
    unfold condH
    change ∑ x : Bool × Bool × (Fin s.length → G), K.snd.p x * shannonH (K.condSnd x) = _
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hKsnd, mul_assoc, ← Finset.mul_sum]
    have heq : ∀ a sw : Bool,
        ∑ c : Fin s.length → G,
          ((fiberLaw (a, sw)).map proj).snd.p c * shannonH (K.condSnd (a, sw, c)) =
        ∑ c : Fin s.length → G,
          ((fiberLaw (a, sw)).map proj).snd.p c * shannonH (((fiberLaw (a, sw)).map proj).condSnd c) := by
      intro a sw
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rcases eq_or_lt_of_le (((fiberLaw (a, sw)).map proj).snd.nonneg c) with h0 | hpos
      · simp [← h0]
      · rw [hKcond a sw c hpos]
    simp_rw [heq]; ring
  -- Entropy of (w · z, evalSpace p s z) equals H(W) when rowSpace(s) ⊔ ⟨w⟩ = rowSpace(W)!
  have hpair_H : ∀ (a : Bool) (w : Fin 6 → ZMod p) (W : List ℕ),
      rowSpace p s ⊔ Submodule.span (ZMod p) {w} = rowSpace p W →
      shannonH ((pairZLaw ctx a).map (fun z => (evalZVec w z, evalSpace p s z))) =
        shannonH ((pairZLaw ctx a).map (evalSpace p W)) := by
    intro a w W hspW
    have hfw : ∀ k : Fin W.length, ∃ f : G × (Fin s.length → G) → G,
        ∀ z, evalZVec (vecF p (W.get k)) z = f (evalZVec w z, evalSpace p s z) := by
      intro k
      have hmem : vecF p (W.get k) ∈ rowSpace p s ⊔ Submodule.span (ZMod p) {w} := by
        rw [hspW]; exact rowSpace_subset_of_mem (List.get_mem W k)
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u_s, hu_s, v_w, hv_w, hsum_k⟩ := hmem
      rw [Submodule.mem_span_singleton] at hv_w
      obtain ⟨c, rfl⟩ := hv_w
      obtain ⟨f_s, hf_s⟩ := exists_fn_of_mem_rowSpace hp ht s u_s hu_s
      refine ⟨fun p0 => f_s p0.2 + c.val • p0.1, fun z => ?_⟩
      rw [← hsum_k, evalZVec_add hp ht, evalZVec_smul hp ht, hf_s z]
    choose fw hfw using hfw
    obtain ⟨gw, hgw⟩ := exists_fn_of_mem_rowSpace hp ht W w
      (by rw [← hspW]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
    have hgs : ∀ k : Fin s.length, ∃ f : (Fin W.length → G) → G,
        ∀ z, evalZVec (vecF p (s.get k)) z = f (evalSpace p W z) :=
      fun k => exists_fn_of_mem_rowSpace hp ht W _
        (by rw [← hspW]; exact Submodule.mem_sup_left (rowSpace_subset_of_mem (List.get_mem s k)))
    choose gs hgs using hgs
    exact shannonH_map_eq_of_bij (pairZLaw ctx a) _ _
      (fun p0 k => fw k p0) (fun u => (gw u, fun k => gs k u))
      (fun z => funext fun k => (hfw k z).symm)
      (fun z => Prod.ext (hgw z).symm (funext fun k => (hgs k z).symm))
  have hsp_sv₁ : rowSpace p s ⊔ Submodule.span (ZMod p) {v₁} = rowSpace p vv := by
    rw [← hv₀_sp]; congr 1
    apply le_antisymm
    · exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · refine Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_
      have hv0eq : v₀ = (-c₁)⁻¹ • v₁ := by dsimp only [v₁]; rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc₁), one_smul]
      rw [hv0eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hsp_sr₁ : rowSpace p s ⊔ Submodule.span (ZMod p) {r₁} = rowSpace p rr := by
    rw [← hr₀_sp]; congr 1
    apply le_antisymm
    · exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · refine Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_
      have hr0eq : r₀ = c₂⁻¹ • r₁ := by dsimp only [r₁]; rw [smul_smul, inv_mul_cancel₀ hc₂, one_smul]
      rw [hr0eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hsp_st₁ : rowSpace p s ⊔ Submodule.span (ZMod p) {r₁ - v₁} = rowSpace p t := by
    have hle : rowSpace p s ⊔ Submodule.span (ZMod p) {r₁ - v₁} ≤ rowSpace p t :=
      sup_le hst (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hrv_in_t)
    have hlt : rowSpace p s < rowSpace p s ⊔ Submodule.span (ZMod p) {r₁ - v₁} :=
      lt_of_le_of_ne le_sup_left (fun heq => hrv_not_s (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    have hr1 := Submodule.finrank_lt_finrank_of_lt hlt
    have hr2 := Submodule.finrank_mono hle
    rw [hrank_s] at hr1
    rw [hrank_t] at hr2
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_t]; omega)
  have hsp_st_neg : rowSpace p s ⊔ Submodule.span (ZMod p) {v₁ - r₁} = rowSpace p t := by
    rw [← hsp_st₁]; congr 1
    apply le_antisymm
    · refine Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_
      have hneg : v₁ - r₁ = -(r₁ - v₁) := by abel
      rw [hneg]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    · refine Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_
      have hneg : r₁ - v₁ = -(v₁ - r₁) := by abel
      rw [hneg]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  have htriple_H : ∀ a : Bool,
      shannonH ((pairZLaw ctx a).map (fun z => ((evalZVec v₁ z, evalZVec r₁ z), evalSpace p s z))) =
        shannonH ((pairZLaw ctx a).map (evalSpace p u)) := by
    intro a
    have hspU : rowSpace p s ⊔ Submodule.span (ZMod p) {v₁} ⊔ Submodule.span (ZMod p) {r₁} = rowSpace p u := by
      rw [hsp_sv₁, hsp_u_vr, rowSpace_append, ← hsp_sr₁]
      calc rowSpace p vv ⊔ Submodule.span (ZMod p) {r₁}
          = (rowSpace p vv ⊔ rowSpace p s) ⊔ Submodule.span (ZMod p) {r₁} := by rw [sup_eq_left.mpr hsv]
        _ = rowSpace p vv ⊔ (rowSpace p s ⊔ Submodule.span (ZMod p) {r₁}) := sup_assoc _ _ _
    have hfu : ∀ k : Fin u.length, ∃ f : (G × G) × (Fin s.length → G) → G,
        ∀ z, evalZVec (vecF p (u.get k)) z = f ((evalZVec v₁ z, evalZVec r₁ z), evalSpace p s z) := by
      intro k
      have hm : vecF p (u.get k) ∈ rowSpace p s ⊔ Submodule.span (ZMod p) {v₁} ⊔ Submodule.span (ZMod p) {r₁} := by
        rw [hspU]; exact rowSpace_subset_of_mem (List.get_mem u k)
      rw [Submodule.mem_sup] at hm
      obtain ⟨sv, hsv_m, sr, hsr_m, hsum_k⟩ := hm
      rw [Submodule.mem_sup] at hsv_m
      obtain ⟨us, hus, sv', hsv'_m, rfl⟩ := hsv_m
      rw [Submodule.mem_span_singleton] at hsv'_m hsr_m
      obtain ⟨a₁, rfl⟩ := hsv'_m
      obtain ⟨a₂, rfl⟩ := hsr_m
      obtain ⟨fs, hfs⟩ := exists_fn_of_mem_rowSpace hp ht s us hus
      refine ⟨fun p0 => fs p0.2 + a₁.val • p0.1.1 + a₂.val • p0.1.2, fun z => ?_⟩
      rw [← hsum_k, evalZVec_add hp ht, evalZVec_add hp ht, evalZVec_smul hp ht a₁, evalZVec_smul hp ht a₂, hfs z]
    choose fu hfu using hfu
    obtain ⟨gv, hgv⟩ := exists_fn_of_mem_rowSpace hp ht u v₁ (hvu hv₁_in)
    obtain ⟨gr, hgr⟩ := exists_fn_of_mem_rowSpace hp ht u r₁ (hru hr₁_in)
    have hgs : ∀ k : Fin s.length, ∃ f : (Fin u.length → G) → G,
        ∀ z, evalZVec (vecF p (s.get k)) z = f (evalSpace p u z) :=
      fun k => exists_fn_of_mem_rowSpace hp ht u _ (hvu (hsv (rowSpace_subset_of_mem (List.get_mem s k))))
    choose gs hgs using hgs
    exact shannonH_map_eq_of_bij (pairZLaw ctx a) _ _
      (fun p0 k => fu k p0) (fun w => ((gv w, gr w), fun k => gs k w))
      (fun z => funext fun k => (hfu k z).symm)
      (fun z => Prod.ext (Prod.ext (hgv z).symm (hgr z).symm) (funext fun k => (hgs k z).symm))
  have htriple_H_sw : ∀ a : Bool,
      shannonH ((pairZLaw ctx a).map (fun z => ((evalZVec r₁ z, evalZVec v₁ z), evalSpace p s z))) =
        shannonH ((pairZLaw ctx a).map (evalSpace p u)) := fun a => by
    rw [← htriple_H a]
    exact shannonH_map_eq_of_bij (pairZLaw ctx a) _ _
      (fun p0 => ((p0.1.2, p0.1.1), p0.2)) (fun p0 => ((p0.1.2, p0.1.1), p0.2))
      (fun _ => rfl) (fun _ => rfl)
  -- Compute H1, H2 (both equal Hstar!)
  have hH1 : condH (J.map (fun t0 => (t0.1.1, t0.2))) =
      ((pairSemE p ctx vv + pairSemE p ctx rr) / 2 - pairSemE p ctx s + ctx.h) := by
    have h := hcondH_J (fun q => (q.1.1, q.2))
    change condH (J.map (fun t0 => (t0.1.1, t0.2))) = _ at h
    rw [h]
    have hf : ∀ a : Bool,
        condH ((fiberLaw (a, false)).map (fun q => (q.1.1, q.2))) =
          shannonH ((pairZLaw ctx a).map (evalSpace p vv)) - shannonH ((pairZLaw ctx a).map (evalSpace p s)) := by
      intro a
      rw [condH_eq_sub]
      have hm : (fiberLaw (a, false)).map (fun q => (q.1.1, q.2)) =
          (pairZLaw ctx a).map (fun z => (evalZVec v₁ z, evalSpace p s z)) := by
        unfold fiberLaw; rw [FinLaw.map_comp]; rfl
      have hsnd : ((fiberLaw (a, false)).map (fun q => (q.1.1, q.2))).snd = (pairZLaw ctx a).map (evalSpace p s) := by
        rw [hm]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd, hm, hpair_H a v₁ vv hsp_sv₁]
    have ht_sw : ∀ a : Bool,
        condH ((fiberLaw (a, true)).map (fun q => (q.1.1, q.2))) =
          shannonH ((pairZLaw ctx a).map (evalSpace p rr)) - shannonH ((pairZLaw ctx a).map (evalSpace p s)) := by
      intro a
      rw [condH_eq_sub]
      have hm : (fiberLaw (a, true)).map (fun q => (q.1.1, q.2)) =
          (pairZLaw ctx a).map (fun z => (evalZVec r₁ z, evalSpace p s z)) := by
        unfold fiberLaw; rw [FinLaw.map_comp]; rfl
      have hsnd : ((fiberLaw (a, true)).map (fun q => (q.1.1, q.2))).snd = (pairZLaw ctx a).map (evalSpace p s) := by
        rw [hm]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd, hm, hpair_H a r₁ rr hsp_sr₁]
    simp only [Fintype.sum_bool, hf, ht_sw]
    unfold pairSemE
    have hdvR : (vv.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hdv
    have hdrR : (rr.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hdr
    rw [hdvR, hdrR]; ring
  have hH2 : condH (J.map (fun t0 => (t0.1.2, t0.2))) =
      ((pairSemE p ctx vv + pairSemE p ctx rr) / 2 - pairSemE p ctx s + ctx.h) := by
    have h := hcondH_J (fun q => (q.1.2, q.2))
    change condH (J.map (fun t0 => (t0.1.2, t0.2))) = _ at h
    rw [h]
    have hf : ∀ a : Bool,
        condH ((fiberLaw (a, false)).map (fun q => (q.1.2, q.2))) =
          shannonH ((pairZLaw ctx a).map (evalSpace p rr)) - shannonH ((pairZLaw ctx a).map (evalSpace p s)) := by
      intro a
      rw [condH_eq_sub]
      have hm : (fiberLaw (a, false)).map (fun q => (q.1.2, q.2)) =
          (pairZLaw ctx a).map (fun z => (evalZVec r₁ z, evalSpace p s z)) := by
        unfold fiberLaw; rw [FinLaw.map_comp]; rfl
      have hsnd : ((fiberLaw (a, false)).map (fun q => (q.1.2, q.2))).snd = (pairZLaw ctx a).map (evalSpace p s) := by
        rw [hm]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd, hm, hpair_H a r₁ rr hsp_sr₁]
    have ht_sw : ∀ a : Bool,
        condH ((fiberLaw (a, true)).map (fun q => (q.1.2, q.2))) =
          shannonH ((pairZLaw ctx a).map (evalSpace p vv)) - shannonH ((pairZLaw ctx a).map (evalSpace p s)) := by
      intro a
      rw [condH_eq_sub]
      have hm : (fiberLaw (a, true)).map (fun q => (q.1.2, q.2)) =
          (pairZLaw ctx a).map (fun z => (evalZVec v₁ z, evalSpace p s z)) := by
        unfold fiberLaw; rw [FinLaw.map_comp]; rfl
      have hsnd : ((fiberLaw (a, true)).map (fun q => (q.1.2, q.2))).snd = (pairZLaw ctx a).map (evalSpace p s) := by
        rw [hm]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd, hm, hpair_H a v₁ vv hsp_sv₁]
    simp only [Fintype.sum_bool, hf, ht_sw]
    unfold pairSemE
    have hdvR : (vv.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hdv
    have hdrR : (rr.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hdr
    rw [hdvR, hdrR]; ring
  -- Compute h₀ = condH (J.map (fun t0 => (t0.1.2, (t0.1.1, t0.2))))
  have hh₀ : condH (J.map (fun t0 => (t0.1.2, (t0.1.1, t0.2)))) =
      pairSemE p ctx u - (pairSemE p ctx vv + pairSemE p ctx rr) / 2 + ctx.h := by
    rw [condH_eq_sub]
    have hsnd : (J.map (fun t0 => (t0.1.2, (t0.1.1, t0.2)))).snd = J.map (fun t0 => (t0.1.1, t0.2)) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have htop : shannonH (J.map (fun t0 => (t0.1.2, (t0.1.1, t0.2)))) = shannonH J :=
      shannonH_map_eq_self_of_bij J _ (fun p0 => ((p0.2.1, p0.1), p0.2.2)) (fun _ => rfl)
    rw [hsnd, htop]
    -- Use chain rule on J w.r.t. (a, sw, evalSpace s) vs direct sum
    have hJ_H : shannonH J = 2 + (∑ a : Bool, ∑ sw : Bool, shannonH (fiberLaw (a, sw))) / 4 := by
      -- Conditioning J on (a, sw) ∈ Bool × Bool
      let M : FinLaw (((G × G) × (Fin s.length → G)) × (Bool × Bool)) :=
        J.map (fun t0 => ((t0.1, t0.2.2.2), (t0.2.1, t0.2.2.1)))
      have hMbij : shannonH J = shannonH M :=
        (shannonH_map_eq_self_of_bij J _ (fun p0 => (p0.1.1, (p0.2.1, p0.2.2, p0.1.2))) (fun _ => rfl)).symm
      have hMp : ∀ q asw, M.p (q, asw) = (1 / 4) * (fiberLaw asw).p q := by
        intro q asw
        exact FinLaw.map_p_of_equiv J
          { toFun := fun t0 => ((t0.1, t0.2.2.2), (t0.2.1, t0.2.2.1))
            invFun := fun p0 => (p0.1.1, (p0.2.1, p0.2.2, p0.1.2))
            left_inv := fun _ => rfl, right_inv := fun _ => rfl } (q, asw)
      have hMsnd : ∀ asw, M.snd.p asw = 1 / 4 := by
        intro asw; rw [FinLaw.snd_p]; simp_rw [hMp, ← Finset.mul_sum, (fiberLaw asw).sum_eq_one, mul_one]
      have hMcond : ∀ asw, M.condSnd asw = fiberLaw asw := by
        intro asw
        have hpos : 0 < M.snd.p asw := by rw [hMsnd]; norm_num
        ext q; rw [M.condSnd_p_of_pos hpos, hMp, hMsnd, mul_div_cancel_left₀ _ (by norm_num)]
      have hH_Msnd : shannonH M.snd = 2 := by
        unfold shannonH
        simp_rw [hMsnd, eta]
        have hlog : Real.logb 2 (1 / 4 : ℝ) = -2 := by
          rw [logb_two_div (by norm_num) (by norm_num), logb_two_one,
            show (4 : ℝ) = 2 ^ 2 by norm_num, logb_two_pow, logb_two_two]
          norm_num
        rw [hlog]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
      rw [hMbij, chain_rule M, hH_Msnd]
      unfold condH
      simp_rw [hMsnd, hMcond, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]; ring
    have hH1_full : shannonH (J.map (fun t0 => (t0.1.1, t0.2))) =
        2 + (∑ a : Bool, ∑ sw : Bool, shannonH ((fiberLaw (a, sw)).map (fun q => (q.1.1, q.2)))) / 4 := by
      let J1 := J.map (fun t0 => (t0.1.1, t0.2))
      let M1 : FinLaw ((G × (Fin s.length → G)) × (Bool × Bool)) :=
        J1.map (fun p0 => ((p0.1, p0.2.2.2), (p0.2.1, p0.2.2.1)))
      have hM1bij : shannonH J1 = shannonH M1 :=
        (shannonH_map_eq_self_of_bij J1 _ (fun p0 => (p0.1.1, (p0.2.1, p0.2.2, p0.1.2))) (fun _ => rfl)).symm
      have hM1p : ∀ gc asw, M1.p (gc, asw) = (1 / 4) * ((fiberLaw asw).map (fun q => (q.1.1, q.2))).p gc := by
        intro ⟨g, c⟩ ⟨a, sw⟩
        classical
        have hM1rew : M1 = J.map (fun t0 => ((t0.1.1, t0.2.2.2), (t0.2.1, t0.2.2.1))) := by
          unfold M1 J1; rw [FinLaw.map_comp]; rfl
        rw [hM1rew, FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
        have hf : Finset.univ.filter (fun t0 : (G × G) × (Bool × Bool × (Fin s.length → G)) =>
            ((t0.1.1, t0.2.2.2), (t0.2.1, t0.2.2.1)) = ((g, c), (a, sw))) =
            (Finset.univ.filter (fun q : (G × G) × (Fin s.length → G) => (q.1.1, q.2) = (g, c))).image
              (fun q => (q.1, (a, sw, q.2))) := by
          ext ⟨xy, ⟨a', sw', u⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
          constructor
          · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨(xy, u), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
          · rintro ⟨⟨xy', u'⟩, ⟨hg, hu⟩, heq⟩
            rcases heq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨⟨hg, hu⟩, rfl, rfl⟩
        rw [hf, Finset.sum_image]
        · intro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2.2.2
      have hM1snd : ∀ asw, M1.snd.p asw = 1 / 4 := fun asw => by
        rw [FinLaw.snd_p]; simp_rw [hM1p, ← Finset.mul_sum, ((fiberLaw asw).map _).sum_eq_one, mul_one]
      have hM1cond : ∀ asw, M1.condSnd asw = (fiberLaw asw).map (fun q => (q.1.1, q.2)) := fun asw => by
        have hpos : 0 < M1.snd.p asw := by rw [hM1snd]; norm_num
        ext gc; rw [M1.condSnd_p_of_pos hpos, hM1p, hM1snd, mul_div_cancel_left₀ _ (by norm_num)]
      have hH_M1snd : shannonH M1.snd = 2 := by
        unfold shannonH; simp_rw [hM1snd, eta]
        have hlog : Real.logb 2 (1 / 4 : ℝ) = -2 := by
          rw [logb_two_div (by norm_num) (by norm_num), logb_two_one,
            show (4 : ℝ) = 2 ^ 2 by norm_num, logb_two_pow, logb_two_two]
          norm_num
        rw [hlog]; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
      rw [hM1bij, chain_rule M1, hH_M1snd]
      unfold condH
      simp_rw [hM1snd, hM1cond, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]; ring
    rw [hJ_H, hH1_full]
    have hfib_H : ∀ a : Bool,
        shannonH (fiberLaw (a, false)) = shannonH ((pairZLaw ctx a).map (evalSpace p u)) ∧
        shannonH (fiberLaw (a, true)) = shannonH ((pairZLaw ctx a).map (evalSpace p u)) := fun a =>
      ⟨htriple_H a, htriple_H_sw a⟩
    have hfib1_H : ∀ a : Bool,
        shannonH ((fiberLaw (a, false)).map (fun q => (q.1.1, q.2))) =
          shannonH ((pairZLaw ctx a).map (evalSpace p vv)) ∧
        shannonH ((fiberLaw (a, true)).map (fun q => (q.1.1, q.2))) =
          shannonH ((pairZLaw ctx a).map (evalSpace p rr)) := fun a => by
      constructor
      · have hm : (fiberLaw (a, false)).map (fun q => (q.1.1, q.2)) =
            (pairZLaw ctx a).map (fun z => (evalZVec v₁ z, evalSpace p s z)) := by
          unfold fiberLaw; rw [FinLaw.map_comp]; rfl
        rw [hm, hpair_H a v₁ vv hsp_sv₁]
      · have hm : (fiberLaw (a, true)).map (fun q => (q.1.1, q.2)) =
            (pairZLaw ctx a).map (fun z => (evalZVec r₁ z, evalSpace p s z)) := by
          unfold fiberLaw; rw [FinLaw.map_comp]; rfl
        rw [hm, hpair_H a r₁ rr hsp_sr₁]
    simp only [Fintype.sum_bool, (hfib_H false).1, (hfib_H false).2, (hfib_H true).1, (hfib_H true).2,
      (hfib1_H false).1, (hfib1_H false).2, (hfib1_H true).1, (hfib1_H true).2]
    unfold pairSemE
    have hduR : (u.length : ℝ) = (s.length : ℝ) + 2 := by exact_mod_cast hdu
    have hdvR : (vv.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hdv
    have hdrR : (rr.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hdr
    rw [hduR, hdvR, hdrR]; ring
  -- Compute e = condMutInfo (J.map (fun t0 => ((t0.1.2 - t0.1.1, t0.1.1), t0.2)))
  have he_eq : condMutInfo (J.map (fun t0 => ((t0.1.2 - t0.1.1, t0.1.1), t0.2))) =
      pairSemE p ctx t + (pairSemE p ctx vv + pairSemE p ctx rr) / 2 - pairSemE p ctx s - pairSemE p ctx u := by
    have hI_split : condMutInfo (J.map (fun t0 => ((t0.1.2 - t0.1.1, t0.1.1), t0.2))) =
        condH (J.map (fun t0 => (t0.1.2 - t0.1.1, t0.2))) -
        condH (J.map (fun t0 => (t0.1.2, (t0.1.1, t0.2)))) := by
      unfold condMutInfo
      have hA : (J.map (fun t0 => ((t0.1.2 - t0.1.1, t0.1.1), t0.2))).map (fun p0 => (p0.1.1, p0.2)) =
          J.map (fun t0 => (t0.1.2 - t0.1.1, t0.2)) := by rw [FinLaw.map_comp]; rfl
      have hB : (J.map (fun t0 => ((t0.1.2 - t0.1.1, t0.1.1), t0.2))).map (fun p0 => (p0.1.2, p0.2)) =
          J.map (fun t0 => (t0.1.1, t0.2)) := by rw [FinLaw.map_comp]; rfl
      have hC : (J.map (fun t0 => ((t0.1.2 - t0.1.1, t0.1.1), t0.2))).map Prod.snd =
          (J.map (fun t0 => (t0.1.2 - t0.1.1, t0.2))).snd := by
        unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have hD : shannonH (J.map (fun t0 => ((t0.1.2 - t0.1.1, t0.1.1), t0.2))) =
          shannonH (J.map (fun t0 => (t0.1.2, (t0.1.1, t0.2)))) :=
        shannonH_map_eq_of_bij J _ _ (fun p0 => (p0.1.1 + p0.1.2, (p0.1.2, p0.2)))
          (fun p0 => ((p0.1 - p0.2.1, p0.2.1), p0.2.2))
          (fun t0 => Prod.ext (by simp) rfl)
          (fun t0 => Prod.ext (Prod.ext (by simp) rfl) rfl)
      have hE : (J.map (fun t0 => (t0.1.2, (t0.1.1, t0.2)))).snd = J.map (fun t0 => (t0.1.1, t0.2)) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hA, hB, hC, hD, condH_eq_sub, condH_eq_sub, hE]; ring
    rw [hI_split, hh₀]
    have hHdiff : condH (J.map (fun t0 => (t0.1.2 - t0.1.1, t0.2))) =
        pairSemE p ctx t - pairSemE p ctx s + ctx.h := by
      have h := hcondH_J (fun q => (q.1.2 - q.1.1, q.2))
      change condH (J.map (fun t0 => (t0.1.2 - t0.1.1, t0.2))) = _ at h
      rw [h]
      have hf : ∀ a : Bool,
          condH ((fiberLaw (a, false)).map (fun q => (q.1.2 - q.1.1, q.2))) =
            shannonH ((pairZLaw ctx a).map (evalSpace p t)) - shannonH ((pairZLaw ctx a).map (evalSpace p s)) := by
        intro a
        rw [condH_eq_sub]
        have hm : (fiberLaw (a, false)).map (fun q => (q.1.2 - q.1.1, q.2)) =
            (pairZLaw ctx a).map (fun z => (evalZVec (r₁ - v₁) z, evalSpace p s z)) := by
          unfold fiberLaw; rw [FinLaw.map_comp]; congr 1; funext z
          exact Prod.ext (evalZVec_sub hp ht r₁ v₁ z).symm rfl
        have hsnd : ((fiberLaw (a, false)).map (fun q => (q.1.2 - q.1.1, q.2))).snd =
            (pairZLaw ctx a).map (evalSpace p s) := by
          rw [hm]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd, hm, hpair_H a (r₁ - v₁) t hsp_st₁]
      have ht_sw : ∀ a : Bool,
          condH ((fiberLaw (a, true)).map (fun q => (q.1.2 - q.1.1, q.2))) =
            shannonH ((pairZLaw ctx a).map (evalSpace p t)) - shannonH ((pairZLaw ctx a).map (evalSpace p s)) := by
        intro a
        rw [condH_eq_sub]
        have hm : (fiberLaw (a, true)).map (fun q => (q.1.2 - q.1.1, q.2)) =
            (pairZLaw ctx a).map (fun z => (evalZVec (v₁ - r₁) z, evalSpace p s z)) := by
          unfold fiberLaw; rw [FinLaw.map_comp]; congr 1; funext z
          exact Prod.ext (evalZVec_sub hp ht v₁ r₁ z).symm rfl
        have hsnd : ((fiberLaw (a, true)).map (fun q => (q.1.2 - q.1.1, q.2))).snd =
            (pairZLaw ctx a).map (evalSpace p s) := by
          rw [hm]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd, hm, hpair_H a (v₁ - r₁) t hsp_st_neg]
      simp only [Fintype.sum_bool, hf, ht_sw]
      unfold pairSemE
      have hdtR : (t.length : ℝ) = (s.length : ℝ) + 1 := by exact_mod_cast hdt
      rw [hdtR]; ring
    rw [hHdiff]; ring
  -- Helper: condGapSym of J-projection averages fiberLaw condGapSym with weight 1/4!
  have hcondGapSym_J : ∀ (proj : (G × G) × (Fin s.length → G) → G × (Fin s.length → G)),
      condGapSym F (J.map (fun t0 => ((proj (t0.1, t0.2.2.2)).1, (t0.2.1, t0.2.2.1, (proj (t0.1, t0.2.2.2)).2)))) =
        (∑ a : Bool, ∑ sw : Bool, condGapSym F ((fiberLaw (a, sw)).map proj)) / 4 := by
    intro proj
    let K := J.map (fun t0 => ((proj (t0.1, t0.2.2.2)).1, (t0.2.1, t0.2.2.1, (proj (t0.1, t0.2.2.2)).2)))
    have hKp : ∀ g a sw c, K.p (g, (a, sw, c)) = (1 / 4) * ((fiberLaw (a, sw)).map proj).p (g, c) := by
      intro g a sw c
      classical
      unfold K; rw [FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
      have hf : Finset.univ.filter (fun t0 : (G × G) × (Bool × Bool × (Fin s.length → G)) =>
          ((proj (t0.1, t0.2.2.2)).1, (t0.2.1, t0.2.2.1, (proj (t0.1, t0.2.2.2)).2)) = (g, (a, sw, c))) =
          (Finset.univ.filter (fun q : (G × G) × (Fin s.length → G) => proj q = (g, c))).image
            (fun q => (q.1, (a, sw, q.2))) := by
        ext ⟨xy, ⟨a', sw', u⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
        constructor
        · rintro ⟨hg, rfl, rfl, hc⟩; exact ⟨(xy, u), Prod.ext hg hc, rfl, rfl, rfl, rfl⟩
        · rintro ⟨⟨xy', u'⟩, hp0, heq⟩
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨congrArg Prod.fst hp0, rfl, rfl, congrArg Prod.snd hp0⟩
      rw [hf, Finset.sum_image]
      · intro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2.2.2
    have hKsnd : ∀ a sw c, K.snd.p (a, sw, c) = (1 / 4) * ((fiberLaw (a, sw)).map proj).snd.p c := by
      intro a sw c; rw [FinLaw.snd_p, FinLaw.snd_p, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => hKp g a sw c)
    have hKcond : ∀ a sw c, 0 < ((fiberLaw (a, sw)).map proj).snd.p c →
        K.condSnd (a, sw, c) = ((fiberLaw (a, sw)).map proj).condSnd c := by
      intro a sw c hpos
      have hpos' : 0 < K.snd.p (a, sw, c) := by rw [hKsnd]; linarith
      ext g
      rw [K.condSnd_p_of_pos hpos', ((fiberLaw (a, sw)).map proj).condSnd_p_of_pos hpos, hKp, hKsnd]
      exact mul_div_mul_left _ _ (by norm_num)
    unfold condGapSym
    change ∑ x : Bool × Bool × (Fin s.length → G), K.snd.p x * gapSym F (K.condSnd x) = _
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hKsnd, mul_assoc, ← Finset.mul_sum]
    have heq : ∀ a sw : Bool,
        ∑ c : Fin s.length → G,
          ((fiberLaw (a, sw)).map proj).snd.p c * gapSym F (K.condSnd (a, sw, c)) =
        ∑ c : Fin s.length → G,
          ((fiberLaw (a, sw)).map proj).snd.p c * gapSym F (((fiberLaw (a, sw)).map proj).condSnd c) := by
      intro a sw
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rcases eq_or_lt_of_le (((fiberLaw (a, sw)).map proj).snd.nonneg c) with h0 | hpos
      · simp [← h0]
      · rw [hKcond a sw c hpos]
    simp_rw [heq]; ring
  -- Bound P = (Q(s, vv) + Q(s, rr)) / 2
  have hP : ctx.gStar - (pairSemQ p ctx s vv + pairSemQ p ctx s rr) / 2 ≤
      condGapSym F (J.map (fun t0 => (t0.1.2, t0.2))) := by
    have h := hcondGapSym_J (fun q => (q.1.2, q.2))
    change condGapSym F (J.map (fun t0 => (t0.1.2, t0.2))) = _ at h
    rw [h]
    rw [pairSemQ_eq_vec hp ht ctx s vv hsv (by rw [hrank_v, hrank_s, hdv]) v₁ hv₁_in hv₁_not,
        pairSemQ_eq_vec hp ht ctx s rr hsr (by rw [hrank_r, hrank_s, hdr]) r₁ hr₁_in hr₁_not]
    have h1 : ∀ a : Bool, pairMaxFixedGap p ctx a s r₁ ≤
        condGapSym F ((fiberLaw (a, false)).map (fun q => (q.1.2, q.2))) := fun a => by
      have hm : (fiberLaw (a, false)).map (fun q => (q.1.2, q.2)) =
          (pairZLaw ctx a).map (fun z => (evalZVec r₁ z, evalSpace p s z)) := by
        unfold fiberLaw; rw [FinLaw.map_comp]; rfl
      rw [hm]; exact pairMaxFixedGap_le_condGapSym p ctx a s r₁
    have h2 : ∀ a : Bool, pairMaxFixedGap p ctx a s v₁ ≤
        condGapSym F ((fiberLaw (a, true)).map (fun q => (q.1.2, q.2))) := fun a => by
      have hm : (fiberLaw (a, true)).map (fun q => (q.1.2, q.2)) =
          (pairZLaw ctx a).map (fun z => (evalZVec v₁ z, evalSpace p s z)) := by
        unfold fiberLaw; rw [FinLaw.map_comp]; rfl
      rw [hm]; exact pairMaxFixedGap_le_condGapSym p ctx a s v₁
    unfold pairSemQVec
    simp only [Fintype.sum_bool]
    linarith [h1 false, h1 true, h2 false, h2 true]
  -- Bound q = (Q(vv, u) + Q(rr, u)) / 2
  have hq : ctx.gStar - (pairSemQ p ctx vv u + pairSemQ p ctx rr u) / 2 ≤
      condGapSym F (J.map (fun t0 => (t0.1.2 - t0.1.1, (t0.1.1, t0.2)))) := by
    -- Express condGapSym over (t0.1.1, (a, sw, u)) as 1/4 average over (a, sw) of condGapSym on fiberLaw (a, sw)
    let K := J.map (fun t0 => (t0.1.2 - t0.1.1, (t0.1.1, t0.2)))
    let Ksub (a sw : Bool) : FinLaw (G × (G × (Fin s.length → G))) :=
      (fiberLaw (a, sw)).map (fun q => (q.1.2 - q.1.1, (q.1.1, q.2)))
    have hK_avg : condGapSym F K = (∑ a : Bool, ∑ sw : Bool, condGapSym F (Ksub a sw)) / 4 := by
      let eKey : G × (Bool × Bool × (Fin s.length → G)) ≃ Bool × Bool × (G × (Fin s.length → G)) :=
        { toFun := fun p0 => (p0.2.1, p0.2.2.1, (p0.1, p0.2.2.2))
          invFun := fun p0 => (p0.2.2.1, (p0.1, p0.2.1, p0.2.2.2))
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← condGapSym_map_snd_equiv F K eKey]
      let K' := K.map (fun xc => (xc.1, eKey xc.2))
      have hK'p : ∀ g a sw c, K'.p (g, (a, sw, c)) = (1 / 4) * (Ksub a sw).p (g, c) := by
        intro g a sw ⟨x₁, u0⟩
        classical
        have hrew : K' = J.map (fun t0 => (t0.1.2 - t0.1.1, (t0.2.1, t0.2.2.1, (t0.1.1, t0.2.2.2)))) := by
          unfold K' K; rw [FinLaw.map_comp]; rfl
        rw [hrew, FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
        have hf : Finset.univ.filter (fun t0 : (G × G) × (Bool × Bool × (Fin s.length → G)) =>
            (t0.1.2 - t0.1.1, (t0.2.1, t0.2.2.1, (t0.1.1, t0.2.2.2))) = (g, (a, sw, (x₁, u0)))) =
            (Finset.univ.filter (fun q : (G × G) × (Fin s.length → G) =>
              (q.1.2 - q.1.1, (q.1.1, q.2)) = (g, (x₁, u0)))).image
              (fun q => (q.1, (a, sw, q.2))) := by
          ext ⟨xy, ⟨a', sw', u'⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
          constructor
          · rintro ⟨hg, rfl, rfl, hx, hu⟩; exact ⟨(xy, u'), ⟨hg, hx, hu⟩, rfl, rfl, rfl, rfl⟩
          · rintro ⟨⟨xy', u''⟩, ⟨hg, hx, hu⟩, heq⟩
            rcases heq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨hg, rfl, rfl, hx, hu⟩
        rw [hf, Finset.sum_image]
        · intro ⟨x₁', u₁'⟩ _ ⟨x₂', u₂'⟩ _ heq
          simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2.2.2
      have hK'snd : ∀ a sw c, K'.snd.p (a, sw, c) = (1 / 4) * (Ksub a sw).snd.p c := by
        intro a sw c; rw [FinLaw.snd_p, FinLaw.snd_p, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun g _ => hK'p g a sw c)
      have hK'cond : ∀ a sw c, 0 < (Ksub a sw).snd.p c → K'.condSnd (a, sw, c) = (Ksub a sw).condSnd c := by
        intro a sw c hpos
        have hpos' : 0 < K'.snd.p (a, sw, c) := by rw [hK'snd]; linarith
        ext g; rw [K'.condSnd_p_of_pos hpos', (Ksub a sw).condSnd_p_of_pos hpos, hK'p, hK'snd]
        exact mul_div_mul_left _ _ (by norm_num)
      unfold condGapSym
      change ∑ x : Bool × Bool × (G × (Fin s.length → G)), K'.snd.p x * gapSym F (K'.condSnd x) = _
      rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext a; rw [Fintype.sum_prod_type]
      simp_rw [hK'snd, mul_assoc, ← Finset.mul_sum]
      have heq : ∀ a sw : Bool,
          ∑ c, (Ksub a sw).snd.p c * gapSym F (K'.condSnd (a, sw, c)) =
          ∑ c, (Ksub a sw).snd.p c * gapSym F ((Ksub a sw).condSnd c) := by
        intro a sw; refine Finset.sum_congr rfl (fun c _ => ?_)
        rcases eq_or_lt_of_le ((Ksub a sw).snd.nonneg c) with h0 | hpos
        · simp [← h0]
        · rw [hK'cond a sw c hpos]
      simp_rw [heq]; ring
    -- Compare condGapSym (Ksub a false) to pairMaxFixedGap a vv (r₁ - v₁), and (Ksub a true) to pairMaxFixedGap a rr (r₁ - v₁)!
    have hKsub_ge : ∀ (a : Bool) (W : List ℕ) (w_cond w_target : Fin 6 → ZMod p),
        rowSpace p s ⊔ Submodule.span (ZMod p) {w_cond} = rowSpace p W →
        pairMaxFixedGap p ctx a W w_target ≤
          condGapSym F ((pairZLaw ctx a).map (fun z => (evalZVec w_target z, (evalZVec w_cond z, evalSpace p s z)))) := by
      intro a W w_cond w_target hspW
      -- Use condGapSign_le_condGapSym and mutual determinability between (evalZVec w_cond, evalSpace s) and evalSpace W!
      have hfw : ∀ k : Fin W.length, ∃ f : G × (Fin s.length → G) → G,
          ∀ z, evalZVec (vecF p (W.get k)) z = f (evalZVec w_cond z, evalSpace p s z) := by
        intro k
        have hm : vecF p (W.get k) ∈ rowSpace p s ⊔ Submodule.span (ZMod p) {w_cond} := by
          rw [hspW]; exact rowSpace_subset_of_mem (List.get_mem W k)
        rw [Submodule.mem_sup] at hm
        obtain ⟨us, hus, vw, hvw, hsk⟩ := hm
        rw [Submodule.mem_span_singleton] at hvw; obtain ⟨c, rfl⟩ := hvw
        obtain ⟨fs, hfs⟩ := exists_fn_of_mem_rowSpace hp ht s us hus
        exact ⟨fun p0 => fs p0.2 + c.val • p0.1, fun z => by rw [← hsk, evalZVec_add hp ht, evalZVec_smul hp ht, hfs z]⟩
      choose fw hfw using hfw
      obtain ⟨gw, hgw⟩ := exists_fn_of_mem_rowSpace hp ht W w_cond
        (by rw [← hspW]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      have hgs : ∀ k : Fin s.length, ∃ f : (Fin W.length → G) → G,
          ∀ z, evalZVec (vecF p (s.get k)) z = f (evalSpace p W z) :=
        fun k => exists_fn_of_mem_rowSpace hp ht W _
          (by rw [← hspW]; exact Submodule.mem_sup_left (rowSpace_subset_of_mem (List.get_mem s k)))
      choose gs hgs using hgs
      -- Both conditioning variables determine each other on the support of pairZLaw ctx a -> same condGapSym!
      let J_A := (pairZLaw ctx a).map (fun z => (evalZVec w_target z, evalSpace p W z))
      let J_B := (pairZLaw ctx a).map (fun z => (evalZVec w_target z, (evalZVec w_cond z, evalSpace p s z)))
      let Fmap : (Fin W.length → G) → G × (Fin s.length → G) := fun v => (gw v, fun k => gs k v)
      let Gmap : G × (Fin s.length → G) → (Fin W.length → G) := fun p0 k => fw k p0
      have hFG : ∀ z, Fmap (evalSpace p W z) = (evalZVec w_cond z, evalSpace p s z) := fun z =>
        Prod.ext (hgw z).symm (funext fun k => (hgs k z).symm)
      have hGF : ∀ z, Gmap (evalZVec w_cond z, evalSpace p s z) = evalSpace p W z := fun z =>
        funext fun k => (hfw k z).symm
      have hAB_eq : condGapSym F J_A = condGapSym F J_B := by
        classical
        have hJB_eq : J_B = J_A.map (fun xu => (xu.1, Fmap xu.2)) := by
          unfold J_A J_B; rw [FinLaw.map_comp]; congr 1; funext z; exact Prod.ext rfl (hFG z).symm
        have hJA_eq : J_A = J_B.map (fun xv => (xv.1, Gmap xv.2)) := by
          unfold J_A J_B; rw [FinLaw.map_comp]; congr 1; funext z; exact Prod.ext rfl (hGF z).symm
        have hinvA : ∀ u, 0 < J_A.snd.p u → Gmap (Fmap u) = u := by
          intro u hu
          have hJs : J_A.snd = (pairZLaw ctx a).map (evalSpace p W) := by
            unfold J_A FinLaw.snd; rw [FinLaw.map_comp]; rfl
          rw [hJs, FinLaw.map_p] at hu
          have hex : ∃ z, evalSpace p W z = u := by
            by_contra hall; push Not at hall
            have h0 : ∑ z ∈ Finset.univ.filter (fun z => evalSpace p W z = u), (pairZLaw ctx a).p z = 0 :=
              Finset.sum_eq_zero (fun z hz => (hall z (Finset.mem_filter.mp hz).2).elim)
            linarith
          obtain ⟨z, rfl⟩ := hex; rw [hFG, hGF]
        have hinvB : ∀ v, 0 < J_B.snd.p v → Fmap (Gmap v) = v := by
          intro v hv
          have hJs : J_B.snd = (pairZLaw ctx a).map (fun z => (evalZVec w_cond z, evalSpace p s z)) := by
            unfold J_B FinLaw.snd; rw [FinLaw.map_comp]; rfl
          rw [hJs, FinLaw.map_p] at hv
          have hex : ∃ z, (evalZVec w_cond z, evalSpace p s z) = v := by
            by_contra hall; push Not at hall
            have h0 : ∑ z ∈ Finset.univ.filter (fun z => (evalZVec w_cond z, evalSpace p s z) = v),
                (pairZLaw ctx a).p z = 0 :=
              Finset.sum_eq_zero (fun z hz => (hall z (Finset.mem_filter.mp hz).2).elim)
            linarith
          obtain ⟨z, rfl⟩ := hex; rw [hGF, hFG]
        have hmatch : ∀ u, 0 < J_A.snd.p u → J_B.snd.p (Fmap u) = J_A.snd.p u ∧ J_B.condSnd (Fmap u) = J_A.condSnd u := by
          intro u hu
          have hBsnd : J_B.snd = J_A.snd.map Fmap := by
            rw [hJB_eq]; exact FinLaw.map_snd_comp J_A Fmap
          have hpv : J_B.snd.p (Fmap u) = J_A.snd.p u := by
            rw [hBsnd, FinLaw.map_p]
            refine Finset.sum_eq_single u (fun u' hu' hne => ?_) (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)).elim)
            by_cases h0 : J_A.snd.p u' = 0
            · exact h0
            · exfalso
              have := congrArg Gmap (Finset.mem_filter.mp hu').2
              rw [hinvA u' (lt_of_le_of_ne (J_A.snd.nonneg u') (Ne.symm h0)), hinvA u hu] at this
              exact hne this
          refine ⟨hpv, ?_⟩
          have hvpos : 0 < J_B.snd.p (Fmap u) := by rwa [hpv]
          ext g; rw [J_B.condSnd_p_of_pos hvpos, J_A.condSnd_p_of_pos hu, hpv]; congr 1
          rw [hJB_eq, FinLaw.map_p]
          refine Finset.sum_eq_single (g, u) (fun p' hp' hne => ?_) (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim)
          have hfeq := (Finset.mem_filter.mp hp').2
          simp only [Prod.mk.injEq] at hfeq
          by_cases h0 : J_A.p p' = 0
          · exact h0
          · exfalso
            have hpos' : 0 < J_A.snd.p p'.2 := by
              rw [FinLaw.snd_p]
              exact lt_of_lt_of_le (lt_of_le_of_ne (J_A.nonneg p') (Ne.symm h0))
                (Finset.single_le_sum (fun x _ => J_A.nonneg (x, p'.2)) (Finset.mem_univ p'.1))
            have := congrArg Gmap hfeq.2
            rw [hinvA p'.2 hpos', hinvA u hu] at this
            exact hne (Prod.ext hfeq.1 this)
        unfold condGapSym
        have hsumA : ∑ u, J_A.snd.p u * gapSym F (J_A.condSnd u) =
            ∑ u ∈ Finset.univ.filter (fun u => 0 < J_A.snd.p u), J_A.snd.p u * gapSym F (J_A.condSnd u) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => ?_)
          split_ifs with hp0; · rfl
          · simp [le_antisymm (not_lt.mp hp0) (J_A.snd.nonneg u)]
        have hsumB : ∑ v, J_B.snd.p v * gapSym F (J_B.condSnd v) =
            ∑ v ∈ Finset.univ.filter (fun v => 0 < J_B.snd.p v), J_B.snd.p v * gapSym F (J_B.condSnd v) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_)
          split_ifs with hp0; · rfl
          · simp [le_antisymm (not_lt.mp hp0) (J_B.snd.nonneg v)]
        rw [hsumA, hsumB]
        refine Finset.sum_nbij Fmap ?_ ?_ ?_ ?_
        · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmatch u (Finset.mem_filter.mp hu).2).1.symm ▸ (Finset.mem_filter.mp hu).2⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have := congrArg Gmap heq
          rwa [hinvA u₁ (Finset.mem_filter.mp hu₁).2, hinvA u₂ (Finset.mem_filter.mp hu₂).2] at this
        · intro v hv
          have hvpos := (Finset.mem_filter.mp hv).2
          have hupos : 0 < J_A.snd.p (Gmap v) := by
            have hAsnd : J_A.snd = J_B.snd.map Gmap := by
              rw [hJA_eq]; exact FinLaw.map_snd_comp J_B Gmap
            rw [hAsnd, FinLaw.map_p]
            exact lt_of_lt_of_le hvpos (Finset.single_le_sum (fun x _ => J_B.snd.nonneg x)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩))
          exact ⟨Gmap v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupos⟩, hinvB v hvpos⟩
        · intro u hu; obtain ⟨hpv, hcond⟩ := hmatch u (Finset.mem_filter.mp hu).2; rw [hpv, hcond]
      rw [← hAB_eq]
      exact pairMaxFixedGap_le_condGapSym p ctx a W w_target
    have hKfalse : ∀ a : Bool, pairMaxFixedGap p ctx a vv (r₁ - v₁) ≤ condGapSym F (Ksub a false) := fun a => by
      have hm : Ksub a false = (pairZLaw ctx a).map (fun z => (evalZVec (r₁ - v₁) z, (evalZVec v₁ z, evalSpace p s z))) := by
        unfold Ksub fiberLaw; rw [FinLaw.map_comp]; congr 1; funext z
        exact Prod.ext (evalZVec_sub hp ht r₁ v₁ z).symm rfl
      rw [hm]; exact hKsub_ge a vv v₁ (r₁ - v₁) hsp_sv₁
    have hKtrue : ∀ a : Bool, pairMaxFixedGap p ctx a rr (r₁ - v₁) ≤ condGapSym F (Ksub a true) := fun a => by
      have hm : Ksub a true = (pairZLaw ctx a).map (fun z => (evalZVec (v₁ - r₁) z, (evalZVec r₁ z, evalSpace p s z))) := by
        unfold Ksub fiberLaw; rw [FinLaw.map_comp]; congr 1; funext z
        exact Prod.ext (evalZVec_sub hp ht v₁ r₁ z).symm rfl
      rw [hm]
      have hneg_max : pairMaxFixedGap p ctx a rr (r₁ - v₁) = pairMaxFixedGap p ctx a rr (v₁ - r₁) :=
        (pairMaxFixedGap_invar_coset hp ht ctx a rr rr rfl (r₁ - v₁) (v₁ - r₁) (-1) (Or.inr rfl)
          (by rw [neg_one_smul]; convert Submodule.zero_mem (rowSpace p rr); abel)).symm
      rw [hneg_max]
      exact hKsub_ge a rr r₁ (v₁ - r₁) hsp_sr₁
    rw [hK_avg,
        pairSemQ_eq_vec hp ht ctx vv u hvu (by rw [hrank_u, hrank_v, hdu, hdv]) (r₁ - v₁) (htu hrv_in_t) hrv_not_v,
        pairSemQ_eq_vec hp ht ctx rr u hru (by rw [hrank_u, hrank_r, hdu, hdr]) (r₁ - v₁) (htu hrv_in_t) hrv_not_r]
    unfold pairSemQVec
    simp only [Fintype.sum_bool]
    linarith [hKfalse false, hKfalse true, hKtrue false, hKtrue true]
  -- Apply endpoint_two_step!
  have hs_valid : sp = 0 ∨ sp = b / (b + 1) := by
    dsimp only [sp]; cases flag <;> simp
  have hstep := endpoint_two_step ctx J (by rw [hH1, hH2]) hq hP hs_valid
  dsimp only at hstep
  rw [hH2, hh₀, he_eq] at hstep
  have hdiv : ((pairSemQ p ctx vv u + pairSemQ p ctx rr u) / 2 +
      sp * ((pairSemQ p ctx s vv + pairSemQ p ctx s rr) / 2)) / b =
      (pairSemQ p ctx vv u + pairSemQ p ctx rr u) / (2 * b) +
      sp * (pairSemQ p ctx s vv + pairSemQ p ctx s rr) / (2 * b) := by
    have hbpos := ctx.b_pos; field_simp [ne_of_gt hbpos]
  rw [hdiv] at hstep
  linarith

/-- Soundness of `verifyPairCert`: any kernel-verified pair certificate at `(p, bNum/bDen)`
    (`p ∈ {2, 3}`, `bNum > bDen > 0`) proves `IsPairCap p (bNum / bDen)`. -/
theorem verifyPairCert_sound (p depth : ℕ) (hp : p = 2 ∨ p = 3)
    (bNum bDen : ℤ) (hb : bDen < bNum) (hbDen : 0 < bDen)
    (eReps : BitTrie (List ℕ)) (qReps : BitTrie (List ℕ × List ℕ))
    (oidEmpty oidOne : ℕ) (hEmptyLt : oidEmpty < 2 ^ depth) (hOneLt : oidOne < 2 ^ depth)
    (rows : RowTree (ℤ × PairRow))
    (hcert : verifyPairCert p 6 depth bNum bDen pairPerms6Trie eReps qReps oidEmpty oidOne rows = true) :
    IsPairCap p ((bNum : ℝ) / (bDen : ℝ)) := by
  have hbDenR : (0 : ℝ) < (bDen : ℝ) := Int.cast_pos.mpr hbDen
  have hb_gt_one : (1 : ℝ) < (bNum : ℝ) / (bDen : ℝ) := by
    rw [one_lt_div hbDenR]; exact Int.cast_lt.mpr hb
  refine isPairCap_of_no_extremalCtx hb_gt_one (fun G _ _ ht F ctx => ?_)
  set b : ℝ := (bNum : ℝ) / (bDen : ℝ)
  -- Unpack verifyPairCert = true
  unfold verifyPairCert at hcert
  dsimp only at hcert
  by_cases hinit :
      (decide (oidEmpty < powNat 2 depth) && decide (oidOne < powNat 2 depth) &&
        BitTrie.get depth oidEmpty eReps == some [] &&
        BitTrie.get depth oidOne eReps == some [1 + powNat p (6 / 2)]) = true
  · simp only [hinit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hinit
    have hgetEmpty : BitTrie.get depth oidEmpty eReps = some [] := hinit.1.2
    have hgetOne : BitTrie.get depth oidOne eReps = some [1 + powNat p 3] := hinit.2
    have hne : oidEmpty ≠ oidOne := by
      intro heq; rw [heq, hgetOne] at hgetEmpty; simp at hgetEmpty
    cases hred : RowTree.reduceMerge
        (stepPairRow p 6 depth bNum bDen pairPerms6Trie eReps qReps oidOne)
        (.empty, .empty) (pairAccMerge depth) rows with
    | none => simp [hred] at hcert
    | some acc =>
      rcases acc with ⟨eAcc, qAcc⟩
      simp only [hred, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨⟨hqZero, heExcept⟩, honeNeg⟩ := hcert
      -- Define valuations valE, valQ on orbit IDs
      let valE : ℕ → ℝ := fun oid =>
        match BitTrie.get depth oid eReps with
        | some s => pairSemE p ctx s
        | none => 0
      let valQ : ℕ → ℝ := fun oid =>
        match BitTrie.get depth oid qReps with
        | some st => pairSemQ p ctx st.1 st.2
        | none => 0
      let Φ : BitTrie ℤ × BitTrie ℤ → ℝ := fun a => trieSum valE depth a.1 + trieSum valQ depth a.2
      have hvalEmpty : valE oidEmpty = 0 := by simp [valE, hgetEmpty, pairSemE_nil]
      have hvalOne : valE oidOne = ctx.D := by simp [valE, hgetOne, pairSemE_one hp ht ctx]
      -- Helper lemmas for checkEWit and checkQWit
      let : Fact (Nat.Prime p) := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
      have hcheckE : ∀ s wit, Module.finrank (ZMod p) (rowSpace p s) = s.length →
          checkEWit p 6 depth pairPerms6Trie eReps s wit = true →
          wit.1 < 2 ^ depth ∧ valE wit.1 = pairSemE p ctx s := by
        intro s ⟨oid, pidx⟩ hrank_s hc
        unfold checkEWit at hc
        cases hgp : BitTrie.get 7 pidx pairPerms6Trie with
        | none => simp [hgp] at hc
        | some perm =>
          simp only [hgp] at hc
          cases hrp : rref p 6 (s.map (vecPerm p perm)) with
          | none => simp [hrp] at hc
          | some ps =>
            cases hge : BitTrie.get depth oid eReps with
            | none => simp [hrp, hge] at hc
            | some rep =>
              simp only [hrp, hge, Bool.and_eq_true, beq_iff_eq, powNat] at hc
              rcases hc with ⟨rfl, hlt⟩
              have hperm := BitTrie.get_satisfies_of_allPred _ 7 pidx pairPerms6Trie perm pairPerms6Trie_valid hgp
              refine ⟨of_decide_eq_true hlt, ?_⟩
              simp only [valE, hge]
              exact pairSemE_perm hp ht ctx perm hperm s ps hrp hrank_s
      have hcheckQ : ∀ s t wit,
          Module.finrank (ZMod p) (rowSpace p s) = s.length →
          Module.finrank (ZMod p) (rowSpace p t) = t.length →
          rowSpace p s ≤ rowSpace p t → t.length = s.length + 1 →
          checkQWit p 6 depth pairPerms6Trie qReps s t wit = true →
          wit.1 < 2 ^ depth ∧ valQ wit.1 = pairSemQ p ctx s t := by
        intro s t ⟨oid, pidx⟩ hrank_s hrank_t hst hdim hc
        unfold checkQWit at hc
        cases hgp : BitTrie.get 7 pidx pairPerms6Trie with
        | none => simp [hgp] at hc
        | some perm =>
          simp only [hgp] at hc
          cases hrps : rref p 6 (s.map (vecPerm p perm)) with
          | none => simp [hrps] at hc
          | some ps =>
            cases hrpt : rref p 6 (t.map (vecPerm p perm)) with
            | none => simp [hrps, hrpt] at hc
            | some pt =>
              cases hgq : BitTrie.get depth oid qReps with
              | none => simp [hrps, hrpt, hgq] at hc
              | some rep =>
                rcases rep with ⟨rs, rt⟩
                simp only [hrps, hrpt, hgq, Bool.and_eq_true, beq_iff_eq, powNat] at hc
                rcases hc with ⟨⟨rfl, rfl⟩, hlt⟩
                have hperm := BitTrie.get_satisfies_of_allPred _ 7 pidx pairPerms6Trie perm pairPerms6Trie_valid hgp
                refine ⟨of_decide_eq_true hlt, ?_⟩
                simp only [valQ, hgq]
                exact pairSemQ_perm hp ht ctx perm hperm s t ps pt hrps hrpt hrank_s hrank_t hst hdim
      -- Prove every valid stepPairRow increases Φ!
      have hStep : ∀ item a a',
          stepPairRow p 6 depth bNum bDen pairPerms6Trie eReps qReps oidOne item a = some a' →
          Φ a ≤ Φ a' := by
        rintro ⟨wt, row⟩ ⟨eA, qA⟩ ⟨eA', qA'⟩ hst
        unfold stepPairRow at hst
        by_cases hwt0 : wt ≤ 0
        · simp [hwt0] at hst
        · simp only [hwt0, ↓reduceIte] at hst
          have hwt_pos : (0 : ℝ) < (wt : ℝ) := Int.cast_pos.mpr (by omega)
          have hb_pos : (0 : ℝ) < b := ctx.b_pos
          have hbNum_pos : (0 : ℝ) < (bNum : ℝ) := by linarith [(Int.cast_lt (R := ℝ)).mpr hb]
          have hscale_pos : (0 : ℝ) < ((2 * bNum * (bNum + bDen) : ℤ) : ℝ) := by
            push_cast; nlinarith
          have hbr : (bNum : ℝ) = b * (bDen : ℝ) := by
            dsimp only [b]; field_simp [ne_of_gt hbDenR]
          cases row with
          | gap sign qWit =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hst
            split_ifs at hst with hc
            · simp only [Option.some.injEq, Prod.mk.injEq] at hst
              rcases hst with ⟨rfl, rfl⟩
              have hr0 : rref p 6 [] = some [] := by rcases hp with rfl | rfl <;> rfl
              have hr1 : rref p 6 [1] = some [1] := by rcases hp with rfl | rfl <;> rfl
              obtain ⟨hlt, hval⟩ := hcheckQ [] ([1] : List ℕ) qWit
                (rref_spec p hp [] [] hr0).2.1 (rref_spec p hp [1] [1] hr1).2.1
                (rowSpace_mono (by simp)) rfl hc.2
              simp only [Φ, trieSum_addAt valQ depth qWit.1 hlt, hval, pairSemQ_gap hp ht ctx]
              linarith
          | zero sign eWit =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hst
            split_ifs at hst with hc
            · simp only [Option.some.injEq, Prod.mk.injEq] at hst
              rcases hst with ⟨rfl, rfl⟩
              have hr1 : rref p 6 [1] = some [1] := by rcases hp with rfl | rfl <;> rfl
              obtain ⟨hlt, hval⟩ := hcheckE [1] eWit (rref_spec p hp [1] [1] hr1).2.1 hc.2
              have hE1 : pairSemE p ctx [1] = 0 := pairSemE_unit_singleton hp ctx 0
              simp only [Φ, trieSum_addAt valE depth eWit.1 hlt, hval, hE1]
              linarith
          | unit sign r x eS eSub =>
            cases hsc : spaceCheck p 6 r with
            | none => simp [hsc] at hst
            | some s =>
              simp only [hsc] at hst
              split_ifs at hst with hc
              · simp only [Option.some.injEq, Prod.mk.injEq] at hst
                rcases hst with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨⟨⟨_, hisU⟩, hxmem0⟩, hcS⟩, hcSub⟩ := hc
                have hxmem : x ∈ s := by
                  have hcont : ∀ (l : List ℕ), l.contains x = true → x ∈ l := by
                    intro l; induction l with
                    | nil => intro h; simp at h
                    | cons a tl ih =>
                      intro h
                      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
                      rcases h with rfl | htl
                      · exact List.mem_cons_self ..
                      · exact List.mem_cons_of_mem _ (ih htl)
                  exact hcont s hxmem0
                obtain ⟨hr_s, _, hrank_s, _⟩ := spaceCheck_spec p hp r s hsc
                -- Unpack isUnitVec: x = powNat p i for some i < 6
                simp only [isUnitVec, List.any_eq_true, List.mem_range, beq_iff_eq] at hisU
                obtain ⟨i0, hi0, rfl⟩ := hisU
                -- Unpack rrefPivots to get IsRrefPivots for s
                unfold rref at hr_s
                cases hpv : rrefPivots p 6 r with
                | none => simp [hpv] at hr_s
                | some pivs =>
                  simp only [hpv, Option.map_some, Option.some.injEq] at hr_s
                  subst hr_s
                  obtain ⟨hpiv, _⟩ := rrefPivots_spec p hp r pivs hpv
                  set s := pivs.map Prod.snd
                  set sub := s.filter (· != powNat p i0)
                  -- Find pivot entry for powNat p i0: its column MUST be i0!
                  obtain ⟨kv0, hkv0_mem, hkv0_snd⟩ := List.mem_map.mp hxmem
                  have hkv0_col : kv0.1 = i0 := by
                    have hkv0_lt : kv0.1 < 6 := (hpiv.2.1 kv0 hkv0_mem).1
                    have h1 : vecF p kv0.2 ⟨kv0.1, hkv0_lt⟩ = 1 := (hpiv.2.1 kv0 hkv0_mem).2.2 hkv0_lt
                    rw [hkv0_snd] at h1
                    by_contra hne
                    have hp_pos : 0 < p := by omega
                    have hd0 : vecDigit p (powNat p i0) kv0.1 = 0 := by
                      rw [vecDigit_eq_div_mod p hp, powNat]
                      by_cases hlt : i0 < kv0.1
                      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hlt), Nat.zero_mod]
                      · have hgt : kv0.1 < i0 := by omega
                        have hsub : p ^ i0 = p ^ kv0.1 * p ^ (i0 - kv0.1) := by
                          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
                        rw [hsub, Nat.mul_div_cancel_left _ (by positivity)]
                        exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
                    have hzero : vecF p (powNat p i0) ⟨kv0.1, (hpiv.2.1 kv0 hkv0_mem).1⟩ = 0 := by
                      simp [vecF, hd0]
                    rw [hzero] at h1
                    exact zero_ne_one h1
                  -- Every y ∈ sub has 0 in column i0!
                  have hsub_zero_i0 : ∀ y ∈ sub, vecDigit p y i0 = 0 := by
                    intro y hy
                    simp only [sub, List.mem_filter, bne_iff_ne, ne_eq] at hy
                    obtain ⟨kv, hkv_mem, rfl⟩ := List.mem_map.mp hy.1
                    have hne_col : kv.1 ≠ kv0.1 := by
                      intro heq
                      have hnd := hpiv.1
                      rw [List.nodup_iff_injective_get] at hnd
                      obtain ⟨j1, hj1⟩ := List.mem_iff_get.mp hkv_mem
                      obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hkv0_mem
                      have hget : (pivs.map Prod.fst).get (j1.cast (by simp)) =
                          (pivs.map Prod.fst).get (j0.cast (by simp)) := by
                        simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
                        simp only [List.get_eq_getElem] at hj1 hj0
                        rw [hj1, hj0, heq]
                      have hj_eq : j1 = j0 := Fin.ext (by simpa using congrArg Fin.val (hnd hget))
                      have : kv = kv0 := by rw [← hj1, ← hj0, hj_eq]
                      exact hy.2 (this ▸ hkv0_snd)
                    have hz := hpiv.2.2 kv hkv_mem kv0 hkv0_mem hne_col (hpiv.2.1 kv0 hkv0_mem).1
                    have hz' : vecF p kv.2 ⟨i0, hi0⟩ = 0 := by
                      convert hz using 2; exact Fin.ext hkv0_col.symm
                    have hval := congrArg ZMod.val hz'
                    rw [vecF_val p hp] at hval
                    simpa using hval
                  -- Therefore sub and [powNat p i0] have disjoint support masks!
                  have hdisj_sub : (spaceSupportMask p 6 sub &&& spaceSupportMask p 6 [powNat p i0]) = 0 := by
                    have hbit_unit : ∀ k : ℕ, (vecSupportMask p 6 (powNat p i0)).testBit k = decide (k = i0) := by
                      intro k
                      rcases hp with rfl | rfl
                      · simp only [vecSupportMask, beq_self_eq_true, ↓reduceIte, powNat, Nat.testBit_two_pow]
                        by_cases hki : k = i0
                        · subst hki; simp
                        · simp [hki, Ne.symm hki]
                      · simp only [vecSupportMask, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
                        rw [show powNat 3 i0 = 3 ^ i0 from rfl]
                        have hgo : ∀ (m i acc : ℕ),
                            (vecSupportMask.go 3 m (2 ^ i) (3 ^ i0 / 3 ^ i) acc).testBit k =
                              (acc.testBit k || (decide (i ≤ k ∧ k < i + m) && decide ((3 ^ i0 / 3 ^ k) % 3 ≠ 0))) := by
                          intro m; induction m with
                          | zero => intro i acc; simp [vecSupportMask.go, show ¬(i ≤ k ∧ k < i) by omega]
                          | succ m ih =>
                            intro i acc; simp only [vecSupportMask.go]
                            have hpow : 2 ^ i * 2 = 2 ^ (i + 1) := by ring
                            have hdiv : (3 ^ i0 / 3 ^ i) / 3 = 3 ^ i0 / 3 ^ (i + 1) := by
                              rw [Nat.div_div_eq_div_mul, pow_succ]
                            rw [hpow, hdiv, ih (i + 1)]
                            by_cases hki : k = i
                            · subst hki
                              simp only [show ¬(k + 1 ≤ k ∧ k < k + 1 + m) by omega, decide_false, Bool.false_and,
                                Bool.or_false, show k ≤ k ∧ k < k + (m + 1) by omega]
                              split_ifs with hm
                              · rw [Nat.testBit_or, Nat.testBit_two_pow_self]; simp [show (3 ^ i0 / 3 ^ k) % 3 ≠ 0 by simpa using hm]
                              · simp [show (3 ^ i0 / 3 ^ k) % 3 = 0 by simpa using hm]
                            · have hne_b : (2 ^ i).testBit k = false := by
                                rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hki)
                              have hrng : (i + 1 ≤ k ∧ k < i + 1 + m) ↔ (i ≤ k ∧ k < i + (m + 1)) := by omega
                              simp only [hrng]; split_ifs
                              · rw [Nat.testBit_or, hne_b, Bool.or_false]
                              · rfl
                        have h0 := hgo 6 0 0
                        simp only [pow_zero, Nat.div_one, Nat.zero_testBit, Bool.false_or, Nat.zero_le,
                          true_and] at h0
                        rw [h0]
                        by_cases hki : k = i0
                        · subst hki; simp [hi0, Nat.div_self (by positivity : 0 < 3 ^ k)]
                        · have hd0 : (3 ^ i0 / 3 ^ k) % 3 = 0 := by
                            by_cases hlt : i0 < k
                            · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hlt), Nat.zero_mod]
                            · have hgt : k < i0 := by omega
                              have hs : 3 ^ i0 = 3 ^ k * 3 ^ (i0 - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
                              rw [hs, Nat.mul_div_cancel_left _ (by positivity)]
                              exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
                          simp [hki, hd0]
                    have hbit_sub_i0 : (spaceSupportMask p 6 sub).testBit i0 = false := by
                      have hfold : ∀ (l : List ℕ) (acc : ℕ), acc.testBit i0 = false →
                          (∀ y ∈ l, vecDigit p y i0 = 0) →
                          (l.foldl (fun a y => a ||| vecSupportMask p 6 y) acc).testBit i0 = false := by
                        intro l; induction l with
                        | nil => intro acc ha _; exact ha
                        | cons y ys ih =>
                          intro acc ha hall
                          simp only [List.foldl_cons]
                          refine ih _ ?_ (fun z hz => hall z (List.mem_cons_of_mem _ hz))
                          rw [Nat.testBit_or, ha, Bool.false_or]
                          have hy0 := hall y (List.mem_cons_self ..)
                          rcases hp with rfl | rfl
                          · simp only [vecSupportMask, beq_self_eq_true, ↓reduceIte]
                            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
                            rw [vecDigit_eq_div_mod 2 (Or.inl rfl)] at hy0; omega
                          · simp only [vecSupportMask, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
                            have hgo : ∀ (m i acc' : ℕ),
                                (vecSupportMask.go 3 m (2 ^ i) (y / 3 ^ i) acc').testBit i0 =
                                  (acc'.testBit i0 || (decide (i ≤ i0 ∧ i0 < i + m) && decide ((y / 3 ^ i0) % 3 ≠ 0))) := by
                              intro m; induction m with
                              | zero => intro i acc'; simp [vecSupportMask.go, show ¬(i ≤ i0 ∧ i0 < i) by omega]
                              | succ m ih2 =>
                                intro i acc'; simp only [vecSupportMask.go]
                                have hpow : 2 ^ i * 2 = 2 ^ (i + 1) := by ring
                                have hdiv : (y / 3 ^ i) / 3 = y / 3 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
                                rw [hpow, hdiv, ih2 (i + 1)]
                                by_cases hki : i0 = i
                                · subst hki
                                  simp only [show ¬(i0 + 1 ≤ i0 ∧ i0 < i0 + 1 + m) by omega, decide_false, Bool.false_and,
                                    Bool.or_false, show i0 ≤ i0 ∧ i0 < i0 + (m + 1) by omega]
                                  split_ifs with hm
                                  · rw [Nat.testBit_or, Nat.testBit_two_pow_self]; simp [show (y / 3 ^ i0) % 3 ≠ 0 by simpa using hm]
                                  · simp [show (y / 3 ^ i0) % 3 = 0 by simpa using hm]
                                · have hne_b : (2 ^ i).testBit i0 = false := by
                                    rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hki)
                                  have hrng : (i + 1 ≤ i0 ∧ i0 < i + 1 + m) ↔ (i ≤ i0 ∧ i0 < i + (m + 1)) := by omega
                                  simp only [hrng]; split_ifs
                                  · rw [Nat.testBit_or, hne_b, Bool.or_false]
                                  · rfl
                            have h0 := hgo 6 0 0
                            simp only [pow_zero, Nat.div_one, Nat.zero_testBit, Bool.false_or] at h0
                            rw [vecDigit_eq_div_mod 3 (Or.inr rfl)] at hy0
                            rw [h0, hy0]; simp
                      exact hfold sub 0 (Nat.zero_testBit i0) hsub_zero_i0
                    apply Nat.eq_of_testBit_eq
                    intro k
                    rw [Nat.testBit_and, Nat.zero_testBit]
                    have hu_eq : spaceSupportMask p 6 [powNat p i0] = vecSupportMask p 6 (powNat p i0) := by
                      simp [spaceSupportMask]
                    rw [hu_eq, hbit_unit k]
                    by_cases hki : k = i0
                    · subst hki; simp [hbit_sub_i0]
                    · simp [hki]
                  -- s and sub ++ [powNat p i0] have the same rowSpace and s.length = sub.length + 1!
                  have hsp_eq : rowSpace p s = rowSpace p (sub ++ [powNat p i0]) := by
                    apply le_antisymm
                    · refine rowSpace_mono (fun y hy => ?_)
                      by_cases hyx : y = powNat p i0
                      · subst hyx; exact rowSpace_subset_of_mem (by simp)
                      · exact rowSpace_subset_of_mem (List.mem_append_left _ (List.mem_filter.mpr ⟨hy, by simpa using hyx⟩))
                    · refine rowSpace_mono (fun y hy => ?_)
                      simp only [List.mem_append, List.mem_singleton, sub, List.mem_filter] at hy
                      rcases hy with ⟨hy, _⟩ | rfl
                      · exact rowSpace_subset_of_mem hy
                      · exact rowSpace_subset_of_mem hxmem
                  have hs_nodup : s.Nodup := by
                    have hli := (rref_spec p hp r s (by simp [rref, hpv, s])).2.2
                    rw [List.nodup_iff_injective_get]
                    intro a b hab
                    exact hli.injective (congrArg (vecF p) hab)
                  have hlen_sub : s.length = sub.length + 1 := by
                    have hfilt_add : ∀ (l : List ℕ),
                        (l.filter (· != powNat p i0)).length + (l.filter (· == powNat p i0)).length = l.length := by
                      intro l; induction l with
                      | nil => rfl
                      | cons a tl ih =>
                        simp only [List.filter_cons, List.length_cons]
                        by_cases ha : a = powNat p i0 <;> simp [ha] <;> omega
                    have hsub_len := hfilt_add s
                    change sub.length + (s.filter (· == powNat p i0)).length = s.length at hsub_len
                    have hcount1 : (s.filter (· == powNat p i0)).length = 1 := by
                      rw [← List.countP_eq_length_filter, ← List.count_eq_countP', List.Nodup.count hs_nodup]
                      simp [hxmem]
                    omega
                  have hrank_sub : Module.finrank (ZMod p) (rowSpace p sub) = sub.length := by
                    have hli_s := (rref_spec p hp r s (by simp [rref, hpv, s])).2.2
                    have hsub_li : LinearIndependent (ZMod p) (fun j : Fin sub.length => vecF p (sub.get j)) := by
                      have hsub_sublist : sub.Sublist s := List.filter_sublist
                      have hsub_nd : sub.Nodup := hs_nodup.sublist hsub_sublist
                      have hmem_s : ∀ j : Fin sub.length, sub.get j ∈ s :=
                        fun j => (List.mem_filter.mp (List.get_mem sub j)).1
                      choose idx hidx using fun j : Fin sub.length => List.mem_iff_get.mp (hmem_s j)
                      have hinj : Function.Injective idx := by
                        intro a b hab
                        have hget : sub.get a = sub.get b := by rw [← hidx a, ← hidx b, hab]
                        exact (List.nodup_iff_injective_get.mp hsub_nd) hget
                      have hfn : (fun j : Fin sub.length => vecF p (sub.get j)) =
                          (fun k : Fin s.length => vecF p (s.get k)) ∘ idx :=
                        funext fun j => congrArg (vecF p) (hidx j).symm
                      rw [hfn]; exact hli_s.comp idx hinj
                    have hspan_r : Submodule.span (ZMod p) (Set.range (fun j : Fin sub.length => vecF p (sub.get j))) =
                        rowSpace p sub := by
                      unfold rowSpace; congr 1; ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]
                      exact ⟨fun ⟨j, hj⟩ => ⟨sub.get j, List.get_mem _ j, hj.symm⟩,
                             fun ⟨y, hy, hv⟩ => let ⟨j, hj⟩ := List.mem_iff_get.mp hy; ⟨j, hj ▸ hv.symm⟩⟩
                    rw [← hspan_r, finrank_span_eq_card hsub_li, Fintype.card_fin]
                  have hE_eq : pairSemE p ctx s = pairSemE p ctx sub := by
                    have hH_eq : ∀ a : Bool,
                        shannonH ((pairZLaw ctx a).map (evalSpace p s)) =
                        shannonH ((pairZLaw ctx a).map (evalSpace p sub)) +
                        shannonH ((pairZLaw ctx a).map (evalSpace p [powNat p i0])) := fun a => by
                      rw [shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ s _ hsp_eq,
                          shannonH_evalSpace_indep hp ht ctx a sub [powNat p i0] hdisj_sub]
                    have hEu := pairSemE_unit_singleton hp ctx ⟨i0, hi0⟩
                    unfold pairSemE at hEu ⊢
                    have hlen_subR : (s.length : ℝ) = (sub.length : ℝ) + 1 := by exact_mod_cast hlen_sub
                    rw [hH_eq false, hH_eq true, hlen_subR]
                    simp only [List.length_singleton, Nat.cast_one, one_mul] at hEu ⊢
                    linarith
                  obtain ⟨hltS, hvalS⟩ := hcheckE s eS hrank_s hcS
                  obtain ⟨hltSub, hvalSub⟩ := hcheckE sub eSub hrank_sub hcSub
                  simp only [Φ, trieSum_addAt valE depth eSub.1 hltSub, trieSum_addAt valE depth eS.1 hltS,
                    hvalS, hvalSub, hE_eq]
                  push_cast; linarith
          | ind sign r1 r2 eST eS eT =>
            cases hs1 : spaceCheck p 6 r1 with
            | none => simp [hs1] at hst
            | some s =>
              cases hs2 : spaceCheck p 6 r2 with
              | none => simp [hs1, hs2] at hst
              | some t =>
                cases hs12 : spaceCheck p 6 (s ++ t) with
                | none => simp [hs1, hs2, hs12] at hst
                | some st =>
                  simp only [hs1, hs2, hs12] at hst
                  split_ifs at hst with hc
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hst
                    rcases hst with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                    obtain ⟨⟨⟨⟨_, hdisj⟩, hcST⟩, hcS⟩, hcT⟩ := hc
                    obtain ⟨_, _, hrank_s, _⟩ := spaceCheck_spec p hp r1 s hs1
                    obtain ⟨_, _, hrank_t, _⟩ := spaceCheck_spec p hp r2 t hs2
                    obtain ⟨_, hsp_st, hrank_st, hlen_st⟩ := spaceCheck_spec p hp (s ++ t) st hs12
                    obtain ⟨hltST, hvalST⟩ := hcheckE st eST hrank_st hcST
                    obtain ⟨hltS, hvalS⟩ := hcheckE s eS hrank_s hcS
                    obtain ⟨hltT, hvalT⟩ := hcheckE t eT hrank_t hcT
                    have hE_ind : pairSemE p ctx st = pairSemE p ctx s + pairSemE p ctx t := by
                      unfold pairSemE
                      have hlen_stR : (st.length : ℝ) = (s.length : ℝ) + (t.length : ℝ) := by
                        rw [hlen_st, List.length_append]; push_cast; rfl
                      rw [shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ st (s ++ t) hsp_st,
                          shannonH_evalSpace_eq_of_rowSpace_eq hp ht _ st (s ++ t) hsp_st,
                          shannonH_evalSpace_indep hp ht ctx false s t hdisj,
                          shannonH_evalSpace_indep hp ht ctx true s t hdisj,
                          hlen_stR]
                      ring
                    simp only [Φ, trieSum_addAt valE depth eT.1 hltT,
                      trieSum_addAt valE depth eS.1 hltS, trieSum_addAt valE depth eST.1 hltST,
                      hvalST, hvalS, hvalT, hE_ind]
                    push_cast; linarith
          | sh r x y eT eR eS eU =>
            cases hs0 : spaceCheck p 6 r with
            | none => simp [hs0] at hst
            | some s =>
              cases hst0 : spaceCheck p 6 (s ++ [x]) with
              | none => simp [hs0, hst0] at hst
              | some t =>
                cases hsr0 : spaceCheck p 6 (s ++ [y]) with
                | none => simp [hs0, hst0, hsr0] at hst
                | some rr =>
                  cases hsu0 : spaceCheck p 6 (s ++ [x, y]) with
                  | none => simp [hs0, hst0, hsr0, hsu0] at hst
                  | some u =>
                    simp only [hs0, hst0, hsr0, hsu0] at hst
                    split_ifs at hst with hc
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hst
                      rcases hst with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true] at hc
                      obtain ⟨⟨⟨hcT, hcR⟩, hcS⟩, hcU⟩ := hc
                      obtain ⟨_, _, hrank_s, _⟩ := spaceCheck_spec p hp r s hs0
                      obtain ⟨_, _, hrank_t, _⟩ := spaceCheck_spec p hp _ t hst0
                      obtain ⟨_, _, hrank_r, _⟩ := spaceCheck_spec p hp _ rr hsr0
                      obtain ⟨_, _, hrank_u, _⟩ := spaceCheck_spec p hp _ u hsu0
                      obtain ⟨hltT, hvalT⟩ := hcheckE t eT hrank_t hcT
                      obtain ⟨hltR, hvalR⟩ := hcheckE rr eR hrank_r hcR
                      obtain ⟨hltS, hvalS⟩ := hcheckE s eS hrank_s hcS
                      obtain ⟨hltU, hvalU⟩ := hcheckE u eU hrank_u hcU
                      have hsh_ge : 0 ≤ pairSemE p ctx t + pairSemE p ctx rr - pairSemE p ctx s - pairSemE p ctx u := by
                        rw [pair_sh_eq_condMutInfo hp ht ctx s t rr u x y hst0 hsr0 hsu0]
                        linarith [condMutInfo_nonneg ((pairZLaw ctx false).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z))),
                                  condMutInfo_nonneg ((pairZLaw ctx true).map (fun z => ((evalZVec (vecF p x) z, evalZVec (vecF p y) z), evalSpace p s z)))]
                      simp only [Φ, trieSum_addAt valE depth eU.1 hltU, trieSum_addAt valE depth eS.1 hltS,
                        trieSum_addAt valE depth eR.1 hltR, trieSum_addAt valE depth eT.1 hltT,
                        hvalT, hvalR, hvalS, hvalU]
                      have hrow : 0 ≤ ((wt : ℝ) * ((2 * bNum * (bNum + bDen) : ℤ) : ℝ)) *
                          (pairSemE p ctx t + pairSemE p ctx rr - pairSemE p ctx s - pairSemE p ctx u) :=
                        mul_nonneg (mul_nonneg (le_of_lt hwt_pos) (le_of_lt hscale_pos)) hsh_ge
                      push_cast at hrow ⊢; linarith
          | cond r x y sign eT eR eS eU qST qRU =>
            cases hs0 : spaceCheck p 6 r with
            | none => simp [hs0] at hst
            | some s =>
              cases hst0 : spaceCheck p 6 (s ++ [x]) with
              | none => simp [hs0, hst0] at hst
              | some t =>
                cases hsr0 : spaceCheck p 6 (s ++ [y]) with
                | none => simp [hs0, hst0, hsr0] at hst
                | some rr =>
                  cases hsu0 : spaceCheck p 6 (s ++ [x, y]) with
                  | none => simp [hs0, hst0, hsr0, hsu0] at hst
                  | some u =>
                    simp only [hs0, hst0, hsr0, hsu0] at hst
                    split_ifs at hst with hc
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hst
                      rcases hst with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                      obtain ⟨⟨⟨⟨⟨⟨hsign, hcT⟩, hcR⟩, hcS⟩, hcU⟩, hcQst⟩, hcQru⟩ := hc
                      obtain ⟨_, _, hrank_s, _⟩ := spaceCheck_spec p hp r s hs0
                      obtain ⟨_, hsp_t, hrank_t, hlen_t⟩ := spaceCheck_spec p hp _ t hst0
                      obtain ⟨_, hsp_r, hrank_r, hlen_r⟩ := spaceCheck_spec p hp _ rr hsr0
                      obtain ⟨_, hsp_u, hrank_u, hlen_u⟩ := spaceCheck_spec p hp _ u hsu0
                      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_t hlen_r hlen_u
                      have hst_sub : rowSpace p s ≤ rowSpace p t := by rw [hsp_t, rowSpace_append]; exact le_sup_left
                      have hru_sub : rowSpace p rr ≤ rowSpace p u := by
                        rw [hsp_r, hsp_u]; exact rowSpace_mono (fun z hz => by
                          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
                          rcases hz with hz | rfl
                          · exact rowSpace_subset_of_mem (List.mem_append_left _ hz)
                          · exact rowSpace_subset_of_mem (List.mem_append_right _ (by simp)))
                      obtain ⟨hltT, hvalT⟩ := hcheckE t eT hrank_t hcT
                      obtain ⟨hltR, hvalR⟩ := hcheckE rr eR hrank_r hcR
                      obtain ⟨hltS, hvalS⟩ := hcheckE s eS hrank_s hcS
                      obtain ⟨hltU, hvalU⟩ := hcheckE u eU hrank_u hcU
                      obtain ⟨hltQst, hvalQst⟩ := hcheckQ s t qST hrank_s hrank_t hst_sub hlen_t hcQst
                      obtain ⟨hltQru, hvalQru⟩ := hcheckQ rr u qRU hrank_r hrank_u hru_sub (by omega) hcQru
                      have hcond := abs_le.mp (pair_cond_ineq hp ht ctx s t rr u x y hrank_s hst0 hsr0 hsu0)
                      have hineq : 0 ≤ pairSemE p ctx t + pairSemE p ctx rr - pairSemE p ctx s - pairSemE p ctx u +
                          (sign : ℝ) * (pairSemQ p ctx s t - pairSemQ p ctx rr u) := by
                        rcases hsign with rfl | rfl <;> push_cast <;> linarith
                      simp only [Φ, trieSum_addAt valE depth eU.1 hltU, trieSum_addAt valE depth eS.1 hltS,
                        trieSum_addAt valE depth eR.1 hltR, trieSum_addAt valE depth eT.1 hltT,
                        trieSum_addAt valQ depth qRU.1 hltQru, trieSum_addAt valQ depth qST.1 hltQst,
                        hvalT, hvalR, hvalS, hvalU, hvalQst, hvalQru]
                      have hrow := mul_nonneg (mul_nonneg (le_of_lt hwt_pos) (le_of_lt hscale_pos)) hineq
                      push_cast at hrow ⊢; linarith
          | dist s0 x r0 y z eJ eS eT eR eU qST qRU =>
            by_cases hz : (z == 1 || z == p - 1) = true
            · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
              have hz' : z = 1 ∨ z = p - 1 := by simpa using hz
              cases hs0 : spaceCheck p 6 s0 with
              | none => simp [hs0] at hst
              | some s =>
                cases hr0 : spaceCheck p 6 r0 with
                | none => simp [hs0, hr0] at hst
                | some rr =>
                  cases hst0 : spaceCheck p 6 (s ++ [x]) with
                  | none => simp [hs0, hr0, hst0] at hst
                  | some t =>
                    cases hsu0 : spaceCheck p 6 (rr ++ [y]) with
                    | none => simp [hs0, hr0, hst0, hsu0] at hst
                    | some u =>
                      cases hsj0 : spaceCheck p 6 (s ++ rr ++ [vecAdd p 6 x (vecScale p 6 y z)]) with
                      | none =>
                        rw [hs0, hr0] at hst; dsimp only at hst
                        rw [hst0, hsu0, hsj0] at hst; simp at hst
                      | some j =>
                        rw [hs0, hr0] at hst; dsimp only at hst
                        rw [hst0, hsu0, hsj0] at hst; dsimp only at hst
                        split_ifs at hst with hc
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl⟩
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc
                          obtain ⟨⟨⟨⟨⟨⟨⟨hdisj, hcJ⟩, hcS⟩, hcT⟩, hcR⟩, hcU⟩, hcQst⟩, hcQru⟩ := hc
                          obtain ⟨_, _, hrank_s, _⟩ := spaceCheck_spec p hp s0 s hs0
                          obtain ⟨_, _, hrank_r, _⟩ := spaceCheck_spec p hp r0 rr hr0
                          obtain ⟨_, hsp_t, hrank_t, hlen_t⟩ := spaceCheck_spec p hp _ t hst0
                          obtain ⟨_, hsp_u, hrank_u, hlen_u⟩ := spaceCheck_spec p hp _ u hsu0
                          obtain ⟨_, _, hrank_j, _⟩ := spaceCheck_spec p hp _ j hsj0
                          simp only [List.length_append, List.length_singleton] at hlen_t hlen_u
                          have hst_sub : rowSpace p s ≤ rowSpace p t := by rw [hsp_t, rowSpace_append]; exact le_sup_left
                          have hru_sub : rowSpace p rr ≤ rowSpace p u := by rw [hsp_u, rowSpace_append]; exact le_sup_left
                          obtain ⟨hltJ, hvalJ⟩ := hcheckE j eJ hrank_j hcJ
                          obtain ⟨hltS, hvalS⟩ := hcheckE s eS hrank_s hcS
                          obtain ⟨hltT, hvalT⟩ := hcheckE t eT hrank_t hcT
                          obtain ⟨hltR, hvalR⟩ := hcheckE rr eR hrank_r hcR
                          obtain ⟨hltU, hvalU⟩ := hcheckE u eU hrank_u hcU
                          obtain ⟨hltQst, hvalQst⟩ := hcheckQ s t qST hrank_s hrank_t hst_sub hlen_t hcQst
                          obtain ⟨hltQru, hvalQru⟩ := hcheckQ rr u qRU hrank_r hrank_u hru_sub hlen_u hcQru
                          have hdist := pair_dist_ineq hp ht ctx s t rr u j x y z hz' hrank_s hrank_r hst0 hsu0 hsj0 hdisj
                          -- Multiply hdist by wt * 2 * bDen * (bNum + bDen) > 0!
                          have hfac_pos : (0 : ℝ) < (wt : ℝ) * (2 * (bDen : ℝ) * ((bNum : ℝ) + (bDen : ℝ))) := by
                            positivity
                          have hrow := mul_nonneg (le_of_lt hfac_pos) hdist
                          have hident : (wt : ℝ) * (2 * (bDen : ℝ) * ((bNum : ℝ) + (bDen : ℝ))) *
                              (b * (2 * pairSemE p ctx j - pairSemE p ctx s - pairSemE p ctx t -
                                pairSemE p ctx rr - pairSemE p ctx u - 2 * ctx.D) +
                               pairSemQ p ctx s t + pairSemQ p ctx rr u) =
                              ((wt * (2 * (2 * bNum * (bNum + bDen))) : ℤ) : ℝ) * pairSemE p ctx j +
                              ((wt * -(2 * bNum * (bNum + bDen)) : ℤ) : ℝ) * pairSemE p ctx s +
                              ((wt * -(2 * bNum * (bNum + bDen)) : ℤ) : ℝ) * pairSemE p ctx t +
                              ((wt * -(2 * bNum * (bNum + bDen)) : ℤ) : ℝ) * pairSemE p ctx rr +
                              ((wt * -(2 * bNum * (bNum + bDen)) : ℤ) : ℝ) * pairSemE p ctx u +
                              ((wt * (-2 * (2 * bNum * (bNum + bDen))) : ℤ) : ℝ) * ctx.D +
                              ((wt * (2 * bDen * (bNum + bDen)) : ℤ) : ℝ) * pairSemQ p ctx s t +
                              ((wt * (2 * bDen * (bNum + bDen)) : ℤ) : ℝ) * pairSemQ p ctx rr u := by
                            push_cast; rw [hbr]; ring
                          simp only [Φ, trieSum_addAt valE depth oidOne hOneLt,
                            trieSum_addAt valE depth eU.1 hltU, trieSum_addAt valE depth eR.1 hltR,
                            trieSum_addAt valE depth eT.1 hltT, trieSum_addAt valE depth eS.1 hltS,
                            trieSum_addAt valE depth eJ.1 hltJ,
                            trieSum_addAt valQ depth qRU.1 hltQru, trieSum_addAt valQ depth qST.1 hltQst,
                            hvalJ, hvalS, hvalT, hvalR, hvalU, hvalOne, hvalQst, hvalQru]
                          linarith
            · simp [hz] at hst
          | move s0 t0 v0 r0 flag eV eR eS eU eT qVU qRU qSV qSR =>
            cases hs0 : spaceCheck p 6 s0 with
            | none => simp [hs0] at hst
            | some s =>
              cases ht0 : spaceCheck p 6 t0 with
              | none => simp [hs0, ht0] at hst
              | some t =>
                cases hv0 : spaceCheck p 6 v0 with
                | none => simp [hs0, ht0, hv0] at hst
                | some vv =>
                  cases hr0 : spaceCheck p 6 r0 with
                  | none => simp [hs0, ht0, hv0, hr0] at hst
                  | some rr =>
                    cases hu0 : rref p 6 (vv ++ rr) with
                    | none => simp [hs0, ht0, hv0, hr0, hu0] at hst
                    | some u =>
                      simp only [hs0, ht0, hv0, hr0, hu0] at hst
                      split at hst
                      next hc =>
                        simp only [Option.some.injEq, Prod.mk.injEq] at hst
                        rcases hst with ⟨rfl, rfl⟩
                        simp only [Bool.and_eq_true, beq_iff_eq] at hc
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdu, hdt⟩, hdv⟩, hdr⟩, htv⟩, htrr⟩, hst_r⟩, hsv_r⟩, hsr_r⟩,
                          hcV⟩, hcR⟩, hcS⟩, hcU⟩, hcT⟩, hcQvu⟩, hcQru⟩, hcQsv⟩, hcQsr⟩ := hc
                        obtain ⟨_, _, hrank_s, _⟩ := spaceCheck_spec p hp s0 s hs0
                        obtain ⟨_, _, hrank_t, _⟩ := spaceCheck_spec p hp t0 t ht0
                        obtain ⟨_, _, hrank_v, _⟩ := spaceCheck_spec p hp v0 vv hv0
                        obtain ⟨_, _, hrank_r, _⟩ := spaceCheck_spec p hp r0 rr hr0
                        obtain ⟨hsp_u, hrank_u, _⟩ := rref_spec p hp (vv ++ rr) u hu0
                        have hsv_sub : rowSpace p s ≤ rowSpace p vv := by
                          rw [(rref_spec p hp _ vv hsv_r).1, rowSpace_append]; exact le_sup_left
                        have hsr_sub : rowSpace p s ≤ rowSpace p rr := by
                          rw [(rref_spec p hp _ rr hsr_r).1, rowSpace_append]; exact le_sup_left
                        have hvu_sub : rowSpace p vv ≤ rowSpace p u := by rw [hsp_u, rowSpace_append]; exact le_sup_left
                        have hru_sub : rowSpace p rr ≤ rowSpace p u := by rw [hsp_u, rowSpace_append]; exact le_sup_right
                        obtain ⟨hltV, hvalV⟩ := hcheckE vv eV hrank_v hcV
                        obtain ⟨hltR, hvalR⟩ := hcheckE rr eR hrank_r hcR
                        obtain ⟨hltS, hvalS⟩ := hcheckE s eS hrank_s hcS
                        obtain ⟨hltU, hvalU⟩ := hcheckE u eU hrank_u hcU
                        obtain ⟨hltT, hvalT⟩ := hcheckE t eT hrank_t hcT
                        obtain ⟨hltQvu, hvalQvu⟩ := hcheckQ vv u qVU hrank_v hrank_u hvu_sub (by omega) hcQvu
                        obtain ⟨hltQru, hvalQru⟩ := hcheckQ rr u qRU hrank_r hrank_u hru_sub (by omega) hcQru
                        obtain ⟨hltQsv, hvalQsv⟩ := hcheckQ s vv qSV hrank_s hrank_v hsv_sub hdv hcQsv
                        obtain ⟨hltQsr, hvalQsr⟩ := hcheckQ s rr qSR hrank_s hrank_r hsr_sub hdr hcQsr
                        have hmove := pair_move_ineq hp ht ctx s t vv rr u flag
                          hrank_s hrank_t hrank_v hrank_r hu0 hdu hdt hdv hdr htv htrr hst_r hsv_r hsr_r
                        dsimp only at hmove
                        have hfac_pos : (0 : ℝ) < (wt : ℝ) * ((2 * bNum * (bNum + bDen) : ℤ) : ℝ) :=
                          mul_pos hwt_pos hscale_pos
                        have hrow := mul_nonneg (le_of_lt hfac_pos) hmove
                        have hb1_ne : b + 1 ≠ 0 := by linarith
                        cases flag
                        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, sub_zero, zero_mul, zero_div, one_mul] at hrow ⊢
                          simp only [Φ, trieSum_addAt valE depth oidOne hOneLt,
                            trieSum_addAt valE depth eT.1 hltT, trieSum_addAt valE depth eU.1 hltU,
                            trieSum_addAt valE depth eS.1 hltS, trieSum_addAt valE depth eR.1 hltR,
                            trieSum_addAt valE depth eV.1 hltV,
                            trieSum_addAt valQ depth qRU.1 hltQru, trieSum_addAt valQ depth qVU.1 hltQvu,
                            hvalV, hvalR, hvalS, hvalU, hvalT, hvalOne, hvalQvu, hvalQru]
                          have hident : (wt : ℝ) * ((2 * bNum * (bNum + bDen) : ℤ) : ℝ) *
                              (2 * (pairSemE p ctx vv + pairSemE p ctx rr) -
                               3 * (pairSemE p ctx s + pairSemE p ctx u) +
                               2 * pairSemE p ctx t - ctx.D +
                               (pairSemQ p ctx vv u + pairSemQ p ctx rr u) / (2 * b)) =
                              ((wt * (2 * (2 * bNum * (bNum + bDen))) : ℤ) : ℝ) * pairSemE p ctx vv +
                              ((wt * (2 * (2 * bNum * (bNum + bDen))) : ℤ) : ℝ) * pairSemE p ctx rr +
                              ((wt * (-3 * (2 * bNum * (bNum + bDen))) : ℤ) : ℝ) * pairSemE p ctx s +
                              ((wt * (-3 * (2 * bNum * (bNum + bDen))) : ℤ) : ℝ) * pairSemE p ctx u +
                              ((wt * (2 * (2 * bNum * (bNum + bDen))) : ℤ) : ℝ) * pairSemE p ctx t +
                              ((wt * -(2 * bNum * (bNum + bDen)) : ℤ) : ℝ) * ctx.D +
                              ((wt * (bDen * (bNum + bDen)) : ℤ) : ℝ) * pairSemQ p ctx vv u +
                              ((wt * (bDen * (bNum + bDen)) : ℤ) : ℝ) * pairSemQ p ctx rr u := by
                            push_cast; rw [hbr]; field_simp [ne_of_gt hb_pos]; ring
                          linarith
                        · simp only [↓reduceIte] at hrow ⊢
                          simp only [Φ, trieSum_addAt valE depth oidOne hOneLt,
                            trieSum_addAt valE depth eT.1 hltT, trieSum_addAt valE depth eU.1 hltU,
                            trieSum_addAt valE depth eS.1 hltS, trieSum_addAt valE depth eR.1 hltR,
                            trieSum_addAt valE depth eV.1 hltV,
                            trieSum_addAt valQ depth qSR.1 hltQsr, trieSum_addAt valQ depth qSV.1 hltQsv,
                            trieSum_addAt valQ depth qRU.1 hltQru, trieSum_addAt valQ depth qVU.1 hltQvu,
                            hvalV, hvalR, hvalS, hvalU, hvalT, hvalOne, hvalQvu, hvalQru, hvalQsv, hvalQsr]
                          have hident : (wt : ℝ) * ((2 * bNum * (bNum + bDen) : ℤ) : ℝ) *
                              ((2 + 2 * (b / (b + 1))) * (pairSemE p ctx vv + pairSemE p ctx rr) -
                               (3 + 4 * (b / (b + 1))) * (pairSemE p ctx s + pairSemE p ctx u) +
                               (2 + 4 * (b / (b + 1))) * pairSemE p ctx t - (1 + b / (b + 1)) * ctx.D +
                               (pairSemQ p ctx vv u + pairSemQ p ctx rr u) / (2 * b) +
                               b / (b + 1) * (pairSemQ p ctx s vv + pairSemQ p ctx s rr) / (2 * b)) =
                              ((wt * (2 * (2 * bNum * (bNum + bDen)) + 2 * (2 * bNum * bNum)) : ℤ) : ℝ) * pairSemE p ctx vv +
                              ((wt * (2 * (2 * bNum * (bNum + bDen)) + 2 * (2 * bNum * bNum)) : ℤ) : ℝ) * pairSemE p ctx rr +
                              ((wt * (-3 * (2 * bNum * (bNum + bDen)) - 4 * (2 * bNum * bNum)) : ℤ) : ℝ) * pairSemE p ctx s +
                              ((wt * (-3 * (2 * bNum * (bNum + bDen)) - 4 * (2 * bNum * bNum)) : ℤ) : ℝ) * pairSemE p ctx u +
                              ((wt * (2 * (2 * bNum * (bNum + bDen)) + 4 * (2 * bNum * bNum)) : ℤ) : ℝ) * pairSemE p ctx t +
                              ((wt * (-(2 * bNum * (bNum + bDen)) - (2 * bNum * bNum)) : ℤ) : ℝ) * ctx.D +
                              ((wt * (bDen * (bNum + bDen)) : ℤ) : ℝ) * pairSemQ p ctx vv u +
                              ((wt * (bDen * (bNum + bDen)) : ℤ) : ℝ) * pairSemQ p ctx rr u +
                              ((wt * (bDen * bNum) : ℤ) : ℝ) * pairSemQ p ctx s vv +
                              ((wt * (bDen * bNum) : ℤ) : ℝ) * pairSemQ p ctx s rr := by
                            push_cast; rw [hbr]; field_simp [ne_of_gt hb_pos, hb1_ne]; ring
                          linarith
                      next => simp at hst
      -- Combine monotonicity with the certified cancellation!
      have hge0 : 0 ≤ Φ (eAcc, qAcc) :=
        RowTree.reduceMerge_mono _ (.empty, .empty) _ Φ
          (by simp [Φ, trieSum_empty])
          (fun a b => by simp only [Φ, pairAccMerge, trieSum_merge]; ring)
          hStep rows (eAcc, qAcc) hred
      have hΦ_eq : Φ (eAcc, qAcc) = (BitTrie.getD depth oidOne 0 eAcc : ℝ) * ctx.D := by
        simp only [Φ, trieSum_eq_zero_of_allZero valQ depth qAcc hqZero, add_zero,
          trieSum_allZeroExcept valE depth oidEmpty oidOne eAcc hEmptyLt hOneLt hne heExcept,
          hvalEmpty, hvalOne, mul_zero, zero_add]
      rw [hΦ_eq] at hge0
      have hneg : (BitTrie.getD depth oidOne 0 eAcc : ℝ) < 0 := Int.cast_lt_zero.mpr honeNeg
      have hDpos : 0 < ctx.D := ctx.D_pos
      nlinarith
  · simp [hinit] at hcert

/-- **Proposition 3.1(i)**: Characteristic-three six-variable pair cap `133 / 10 = 13.3` (`CERT3`). -/
theorem cert3_pairCap : IsPairCap 3 (133 / 10) := by
  have h := verifyPairCert_sound 3 10 (Or.inr rfl) 133 10 (by norm_num) (by norm_num)
    cert3EReps cert3QReps cert3OidEmpty cert3OidOne (by decide) (by decide) cert3Rows cert3_verified
  simpa using h

/-- Characteristic-three diagonal difference and sum caps `133 / 10`. -/
theorem cert3_diff_and_sumCap : IsDiffCap 3 (133 / 10) ∧ IsSumCap 3 (133 / 10) :=
  cert3_pairCap.to_diff_and_sum

/-- Characteristic-three one-law entropic PFR bound `d(X, U_H) ≤ (153 / 20) * d(X, X)`. -/
theorem cert3_one_law {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion 3 G)
    (X : FinLaw G) :
    ∃ H : AddSubgroup G, ruzsaDiff X (FinLaw.uniformSubgroup H) ≤ (153 / 20) * ruzsaDiff X X := by
  obtain ⟨H, hH⟩ := one_law_of_diffCap cert3_diff_and_sumCap.1 ht X
  exact ⟨H, by linarith⟩

/-- Characteristic-three two-law entropic PFR bound `d(X, U_H) + d(Y, U_H) ≤ (163 / 10) * d(X, Y)`. -/
theorem cert3_two_law {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion 3 G)
    (X Y : FinLaw G) :
    ∃ H : AddSubgroup G,
      ruzsaDiff X (FinLaw.uniformSubgroup H) + ruzsaDiff Y (FinLaw.uniformSubgroup H) ≤
        (163 / 10) * ruzsaDiff X Y := by
  obtain ⟨H, hH⟩ := two_law_of_pairCap cert3_pairCap ht X Y
  exact ⟨H, by linarith⟩

/-- **Proposition 3.1(ii)**: Characteristic-two six-variable pair cap `131 / 20 = 6.55` (`CERT2`). -/
theorem cert2_pairCap : IsPairCap 2 (131 / 20) := by
  have h := verifyPairCert_sound 2 7 (Or.inl rfl) 131 20 (by norm_num) (by norm_num)
    cert2EReps cert2QReps cert2OidEmpty cert2OidOne (by decide) (by decide) cert2Rows cert2_verified
  simpa using h

end PairSemantics

end PairCertSoundness


end PFRShear
