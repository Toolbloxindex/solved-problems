module

public import DAdderioDyck.Graphs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Compositions, Partitions, Permutation Statistics, and Graph-Inversion Polynomials

This module implements Section 2.2 of the manuscript:
- `Composition n` and `Partition n` with `cset`, `rev`, `lambdaOf`, `zComp`, and the bijection
  `Composition n ≃ Finset (Fin (n - 1))` (for `n ≥ 1`), giving `Fintype` instances;
- Proper colorings, `edgeSet`, `invSetColor`, `coInvSetColor`, `invSetTilde`, `invTilde`,
  `desG`, `desTilde`, and Equation (2.1) (`invSetTilde_eq_sdiff_coInvSet`);
- Segment unimodality (`IsUnimodalSeg`), segment admissibility (`IsAdmissibleSeg`),
  admissible permutations `NSet G α`, and graph-inversion polynomials `NPoly G α : Polynomial ℤ`.
-/

@[expose] public section

namespace DAdderioDyck

/-! ## Compositions and Partitions -/

/-- A composition of `n` is a list of positive integers summing to `n`. -/
structure Composition (n : ℕ) where
  parts : List ℕ
  pos : ∀ a ∈ parts, 0 < a
  sum_eq : parts.sum = n

@[ext]
theorem Composition.ext {n : ℕ} {a b : Composition n} (h : a.parts = b.parts) : a = b :=
  @Composition.casesOn n (fun a => a.parts = b.parts → a = b) a
    (fun p1 h1 s1 =>
      @Composition.casesOn n (fun b => p1 = b.parts → Composition.mk p1 h1 s1 = b) b
        (fun p2 h2 s2 h =>
          @Eq.rec (List ℕ) p1
            (fun p2 _ => ∀ (h2 : ∀ a ∈ p2, 0 < a) (s2 : p2.sum = n),
              Composition.mk p1 h1 s1 = Composition.mk p2 h2 s2)
            (fun _ _ => rfl) p2 h h2 s2)) h

instance {n : ℕ} : DecidableEq (Composition n) :=
  fun a b => decidable_of_iff (a.parts = b.parts) ⟨fun h => Composition.ext h, congrArg _⟩

namespace Composition

/-- Length (number of parts) of a composition. -/
def length {n : ℕ} (α : Composition n) : ℕ := α.parts.length

/-- Reversal `α^r` of a composition. -/
def rev {n : ℕ} (α : Composition n) : Composition n where
  parts := α.parts.reverse
  pos a ha := α.pos a (List.mem_reverse.mp ha)
  sum_eq := by rw [List.sum_reverse, α.sum_eq]

@[simp]
lemma rev_parts {n : ℕ} (α : Composition n) : α.rev.parts = α.parts.reverse := rfl

@[simp]
lemma rev_rev {n : ℕ} (α : Composition n) : α.rev.rev = α := by
  ext; simp [rev]

@[simp]
lemma rev_length {n : ℕ} (α : Composition n) : α.rev.length = α.length :=
  List.length_reverse

/-- The sorted partition `λ(α)` obtained by sorting parts into weakly decreasing order. -/
def lambdaOf {n : ℕ} (α : Composition n) : Composition n where
  parts := α.parts.mergeSort (· ≥ ·)
  pos a ha := α.pos a ((List.mergeSort_perm α.parts (· ≥ ·)).subset ha)
  sum_eq := (List.mergeSort_perm α.parts (· ≥ ·)).sum_eq.trans α.sum_eq

lemma lambdaOf_perm {n : ℕ} (α : Composition n) : α.lambdaOf.parts.Perm α.parts :=
  List.mergeSort_perm α.parts (· ≥ ·)

lemma lambdaOf_sorted {n : ℕ} (α : Composition n) : α.lambdaOf.parts.Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (a ≥ b))
    (fun a b c h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2 ⊢
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
    α.parts
  exact h.imp (fun {a b} hab => by simpa only [decide_eq_true_eq] using hab)

lemma lambdaOf_eq_of_perm {n : ℕ} {α β : Composition n} (h : α.parts.Perm β.parts) :
    α.lambdaOf = β.lambdaOf := by
  apply Composition.ext
  have hp : α.lambdaOf.parts.Perm β.lambdaOf.parts :=
    (lambdaOf_perm α).trans (h.trans (lambdaOf_perm β).symm)
  exact List.Perm.eq_of_pairwise' (lambdaOf_sorted α) (lambdaOf_sorted β) hp

lemma lambdaOf_idem {n : ℕ} (α : Composition n) : α.lambdaOf.lambdaOf = α.lambdaOf :=
  lambdaOf_eq_of_perm (lambdaOf_perm α)

lemma lambdaOf_rev {n : ℕ} (α : Composition n) : α.rev.lambdaOf = α.lambdaOf :=
  lambdaOf_eq_of_perm (List.reverse_perm α.parts)

lemma lambdaOf_eq_iff_perm {n : ℕ} {α β : Composition n} :
    α.lambdaOf = β.lambdaOf ↔ α.parts.Perm β.parts := by
  constructor
  · intro h
    have h' : α.lambdaOf.parts = β.lambdaOf.parts := congrArg Composition.parts h
    exact (lambdaOf_perm α).symm.trans (h' ▸ lambdaOf_perm β)
  · exact lambdaOf_eq_of_perm

/-- The single-part composition `(n)` for `n ≥ 1`. -/
def single {n : ℕ} (hn : 0 < n) : Composition n where
  parts := [n]
  pos a ha := by simp only [List.mem_singleton] at ha; omega
  sum_eq := by simp

/-- Start offset (0-indexed) of the `t`-th block of `α`. -/
def blockStart {n : ℕ} (α : Composition n) (t : ℕ) : ℕ :=
  (α.parts.take t).sum

/-- End offset (0-indexed, exclusive) of the `t`-th block of `α`. -/
def blockEnd {n : ℕ} (α : Composition n) (t : ℕ) : ℕ :=
  (α.parts.take (t + 1)).sum

lemma blockStart_zero {n : ℕ} (α : Composition n) : α.blockStart 0 = 0 := by
  simp [blockStart]

lemma blockEnd_eq_add {n : ℕ} (α : Composition n) {t : ℕ} (ht : t < α.parts.length) :
    α.blockEnd t = α.blockStart t + α.parts[t] := by
  simp only [blockStart, blockEnd, List.take_add_one, List.getElem?_eq_getElem ht,
    Option.toList_some, List.sum_append, List.sum_singleton]

lemma blockStart_succ {n : ℕ} (α : Composition n) (t : ℕ) :
    α.blockStart (t + 1) = α.blockEnd t := rfl

lemma blockStart_le_blockEnd {n : ℕ} (α : Composition n) (t : ℕ) :
    α.blockStart t ≤ α.blockEnd t := by
  by_cases ht : t < α.parts.length
  · rw [blockEnd_eq_add α ht]; omega
  · simp only [blockStart, blockEnd, List.take_of_length_le (by omega : α.parts.length ≤ t),
      List.take_of_length_le (by omega : α.parts.length ≤ t + 1), le_refl]

lemma blockStart_lt_blockEnd {n : ℕ} (α : Composition n) {t : ℕ} (ht : t < α.parts.length) :
    α.blockStart t < α.blockEnd t := by
  rw [blockEnd_eq_add α ht]
  have := α.pos α.parts[t] (List.getElem_mem ht)
  omega

lemma blockStart_mono {n : ℕ} (α : Composition n) : Monotone α.blockStart := by
  intro a b hab
  simp only [blockStart]
  have htake : α.parts.take b = α.parts.take a ++ (α.parts.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' hab]
  rw [htake, List.sum_append]
  omega

lemma blockEnd_le_n {n : ℕ} (α : Composition n) (t : ℕ) : α.blockEnd t ≤ n := by
  calc α.blockEnd t = (α.parts.take (t + 1)).sum := rfl
    _ ≤ (α.parts.take (t + 1)).sum + (α.parts.drop (t + 1)).sum := Nat.le_add_right _ _
    _ = α.parts.sum := by rw [← List.sum_append, List.take_append_drop]
    _ = n := α.sum_eq

lemma blockStart_le_n {n : ℕ} (α : Composition n) (t : ℕ) : α.blockStart t ≤ n :=
  le_trans (α.blockStart_le_blockEnd t) (α.blockEnd_le_n t)

lemma blockEnd_last {n : ℕ} (α : Composition n) (h : 0 < α.parts.length) :
    α.blockEnd (α.parts.length - 1) = n := by
  simp only [blockEnd, Nat.sub_add_cancel h, List.take_length, α.sum_eq]

lemma blockStart_length {n : ℕ} (α : Composition n) : α.blockStart α.parts.length = n := by
  simp only [blockStart, List.take_length, α.sum_eq]

lemma blockEnd_lt_of_lt_last {n : ℕ} (α : Composition n) {t : ℕ} (ht : t + 1 < α.parts.length) :
    α.blockEnd t < n := by
  have h1 : α.blockEnd t = α.blockStart (t + 1) := rfl
  have h2 : α.blockStart (t + 1) < α.blockEnd (t + 1) := α.blockStart_lt_blockEnd ht
  exact lt_of_lt_of_le (h1 ▸ h2) (α.blockEnd_le_n (t + 1))

lemma blockEnd_strictMono_lt {n : ℕ} (α : Composition n) {t1 t2 : ℕ}
    (h12 : t1 < t2) (ht2 : t2 < α.parts.length) :
    α.blockEnd t1 < α.blockEnd t2 := by
  have h1 : α.blockEnd t1 ≤ α.blockStart t2 := α.blockStart_mono h12
  exact lt_of_le_of_lt h1 (α.blockStart_lt_blockEnd ht2)

/-- Every index `i < n` lies in a unique block `[blockStart α t, blockEnd α t)`. -/
lemma exists_unique_block {n : ℕ} (α : Composition n) {i : ℕ} (hi : i < n) :
    ∃! t : Fin α.parts.length, α.blockStart t.val ≤ i ∧ i < α.blockEnd t.val := by
  -- Existence by induction on the list `parts`
  have hex : ∃ t : Fin α.parts.length, α.blockStart t.val ≤ i ∧ i < α.blockEnd t.val := by
    suffices ∀ (l : List ℕ) (k : ℕ), k < l.sum →
        ∃ t : Fin l.length, (l.take t.val).sum ≤ k ∧ k < (l.take (t.val + 1)).sum by
      exact this α.parts i (α.sum_eq.symm ▸ hi)
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a rest ih =>
      intro k hk
      by_cases hka : k < a
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, by simp [hka]⟩
      · have hk' : k - a < rest.sum := by simp only [List.sum_cons] at hk; omega
        obtain ⟨t, ht1, ht2⟩ := ih (k - a) hk'
        refine ⟨⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.sum_cons]; omega
        · simp only [List.take_succ_cons, List.sum_cons]; omega
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ht, ?_⟩
  intro t' ht'
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := α.blockStart_mono (Nat.succ_le_of_lt hlt)
    exact absurd ht'.2 (not_lt_of_ge (le_trans this ht.1))
  · have := α.blockStart_mono (Nat.succ_le_of_lt hgt)
    exact absurd ht.2 (not_lt_of_ge (le_trans this ht'.1))

/-- The cut set `cset(α) ⊆ Fin (n - 1)` of a composition `α` (0-indexed: `i ∈ cset α` means
there is a block boundary right after index `i`, i.e., `blockEnd α t = i + 1`). -/
def cset {n : ℕ} (α : Composition n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun i : Fin (n - 1) => ∃ t : Fin α.parts.length, α.blockEnd t.val = i.val + 1)

lemma mem_cset_iff {n : ℕ} (α : Composition n) (i : Fin (n - 1)) :
    i ∈ α.cset ↔ ∃ t : Fin α.parts.length, α.blockEnd t.val = i.val + 1 := by
  simp [cset]

lemma not_mem_cset_iff_in_block {n : ℕ} (α : Composition n) (i : Fin (n - 1)) :
    i ∉ α.cset ↔ ∃ t : Fin α.parts.length, α.blockStart t.val ≤ i.val ∧ i.val + 1 < α.blockEnd t.val := by
  have hi_lt : i.val < n := by omega
  obtain ⟨t, ⟨hts, hte⟩, huniq⟩ := α.exists_unique_block hi_lt
  constructor
  · intro hnot
    refine ⟨t, hts, ?_⟩
    by_contra hge
    have heq : α.blockEnd t.val = i.val + 1 := by omega
    exact hnot ((α.mem_cset_iff i).mpr ⟨t, heq⟩)
  · rintro ⟨t', ht's, ht'e⟩ hmem
    obtain ⟨u, hu⟩ := (α.mem_cset_iff i).mp hmem
    have hu_in : α.blockStart u.val ≤ i.val ∧ i.val < α.blockEnd u.val := by
      have := α.blockStart_lt_blockEnd u.isLt
      omega
    have ht'_in : α.blockStart t'.val ≤ i.val ∧ i.val < α.blockEnd t'.val := ⟨ht's, by omega⟩
    have hut : u = t := huniq u hu_in
    have ht't : t' = t := huniq t' ht'_in
    subst hut; subst ht't
    omega

/-- Reconstruct a list of positive gaps from a strictly sorted list of cut points in `1..n-1`
followed by `n`. -/
def diffsFrom (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - prev) :: diffsFrom x xs

lemma diffsFrom_pos (prev : ℕ) (xs : List ℕ)
    (hchain : List.IsChain (· < ·) (prev :: xs)) :
    ∀ a ∈ diffsFrom prev xs, 0 < a := by
  induction xs generalizing prev with
  | nil => simp [diffsFrom]
  | cons x rest ih =>
    simp only [List.isChain_cons_cons] at hchain
    intro a ha
    simp only [diffsFrom, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · omega
    · exact ih x hchain.2 a hmem

lemma diffsFrom_sum (prev : ℕ) (xs : List ℕ) (hne : xs ≠ [])
    (hchain : List.IsChain (· < ·) (prev :: xs)) :
    (diffsFrom prev xs).sum = xs.getLast hne - prev := by
  induction xs generalizing prev with
  | nil => contradiction
  | cons x rest ih =>
    simp only [List.isChain_cons_cons] at hchain
    cases rest with
    | nil => simp [diffsFrom]
    | cons y ys =>
      have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
      simp only [diffsFrom, List.sum_cons]
      have hsub := ih x hne' hchain.2
      simp only [diffsFrom, List.sum_cons] at hsub
      have hlast : (x :: y :: ys).getLast hne = (y :: ys).getLast hne' := rfl
      have hle : x ≤ (y :: ys).getLast hne' := by
        have hp : (x :: y :: ys).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hchain.2
        exact le_of_lt (List.rel_of_pairwise_cons hp (List.getLast_mem hne'))
      rw [hlast]
      omega

/-- Prefix sums of `diffsFrom prev xs` recover `xs` when `prev :: xs` is strictly increasing. -/
lemma take_sum_diffsFrom (prev : ℕ) (xs : List ℕ)
    (hchain : List.IsChain (· < ·) (prev :: xs)) (k : ℕ) (hk : k < xs.length) :
    prev + ((diffsFrom prev xs).take (k + 1)).sum = xs[k] := by
  induction xs generalizing prev k with
  | nil => simp at hk
  | cons x rest ih =>
    simp only [List.isChain_cons_cons] at hchain
    cases k with
    | zero =>
      simp only [diffsFrom, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
        List.getElem_cons_zero]
      omega
    | succ k' =>
      simp only [diffsFrom, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      have hrec := ih x hchain.2 k' (Nat.lt_of_succ_lt_succ hk)
      omega

lemma diffsFrom_length (prev : ℕ) (xs : List ℕ) : (diffsFrom prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons _ rest ih => simp [diffsFrom, ih]

lemma sort_pairwise_lt {α : Type*} [LinearOrder α] (S : Finset α) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)

/-- Build a composition of `n` (`n > 0`) from its cut set `S : Finset (Fin (n - 1))`. -/
def ofSet {n : ℕ} (hn : 0 < n) (S : Finset (Fin (n - 1))) : Composition n :=
  let pts : List ℕ := (S.sort (· ≤ ·)).map (fun i => i.val + 1) ++ [n]
  have hchain : List.IsChain (· < ·) (0 :: pts) := by
    have hsort : (S.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt S
    have hmap : ((S.sort (· ≤ ·)).map (fun i => i.val + 1)).Pairwise (· < ·) :=
      hsort.map _ (fun _ _ h => Nat.succ_lt_succ h)
    have hpts : pts.Pairwise (· < ·) := by
      simp only [pts, List.pairwise_append, List.pairwise_singleton, true_and]
      refine ⟨hmap, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [List.mem_map] at ha
      rcases ha with ⟨i, _, rfl⟩
      omega
    have h0pts : (0 :: pts).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      refine ⟨?_, hpts⟩
      intro a ha
      simp only [pts, List.mem_append, List.mem_map, List.mem_singleton] at ha
      rcases ha with ⟨i, _, rfl⟩ | rfl
      · exact Nat.succ_pos _
      · exact hn
    exact List.isChain_iff_pairwise.mpr h0pts
  { parts := diffsFrom 0 pts
    pos := diffsFrom_pos 0 pts hchain
    sum_eq := by
      have hne : pts ≠ [] := by simp [pts]
      have hsum := diffsFrom_sum 0 pts hne hchain
      have hlast : pts.getLast hne = n := List.getLast_append_singleton _
      rw [hsum, hlast, Nat.sub_zero] }

lemma cset_ofSet {n : ℕ} (hn : 0 < n) (S : Finset (Fin (n - 1))) :
    (ofSet hn S).cset = S := by
  ext i
  rw [mem_cset_iff]
  set pts : List ℕ := (S.sort (· ≤ ·)).map (fun j => j.val + 1) ++ [n]
  have hchain : List.IsChain (· < ·) (0 :: pts) := by
    have hsort : (S.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt S
    have hmap : ((S.sort (· ≤ ·)).map (fun j => j.val + 1)).Pairwise (· < ·) :=
      hsort.map _ (fun _ _ h => Nat.succ_lt_succ h)
    have hpts : pts.Pairwise (· < ·) := by
      simp only [pts, List.pairwise_append, List.pairwise_singleton, true_and]
      refine ⟨hmap, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb; subst hb
      simp only [List.mem_map] at ha
      rcases ha with ⟨j, _, rfl⟩; omega
    have h0pts : (0 :: pts).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      refine ⟨?_, hpts⟩
      intro a ha
      simp only [pts, List.mem_append, List.mem_map, List.mem_singleton] at ha
      rcases ha with ⟨j, _, rfl⟩ | rfl
      · exact Nat.succ_pos _
      · exact hn
    exact List.isChain_iff_pairwise.mpr h0pts
  have hlen : (ofSet hn S).parts.length = pts.length := diffsFrom_length 0 pts
  constructor
  · rintro ⟨t, ht⟩
    have ht' : t.val < pts.length := hlen ▸ t.isLt
    have hval := take_sum_diffsFrom 0 pts hchain t.val ht'
    simp only [Nat.zero_add] at hval
    have hpt : pts[t.val]'ht' = i.val + 1 := hval.symm.trans ht
    have hmem : i.val + 1 ∈ pts := hpt ▸ List.getElem_mem ht'
    simp only [pts, List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩ | hbad
    · have hij : j = i := Fin.ext (by omega)
      subst hij
      exact (Finset.mem_sort (· ≤ ·)).mp hj
    · omega
  · intro hiS
    have hmem : i.val + 1 ∈ pts := by
      simp only [pts, List.mem_append, List.mem_map]
      exact Or.inl ⟨i, (Finset.mem_sort (· ≤ ·)).mpr hiS, rfl⟩
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨k, hlen.symm ▸ hk⟩, ?_⟩
    have hval := take_sum_diffsFrom 0 pts hchain k hk
    simp only [Nat.zero_add] at hval
    exact hval.trans hkeq

lemma cset_injective {n : ℕ} : Function.Injective (cset (n := n)) := by
  intro α β h
  -- Two compositions of `n` with the same cut set have the same sorted endpoints, hence same parts.
  by_cases hn : n = 0
  · subst hn
    ext
    have ha : α.parts = [] := by
      cases hpa : α.parts with
      | nil => rfl
      | cons a rest =>
        have h1 := α.pos a (by simp [hpa])
        have h2 := α.sum_eq
        simp [hpa] at h2
        omega
    have hb : β.parts = [] := by
      cases hpb : β.parts with
      | nil => rfl
      | cons a rest =>
        have h1 := β.pos a (by simp [hpb])
        have h2 := β.sum_eq
        simp [hpb] at h2
        omega
    rw [ha, hb]
  · -- Prove by induction on `k` that `α.parts.take k = β.parts.take k` or compare sorted blockEnd lists!
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    -- Define the full list of prefix sums `ends γ := (List.finRange γ.parts.length).map (fun t => γ.blockEnd t.val)`
    -- Show `ends α = ends β` because both are strictly increasing with the same set of elements!
    let ends (γ : Composition n) : List ℕ :=
      (List.finRange γ.parts.length).map (fun t => γ.blockEnd t.val)
    have hends_pw : ∀ γ : Composition n, (ends γ).Pairwise (· < ·) := by
      intro γ
      refine List.Pairwise.map _ (fun a b hab => γ.blockEnd_strictMono_lt hab b.isLt) ?_
      exact List.pairwise_lt_finRange _
    have hends_mem : ∀ (γ : Composition n) (x : ℕ),
        x ∈ ends γ ↔ x = n ∨ ∃ i : Fin (n - 1), i ∈ γ.cset ∧ i.val + 1 = x := by
      intro γ x
      simp only [ends, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        have hle := γ.blockEnd_le_n t.val
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl heq
        · have hgt : 0 < γ.blockEnd t.val := lt_of_le_of_lt (Nat.zero_le _) (γ.blockStart_lt_blockEnd t.isLt)
          refine Or.inr ⟨⟨γ.blockEnd t.val - 1, by omega⟩, ?_, by dsimp only; omega⟩
          rw [mem_cset_iff]
          exact ⟨t, by dsimp only; omega⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · have hlen : 0 < γ.parts.length := by
            by_contra h0
            have hemp : γ.parts = [] := List.eq_nil_of_length_eq_zero (by omega)
            have := γ.sum_eq
            simp [hemp] at this
            omega
          exact ⟨⟨γ.parts.length - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩, γ.blockEnd_last hlen⟩
        · obtain ⟨t, ht⟩ := (γ.mem_cset_iff i).mp hi
          exact ⟨t, ht⟩
    have hends_eq : ends α = ends β := by
      have hnd1 : (ends α).Nodup := (hends_pw α).imp ne_of_lt
      have hnd2 : (ends β).Nodup := (hends_pw β).imp ne_of_lt
      have hperm : (ends α).Perm (ends β) :=
        (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun x => by
          rw [hends_mem α x, hends_mem β x, h])
      exact List.Perm.eq_of_pairwise' (hends_pw α) (hends_pw β) hperm
    have hlen_eq : α.parts.length = β.parts.length := by
      have := congrArg List.length hends_eq
      simpa [ends] using this
    apply Composition.ext
    refine List.ext_getElem hlen_eq ?_
    intro k hk1 hk2
    have hget : ∀ (γ : Composition n) (j : ℕ) (hj : j < γ.parts.length),
        (ends γ)[j]'(by simp [ends, hj]) = γ.blockEnd j := by
      intro γ j hj
      simp [ends]
    have hbe : ∀ (j : ℕ) (hj1 : j < α.parts.length) (hj2 : j < β.parts.length),
        α.blockEnd j = β.blockEnd j := by
      intro j hj1 hj2
      rw [← hget α j hj1, ← hget β j hj2]
      simp [hends_eq]
    cases k with
    | zero =>
      have h0 := hbe 0 hk1 hk2
      rw [α.blockEnd_eq_add hk1, β.blockEnd_eq_add hk2, α.blockStart_zero, β.blockStart_zero] at h0
      omega
    | succ k' =>
      have h1 := hbe (k' + 1) hk1 hk2
      have h0 := hbe k' (Nat.lt_of_succ_lt hk1) (Nat.lt_of_succ_lt hk2)
      rw [α.blockEnd_eq_add hk1, β.blockEnd_eq_add hk2,
          α.blockStart_succ, β.blockStart_succ, h0] at h1
      omega

/-- Bijection `Composition n ≃ Finset (Fin (n - 1))` for `n ≥ 1`. -/
def equivFinset {n : ℕ} (hn : 0 < n) : Composition n ≃ Finset (Fin (n - 1)) where
  toFun := cset
  invFun := ofSet hn
  left_inv α := cset_injective (cset_ofSet hn α.cset)
  right_inv S := cset_ofSet hn S

lemma length_le_sum_of_pos : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → l.length ≤ l.sum :=
  @List.rec ℕ (fun l => (∀ a ∈ l, 0 < a) → l.length ≤ l.sum)
    (fun _ => Nat.le_refl 0)
    (fun a t ih hpos =>
      Nat.le_trans (Nat.le_of_eq (Nat.add_comm t.length 1))
        (Nat.add_le_add (hpos a List.mem_cons_self)
          (ih (fun b hb => hpos b (List.mem_cons_of_mem a hb)))))

lemma mem_le_sum : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.sum :=
  @List.rec ℕ (fun l => ∀ a, a ∈ l → a ≤ l.sum)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun x t ih a ha =>
      Or.elim (List.mem_cons.mp ha)
        (fun h => h ▸ Nat.le_add_right x t.sum)
        (fun h => Nat.le_trans (ih a h) (Nat.le_add_left t.sum x)))

def encodeComp (n : ℕ) (α : Composition n) : Fin (n + 1) × (Fin (n + 1) → Fin (n + 1)) :=
  (⟨α.parts.length, Nat.lt_succ_of_le (Nat.le_trans (length_le_sum_of_pos α.parts α.pos) (Nat.le_of_eq α.sum_eq))⟩,
   fun i =>
     if h : i.val < α.parts.length then
       ⟨α.parts[i.val]'h,
        Nat.lt_succ_of_le (Nat.le_trans (mem_le_sum α.parts (α.parts[i.val]'h) (List.getElem_mem h)) (Nat.le_of_eq α.sum_eq))⟩
     else ⟨0, Nat.zero_lt_succ n⟩)

lemma encodeComp_injective (n : ℕ) : Function.Injective (encodeComp n) :=
  fun α β h =>
    Composition.ext
      (List.ext_getElem
        (congrArg (fun p => p.1.val) h)
        (fun i h1 h2 =>
          let hi : i < n + 1 :=
            Nat.lt_trans h1 (Nat.lt_succ_of_le (Nat.le_trans (length_le_sum_of_pos α.parts α.pos) (Nat.le_of_eq α.sum_eq)))
          have hval : (encodeComp n α).2 ⟨i, hi⟩ = (encodeComp n β).2 ⟨i, hi⟩ :=
            congrFun (congrArg Prod.snd h) ⟨i, hi⟩
          have hL : ((encodeComp n α).2 ⟨i, hi⟩).val = α.parts[i]'h1 :=
            congrArg Fin.val (dite_eq_left h1)
          have hR : ((encodeComp n β).2 ⟨i, hi⟩).val = β.parts[i]'h2 :=
            congrArg Fin.val (dite_eq_left h2)
          hL.symm.trans ((congrArg Fin.val hval).trans hR)))

noncomputable instance instFintype (n : ℕ) : Fintype (Composition n) :=
  @Fintype.ofFinite (Composition n) (@Finite.of_injective _ _ (Finite.of_fintype _) (encodeComp n) (encodeComp_injective n))

/-- The centralizer size `z_α = ∏_{i ≥ 1} m_i! · i^{m_i}`. -/
def zList (l : List ℕ) : ℕ :=
  ∏ x ∈ l.toFinset, (l.count x).factorial * x ^ (l.count x)

/-- The centralizer size `z_α` of a composition. -/
def zComp {n : ℕ} (α : Composition n) : ℕ := zList α.parts

lemma zList_pos {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) : 0 < zList l := by
  apply Finset.prod_pos
  intro x hx
  have hx' : 0 < x := hpos x (List.mem_toFinset.mp hx)
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hx')

lemma zComp_pos {n : ℕ} (α : Composition n) : 0 < α.zComp :=
  zList_pos α.pos

lemma zList_perm {l1 l2 : List ℕ} (h : l1.Perm l2) : zList l1 = zList l2 := by
  unfold zList
  have hfs : l1.toFinset = l2.toFinset := by
    ext x; simp only [List.mem_toFinset]; exact h.mem_iff
  rw [hfs]
  apply Finset.prod_congr rfl
  intro x _
  rw [h.count_eq]

lemma zComp_rev {n : ℕ} (α : Composition n) : α.rev.zComp = α.zComp :=
  zList_perm (List.reverse_perm α.parts)

lemma zComp_lambdaOf {n : ℕ} (α : Composition n) : α.lambdaOf.zComp = α.zComp :=
  zList_perm (lambdaOf_perm α)

/-- A subset `T ⊆ Fin (n - 1)` is `α`-unimodal (`T ∈ U_α`) if its intersection with the internal
indices of each block of `α` is a prefix of that block's internal indices. -/
def IsUnimodalSet {n : ℕ} (α : Composition n) (T : Finset (Fin (n - 1))) : Prop :=
  ∀ t : Fin α.parts.length, ∀ i j : Fin (n - 1),
    α.blockStart t.val ≤ i.val → i.val < j.val → j.val + 1 < α.blockEnd t.val →
    j ∈ T → i ∈ T

instance instDecidableIsUnimodalSet {n : ℕ} (α : Composition n) (T : Finset (Fin (n - 1))) :
    Decidable (α.IsUnimodalSet T) := by
  unfold IsUnimodalSet
  infer_instance

end Composition

/-- A partition of `n` is a composition with weakly decreasing parts. -/
structure Partition (n : ℕ) where
  toComp : Composition n
  sorted : toComp.parts.Pairwise (· ≥ ·)

@[ext]
theorem Partition.ext {n : ℕ} {a b : Partition n} (h : a.toComp = b.toComp) : a = b :=
  @Partition.casesOn n (fun a => a.toComp = b.toComp → a = b) a
    (fun c1 s1 =>
      @Partition.casesOn n (fun b => c1 = b.toComp → Partition.mk c1 s1 = b) b
        (fun c2 s2 h =>
          @Eq.rec (Composition n) c1
            (fun c2 _ => ∀ (s2 : c2.parts.Pairwise (· ≥ ·)), Partition.mk c1 s1 = Partition.mk c2 s2)
            (fun _ => rfl) c2 h s2)) h

instance {n : ℕ} : DecidableEq (Partition n) :=
  fun a b => decidable_of_iff (a.toComp = b.toComp) ⟨fun h => Partition.ext h, congrArg _⟩

noncomputable instance {n : ℕ} : Fintype (Partition n) :=
  Fintype.ofEquiv { α : Composition n // α.parts.Pairwise (· ≥ ·) }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun p => ⟨p.toComp, p.sorted⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Map a composition `α` to its underlying partition `λ(α)`. -/
def Composition.toPartition {n : ℕ} (α : Composition n) : Partition n :=
  ⟨α.lambdaOf, α.lambdaOf_sorted⟩

lemma Partition.toComp_toPartition {n : ℕ} (lam : Partition n) :
    lam.toComp.toPartition = lam := by
  apply Partition.ext
  apply Composition.ext
  have hp := lam.toComp.lambdaOf_perm
  exact List.Perm.eq_of_pairwise' lam.toComp.lambdaOf_sorted lam.sorted hp

/-! ## Colorings, Edges, Inversions, Descents, and Admissible Permutations -/

/-- The set of edges of `G`, canonically oriented as ordered pairs `(u, v)` with `u < v`. -/
def edgeSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)

@[simp]
lemma mem_edgeSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] {u v : Fin n} :
    (u, v) ∈ edgeSet G ↔ u < v ∧ G.Adj u v := by
  simp [edgeSet]

/-- A coloring `κ : Fin n → ℕ` is proper if adjacent vertices receive distinct colors. -/
def ProperColoring {n : ℕ} (G : LabelledGraph n) (κ : Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → κ u ≠ κ v

instance properColoring.decidable {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (κ : Fin n → ℕ) : Decidable (ProperColoring G κ) :=
  inferInstanceAs (Decidable (∀ u v : Fin n, G.Adj u v → κ u ≠ κ v))

/-- The set of `G`-inversions `Inv_G(κ)` of a coloring `κ`. -/
def invSetColor {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (κ : Fin n → ℕ) :
    Finset (Fin n × Fin n) :=
  (edgeSet G).filter (fun p => κ p.2 < κ p.1)

/-- The set of `G`-coinversions `CoInv_G(κ)` of a coloring `κ`. -/
def coInvSetColor {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (κ : Fin n → ℕ) :
    Finset (Fin n × Fin n) :=
  (edgeSet G).filter (fun p => κ p.1 < κ p.2)

/-- The number of `G`-coinversions `coinv_G(κ)`. -/
def coInvCountColor {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (κ : Fin n → ℕ) : ℕ :=
  (coInvSetColor G κ).card

/-- For any proper coloring `κ`, `Inv_G(κ)` and `CoInv_G(κ)` partition `edgeSet G`. -/
lemma invSetColor_eq_sdiff_coInvSetColor {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {κ : Fin n → ℕ} (hκ : ProperColoring G κ) :
    invSetColor G κ = edgeSet G \ coInvSetColor G κ := by
  ext ⟨u, v⟩
  simp only [invSetColor, coInvSetColor, Finset.mem_filter, Finset.mem_sdiff, mem_edgeSet]
  constructor
  · rintro ⟨⟨huv, hadj⟩, hgt⟩
    exact ⟨⟨huv, hadj⟩, fun h => absurd h.2 (not_lt_of_gt hgt)⟩
  · rintro ⟨⟨huv, hadj⟩, hnot⟩
    refine ⟨⟨huv, hadj⟩, ?_⟩
    have hne : κ u ≠ κ v := hκ u v hadj
    have hnlt : ¬ κ u < κ v := fun h => hnot ⟨⟨huv, hadj⟩, h⟩
    omega

lemma coInvSetColor_subset_edgeSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (κ : Fin n → ℕ) : coInvSetColor G κ ⊆ edgeSet G :=
  Finset.filter_subset _ _

/-- Permutation `G`-inversions `widetilde{Inv}_G(σ)` (as ordered edges `(u, v)` with `u < v`
appearing in reverse order `v` before `u` in the one-line notation of `σ`). -/
def invSetTilde {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  (edgeSet G).filter (fun p => σ.symm p.2 < σ.symm p.1)

/-- The permutation `G`-inversion count `widetilde{inv}_G(σ)`. -/
def invTilde {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) : ℕ :=
  (invSetTilde G σ).card

/-- The coloring associated to a permutation `π : Equiv.Perm (Fin n)`. -/
def permColor {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun x => (π x).val

lemma properColoring_permColor {n : ℕ} (G : LabelledGraph n) (π : Equiv.Perm (Fin n)) :
    ProperColoring G (permColor π) := by
  intro u v hadj heq
  have huv : u = v := π.injective (Fin.ext heq)
  exact G.loopless.irrefl u (huv ▸ hadj)

/-- Equation (2.1): `widetilde{Inv}_G(σ) = Inv_G(σ⁻¹)`. -/
lemma invSetTilde_eq_invSetColor_symm {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) :
    invSetTilde G σ = invSetColor G (permColor σ.symm) := by
  ext ⟨u, v⟩
  simp [invSetTilde, invSetColor, permColor]

/-- Equation (2.1): `widetilde{Inv}_G(σ) = E \ CoInv_G(σ⁻¹)`. -/
lemma invSetTilde_eq_sdiff_coInvSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) :
    invSetTilde G σ = edgeSet G \ coInvSetColor G (permColor σ.symm) := by
  rw [invSetTilde_eq_invSetColor_symm,
      invSetColor_eq_sdiff_coInvSetColor G (properColoring_permColor G σ.symm)]

/-- Equation (2.1) at cardinality level: `widetilde{inv}_G(σ) = |E| - coinv_G(σ⁻¹)`. -/
lemma invTilde_eq_card_sub_coInv {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) :
    invTilde G σ = (edgeSet G).card - coInvCountColor G (permColor σ.symm) := by
  rw [invTilde, invSetTilde_eq_sdiff_coInvSet, Finset.card_sdiff, coInvCountColor]
  simp only [Finset.inter_eq_left.mpr (coInvSetColor_subset_edgeSet G _)]

/-- Position-pair characterization of `invTilde G σ`: number of index pairs `i < j`
with `σ j < σ i` and `G.Adj (σ i) (σ j)`. -/
lemma invTilde_eq_pos_pairs {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) :
    invTilde G σ =
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ G.Adj (σ p.1) (σ p.2))).card := by
  unfold invTilde invSetTilde
  refine Finset.card_bij (fun p _ => (σ.symm p.2, σ.symm p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ h
    simp only [Finset.mem_filter, mem_edgeSet, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.2, by simpa using h.1.1, by simpa using G.symm.symm _ _ h.1.2⟩
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (σ.symm.injective heq.2) (σ.symm.injective heq.1)
  · intro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(σ j, σ i), ?_, by simp⟩
    simp only [Finset.mem_filter, mem_edgeSet]
    exact ⟨⟨h.2.1, G.symm.symm _ _ h.2.2⟩, by simpa using h.1⟩

/-- `Des_G(τ) := {i ∈ Fin (n - 1) | τ(i) > τ(i+1) ∨ G.Adj (τ i) (τ (i+1))}`. -/
def desG {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (τ : Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun i : Fin (n - 1) =>
    τ ⟨i.val + 1, by omega⟩ < τ ⟨i.val, by omega⟩ ∨
      G.Adj (τ ⟨i.val, by omega⟩) (τ ⟨i.val + 1, by omega⟩))

/-- `widetilde{Des}_G(σ) := {i ∈ Fin (n - 1) | σ(i) >_P σ(i+1)}`. -/
def desTilde {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun i : Fin (n - 1) =>
    ltP G (σ ⟨i.val + 1, by omega⟩) (σ ⟨i.val, by omega⟩))

lemma mem_desTilde_iff {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    i ∈ desTilde G σ ↔ ltP G (σ ⟨i.val + 1, by omega⟩) (σ ⟨i.val, by omega⟩) := by
  simp [desTilde]

/-! ## Segments, Unimodality, Admissibility, and `N_{G, α}(q)` -/

lemma Composition.part_idx_lt {n : ℕ} (α : Composition n) (t : Fin α.parts.length) :
    t.val < α.parts.length := t.isLt

/-- The `t`-th contiguous segment of permutation `σ` cut according to composition `α`. -/
def segOfPerm {n : ℕ} (α : Composition n) (σ : Equiv.Perm (Fin n)) (t : Fin α.parts.length) :
    List (Fin n) :=
  (List.finRange (α.parts[t.val]'(α.part_idx_lt t))).map (fun j =>
    σ ⟨α.blockStart t.val + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (α.blockStart t.val))
        ((α.blockEnd_eq_add t.isLt).symm ▸ α.blockEnd_le_n t.val)⟩)

@[simp]
lemma segOfPerm_length {n : ℕ} (α : Composition n) (σ : Equiv.Perm (Fin n))
    (t : Fin α.parts.length) :
    (segOfPerm α σ t).length = α.parts[t.val] := by
  simp [segOfPerm]

lemma segOfPerm_getElem {n : ℕ} (α : Composition n) (σ : Equiv.Perm (Fin n))
    (t : Fin α.parts.length) (j : ℕ) (hj : j < (segOfPerm α σ t).length) :
    (segOfPerm α σ t)[j] =
      σ ⟨α.blockStart t.val + j, by
        simp only [segOfPerm_length] at hj
        have h1 := α.blockEnd_eq_add t.isLt
        have h2 := α.blockEnd_le_n t.val
        omega⟩ := by
  simp [segOfPerm]

lemma segOfPerm_nodup {n : ℕ} (α : Composition n) (σ : Equiv.Perm (Fin n))
    (t : Fin α.parts.length) : (segOfPerm α σ t).Nodup := by
  apply List.Nodup.map
  · intro a b hab
    have h1 := σ.injective hab
    have h2 : α.blockStart t.val + a.val = α.blockStart t.val + b.val := congrArg Fin.val h1
    exact Fin.ext (Nat.add_left_cancel h2)
  · exact List.nodup_finRange _

/-- A word `w` of vertices is `G`-unimodal if its `G`-descent indices form a prefix `0, ..., k-1`. -/
def IsUnimodalSeg {n : ℕ} (G : LabelledGraph n) (w : List (Fin n)) : Prop :=
  ∀ i j : ℕ, (hij : i < j) → (hj : j + 1 < w.length) →
    ltP G w[j + 1] w[j] → ltP G (w[i + 1]'(by omega)) (w[i]'(by omega))

/-- A word `w` of vertices is `G`-admissible (`w ∈ N(V)`) if it has neither a `G`-descent nor a
nontrivial left-to-right `G`-maximum. -/
def IsAdmissibleSeg {n : ℕ} (G : LabelledGraph n) (w : List (Fin n)) : Prop :=
  (∀ i : ℕ, (hi : i + 1 < w.length) → ¬ ltP G (w[i + 1]'hi) (w[i]'(Nat.lt_of_succ_lt hi))) ∧
  (∀ r : ℕ, 0 < r → (hr : r < w.length) → ¬ ∀ s : ℕ, (hs : s < r) → ltP G (w[s]'(Nat.lt_trans hs hr)) (w[r]'hr))

instance instDecidableIsAdmissibleSeg {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (w : List (Fin n)) : Decidable (IsAdmissibleSeg G w) :=
  decidable_of_iff
    ((∀ i : Fin w.length, (hi : i.val + 1 < w.length) → ¬ ltP G (w[i.val + 1]'hi) (w[i.val]'i.isLt)) ∧
     (∀ r : Fin w.length, 0 < r.val → ¬ ∀ s : Fin r.val, ltP G (w[s.val]'(Nat.lt_trans s.isLt r.isLt)) (w[r.val]'r.isLt)))
    ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => h1 ⟨i, Nat.lt_of_succ_lt hi⟩ hi,
        fun r hr hrlt hall => h2 ⟨r, hrlt⟩ hr (fun s => hall s.val s.isLt)⟩,
     fun ⟨h1, h2⟩ => ⟨fun i hi => h1 i.val hi,
        fun r hr hall => h2 r.val hr r.isLt (fun s hs => hall ⟨s, hs⟩)⟩⟩

lemma IsAdmissibleSeg.toUnimodal {n : ℕ} {G : LabelledGraph n} {w : List (Fin n)}
    (h : IsAdmissibleSeg G w) : IsUnimodalSeg G w :=
  fun _ j _ hj hdes => absurd hdes (h.1 j hj)

/-- Equivalence between `desTilde G σ ∈ U_α` and every segment `segOfPerm α σ t` being unimodal. -/
lemma isUnimodalSet_desTilde_iff {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (σ : Equiv.Perm (Fin n)) :
    α.IsUnimodalSet (desTilde G σ) ↔ ∀ t : Fin α.parts.length, IsUnimodalSeg G (segOfPerm α σ t) := by
  constructor
  · intro hU t i j hij hj hdes
    rw [segOfPerm_length] at hj
    have hbe := α.blockEnd_eq_add t.isLt
    have hbn := α.blockEnd_le_n t.val
    let fi : Fin (n - 1) := ⟨α.blockStart t.val + i, by omega⟩
    let fj : Fin (n - 1) := ⟨α.blockStart t.val + j, by omega⟩
    have hfj_mem : fj ∈ desTilde G σ := by
      rw [mem_desTilde_iff]
      simpa [segOfPerm_getElem, fj, Nat.add_assoc] using hdes
    have hfi_mem := hU t fi fj (by simp [fi]) (by simp [fi, fj]; omega) (by simp [fj]; omega) hfj_mem
    rw [mem_desTilde_iff] at hfi_mem
    simpa [segOfPerm_getElem, fi, Nat.add_assoc] using hfi_mem
  · intro hseg t fi fj hsi hij hjend hfj
    have hbe := α.blockEnd_eq_add t.isLt
    let i := fi.val - α.blockStart t.val
    let j := fj.val - α.blockStart t.val
    have hjlt : j + 1 < (segOfPerm α σ t).length := by
      rw [segOfPerm_length]; omega
    have hdes_j : ltP G (segOfPerm α σ t)[j + 1] (segOfPerm α σ t)[j] := by
      rw [mem_desTilde_iff] at hfj
      simp only [segOfPerm_getElem]
      have heq1 : α.blockStart t.val + (j + 1) = fj.val + 1 := by omega
      have heq2 : α.blockStart t.val + j = fj.val := by omega
      simpa [heq1, heq2] using hfj
    have hdes_i := hseg t i j (by omega) hjlt hdes_j
    rw [mem_desTilde_iff]
    simp only [segOfPerm_getElem] at hdes_i
    have heq1 : α.blockStart t.val + (i + 1) = fi.val + 1 := by omega
    have heq2 : α.blockStart t.val + i = fi.val := by omega
    simpa [heq1, heq2] using hdes_i

/-- The set `N_{G, α}` of `α`-admissible permutations in `S_n`. -/
def NSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ t : Fin α.parts.length, IsAdmissibleSeg G (segOfPerm α σ t))

lemma mem_NSet_iff {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ NSet G α ↔ ∀ t : Fin α.parts.length, IsAdmissibleSeg G (segOfPerm α σ t) := by
  simp [NSet]

/-- The graph-inversion polynomial `N_{G, α}(q) = ∑_{σ ∈ N_{G, α}} q^{widetilde{inv}_G(σ)} ∈ ℤ[q]`. -/
noncomputable def NPoly {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    Polynomial ℤ :=
  ∑ σ ∈ NSet G α, Polynomial.X ^ (invTilde G σ)

/-- The rational-coefficient version of `N_{G, α}(q)` in `ℚ[q]`. -/
noncomputable def NPolyQ {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    Polynomial ℚ :=
  ∑ σ ∈ NSet G α, Polynomial.X ^ (invTilde G σ)

lemma NPolyQ_eq_map {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    NPolyQ G α = (NPoly G α).map (Int.castRingHom ℚ) := by
  simp [NPolyQ, NPoly, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]

lemma NPoly_eq_of_NPolyQ_eq {n : ℕ} {G1 G2 : LabelledGraph n}
    [DecidableRel G1.Adj] [DecidableRel G2.Adj] {α1 α2 : Composition n}
    (h : NPolyQ G1 α1 = NPolyQ G2 α2) : NPoly G1 α1 = NPoly G2 α2 := by
  rw [NPolyQ_eq_map, NPolyQ_eq_map] at h
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective h

end DAdderioDyck
