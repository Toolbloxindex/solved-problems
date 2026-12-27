module

public import SkewMergedLIS.Defs

/-!
# Self-Contained Hook-RSK Bijection and Schensted Hook Enumeration

This module proves Schensted's hook enumeration theorem directly without requiring general 2D
Young tableau machinery: for every `m : ℕ` and `j : ℕ`, the number of permutations
`π : Equiv.Perm (Fin (m + 1))` with `lis π + lds π = m + 2` and `lis π = j + 1` is
`(m.choose j) ^ 2`.

The proof runs row-1 / column-1 Schensted bumping restricted to hook shapes (`HookState`),
establishes an exact two-sided inverse (`hookStep` / `hookUnstep`), and proves the exact
patience-sorting + hook-column invariant characterizing when a permutation satisfies
`lis π + lds π = n + 1`.
-/

@[expose] public section

namespace SkewMergedLIS

open Finset

private lemma pairwise_append_singleton {β : Type*} {R : β → β → Prop} {s : List β} {x : β} :
    (s ++ [x]).Pairwise R ↔ s.Pairwise R ∧ ∀ a ∈ s, R a x := by
  simp [List.pairwise_append]

section HookRSKCore

variable {α : Type*} [LinearOrder α]

/-! ## 1. Sublist-Based Increasing/Decreasing Predicates -/

/-- `L` contains a strictly increasing sublist of length `j`. -/
def IncLen (L : List α) (j : ℕ) : Prop :=
  ∃ s : List α, s.Sublist L ∧ s.Pairwise (· < ·) ∧ s.length = j

/-- `L` contains a strictly decreasing sublist of length `j`. -/
def DecLen (L : List α) (j : ℕ) : Prop :=
  ∃ s : List α, s.Sublist L ∧ s.Pairwise (· > ·) ∧ s.length = j

/-- `L` contains a strictly increasing sublist of length `j` ending at `e`. -/
def IncEnd (L : List α) (j : ℕ) (e : α) : Prop :=
  ∃ s : List α, s.Sublist L ∧ s.Pairwise (· < ·) ∧ s.length = j ∧ s.getLast? = some e

/-- `L` contains a strictly decreasing sublist of length `j` ending at `e`. -/
def DecEnd (L : List α) (j : ℕ) (e : α) : Prop :=
  ∃ s : List α, s.Sublist L ∧ s.Pairwise (· > ·) ∧ s.length = j ∧ s.getLast? = some e

private lemma incEnd_append_right {L : List α} {x : α} {j : ℕ} {e : α} (h : IncEnd L j e) :
    IncEnd (L ++ [x]) j e := by
  rcases h with ⟨s, hsL, hpw, hlen, hlast⟩
  exact ⟨s, hsL.trans (List.sublist_append_left L [x]), hpw, hlen, hlast⟩

private lemma decEnd_append_right {L : List α} {x : α} {j : ℕ} {e : α} (h : DecEnd L j e) :
    DecEnd (L ++ [x]) j e := by
  rcases h with ⟨s, hsL, hpw, hlen, hlast⟩
  exact ⟨s, hsL.trans (List.sublist_append_left L [x]), hpw, hlen, hlast⟩

private lemma incEnd_singleton_append {L : List α} {x : α} :
    IncEnd (L ++ [x]) 1 x :=
  ⟨[x], List.sublist_append_right L [x], List.pairwise_singleton _ _, rfl, rfl⟩

private lemma decEnd_singleton_append {L : List α} {x : α} :
    DecEnd (L ++ [x]) 1 x :=
  ⟨[x], List.sublist_append_right L [x], List.pairwise_singleton _ _, rfl, rfl⟩

omit [LinearOrder α] in
private lemma sublist_append_singleton_cases {s L : List α} {x : α} (h : s.Sublist (L ++ [x])) :
    s.Sublist L ∨ ∃ s', s'.Sublist L ∧ s = s' ++ [x] := by
  induction L generalizing s with
  | nil =>
    simp only [List.nil_append] at h
    rcases List.sublist_singleton.mp h with rfl | rfl
    · exact Or.inl List.Sublist.slnil
    · exact Or.inr ⟨[], List.Sublist.slnil, rfl⟩
  | cons a t ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons _ h' =>
      rcases ih h' with hsub | ⟨s', hs', rfl⟩
      · exact Or.inl (hsub.cons a)
      · exact Or.inr ⟨s', hs'.cons a, rfl⟩
    | cons_cons _ h' =>
      rcases ih h' with hsub | ⟨s', hs', rfl⟩
      · exact Or.inl (hsub.cons_cons a)
      · exact Or.inr ⟨a :: s', hs'.cons_cons a, rfl⟩

private lemma pairwise_lt_le_last {s : List α} {e : α}
    (hpw : s.Pairwise (· < ·)) (hlast : s.getLast? = some e) :
    ∀ a ∈ s, a ≤ e := by
  induction s with
  | nil => simp at hlast
  | cons b t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      intro a ha
      simp only [List.mem_singleton] at ha
      rw [ha, hlast]
    | cons c u =>
      simp only [List.getLast?_cons_cons] at hlast
      rw [List.pairwise_cons] at hpw
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hat
      · exact le_of_lt (hpw.1 e (List.mem_of_getLast? hlast))
      · exact ih hpw.2 hlast a hat

private lemma pairwise_gt_ge_last {s : List α} {e : α}
    (hpw : s.Pairwise (· > ·)) (hlast : s.getLast? = some e) :
    ∀ a ∈ s, e ≤ a := by
  induction s with
  | nil => simp at hlast
  | cons b t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      intro a ha
      simp only [List.mem_singleton] at ha
      rw [ha, hlast]
    | cons c u =>
      simp only [List.getLast?_cons_cons] at hlast
      rw [List.pairwise_cons] at hpw
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hat
      · exact le_of_lt (hpw.1 e (List.mem_of_getLast? hlast))
      · exact ih hpw.2 hlast a hat

private lemma incEnd_extend {L : List α} {x e : α} {j : ℕ}
    (h : IncEnd L j e) (hex : e < x) : IncEnd (L ++ [x]) (j + 1) x := by
  rcases h with ⟨s, hsL, hpw, hlen, hlast⟩
  refine ⟨s ++ [x], hsL.append (List.Sublist.refl _), ?_, by simp [hlen], by simp⟩
  rw [pairwise_append_singleton]
  refine ⟨hpw, fun a ha => lt_of_le_of_lt (pairwise_lt_le_last hpw hlast a ha) hex⟩

private lemma decEnd_extend {L : List α} {x e : α} {j : ℕ}
    (h : DecEnd L j e) (hxe : x < e) : DecEnd (L ++ [x]) (j + 1) x := by
  rcases h with ⟨s, hsL, hpw, hlen, hlast⟩
  refine ⟨s ++ [x], hsL.append (List.Sublist.refl _), ?_, by simp [hlen], by simp⟩
  rw [pairwise_append_singleton]
  refine ⟨hpw, fun a ha => lt_of_lt_of_le hxe (pairwise_gt_ge_last hpw hlast a ha)⟩

private lemma incEnd_append_iff {L : List α} {x e : α} {j : ℕ} (hj : 1 ≤ j) :
    IncEnd (L ++ [x]) j e ↔
      IncEnd L j e ∨ (e = x ∧ (j = 1 ∨ ∃ e', IncEnd L (j - 1) e' ∧ e' < x)) := by
  constructor
  · rintro ⟨s, hs, hpw, hlen, hlast⟩
    rcases sublist_append_singleton_cases hs with hsL | ⟨s', hs'L, rfl⟩
    · exact Or.inl ⟨s, hsL, hpw, hlen, hlast⟩
    · right
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast
      refine ⟨hlast.symm, ?_⟩
      cases s' with
      | nil =>
        simp at hlen
        exact Or.inl hlen.symm
      | cons a t =>
        right
        rw [pairwise_append_singleton] at hpw
        have hne : a :: t ≠ [] := List.cons_ne_nil _ _
        obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
        refine ⟨e', ⟨a :: t, hs'L, hpw.1, ?_, he'⟩, hpw.2 e' (List.mem_of_getLast? he')⟩
        simp only [List.length_append, List.length_singleton] at hlen
        omega
  · rintro (hL | ⟨rfl, rfl | ⟨e', he', hex⟩⟩)
    · exact incEnd_append_right hL
    · exact incEnd_singleton_append
    · have hj' : j - 1 + 1 = j := by omega
      rw [← hj']
      exact incEnd_extend he' hex

private lemma decEnd_append_iff {L : List α} {x e : α} {j : ℕ} (hj : 1 ≤ j) :
    DecEnd (L ++ [x]) j e ↔
      DecEnd L j e ∨ (e = x ∧ (j = 1 ∨ ∃ e', DecEnd L (j - 1) e' ∧ x < e')) := by
  constructor
  · rintro ⟨s, hs, hpw, hlen, hlast⟩
    rcases sublist_append_singleton_cases hs with hsL | ⟨s', hs'L, rfl⟩
    · exact Or.inl ⟨s, hsL, hpw, hlen, hlast⟩
    · right
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast
      refine ⟨hlast.symm, ?_⟩
      cases s' with
      | nil =>
        simp at hlen
        exact Or.inl hlen.symm
      | cons a t =>
        right
        rw [pairwise_append_singleton] at hpw
        have hne : a :: t ≠ [] := List.cons_ne_nil _ _
        obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
        refine ⟨e', ⟨a :: t, hs'L, hpw.1, ?_, he'⟩, hpw.2 e' (List.mem_of_getLast? he')⟩
        simp only [List.length_append, List.length_singleton] at hlen
        omega
  · rintro (hL | ⟨rfl, rfl | ⟨e', he', hxe⟩⟩)
    · exact decEnd_append_right hL
    · exact decEnd_singleton_append
    · have hj' : j - 1 + 1 = j := by omega
      rw [← hj']
      exact decEnd_extend he' hxe

private lemma incLen_iff_exists_incEnd {L : List α} {j : ℕ} (hj : 1 ≤ j) :
    IncLen L j ↔ ∃ e, IncEnd L j e := by
  constructor
  · rintro ⟨s, hsL, hpw, hlen⟩
    have hne : s ≠ [] := by intro h; simp [h] at hlen; omega
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
    exact ⟨e, s, hsL, hpw, hlen, he⟩
  · rintro ⟨_, s, hsL, hpw, hlen, _⟩
    exact ⟨s, hsL, hpw, hlen⟩

private lemma decLen_iff_exists_decEnd {L : List α} {j : ℕ} (hj : 1 ≤ j) :
    DecLen L j ↔ ∃ e, DecEnd L j e := by
  constructor
  · rintro ⟨s, hsL, hpw, hlen⟩
    have hne : s ≠ [] := by intro h; simp [h] at hlen; omega
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
    exact ⟨e, s, hsL, hpw, hlen, he⟩
  · rintro ⟨_, s, hsL, hpw, hlen, _⟩
    exact ⟨s, hsL, hpw, hlen⟩

private lemma not_incLen_append_add_two {L : List α} {x : α} {k : ℕ}
    (hk : ¬ IncLen L (k + 1)) : ¬ IncLen (L ++ [x]) (k + 2) := by
  intro h
  obtain ⟨e, he⟩ := (incLen_iff_exists_incEnd (by omega)).mp h
  rw [incEnd_append_iff (by omega)] at he
  rcases he with hL | ⟨_, h1 | ⟨e', he', _⟩⟩
  · exact hk (by
      rcases hL with ⟨s, hsL, hpw, hlen, _⟩
      exact ⟨s.take (k + 1), (List.take_sublist _ _).trans hsL,
        hpw.sublist (List.take_sublist _ _), by simp [hlen]⟩)
  · omega
  · exact hk ((incLen_iff_exists_incEnd (by omega)).mpr ⟨e', he'⟩)

private lemma not_decLen_append_add_two {L : List α} {x : α} {d : ℕ}
    (hd : ¬ DecLen L (d + 1)) : ¬ DecLen (L ++ [x]) (d + 2) := by
  intro h
  obtain ⟨e, he⟩ := (decLen_iff_exists_decEnd (by omega)).mp h
  rw [decEnd_append_iff (by omega)] at he
  rcases he with hL | ⟨_, h1 | ⟨e', he', _⟩⟩
  · exact hd (by
      rcases hL with ⟨s, hsL, hpw, hlen, _⟩
      exact ⟨s.take (d + 1), (List.take_sublist _ _).trans hsL,
        hpw.sublist (List.take_sublist _ _), by simp [hlen]⟩)
  · omega
  · exact hd ((decLen_iff_exists_decEnd (by omega)).mpr ⟨e', he'⟩)

/-- For any two nonempty sublists `sI` (increasing, ending at `u`) and `sD` (decreasing,
ending at `v`) of `L` with `u < v`, either `sI ++ [v]` is an increasing sublist of `L`
or `sD ++ [u]` is a decreasing sublist of `L`. -/
private lemma exists_extend_of_last_lt {L sI sD : List α} {u v : α}
    (hsI : sI.Sublist L) (hpwI : sI.Pairwise (· < ·)) (hlastI : sI.getLast? = some u)
    (hsD : sD.Sublist L) (hpwD : sD.Pairwise (· > ·)) (hlastD : sD.getLast? = some v)
    (huv : u < v) :
    IncLen L (sI.length + 1) ∨ DecLen L (sD.length + 1) := by
  induction L using List.reverseRecOn generalizing sI sD with
  | nil =>
    simp only [List.sublist_nil] at hsI
    subst hsI; simp at hlastI
  | append_singleton L' y ih =>
    rcases sublist_append_singleton_cases hsI with hsIL' | ⟨sI', hsI'L', rfl⟩
    · rcases sublist_append_singleton_cases hsD with hsDL' | ⟨sD', hsD'L', rfl⟩
      · rcases ih hsIL' hpwI hlastI hsDL' hpwD hlastD with h1 | h2
        · left
          rcases h1 with ⟨s, hs, hpw, hlen⟩
          exact ⟨s, hs.trans (List.sublist_append_left _ _), hpw, hlen⟩
        · right
          rcases h2 with ⟨s, hs, hpw, hlen⟩
          exact ⟨s, hs.trans (List.sublist_append_left _ _), hpw, hlen⟩
      · left
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlastD
        subst hlastD
        have hIext := incEnd_extend (x := y) ⟨sI, hsIL', hpwI, rfl, hlastI⟩ huv
        exact (incLen_iff_exists_incEnd (by omega)).mpr ⟨y, hIext⟩
    · rcases sublist_append_singleton_cases hsD with hsDL' | ⟨sD', hsD'L', rfl⟩
      · right
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlastI
        subst hlastI
        have hDext := decEnd_extend (x := y) ⟨sD, hsDL', hpwD, rfl, hlastD⟩ huv
        exact (decLen_iff_exists_decEnd (by omega)).mpr ⟨y, hDext⟩
      · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlastI hlastD
        rw [← hlastI, ← hlastD] at huv
        exact (lt_irrefl _ huv).elim

/-- Appending one element to a nonempty list cannot simultaneously increase both the longest
increasing and longest decreasing subsequence lengths. -/
private lemma append_sum_bound {L : List α} {x : α} {k d : ℕ}
    (hk1 : 1 ≤ k) (hd1 : 1 ≤ d)
    (hk : ¬ IncLen L (k + 1)) (hd : ¬ DecLen L (d + 1)) :
    ∃ k' d', 1 ≤ k' ∧ 1 ≤ d' ∧ k' + d' ≤ k + d + 1 ∧
      ¬ IncLen (L ++ [x]) (k' + 1) ∧ ¬ DecLen (L ++ [x]) (d' + 1) := by
  by_cases hI : IncLen (L ++ [x]) (k + 1)
  · by_cases hD : DecLen (L ++ [x]) (d + 1)
    · exfalso
      obtain ⟨eI, heI⟩ := (incLen_iff_exists_incEnd (by omega)).mp hI
      rw [incEnd_append_iff (by omega)] at heI
      rcases heI with hIL | ⟨_, h1 | ⟨u, ⟨sI', hsI'L, hpwI', hlenI', hlastI'⟩, hux⟩⟩
      · exact hk ((incLen_iff_exists_incEnd (by omega)).mpr ⟨eI, hIL⟩)
      · omega
      obtain ⟨eD, heD⟩ := (decLen_iff_exists_decEnd (by omega)).mp hD
      rw [decEnd_append_iff (by omega)] at heD
      rcases heD with hDL | ⟨_, h1 | ⟨v, ⟨sD', hsD'L, hpwD', hlenD', hlastD'⟩, hxv⟩⟩
      · exact hd ((decLen_iff_exists_decEnd (by omega)).mpr ⟨eD, hDL⟩)
      · omega
      rcases exists_extend_of_last_lt hsI'L hpwI' hlastI' hsD'L hpwD' hlastD' (lt_trans hux hxv) with
        h1 | h2
      · rw [hlenI', show k + 1 - 1 + 1 = k + 1 by omega] at h1; exact hk h1
      · rw [hlenD', show d + 1 - 1 + 1 = d + 1 by omega] at h2; exact hd h2
    · exact ⟨k + 1, d, by omega, hd1, by omega, not_incLen_append_add_two hk, hD⟩
  · by_cases hD : DecLen (L ++ [x]) (d + 1)
    · exact ⟨k, d + 1, hk1, by omega, by omega, hI, not_decLen_append_add_two hd⟩
    · exact ⟨k, d, hk1, hd1, by omega, hI, hD⟩

/-! ## 2. Hook State, Forward Step, and Reverse Step -/

/-- A hook tableau state: `row` is the entire first row `r_1 < r_2 < ... < r_k` (nonempty),
and `colTail` is the column tail `c_2 < ... < c_d` (all strictly larger than `r_1`). -/
structure HookState (α : Type*) where
  row : Finset α
  colTail : Finset α
deriving DecidableEq

/-- Validity predicate for a `HookState`. -/
def HookState.Valid (st : HookState α) : Prop :=
  st.row.Nonempty ∧ Disjoint st.row st.colTail ∧
    ∀ c ∈ st.colTail, ∀ hne : st.row.Nonempty, st.row.min' hne < c

/-- Single-element hook Schensted row insertion: returns `some (st', wentRow)` if the result
remains a hook, and `none` if a box would be placed at `(2, 2)`. -/
def hookStep (st : HookState α) (x : α) : Option (HookState α × Bool) :=
  let higher := st.row.filter (x < ·)
  if hne : higher.Nonempty then
    let y := higher.min' hne
    if ∀ c ∈ st.colTail, y < c then
      some ({ row := insert x (st.row.erase y), colTail := insert y st.colTail }, false)
    else
      none
  else
    some ({ row := insert x st.row, colTail := st.colTail }, true)

/-- Reverse hook Schensted insertion given the recording bit `wentRow`. -/
def hookUnstep (st : HookState α) (wentRow : Bool) : Option (HookState α × α) :=
  if wentRow then
    if hne : st.row.Nonempty then
      if 2 ≤ st.row.card then
        let x := st.row.max' hne
        some ({ row := st.row.erase x, colTail := st.colTail }, x)
      else none
    else none
  else
    if hB : st.colTail.Nonempty then
      let y := st.colTail.min' hB
      let lower := st.row.filter (· < y)
      if hlow : lower.Nonempty then
        let x := lower.max' hlow
        some ({ row := insert y (st.row.erase x), colTail := st.colTail.erase y }, x)
      else none
    else none

/-- Run `hookStep` across a list `a :: rest`, accumulating recording bits in insertion order. -/
def hookRunAux (st : HookState α) (acc : List Bool) : List α → Option (HookState α × List Bool)
  | [] => some (st, acc)
  | x :: rest =>
    match hookStep st x with
    | none => none
    | some (st', b) => hookRunAux st' (acc ++ [b]) rest

/-- Run hook-RSK on a nonempty list. -/
def hookRun : List α → Option (HookState α × List Bool)
  | [] => none
  | a :: rest => hookRunAux { row := {a}, colTail := ∅ } [] rest

/-- Run reverse hook-RSK on a hook state and recording bits (consumed from the right). -/
def hookUnrun (st : HookState α) (qs : List Bool) : Option (List α) :=
  let rec go (st : HookState α) : List Bool → Option (List α)
    | [] =>
      if hne : st.row.Nonempty then
        if st.row.card = 1 ∧ st.colTail = ∅ then some [st.row.min' hne] else none
      else none
    | b :: revRest =>
      match hookUnstep st b with
      | none => none
      | some (st', x) =>
        match go st' revRest with
        | none => none
        | some L => some (L ++ [x])
  go st qs.reverse

private lemma hookRunAux_append (st : HookState α) (L₁ L₂ : List α) (q : List Bool) :
    hookRunAux st q (L₁ ++ L₂) =
      match hookRunAux st q L₁ with
      | none => none
      | some (st₁, q₁) => hookRunAux st₁ q₁ L₂ := by
  induction L₁ generalizing st q with
  | nil => rfl
  | cons x t ih =>
    simp only [List.cons_append, hookRunAux]
    cases h : hookStep st x with
    | none => rfl
    | some p => exact ih p.1 (q ++ [p.2])

private lemma hookRun_append_singleton {L : List α} (hL : L ≠ []) (x : α) :
    hookRun (L ++ [x]) =
      match hookRun L with
      | none => none
      | some (st, qs) =>
        match hookStep st x with
        | none => none
        | some (st', b) => some (st', qs ++ [b]) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a rest =>
    simp only [List.cons_append, hookRun]
    rw [hookRunAux_append]
    cases hookRunAux { row := {a}, colTail := ∅ } [] rest with
    | none => rfl
    | some p =>
      simp only [hookRunAux]

private lemma hookStep_valid {st st' : HookState α} {x : α} {b : Bool}
    (hv : st.Valid) (hxR : x ∉ st.row) (hxB : x ∉ st.colTail)
    (hstep : hookStep st x = some (st', b)) :
    st'.Valid ∧
    st'.row ∪ st'.colTail = insert x (st.row ∪ st.colTail) ∧
    (b = true → st'.row.card = st.row.card + 1 ∧ st'.colTail.card = st.colTail.card) ∧
    (b = false → st'.row.card = st.row.card ∧ st'.colTail.card = st.colTail.card + 1) := by
  rcases hv with ⟨hne, hdisj, hmin⟩
  unfold hookStep at hstep
  dsimp only at hstep
  split_ifs at hstep with hhi hlt
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    set y := (st.row.filter (x < ·)).min' hhi
    have hy_mem : y ∈ st.row.filter (x < ·) := Finset.min'_mem _ hhi
    have hyR : y ∈ st.row := (mem_filter.mp hy_mem).1
    have hxy : x < y := (mem_filter.mp hy_mem).2
    have hyB : y ∉ st.colTail := Finset.disjoint_left.mp hdisj hyR
    have hx_not_erase : x ∉ st.row.erase y := fun h => hxR (mem_of_mem_erase h)
    refine ⟨⟨⟨x, mem_insert_self _ _⟩, ?_, ?_⟩, ?_, by simp, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha ha'
      rcases mem_insert.mp ha with rfl | ha''
      · rcases mem_insert.mp ha' with hxy' | haB
        · exact ne_of_lt hxy hxy'
        · exact hxB haB
      · rcases mem_insert.mp ha' with rfl | haB
        · exact (mem_erase.mp ha'').1 rfl
        · exact Finset.disjoint_left.mp hdisj (mem_of_mem_erase ha'') haB
    · intro c hc hne'
      rcases mem_insert.mp hc with rfl | hcB
      · exact lt_of_le_of_lt (Finset.min'_le _ x (mem_insert_self _ _)) hxy
      · exact lt_trans (lt_of_le_of_lt (Finset.min'_le _ x (mem_insert_self _ _)) hxy) (hlt c hcB)
    · ext a
      simp only [mem_union, mem_insert, mem_erase]
      by_cases hay : a = y
      · subst hay; simp [hyR]
      · tauto
    · intro _
      refine ⟨?_, Finset.card_insert_of_notMem hyB⟩
      rw [Finset.card_insert_of_notMem hx_not_erase, Finset.card_erase_of_mem hyR]
      have : 1 ≤ st.row.card := Finset.card_pos.mpr hne
      omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    refine ⟨⟨⟨x, mem_insert_self _ _⟩, ?_, ?_⟩, ?_, ?_, by simp⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨hxB, hdisj⟩
    · intro c hc hne'
      have hle : (insert x st.row).min' hne' ≤ st.row.min' hne :=
        Finset.min'_le _ _ (mem_insert_of_mem (Finset.min'_mem _ hne))
      exact lt_of_le_of_lt hle (hmin c hc hne)
    · ext a; simp [mem_union, mem_insert]
    · intro _
      exact ⟨Finset.card_insert_of_notMem hxR, rfl⟩

/-- `hookUnstep` is a left inverse to `hookStep`. -/
private lemma hookUnstep_hookStep {st st' : HookState α} {x : α} {b : Bool}
    (hv : st.Valid) (hxR : x ∉ st.row) (hxB : x ∉ st.colTail)
    (hstep : hookStep st x = some (st', b)) :
    hookUnstep st' b = some (st, x) := by
  rcases hv with ⟨hne, hdisj, hmin⟩
  unfold hookStep at hstep
  dsimp only at hstep
  split_ifs at hstep with hhi hlt
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    set y := (st.row.filter (x < ·)).min' hhi
    have hy_mem : y ∈ st.row.filter (x < ·) := Finset.min'_mem _ hhi
    have hyR : y ∈ st.row := (mem_filter.mp hy_mem).1
    have hxy : x < y := (mem_filter.mp hy_mem).2
    have hyB : y ∉ st.colTail := Finset.disjoint_left.mp hdisj hyR
    have hBne : (insert y st.colTail).Nonempty := ⟨y, mem_insert_self _ _⟩
    have hBmin : (insert y st.colTail).min' hBne = y := by
      apply le_antisymm
      · exact Finset.min'_le _ y (mem_insert_self _ _)
      · apply Finset.le_min'
        intro c hc
        rcases mem_insert.mp hc with rfl | hcB
        · exact le_rfl
        · exact le_of_lt (hlt c hcB)
    have hlow_ne : ((insert x (st.row.erase y)).filter (· < y)).Nonempty :=
      ⟨x, mem_filter.mpr ⟨mem_insert_self _ _, hxy⟩⟩
    have hlow_max : ((insert x (st.row.erase y)).filter (· < y)).max' hlow_ne = x := by
      apply le_antisymm
      · apply Finset.max'_le
        intro r hr
        rcases mem_filter.mp hr with ⟨hr', hry⟩
        rcases mem_insert.mp hr' with rfl | hr''
        · exact le_rfl
        · by_contra hgt
          have hxr : x < r := lt_of_not_ge hgt
          have hyr : y ≤ r := Finset.min'_le _ r (mem_filter.mpr ⟨mem_of_mem_erase hr'', hxr⟩)
          exact not_lt_of_ge hyr hry
      · exact Finset.le_max' _ x (mem_filter.mpr ⟨mem_insert_self _ _, hxy⟩)
    unfold hookUnstep
    simp only [Bool.false_eq_true, ↓reduceIte, hBne, ↓reduceDIte, hBmin, hlow_ne, hlow_max]
    congr 2
    · cases st
      simp only [HookState.mk.injEq]
      refine ⟨?_, ?_⟩
      · ext a
        simp only [mem_insert, mem_erase]
        by_cases hax : a = x
        · subst hax; simp [hxR, ne_of_lt hxy]
        · by_cases hay : a = y
          · subst hay; simp [hyR]
          · simp [hax, hay]
      · exact Finset.erase_insert hyB
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    have hne' : (insert x st.row).Nonempty := ⟨x, mem_insert_self _ _⟩
    have hcard : 2 ≤ (insert x st.row).card := by
      rw [Finset.card_insert_of_notMem hxR]
      have : 1 ≤ st.row.card := Finset.card_pos.mpr hne
      omega
    have hmax : (insert x st.row).max' hne' = x := by
      apply le_antisymm
      · apply Finset.max'_le
        intro r hr
        rcases mem_insert.mp hr with rfl | hrR
        · exact le_rfl
        · by_contra hgt
          have hxr : x < r := lt_of_not_ge hgt
          exact hhi ⟨r, mem_filter.mpr ⟨hrR, hxr⟩⟩
      · exact Finset.le_max' _ x (mem_insert_self _ _)
    unfold hookUnstep
    simp only [↓reduceIte, hne', ↓reduceDIte, hcard, hmax, Finset.erase_insert hxR]

/-- `hookStep` is a left inverse to `hookUnstep`, and `hookUnstep` preserves validity and
disjointness of the popped element. -/
private lemma hookStep_hookUnstep {st' st : HookState α} {b : Bool} {x : α}
    (hv' : st'.Valid) (hunstep : hookUnstep st' b = some (st, x)) :
    st.Valid ∧ x ∉ st.row ∧ x ∉ st.colTail ∧
    st'.row ∪ st'.colTail = insert x (st.row ∪ st.colTail) ∧
    (b = true → st.row.card + 1 = st'.row.card ∧ st.colTail.card = st'.colTail.card) ∧
    (b = false → st.row.card = st'.row.card ∧ st.colTail.card + 1 = st'.colTail.card) ∧
    hookStep st x = some (st', b) := by
  rcases hv' with ⟨hne', hdisj', hmin'⟩
  unfold hookUnstep at hunstep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hunstep
    split_ifs at hunstep with hB hlow
    · simp only [Option.some.injEq, Prod.mk.injEq] at hunstep
      rcases hunstep with ⟨rfl, rfl⟩
      set y := st'.colTail.min' hB
      set x' := (st'.row.filter (· < y)).max' hlow
      have hyB : y ∈ st'.colTail := Finset.min'_mem _ hB
      have hyR : y ∉ st'.row := Finset.disjoint_right.mp hdisj' hyB
      have hx'_mem : x' ∈ st'.row.filter (· < y) := Finset.max'_mem _ hlow
      have hx'R : x' ∈ st'.row := (mem_filter.mp hx'_mem).1
      have hx'y : x' < y := (mem_filter.mp hx'_mem).2
      have hx'B : x' ∉ st'.colTail := Finset.disjoint_left.mp hdisj' hx'R
      have hx'_not_row : x' ∉ insert y (st'.row.erase x') := by
        simp [ne_of_lt hx'y]
      have hx'_not_col : x' ∉ st'.colTail.erase y := fun h => hx'B (mem_of_mem_erase h)
      have hne_st : (insert y (st'.row.erase x')).Nonempty := ⟨y, mem_insert_self _ _⟩
      have hdisj_st : Disjoint (insert y (st'.row.erase x')) (st'.colTail.erase y) := by
        rw [Finset.disjoint_left]
        intro a ha ha'
        rcases mem_insert.mp ha with rfl | ha''
        · exact (mem_erase.mp ha').1 rfl
        · exact Finset.disjoint_left.mp hdisj' (mem_of_mem_erase ha'') (mem_of_mem_erase ha')
      have hmin_st : ∀ c ∈ st'.colTail.erase y, ∀ hne : (insert y (st'.row.erase x')).Nonempty,
          (insert y (st'.row.erase x')).min' hne < c := by
        intro c hc hne
        have hyc : y < c := lt_of_le_of_ne (Finset.min'_le _ c (mem_of_mem_erase hc))
          (mem_erase.mp hc).1.symm
        exact lt_of_le_of_lt (Finset.min'_le _ y (mem_insert_self _ _)) hyc
      have hhi_ne : ((insert y (st'.row.erase x')).filter (x' < ·)).Nonempty :=
        ⟨y, mem_filter.mpr ⟨mem_insert_self _ _, hx'y⟩⟩
      have hhi_min : ((insert y (st'.row.erase x')).filter (x' < ·)).min' hhi_ne = y := by
        apply le_antisymm
        · exact Finset.min'_le _ y (mem_filter.mpr ⟨mem_insert_self _ _, hx'y⟩)
        · apply Finset.le_min'
          intro r hr
          rcases mem_filter.mp hr with ⟨hr', hxr⟩
          rcases mem_insert.mp hr' with rfl | hr''
          · exact le_rfl
          · have hrR' : r ∈ st'.row := mem_of_mem_erase hr''
            have hry_ne : r ≠ y := fun h => hyR (h ▸ hrR')
            rcases lt_or_gt_of_ne hry_ne with hry | hyr
            · have hrx : r ≤ x' := Finset.le_max' _ r (mem_filter.mpr ⟨hrR', hry⟩)
              exact (not_lt_of_ge hrx hxr).elim
            · exact le_of_lt hyr
      have hylt : ∀ c ∈ st'.colTail.erase y, y < c := fun c hc =>
        lt_of_le_of_ne (Finset.min'_le _ c (mem_of_mem_erase hc)) (mem_erase.mp hc).1.symm
      refine ⟨⟨hne_st, hdisj_st, hmin_st⟩, hx'_not_row, hx'_not_col, ?_, by simp, ?_, ?_⟩
      · ext a
        simp only [mem_union, mem_insert, mem_erase]
        by_cases hax : a = x'
        · subst hax; simp [hx'R]
        · by_cases hay : a = y
          · subst hay; simp [y, hyB]
          · tauto
      · intro _
        have hy_not_er : y ∉ st'.row.erase x' := fun h => hyR (mem_of_mem_erase h)
        refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hx'R]
          have : 1 ≤ st'.row.card := Finset.card_pos.mpr hne'
          omega
        · rw [Finset.card_erase_of_mem hyB]
          have : 1 ≤ st'.colTail.card := Finset.card_pos.mpr hB
          omega
      · unfold hookStep
        dsimp only
        rw [dite_eq_left hhi_ne, hhi_min, ite_eq_left hylt]
        congr 2
        rcases st' with ⟨row, colTail⟩
        simp only [HookState.mk.injEq]
        refine ⟨?_, Finset.insert_erase hyB⟩
        have hy_not_er : y ∉ row.erase x' := fun h => hyR (mem_of_mem_erase h)
        rw [Finset.erase_insert hy_not_er, Finset.insert_erase hx'R]
  · simp only [↓reduceIte, hne', ↓reduceDIte] at hunstep
    split_ifs at hunstep with hcard
    simp only [Option.some.injEq, Prod.mk.injEq] at hunstep
    rcases hunstep with ⟨rfl, rfl⟩
    set x' := st'.row.max' hne'
    have hx'R : x' ∈ st'.row := Finset.max'_mem _ hne'
    have hx'B : x' ∉ st'.colTail := Finset.disjoint_left.mp hdisj' hx'R
    have hne_st : (st'.row.erase x').Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx'R]; omega
    have hdisj_st : Disjoint (st'.row.erase x') st'.colTail :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj'
    have hmin_eq : (st'.row.erase x').min' hne_st = st'.row.min' hne' := by
      apply le_antisymm
      · have hne_min_max : st'.row.min' hne' ≠ x' := by
          intro heq
          obtain ⟨z, hz⟩ := hne_st
          have h1 : st'.row.min' hne' ≤ z := Finset.min'_le _ z (mem_of_mem_erase hz)
          have h2 : z ≤ x' := Finset.le_max' _ z (mem_of_mem_erase hz)
          exact (mem_erase.mp hz).1 (le_antisymm h2 (heq ▸ h1))
        exact Finset.min'_le _ _ (mem_erase.mpr ⟨hne_min_max, Finset.min'_mem _ hne'⟩)
      · exact Finset.min'_le _ _ (mem_of_mem_erase (Finset.min'_mem _ hne_st))
    have hmin_st : ∀ c ∈ st'.colTail, ∀ hne : (st'.row.erase x').Nonempty,
        (st'.row.erase x').min' hne < c := by
      intro c hc _
      rw [hmin_eq]
      exact hmin' c hc hne'
    have hhi_empty : ¬ ((st'.row.erase x').filter (x' < ·)).Nonempty := by
      rintro ⟨r, hr⟩
      rcases mem_filter.mp hr with ⟨hr', hxr⟩
      exact not_le_of_gt hxr (Finset.le_max' _ r (mem_of_mem_erase hr'))
    refine ⟨⟨hne_st, hdisj_st, hmin_st⟩, Finset.notMem_erase _ _, hx'B, ?_, ?_, by simp, ?_⟩
    · ext a
      simp only [mem_union, mem_insert, mem_erase]
      by_cases hax : a = x'
      · subst hax; simp [hx'R]
      · tauto
    · intro _
      rw [Finset.card_erase_of_mem hx'R]
      exact ⟨by omega, rfl⟩
    · unfold hookStep
      dsimp only
      simp only [hhi_empty, ↓reduceDIte, Finset.insert_erase hx'R]

/-- `hookUnstep` always succeeds when `wentRow = true` and `2 ≤ st.row.card`, or
`wentRow = false` and `st.colTail.Nonempty`. -/
private lemma hookUnstep_isSome {st : HookState α} {b : Bool} (hv : st.Valid)
    (hb : (b = true → 2 ≤ st.row.card) ∧ (b = false → st.colTail.Nonempty)) :
    (hookUnstep st b).isSome := by
  rcases hv with ⟨hne, _, hmin⟩
  unfold hookUnstep
  cases b
  · have hB : st.colTail.Nonempty := hb.2 rfl
    have hlow : (st.row.filter (· < st.colTail.min' hB)).Nonempty :=
      ⟨st.row.min' hne, mem_filter.mpr ⟨Finset.min'_mem _ hne, hmin _ (Finset.min'_mem _ hB) hne⟩⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hB, ↓reduceDIte, hlow, Option.isSome_some]
  · simp [hne, hb.1 rfl]

/-! ## 3. Exact Patience-Sorting + Hook-Column Invariant -/

/-- 1-based rank of `r` inside a finite set `R`. -/
private def rowRank (R : Finset α) (r : α) : ℕ :=
  (R.filter (· < r)).card + 1

private lemma rowRank_pos (R : Finset α) (r : α) : 1 ≤ rowRank R r :=
  Nat.succ_pos _

private lemma rowRank_le_card {R : Finset α} {r : α} (hr : r ∈ R) :
    rowRank R r ≤ R.card := by
  have hsub : R.filter (· < r) ⊆ R.erase r := by
    intro a ha
    rcases mem_filter.mp ha with ⟨haR, har⟩
    exact mem_erase.mpr ⟨ne_of_lt har, haR⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hr] at h1
  have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨r, hr⟩
  unfold rowRank; omega

private lemma rowRank_max' {R : Finset α} (hne : R.Nonempty) :
    rowRank R (R.max' hne) = R.card := by
  have heq : R.filter (· < R.max' hne) = R.erase (R.max' hne) := by
    ext a
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨haR, hlt⟩; exact ⟨ne_of_lt hlt, haR⟩
    · rintro ⟨hne', haR⟩; exact ⟨haR, lt_of_le_of_ne (Finset.le_max' R a haR) hne'⟩
  unfold rowRank
  rw [heq, Finset.card_erase_of_mem (Finset.max'_mem R hne)]
  have hpos : 1 ≤ R.card := Finset.card_pos.mpr hne
  omega

private lemma rowRank_strictMono {R : Finset α} {a b : α} (ha : a ∈ R) (hab : a < b) :
    rowRank R a < rowRank R b := by
  unfold rowRank
  have hlt : R.filter (· < a) ⊂ R.filter (· < b) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hab⟩, ?_⟩
    intro heq
    have : a ∈ R.filter (· < a) := heq ▸ mem_filter.mpr ⟨ha, hab⟩
    exact lt_irrefl a (mem_filter.mp this).2
  have := Finset.card_lt_card hlt
  omega

private lemma exists_mem_rowRank {R : Finset α} {j : ℕ} (hj1 : 1 ≤ j) (hjc : j ≤ R.card) :
    ∃ r ∈ R, rowRank R r = j := by
  let e : Fin R.card ↪o α := R.orderEmbOfFin rfl
  let idx : Fin R.card := ⟨j - 1, by omega⟩
  refine ⟨e idx, Finset.orderEmbOfFin_mem R rfl idx, ?_⟩
  have hfilt : R.filter (· < e idx) = (Finset.univ.filter (· < idx)).image e := by
    ext a
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨haR, hlt⟩
      have ha_im : a ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin R rfl]; exact haR
      rcases ha_im with ⟨i, rfl⟩
      exact ⟨i, e.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem R rfl i, e.lt_iff_lt.mpr hi⟩
  unfold rowRank
  rw [hfilt, Finset.card_image_of_injective _ e.injective]
  have hcard : (Finset.univ.filter (· < idx)).card = idx.val := by
    have heq : Finset.univ.filter (· < idx) = Finset.Iio idx := by ext; simp
    rw [heq, Fin.card_Iio]
  rw [hcard]
  change j - 1 + 1 = j
  omega

/-- The hook-RSK decreasing maximum parameter `M(st)`: equals `st.row.max'` if `colTail = ∅`,
and equals `(st.row.filter (· < st.colTail.min')).max'` otherwise. -/
private def hookDecMax (st : HookState α) (hv : st.Valid) : α :=
  if hB : st.colTail.Nonempty then
    let c2 := st.colTail.min' hB
    let hlow : (st.row.filter (· < c2)).Nonempty :=
      ⟨st.row.min' hv.1, mem_filter.mpr ⟨Finset.min'_mem _ hv.1, hv.2.2 _ (Finset.min'_mem _ hB) hv.1⟩⟩
    (st.row.filter (· < c2)).max' hlow
  else
    st.row.max' hv.1

private lemma hookDecMax_mem_row {st : HookState α} (hv : st.Valid) :
    hookDecMax st hv ∈ st.row := by
  unfold hookDecMax
  split_ifs with hB
  · exact (mem_filter.mp (Finset.max'_mem _ _)).1
  · exact Finset.max'_mem _ hv.1

private lemma hookDecMax_le_rowMax {st : HookState α} (hv : st.Valid) :
    hookDecMax st hv ≤ st.row.max' hv.1 :=
  Finset.le_max' _ _ (hookDecMax_mem_row hv)

/-- Full induction invariant for `hookRun L = some (st, qs)` on a nonempty `Nodup` list `L`. -/
private structure HookInv (L : List α) (st : HookState α) (qs : List Bool) : Prop where
  valid : st.Valid
  elems : st.row ∪ st.colTail = L.toFinset
  qlen : qs.length + 1 = L.length
  qtrue : qs.count true + 1 = st.row.card
  qfalse : qs.count false = st.colTail.card
  row_wit : ∀ r ∈ st.row, IncEnd L (rowRank st.row r) r
  row_min : ∀ r ∈ st.row, ∀ e, IncEnd L (rowRank st.row r) e → r ≤ e
  no_inc : ¬ IncLen L (st.row.card + 1)
  no_dec : ¬ DecLen L (st.colTail.card + 2)
  dec_wit : DecEnd L (st.colTail.card + 1) (hookDecMax st valid)
  dec_max : ∀ e, DecEnd L (st.colTail.card + 1) e → e ≤ hookDecMax st valid
  prev_le : ∀ hB : st.colTail.Nonempty, ∀ e,
    DecEnd L st.colTail.card e → e ≤ max (st.colTail.min' hB) (st.row.max' valid.1)
  prev_wit : ∀ hB : st.colTail.Nonempty,
    st.row.max' valid.1 < st.colTail.min' hB → DecEnd L st.colTail.card (st.colTail.min' hB)

private lemma hookInv_singleton (a : α) :
    HookInv [a] { row := {a}, colTail := ∅ } [] := by
  have hv : ({ row := ({a} : Finset α), colTail := ∅ } : HookState α).Valid :=
    ⟨Finset.singleton_nonempty a, by simp, by simp⟩
  refine
    { valid := hv
      elems := by simp
      qlen := rfl
      qtrue := by simp
      qfalse := by simp
      row_wit := by
        intro r hr
        rw [mem_singleton] at hr; subst hr
        have hrank : rowRank ({r} : Finset α) r = 1 := by
          unfold rowRank; simp
        rw [hrank]
        exact ⟨[r], List.Sublist.refl _, List.pairwise_singleton _ _, rfl, rfl⟩
      row_min := by
        intro r hr e he
        rw [mem_singleton] at hr; subst hr
        rcases he with ⟨s, hs, _, _, hlast⟩
        have hmem : e ∈ [r] := hs.subset (List.mem_of_getLast? hlast)
        simp only [List.mem_singleton] at hmem
        rw [hmem]
      no_inc := by
        rintro ⟨s, hs, _, hlen⟩
        have := hs.length_le
        simp at this hlen; omega
      no_dec := by
        rintro ⟨s, hs, _, hlen⟩
        have := hs.length_le
        simp at this hlen; omega
      dec_wit := by
        have hM : hookDecMax { row := {a}, colTail := ∅ } hv = a := by
          simp [hookDecMax]
        rw [hM]
        exact ⟨[a], List.Sublist.refl _, List.pairwise_singleton _ _, rfl, rfl⟩
      dec_max := by
        intro e he
        have hM : hookDecMax { row := {a}, colTail := ∅ } hv = a := by
          simp [hookDecMax]
        rw [hM]
        rcases he with ⟨s, hs, _, _, hlast⟩
        have hmem : e ∈ [a] := hs.subset (List.mem_of_getLast? hlast)
        simp only [List.mem_singleton] at hmem
        rw [hmem]
      prev_le := by intro hB; simp at hB
      prev_wit := by intro hB; simp at hB }

/-- Core induction step: advancing `HookInv` by appending `x ∉ L`.
Either `hookStep st x` succeeds and preserves `HookInv`, or `hookStep st x = none` and
`L ++ [x]` already has defect `k + d ≤ (L ++ [x]).length`. -/
private lemma hookInv_step {L : List α} {st : HookState α} {qs : List Bool} {x : α}
    (inv : HookInv L st qs) (hxL : x ∉ L) (hnd : L.Nodup) :
    match hookStep st x with
    | some (st', b) => HookInv (L ++ [x]) st' (qs ++ [b])
    | none =>
      ∃ k d, 1 ≤ k ∧ 1 ≤ d ∧ k + d ≤ (L ++ [x]).length ∧
        ¬ IncLen (L ++ [x]) (k + 1) ∧ ¬ DecLen (L ++ [x]) (d + 1) := by
  have hxU : x ∉ st.row ∪ st.colTail := by rw [inv.elems]; simpa using hxL
  have hxR : x ∉ st.row := fun h => hxU (mem_union_left _ h)
  have hxB : x ∉ st.colTail := fun h => hxU (mem_union_right _ h)
  have hcard_sum : st.row.card + st.colTail.card = L.length := by
    rw [← Finset.card_union_of_disjoint inv.valid.2.1, inv.elems, List.toFinset_card_of_nodup hnd]
  have hne : st.row.Nonempty := inv.valid.1
  unfold hookStep
  dsimp only
  split_ifs with hhi hlt
  · -- Case B1: x bumps y = higher.min' into colTail (succeeds!)
    set y := (st.row.filter (x < ·)).min' hhi
    set st' : HookState α := { row := insert x (st.row.erase y), colTail := insert y st.colTail }
    have hstep_eq : hookStep st x = some (st', false) := by
      unfold hookStep; dsimp only
      rw [dite_eq_left hhi, ite_eq_left hlt]
    obtain ⟨hv', helems', _, hcards'⟩ := hookStep_valid inv.valid hxR hxB hstep_eq
    have hy_mem : y ∈ st.row.filter (x < ·) := Finset.min'_mem _ hhi
    have hyR : y ∈ st.row := (mem_filter.mp hy_mem).1
    have hxy : x < y := (mem_filter.mp hy_mem).2
    have hno_between : ∀ r ∈ st.row, r < y ↔ r < x := by
      intro r hr
      constructor
      · intro hry
        by_contra hge
        have hxr : x < r := lt_of_le_of_ne (not_lt.mp hge) (fun h => hxR (h ▸ hr))
        exact not_le_of_gt hry (Finset.min'_le _ r (mem_filter.mpr ⟨hr, hxr⟩))
      · intro hrx; exact lt_trans hrx hxy
    have hrank_x : rowRank st'.row x = rowRank st.row y := by
      unfold rowRank
      congr 1; congr 1
      ext a
      simp only [st', mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hay, haR⟩, hax⟩
        · exact (lt_irrefl _ hax).elim
        · exact ⟨haR, (hno_between a haR).mpr hax⟩
      · rintro ⟨haR, hay⟩
        exact ⟨Or.inr ⟨ne_of_lt hay, haR⟩, (hno_between a haR).mp hay⟩
    have hrank_other : ∀ r ∈ st.row.erase y, rowRank st'.row r = rowRank st.row r := by
      intro r hr
      have hrR : r ∈ st.row := mem_of_mem_erase hr
      have hry_ne : r ≠ y := (mem_erase.mp hr).1
      unfold rowRank
      congr 1
      rcases lt_or_gt_of_ne hry_ne with hry | hyr
      · have hrx : r < x := (hno_between r hrR).mp hry
        congr 1
        ext a
        simp only [st', mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, haR⟩, har⟩
          · exact (lt_asymm hrx har).elim
          · exact ⟨haR, har⟩
        · rintro ⟨haR, har⟩
          exact ⟨Or.inr ⟨ne_of_lt (lt_trans har hry), haR⟩, har⟩
      · have hxr : x < r := lt_trans hxy hyr
        have hfilt : st'.row.filter (· < r) = insert x ((st.row.filter (· < r)).erase y) := by
          ext a
          simp only [st', mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hay, haR⟩, har⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hay, haR, har⟩
          · rintro (rfl | ⟨hay, haR, har⟩)
            · exact ⟨Or.inl rfl, hxr⟩
            · exact ⟨Or.inr ⟨hay, haR⟩, har⟩
        rw [hfilt]
        have hx_not : x ∉ (st.row.filter (· < r)).erase y := fun h =>
          hxR (mem_filter.mp (mem_of_mem_erase h)).1
        have hy_in : y ∈ st.row.filter (· < r) := mem_filter.mpr ⟨hyR, hyr⟩
        rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hy_in]
        have : 1 ≤ (st.row.filter (· < r)).card := Finset.card_pos.mpr ⟨y, hy_in⟩
        omega
    have hBne' : st'.colTail.Nonempty := ⟨y, mem_insert_self _ _⟩
    have hBmin' : st'.colTail.min' hBne' = y := by
      apply le_antisymm
      · exact Finset.min'_le _ y (mem_insert_self _ _)
      · apply Finset.le_min'
        intro c hc
        rcases mem_insert.mp hc with rfl | hcB
        · exact le_rfl
        · exact le_of_lt (hlt c hcB)
    have hM'_eq : hookDecMax st' hv' = x := by
      unfold hookDecMax
      simp only [hBne', ↓reduceDIte, hBmin']
      apply le_antisymm
      · apply Finset.max'_le
        intro r hr
        rcases mem_filter.mp hr with ⟨hr', hry⟩
        rcases mem_insert.mp hr' with rfl | hr''
        · exact le_rfl
        · exact le_of_lt ((hno_between r (mem_of_mem_erase hr'')).mp hry)
      · exact Finset.le_max' _ x (mem_filter.mpr ⟨mem_insert_self _ _, hxy⟩)
    have hy_le_M : y ≤ hookDecMax st inv.valid := by
      unfold hookDecMax
      split_ifs with hB
      · exact Finset.le_max' (st.row.filter (· < st.colTail.min' hB)) y
          (mem_filter.mpr ⟨hyR, hlt (st.colTail.min' hB) (Finset.min'_mem st.colTail hB)⟩)
      · exact Finset.le_max' _ y hyR
    have hdec_x : DecEnd (L ++ [x]) (st.colTail.card + 2) x :=
      decEnd_extend inv.dec_wit (lt_of_lt_of_le hxy hy_le_M)
    have hcard_row' : st'.row.card = st.row.card := (hcards' rfl).1
    have hcard_col' : st'.colTail.card = st.colTail.card + 1 := (hcards' rfl).2
    refine
      { valid := hv'
        elems := by rw [helems', inv.elems]; simp
        qlen := by simp [inv.qlen]
        qtrue := by simp [hcard_row', inv.qtrue]
        qfalse := by simp [hcard_col', inv.qfalse]
        row_wit := ?_
        row_min := ?_
        no_inc := ?_
        no_dec := ?_
        dec_wit := by rw [hcard_col', hM'_eq]; exact hdec_x
        dec_max := ?_
        prev_le := ?_
        prev_wit := ?_ }
    · -- row_wit
      intro r hr
      rcases mem_insert.mp hr with hrx | hr'
      · rw [hrx, hrank_x]
        by_cases h1 : rowRank st.row y = 1
        · rw [h1]; exact incEnd_singleton_append
        · have hge2 : 2 ≤ rowRank st.row y := by have := rowRank_pos st.row y; omega
          have hjle : rowRank st.row y - 1 ≤ st.row.card := by
            have := rowRank_le_card hyR; omega
          obtain ⟨z, hzR, hzrk⟩ := exists_mem_rowRank (by omega) hjle
          have hzy : z < y := by
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hyz
            · omega
            · have := rowRank_strictMono hyR hyz; omega
          have hzx : z < x := (hno_between z hzR).mp hzy
          have hzwit := inv.row_wit z hzR
          rw [hzrk] at hzwit
          have := incEnd_extend hzwit hzx
          rwa [show rowRank st.row y - 1 + 1 = rowRank st.row y by omega] at this
      · rw [hrank_other r hr']
        exact incEnd_append_right (inv.row_wit r (mem_of_mem_erase hr'))
    · -- row_min
      intro r hr e he
      rcases mem_insert.mp hr with hrx | hr'
      · rw [hrx, hrank_x] at he
        rw [hrx]
        rw [incEnd_append_iff (rowRank_pos st.row y)] at he
        rcases he with hL | ⟨hex, _⟩
        · exact le_of_lt (lt_of_lt_of_le hxy (inv.row_min y hyR e hL))
        · rw [hex]
      · rw [hrank_other r hr'] at he
        have hrR : r ∈ st.row := mem_of_mem_erase hr'
        rw [incEnd_append_iff (rowRank_pos st.row r)] at he
        rcases he with hL | ⟨hex, h1 | ⟨e', he', he'x⟩⟩
        · exact inv.row_min r hrR e hL
        · -- r ∈ st.row.erase y has rank 1, so r < y (since rank y ≥ 1 and r ≠ y), hence r < x
          rw [hex]
          have hry : r < y := by
            by_contra hge
            have hyr : y < r := lt_of_le_of_ne (not_lt.mp hge) (mem_erase.mp hr').1.symm
            have := rowRank_strictMono hyR hyr
            have := rowRank_pos st.row y
            omega
          exact le_of_lt ((hno_between r hrR).mp hry)
        · -- If r > x then y < r, so rank r - 1 ≥ rank y; let z have rank r - 1, then y ≤ z ≤ e' < x!
          rw [hex]
          by_contra hgt
          have hxr : x < r := lt_of_not_ge hgt
          have hyr : y < r := lt_of_le_of_ne (Finset.min'_le _ r (mem_filter.mpr ⟨hrR, hxr⟩))
            (mem_erase.mp hr').1.symm
          have hrk_lt : rowRank st.row y < rowRank st.row r := rowRank_strictMono hyR hyr
          have hj1 : 1 ≤ rowRank st.row r - 1 := by have := rowRank_pos st.row y; omega
          have hjle : rowRank st.row r - 1 ≤ st.row.card := by
            have := rowRank_le_card hrR; omega
          obtain ⟨z, hzR, hzrk⟩ := exists_mem_rowRank hj1 hjle
          have hyz : y ≤ z := by
            by_contra hzy
            have := rowRank_strictMono hzR (lt_of_not_ge hzy)
            omega
          have hze' : z ≤ e' := inv.row_min z hzR e' (hzrk.symm ▸ he')
          exact not_lt_of_ge (le_trans hyz hze') (lt_trans he'x hxy)
    · -- no_inc
      rw [hcard_row']
      intro h
      obtain ⟨e, he⟩ := (incLen_iff_exists_incEnd (by omega)).mp h
      rw [incEnd_append_iff (by omega)] at he
      rcases he with hL | ⟨_, h1 | ⟨e', he', he'x⟩⟩
      · exact inv.no_inc ((incLen_iff_exists_incEnd (by omega)).mpr ⟨e, hL⟩)
      · have : 1 ≤ st.row.card := Finset.card_pos.mpr hne; omega
      · have hmax_rk := rowRank_max' hne
        have hle := inv.row_min (st.row.max' hne) (Finset.max'_mem _ hne) e'
          (by rwa [hmax_rk])
        have hyle : y ≤ st.row.max' hne := Finset.le_max' _ y hyR
        exact not_lt_of_ge (le_trans hyle hle) (lt_trans he'x hxy)
    · -- no_dec
      rw [hcard_col']
      exact not_decLen_append_add_two inv.no_dec
    · -- dec_max
      intro e he
      rw [hM'_eq]
      rw [hcard_col'] at he
      rw [decEnd_append_iff (by omega)] at he
      rcases he with hL | ⟨hex, _⟩
      · exact (inv.no_dec ((decLen_iff_exists_decEnd (by omega)).mpr ⟨e, hL⟩)).elim
      · rw [hex]
    · -- prev_le
      intro hB' e he
      rw [hBmin']
      rw [hcard_col'] at he
      rw [decEnd_append_iff (by omega)] at he
      rcases he with hL | ⟨hex, _⟩
      · have heM : e ≤ hookDecMax st inv.valid := inv.dec_max e hL
        by_cases hy_max : y = st.row.max' hne
        · exact le_trans (le_trans heM (hookDecMax_le_rowMax inv.valid))
            (by rw [← hy_max]; exact le_max_left _ _)
        · have hmax_mem : st.row.max' hne ∈ st'.row :=
            mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hy_max, Finset.max'_mem _ hne⟩)
          have hle_max' : st.row.max' hne ≤ st'.row.max' hv'.1 := Finset.le_max' _ _ hmax_mem
          exact le_trans (le_trans heM (hookDecMax_le_rowMax inv.valid))
            (le_trans hle_max' (le_max_right _ _))
      · rw [hex]; exact le_trans (le_of_lt hxy) (le_max_left _ _)
    · -- prev_wit
      intro hB' hlt_max
      rw [hBmin'] at hlt_max ⊢
      rw [hcard_col']
      -- Since st'.row.max' < y, y MUST be st.row.max'
      have hy_max : y = st.row.max' hne := by
        by_contra hne_max
        have hmem : st.row.max' hne ∈ st'.row :=
          mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hne_max, Finset.max'_mem _ hne⟩)
        have hle1 : st.row.max' hne ≤ st'.row.max' hv'.1 := Finset.le_max' _ _ hmem
        have hle2 : y ≤ st.row.max' hne := Finset.le_max' _ y hyR
        exact not_le_of_gt hlt_max (le_trans hle2 hle1)
      have hM_eq_y : hookDecMax st inv.valid = y := by
        apply le_antisymm
        · rw [hy_max]; exact hookDecMax_le_rowMax inv.valid
        · exact hy_le_M
      exact decEnd_append_right (hM_eq_y ▸ inv.dec_wit)
  · -- Case B2: x bumps y = higher.min', but ∃ c ∈ colTail with c ≤ y (hookStep returns none!)
    push Not at hlt
    obtain ⟨c0, hc0B, hc0y⟩ := hlt
    set y := (st.row.filter (x < ·)).min' hhi
    have hy_mem : y ∈ st.row.filter (x < ·) := Finset.min'_mem _ hhi
    have hyR : y ∈ st.row := (mem_filter.mp hy_mem).1
    have hxy : x < y := (mem_filter.mp hy_mem).2
    have hBne : st.colTail.Nonempty := ⟨c0, hc0B⟩
    set c2 := st.colTail.min' hBne
    have hc2y : c2 < y := lt_of_le_of_ne (le_trans (Finset.min'_le _ c0 hc0B) hc0y)
      (fun h => Finset.disjoint_right.mp inv.valid.2.1 (Finset.min'_mem _ hBne) (by change c2 ∈ st.row; rw [h]; exact hyR))
    set M := hookDecMax st inv.valid
    have hMR : M ∈ st.row := hookDecMax_mem_row inv.valid
    have hMc2 : M < c2 := by
      have hlow : (st.row.filter (· < c2)).Nonempty :=
        ⟨st.row.min' hne, mem_filter.mpr ⟨Finset.min'_mem _ hne, inv.valid.2.2 _ (Finset.min'_mem _ hBne) hne⟩⟩
      have hMeq : M = (st.row.filter (· < c2)).max' hlow := by
        simp only [M, hookDecMax, hBne, ↓reduceDIte, c2]
      have hM_mem : M ∈ st.row.filter (· < c2) := hMeq ▸ Finset.max'_mem _ hlow
      exact (mem_filter.mp hM_mem).2
    have hMy : M < y := lt_trans hMc2 hc2y
    -- Since M ∈ st.row and M < y = min {r ∈ st.row | x < r}, we MUST have M < x!
    have hMx : M < x := by
      by_contra hge
      have hxM : x < M := lt_of_le_of_ne (not_lt.mp hge) (fun h => hxR (h ▸ hMR))
      exact not_le_of_gt hMy (Finset.min'_le _ M (mem_filter.mpr ⟨hMR, hxM⟩))
    -- Neither lis nor lds increases!
    have hnoI : ¬ IncLen (L ++ [x]) (st.row.card + 1) := by
      intro h
      obtain ⟨e, he⟩ := (incLen_iff_exists_incEnd (by omega)).mp h
      rw [incEnd_append_iff (by omega)] at he
      rcases he with hL | ⟨rfl, h1 | ⟨e', he', he'x⟩⟩
      · exact inv.no_inc ((incLen_iff_exists_incEnd (by omega)).mpr ⟨e, hL⟩)
      · have : 1 ≤ st.row.card := Finset.card_pos.mpr hne; omega
      · have hle := inv.row_min (st.row.max' hne) (Finset.max'_mem _ hne) e'
          (by rwa [rowRank_max' hne])
        exact not_lt_of_ge (le_trans (Finset.le_max' _ y hyR) hle) (lt_trans he'x hxy)
    have hnoD : ¬ DecLen (L ++ [x]) (st.colTail.card + 2) := by
      intro h
      obtain ⟨e, he⟩ := (decLen_iff_exists_decEnd (by omega)).mp h
      rw [decEnd_append_iff (by omega)] at he
      rcases he with hL | ⟨rfl, h1 | ⟨e', he', hxe'⟩⟩
      · exact inv.no_dec ((decLen_iff_exists_decEnd (by omega)).mpr ⟨e, hL⟩)
      · omega
      · have he'M : e' ≤ M := inv.dec_max e' he'
        exact not_lt_of_ge (le_trans he'M (le_of_lt hMx)) hxe'
    refine ⟨st.row.card, st.colTail.card + 1, Finset.card_pos.mpr hne, by omega, ?_, hnoI, hnoD⟩
    simp; omega
  · -- Case A: higher = ∅, so x > st.row.max' (appends to row!)
    set st' : HookState α := { row := insert x st.row, colTail := st.colTail }
    have hstep_eq : hookStep st x = some (st', true) := by
      unfold hookStep; simp [hhi, st']
    obtain ⟨hv', helems', hcards', _⟩ := hookStep_valid inv.valid hxR hxB hstep_eq
    have hrx : ∀ r ∈ st.row, r < x := by
      intro r hr
      by_contra hge
      have hxr : x < r := lt_of_le_of_ne (not_lt.mp hge) (fun h => hxR (h ▸ hr))
      exact hhi ⟨r, mem_filter.mpr ⟨hr, hxr⟩⟩
    have hmax_lt_x : st.row.max' hne < x := hrx _ (Finset.max'_mem _ hne)
    have hmax'_eq : st'.row.max' hv'.1 = x := by
      apply le_antisymm
      · apply Finset.max'_le
        intro r hr
        rcases mem_insert.mp hr with rfl | hrR
        · exact le_rfl
        · exact le_of_lt (hrx r hrR)
      · exact Finset.le_max' _ x (mem_insert_self _ _)
    have hrank_x : rowRank st'.row x = st.row.card + 1 := by
      have hfilt : st'.row.filter (· < x) = st.row := by
        ext a
        simp only [st', mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | haR, hax⟩
          · exact (lt_irrefl _ hax).elim
          · exact haR
        · intro haR; exact ⟨Or.inr haR, hrx a haR⟩
      unfold rowRank; rw [hfilt]
    have hrank_old : ∀ r ∈ st.row, rowRank st'.row r = rowRank st.row r := by
      intro r hr
      unfold rowRank
      congr 1; congr 1
      ext a
      simp only [st', mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | haR, har⟩
        · exact (lt_asymm (hrx r hr) har).elim
        · exact ⟨haR, har⟩
      · rintro ⟨haR, har⟩; exact ⟨Or.inr haR, har⟩
    have hcard_row' : st'.row.card = st.row.card + 1 := (hcards' rfl).1
    have hcard_col' : st'.colTail.card = st.colTail.card := (hcards' rfl).2
    refine
      { valid := hv'
        elems := by rw [helems', inv.elems]; simp
        qlen := by simp [inv.qlen]
        qtrue := by simp [hcard_row', inv.qtrue]
        qfalse := by simp [hcard_col', inv.qfalse]
        row_wit := ?_
        row_min := ?_
        no_inc := by rw [hcard_row']; exact not_incLen_append_add_two inv.no_inc
        no_dec := ?_
        dec_wit := ?_
        dec_max := ?_
        prev_le := ?_
        prev_wit := ?_ }
    · -- row_wit
      intro r hr
      rcases mem_insert.mp hr with hrx' | hrR
      · rw [hrx', hrank_x]
        have hw := inv.row_wit (st.row.max' hne) (Finset.max'_mem _ hne)
        rw [rowRank_max' hne] at hw
        exact incEnd_extend hw hmax_lt_x
      · rw [hrank_old r hrR]
        exact incEnd_append_right (inv.row_wit r hrR)
    · -- row_min
      intro r hr e he
      rcases mem_insert.mp hr with hrx' | hrR
      · rw [hrx', hrank_x] at he
        rw [hrx']
        rw [incEnd_append_iff (by omega)] at he
        rcases he with hL | ⟨hex, _⟩
        · exact (inv.no_inc ((incLen_iff_exists_incEnd (by omega)).mpr ⟨e, hL⟩)).elim
        · rw [hex]
      · rw [hrank_old r hrR] at he
        rw [incEnd_append_iff (rowRank_pos st.row r)] at he
        rcases he with hL | ⟨hex, _⟩
        · exact inv.row_min r hrR e hL
        · rw [hex]; exact le_of_lt (hrx r hrR)
    · -- no_dec: M ≤ st.row.max' < x, so x cannot extend a dec subseq of len d
      rw [hcard_col']
      intro h
      obtain ⟨e, he⟩ := (decLen_iff_exists_decEnd (by omega)).mp h
      rw [decEnd_append_iff (by omega)] at he
      rcases he with hL | ⟨_, h1 | ⟨e', he', hxe'⟩⟩
      · exact inv.no_dec ((decLen_iff_exists_decEnd (by omega)).mpr ⟨e, hL⟩)
      · omega
      · have he'M : e' ≤ hookDecMax st inv.valid := inv.dec_max e' he'
        have hMx : hookDecMax st inv.valid < x :=
          lt_of_le_of_lt (hookDecMax_le_rowMax inv.valid) hmax_lt_x
        exact not_lt_of_ge (le_trans he'M (le_of_lt hMx)) hxe'
    · -- dec_wit
      rw [hcard_col']
      unfold hookDecMax
      split_ifs with hB
      · set c2 := st'.colTail.min' hB
        by_cases hxc2 : x < c2
        · have hlow' : (st'.row.filter (· < c2)).Nonempty :=
            ⟨x, mem_filter.mpr ⟨mem_insert_self _ _, hxc2⟩⟩
          have hmax_filt : (st'.row.filter (· < c2)).max' hlow' = x := by
            apply le_antisymm
            · apply Finset.max'_le
              intro r hr
              exact Finset.le_max' _ r (mem_filter.mp hr).1 |> fun h => hmax'_eq ▸ h
            · exact Finset.le_max' _ x (mem_filter.mpr ⟨mem_insert_self _ _, hxc2⟩)
          rw [hmax_filt]
          have hprev := inv.prev_wit hB (lt_trans hmax_lt_x hxc2)
          exact decEnd_extend hprev hxc2
        · have hfilt_eq : st'.row.filter (· < c2) = st.row.filter (· < c2) := by
            ext a
            simp only [st', mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | haR, hac⟩
              · exact (hxc2 hac).elim
              · exact ⟨haR, hac⟩
            · rintro ⟨haR, hac⟩; exact ⟨Or.inr haR, hac⟩
          have hlow' : (st'.row.filter (· < c2)).Nonempty :=
            ⟨st'.row.min' hv'.1, mem_filter.mpr ⟨Finset.min'_mem _ hv'.1, hv'.2.2 _ (Finset.min'_mem _ hB) hv'.1⟩⟩
          have hM_eq : (st'.row.filter (· < c2)).max' hlow' = hookDecMax st inv.valid := by
            have hB0 : st.colTail.Nonempty := hB
            simp only [hookDecMax, hB0, ↓reduceDIte]
            congr 1
          rw [hM_eq]
          exact decEnd_append_right inv.dec_wit
      · rw [hmax'_eq]
        have hcol0 : st.colTail.card = 0 := by
          rw [Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty.mp hB]
        rw [hcol0]
        exact decEnd_singleton_append
    · -- dec_max
      intro e he
      rw [hcard_col'] at he
      unfold hookDecMax
      split_ifs with hB
      · set c2 := st'.colTail.min' hB
        rw [decEnd_append_iff (by omega)] at he
        rcases he with hL | ⟨hex, h1 | ⟨e', he', hxe'⟩⟩
        · have heM : e ≤ hookDecMax st inv.valid := inv.dec_max e hL
          have hM_in : hookDecMax st inv.valid ∈ st'.row.filter (· < c2) := by
            have hB0 : st.colTail.Nonempty := hB
            have hM_mem : hookDecMax st inv.valid ∈ st.row.filter (· < c2) := by
              simp only [hookDecMax, hB0, ↓reduceDIte]
              exact Finset.max'_mem _ _
            exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hM_mem).1, (mem_filter.mp hM_mem).2⟩
          exact le_trans heM (Finset.le_max' _ _ hM_in)
        · have : 1 ≤ st.colTail.card := Finset.card_pos.mpr hB; omega
        · rw [hex]
          have he'_le : e' ≤ max c2 (st.row.max' hne) := inv.prev_le hB e' he'
          have hxc2 : x < c2 := by
            rcases le_max_iff.mp he'_le with h1 | h2
            · exact lt_of_lt_of_le hxe' h1
            · exact (lt_asymm hmax_lt_x (lt_of_lt_of_le hxe' h2)).elim
          exact Finset.le_max' _ x (mem_filter.mpr ⟨mem_insert_self _ _, hxc2⟩)
      · rw [hmax'_eq]
        have hcol0 : st.colTail.card = 0 := by
          rw [Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty.mp hB]
        rw [hcol0] at he
        rw [decEnd_append_iff (by omega)] at he
        rcases he with hL | ⟨hex, _⟩
        · exact le_of_lt (lt_of_le_of_lt (inv.dec_max e (hcol0 ▸ hL))
            (lt_of_le_of_lt (hookDecMax_le_rowMax inv.valid) hmax_lt_x))
        · rw [hex]
    · -- prev_le
      intro hB e he
      rw [hmax'_eq]
      have hpos : 1 ≤ st.colTail.card := Finset.card_pos.mpr hB
      rw [decEnd_append_iff hpos] at he
      rcases he with hL | ⟨hex, _⟩
      · have hle := inv.prev_le hB e hL
        exact le_trans hle (max_le_max_left _ (le_of_lt hmax_lt_x))
      · rw [hex]; exact le_max_right _ _
    · -- prev_wit
      intro hB hlt_max
      rw [hmax'_eq] at hlt_max
      exact decEnd_append_right (inv.prev_wit hB (lt_trans hmax_lt_x hlt_max))

/-- Main invariant theorem for `hookRun`: for any nonempty `Nodup` list `L`,
either `hookRun L = some (st, qs)` with `HookInv L st qs`, or `hookRun L = none` and `L` has
strictly sub-hook `lis + lds ≤ L.length`. -/
private lemma hookRun_spec {L : List α} (hne : L ≠ []) (hnd : L.Nodup) :
    match hookRun L with
    | some (st, qs) => HookInv L st qs
    | none =>
      ∃ k d, k + d ≤ L.length ∧ ¬ IncLen L (k + 1) ∧ ¬ DecLen L (d + 1) := by
  induction L using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton L' x ih =>
    cases L' with
    | nil =>
      simp only [List.nil_append, hookRun, hookRunAux]
      exact hookInv_singleton x
    | cons a t =>
      have hL'ne : a :: t ≠ [] := List.cons_ne_nil _ _
      have hnd' : (a :: t).Nodup ∧ x ∉ a :: t := by
        rw [List.nodup_append] at hnd
        exact ⟨hnd.1, fun hx => hnd.2.2 x hx x (List.mem_singleton_self x) rfl⟩
      have ih' := ih hL'ne hnd'.1
      rw [hookRun_append_singleton hL'ne x]
      cases hrun : hookRun (a :: t) with
      | none =>
        rw [hrun] at ih'
        rcases ih' with ⟨k, d, hsum, hk, hd⟩
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0
          exact hk ⟨[a], List.singleton_sublist.mpr (List.mem_cons_self),
            List.pairwise_singleton _ _, rfl⟩
        have hd1 : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0
          exact hd ⟨[a], List.singleton_sublist.mpr (List.mem_cons_self),
            List.pairwise_singleton _ _, rfl⟩
        obtain ⟨k', d', _, _, hsum', hk', hd'⟩ := append_sum_bound (x := x) hk1 hd1 hk hd
        exact ⟨k', d', by simp [List.length_append] at hsum ⊢; omega, hk', hd'⟩
      | some p =>
        rw [hrun] at ih'
        have hstep := hookInv_step ih' hnd'.2 hnd'.1
        dsimp only
        cases hs : hookStep p.1 x with
        | none =>
          rw [hs] at hstep
          dsimp only at hstep ⊢
          rcases hstep with ⟨k, d, _, _, hsum, hk, hd⟩
          exact ⟨k, d, hsum, hk, hd⟩
        | some q =>
          rw [hs] at hstep
          dsimp only at hstep ⊢
          exact hstep

/-! ## 4. Round-Trip Bijection Between `hookRun` and `hookUnrun` -/

private lemma hookUnrun_go_append_singleton (st : HookState α) (qs : List Bool) (b : Bool) :
    hookUnrun.go st (b :: qs.reverse) =
      match hookUnstep st b with
      | none => none
      | some (st', x) =>
        match hookUnrun.go st' qs.reverse with
        | none => none
        | some L => some (L ++ [x]) := rfl

private lemma hookUnrun_hookRun {L : List α} {st : HookState α} {qs : List Bool}
    (hne : L ≠ []) (hnd : L.Nodup) (hrun : hookRun L = some (st, qs)) :
    hookUnrun st qs = some L := by
  induction L using List.reverseRecOn generalizing st qs with
  | nil => exact (hne rfl).elim
  | append_singleton L' x ih =>
    cases L' with
    | nil =>
      simp only [List.nil_append, hookRun, hookRunAux, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp [hookUnrun, hookUnrun.go]
    | cons a t =>
      have hL'ne : a :: t ≠ [] := List.cons_ne_nil _ _
      have hnd' : (a :: t).Nodup ∧ x ∉ a :: t := by
        rw [List.nodup_append] at hnd
        exact ⟨hnd.1, fun hx => hnd.2.2 x hx x (List.mem_singleton_self x) rfl⟩
      rw [hookRun_append_singleton hL'ne x] at hrun
      cases hrun' : hookRun (a :: t) with
      | none => rw [hrun'] at hrun; simp at hrun
      | some p =>
        rw [hrun'] at hrun
        dsimp only at hrun
        cases hstep : hookStep p.1 x with
        | none => rw [hstep] at hrun; simp at hrun
        | some q =>
          rw [hstep] at hrun
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, rfl⟩
          have inv' : HookInv (a :: t) p.1 p.2 := by
            have := hookRun_spec hL'ne hnd'.1
            rwa [hrun'] at this
          have hxU : x ∉ p.1.row ∪ p.1.colTail := by rw [inv'.elems]; simpa using hnd'.2
          have hunstep : hookUnstep q.1 q.2 = some (p.1, x) :=
            hookUnstep_hookStep inv'.valid
              (fun h => hxU (mem_union_left _ h)) (fun h => hxU (mem_union_right _ h)) hstep
          have hih := ih hL'ne hnd'.1 hrun'
          unfold hookUnrun at hih ⊢
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            hookUnrun.go, hunstep, hih]

private lemma hookRun_hookUnrun {st : HookState α} {qs : List Bool}
    (hv : st.Valid)
    (htrue : qs.count true + 1 = st.row.card)
    (hfalse : qs.count false = st.colTail.card) :
    ∃ L : List α, hookUnrun st qs = some L ∧
      L ≠ [] ∧ L.Nodup ∧ L.length = qs.length + 1 ∧
      L.toFinset = st.row ∪ st.colTail ∧
      hookRun L = some (st, qs) := by
  induction qs using List.reverseRecOn generalizing st with
  | nil =>
    simp only [List.count_nil, zero_add] at htrue hfalse
    have hBempty : st.colTail = ∅ := Finset.card_eq_zero.mp hfalse.symm
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp htrue.symm
    have hmin_a : st.row.min' hv.1 = a := by
      have : st.row.min' hv.1 ∈ ({a} : Finset α) := ha ▸ Finset.min'_mem _ hv.1
      exact mem_singleton.mp this
    refine ⟨[a], ?_, List.cons_ne_nil _ _, List.nodup_singleton _, rfl, ?_, ?_⟩
    · simp [hookUnrun, hookUnrun.go, hv.1, htrue.symm, hBempty, hmin_a]
    · simp [ha, hBempty]
    · cases st
      simp only at ha hBempty ⊢
      simp [hookRun, hookRunAux, ha, hBempty]
  | append_singleton qs' b ih =>
    have hcan : (b = true → 2 ≤ st.row.card) ∧ (b = false → st.colTail.Nonempty) := by
      constructor
      · rintro rfl
        simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at htrue
        omega
      · rintro rfl
        simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hfalse
        rw [← Finset.card_pos]; omega
    obtain ⟨⟨st', x⟩, hunstep⟩ := Option.isSome_iff_exists.mp (hookUnstep_isSome hv hcan)
    obtain ⟨hv', hxR', hxB', helems', hct, hcf, hstep⟩ := hookStep_hookUnstep hv hunstep
    have htrue' : qs'.count true + 1 = st'.row.card := by
      cases b
      · simp only [List.count_append, List.count_singleton] at htrue
        have := (hcf rfl).1; simp at htrue; omega
      · simp only [List.count_append, List.count_singleton] at htrue
        have := (hct rfl).1; simp at htrue; omega
    have hfalse' : qs'.count false = st'.colTail.card := by
      cases b
      · simp only [List.count_append, List.count_singleton] at hfalse
        have := (hcf rfl).2; simp at hfalse; omega
      · simp only [List.count_append, List.count_singleton] at hfalse
        have := (hct rfl).2; simp at hfalse; omega
    obtain ⟨L', hunrun', hL'ne, hnd', hlen', hfin', hrun'⟩ := ih hv' htrue' hfalse'
    refine ⟨L' ++ [x], ?_, by simp, ?_, by simp [hlen'], ?_, ?_⟩
    · unfold hookUnrun at hunrun' ⊢
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        hookUnrun.go, hunstep, hunrun']
    · rw [List.nodup_append]
      refine ⟨hnd', List.nodup_singleton x, fun a ha b' hb' heq => ?_⟩
      simp only [List.mem_singleton] at hb'
      subst hb'; subst heq
      have haU : a ∈ st'.row ∪ st'.colTail := hfin' ▸ List.mem_toFinset.mpr ha
      rcases mem_union.mp haU with haR | haB
      · exact hxR' haR
      · exact hxB' haB
    · rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, hfin', helems']
      ext a; simp [mem_union, mem_insert]
    · rw [hookRun_append_singleton hL'ne x, hrun']
      dsimp only
      rw [hstep]

end HookRSKCore

/-! ## 5. Bridge Between Permutations and `List.ofFn`, and Schensted's Hook Count -/

private lemma incLen_ofFn_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) :
    IncLen (List.ofFn π) j ↔ j ≤ lis π := by
  constructor
  · rintro ⟨s, hs, hpw, rfl⟩
    rw [List.ofFn_eq_map] at hs
    obtain ⟨idxs, hidxs_sub, rfl⟩ := List.sublist_map_iff.mp hs
    have hidxs_pw : idxs.Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).sublist hidxs_sub
    have hidxs_nd : idxs.Nodup := hidxs_pw.imp ne_of_lt
    have hinc : IsIncSubseq π idxs.toFinset := by
      intro a ha b hb hab
      rw [List.mem_toFinset] at ha hb
      rw [List.pairwise_map] at hpw
      -- Extract from pairwise (· < ·) on idxs and pairwise (π · < π ·) on idxs
      have aux : ∀ l : List (Fin n), l.Pairwise (· < ·) → l.Pairwise (fun u v => π u < π v) →
          ∀ u ∈ l, ∀ v ∈ l, u < v → π u < π v := by
        intro l hl1 hl2
        induction l with
        | nil => intro u hu; simp at hu
        | cons c t ih =>
          rw [List.pairwise_cons] at hl1 hl2
          intro u hu v hv huv
          rcases List.mem_cons.mp hu with rfl | hut <;>
          rcases List.mem_cons.mp hv with rfl | hvt
          · exact (lt_irrefl _ huv).elim
          · exact hl2.1 v hvt
          · exact (lt_asymm huv (hl1.1 u hut)).elim
          · exact ih hl1.2 hl2.2 u hut v hvt huv
      exact aux idxs hidxs_pw hpw a ha b hb hab
    calc (idxs.map π).length = idxs.length := List.length_map _
      _ = idxs.toFinset.card := (List.toFinset_card_of_nodup hidxs_nd).symm
      _ ≤ lis π := card_le_lis hinc
  · intro hj
    obtain ⟨S, hSinc, hScard⟩ := exists_isLIS π
    let l : List (Fin n) := S.sort (· ≤ ·)
    have hl_pw_lt : l.Pairwise (· < ·) :=
      ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
    have hl_sub : l.Sublist (List.finRange n) := by
      -- Any strictly increasing list in `Fin n` is a sublist of `List.finRange n`
      have hsub_of_sorted : ∀ m : ℕ, ∀ t : List (Fin m), t.Pairwise (· < ·) → t.Sublist (List.finRange m) := by
        intro m
        induction m with
        | zero =>
          intro t _
          cases t with
          | nil => exact List.Sublist.slnil
          | cons a _ => exact a.elim0
        | succ m ih =>
          intro t hpw
          rw [List.finRange_succ]
          cases t with
          | nil => exact List.nil_sublist _
          | cons a rest =>
            rw [List.pairwise_cons] at hpw
            by_cases ha0 : a = 0
            · subst ha0
              let rest' : List (Fin m) := rest.pmap (fun b hb => b.pred (ne_of_gt (hpw.1 b hb)))
                (fun _ hb => hb)
              have hmap : rest'.map Fin.succ = rest := by
                simp only [rest', List.map_pmap, Fin.succ_pred]
                exact List.pmap_eq_self.mpr (fun _ _ => rfl)
              have hpw' : rest'.Pairwise (· < ·) := by
                rw [← hmap, List.pairwise_map] at hpw
                exact hpw.2.imp fun h => Fin.succ_lt_succ_iff.mp h
              have hsub' := ih rest' hpw'
              rw [← hmap]
              exact (hsub'.map Fin.succ).cons_cons 0
            · have hall : ∀ b ∈ a :: rest, b ≠ 0 := by
                intro b hb
                rcases List.mem_cons.mp hb with rfl | hbr
                · exact ha0
                · exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) (hpw.1 b hbr))
              let t' : List (Fin m) := (a :: rest).pmap (fun b hb => b.pred (hall b hb))
                (fun _ hb => hb)
              have hmap : t'.map Fin.succ = a :: rest := by
                simp only [t', List.map_pmap, Fin.succ_pred]
                exact List.pmap_eq_self.mpr (fun _ _ => rfl)
              have hpw' : t'.Pairwise (· < ·) := by
                have hpw0 : (a :: rest).Pairwise (· < ·) := List.pairwise_cons.mpr hpw
                rw [← hmap, List.pairwise_map] at hpw0
                exact hpw0.imp fun h => Fin.succ_lt_succ_iff.mp h
              have hsub' := ih t' hpw'
              rw [← hmap]
              exact (hsub'.map Fin.succ).cons 0
      exact hsub_of_sorted n l hl_pw_lt
    have hmap_pw : (l.map π).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      have aux : ∀ t : List (Fin n), (∀ a ∈ t, a ∈ S) → t.Pairwise (· < ·) →
          t.Pairwise (fun a b => π a < π b) := by
        intro t ht hpw
        induction t with
        | nil => exact List.Pairwise.nil
        | cons c u ih =>
          rw [List.pairwise_cons] at hpw ⊢
          refine ⟨fun b hb => hSinc c (ht c List.mem_cons_self) b
            (ht b (List.mem_cons_of_mem c hb)) (hpw.1 b hb),
            ih (fun z hz => ht z (List.mem_cons_of_mem c hz)) hpw.2⟩
      exact aux l (fun a ha => (Finset.mem_sort (· ≤ ·)).mp ha) hl_pw_lt
    have hmap_sub : (l.map π).Sublist (List.ofFn π) := by
      rw [List.ofFn_eq_map]; exact hl_sub.map π
    have hmap_len : (l.map π).length = lis π := by
      simp [l, hScard]
    refine ⟨(l.map π).take j, (List.take_sublist j _).trans hmap_sub,
      hmap_pw.sublist (List.take_sublist j _), by simp [hmap_len, hj]⟩

private lemma decLen_ofFn_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) :
    DecLen (List.ofFn π) j ↔ j ≤ lds π := by
  have hrev : List.ofFn (revVal π) = (List.ofFn π).map Fin.rev := by
    ext i; simp [List.getElem?_ofFn]
  have heq : IncLen (List.ofFn (revVal π)) j ↔ DecLen (List.ofFn π) j := by
    rw [hrev]
    constructor
    · rintro ⟨s, hs, hpw, hlen⟩
      obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.mp hs
      rw [List.pairwise_map] at hpw
      exact ⟨t, ht, hpw.imp (fun h => Fin.rev_lt_rev.mp h), by simpa using hlen⟩
    · rintro ⟨t, ht, hpw, hlen⟩
      refine ⟨t.map Fin.rev, ht.map Fin.rev, ?_, by simp [hlen]⟩
      rw [List.pairwise_map]
      exact hpw.imp (fun h => Fin.rev_lt_rev.mpr h)
  rw [← heq, incLen_ofFn_iff, lis_revVal]

/-- Helper: reconstruct a permutation from a `Nodup` list of length `n` in `Fin n`. -/
private noncomputable def permOfNodupList {n : ℕ} (L : List (Fin n)) (hlen : L.length = n) (hnd : L.Nodup) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => L[i.val]'(by omega))
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hidx : i.val = j.val :=
        (List.Nodup.getElem_inj_iff hnd).mp hij
      exact Fin.ext hidx)

private lemma ofFn_permOfNodupList {n : ℕ} (L : List (Fin n)) (hlen : L.length = n) (hnd : L.Nodup) :
    List.ofFn (permOfNodupList L hlen hnd) = L := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp [permOfNodupList]

/-- Convert a list of booleans of length `m` to a subset of `Fin m`. -/
private def bitsToFinset {m : ℕ} (qs : List Bool) (hlen : qs.length = m) : Finset (Fin m) :=
  Finset.univ.filter fun t : Fin m => qs[t.val]'(by omega) = true

/-- Convert a subset of `Fin m` to a list of booleans of length `m`. -/
private def finsetToBits {m : ℕ} (Q : Finset (Fin m)) : List Bool :=
  List.ofFn fun t : Fin m => decide (t ∈ Q)

private lemma bitsToFinset_finsetToBits {m : ℕ} (Q : Finset (Fin m)) :
    bitsToFinset (finsetToBits Q) (List.length_ofFn) = Q := by
  ext t
  simp [bitsToFinset, finsetToBits]

private lemma finsetToBits_bitsToFinset {m : ℕ} (qs : List Bool) (hlen : qs.length = m) :
    finsetToBits (bitsToFinset qs hlen) = qs := by
  apply List.ext_getElem
  · simp [finsetToBits, hlen]
  · intro i hi1 hi2
    simp [finsetToBits, bitsToFinset]

private lemma card_bitsToFinset {m : ℕ} (qs : List Bool) (hlen : qs.length = m) :
    (bitsToFinset qs hlen).card = qs.count true := by
  have h1 : qs = (List.finRange m).map (fun t : Fin m => qs[t.val]'(by omega)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp
  conv_rhs => rw [h1]
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  have hnd : ((List.finRange m).filter ((fun x => x == true) ∘ fun t : Fin m => qs[t.val]'(by omega))).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext t
  simp [bitsToFinset]

private lemma count_true_finsetToBits {m : ℕ} (Q : Finset (Fin m)) :
    (finsetToBits Q).count true = Q.card := by
  rw [← card_bitsToFinset (finsetToBits Q) List.length_ofFn, bitsToFinset_finsetToBits]

private lemma count_false_finsetToBits {m : ℕ} (Q : Finset (Fin m)) :
    (finsetToBits Q).count false = m - Q.card := by
  have hsum : (finsetToBits Q).count true + (finsetToBits Q).count false =
      (finsetToBits Q).length := by
    induction finsetToBits Q with
    | nil => simp
    | cons b t ih => cases b <;> simp <;> omega
  have hlen : (finsetToBits Q).length = m := List.length_ofFn
  have hQle : Q.card ≤ m := by simpa using Q.card_le_univ
  rw [count_true_finsetToBits, hlen] at hsum
  omega

/-- **Schensted's Hook Enumeration Theorem:**
For all `m j : ℕ`, the number of permutations `π : Equiv.Perm (Fin (m + 1))` with
`lis π + lds π = m + 2` and `lis π = j + 1` equals `(m.choose j) ^ 2`. -/
theorem card_hook_perms (m j : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      lis π + lds π = m + 2 ∧ lis π = j + 1).card = (m.choose j) ^ 2 := by
  let S : Finset (Equiv.Perm (Fin (m + 1))) :=
    Finset.univ.filter fun π => lis π + lds π = m + 2 ∧ lis π = j + 1
  let nonZero : Finset (Fin (m + 1)) := Finset.univ.erase 0
  let T : Finset (Finset (Fin (m + 1)) × Finset (Fin m)) :=
    nonZero.powersetCard j ×ˢ (Finset.univ : Finset (Fin m)).powersetCard j
  have hTcard : T.card = (m.choose j) ^ 2 := by
    simp only [T, Finset.card_product, Finset.card_powersetCard, nonZero,
      Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    ring
  rw [← hTcard]
  -- Helper: hookRun succeeds on every π ∈ S
  have hrun_some : ∀ π ∈ S, ∃ st qs,
      hookRun (List.ofFn π) = some (st, qs) ∧ HookInv (List.ofFn π) st qs := by
    intro π hπ
    rcases (mem_filter.mp hπ).2 with ⟨hsum, hlis⟩
    have hne : List.ofFn π ≠ [] := by simp
    have hnd : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
    have hspec := hookRun_spec hne hnd
    cases hrun : hookRun (List.ofFn π) with
    | none =>
      rw [hrun] at hspec
      rcases hspec with ⟨k, d, hle, hk, hd⟩
      simp only [List.length_ofFn] at hle
      rw [incLen_ofFn_iff] at hk
      rw [decLen_ofFn_iff] at hd
      omega
    | some p =>
      rw [hrun] at hspec
      exact ⟨p.1, p.2, rfl, hspec⟩
  -- For any HookInv on List.ofFn π, row.card = lis π and colTail.card + 1 = lds π
  have hinv_lis : ∀ (π : Equiv.Perm (Fin (m + 1))) st qs,
      HookInv (List.ofFn π) st qs →
      st.row.card = lis π ∧ st.colTail.card + 1 = lds π ∧
      (0 : Fin (m + 1)) ∈ st.row ∧ st.row ∪ st.colTail = Finset.univ := by
    intro π st qs inv
    have hlis_eq : st.row.card = lis π := by
      apply le_antisymm
      · have h1 := inv.row_wit (st.row.max' inv.valid.1) (Finset.max'_mem _ inv.valid.1)
        rw [rowRank_max' inv.valid.1] at h1
        exact (incLen_ofFn_iff π _).mp ((incLen_iff_exists_incEnd (Finset.card_pos.mpr inv.valid.1)).mpr ⟨_, h1⟩)
      · have h2 := inv.no_inc
        rw [incLen_ofFn_iff] at h2
        omega
    have hlds_eq : st.colTail.card + 1 = lds π := by
      apply le_antisymm
      · exact (decLen_ofFn_iff π _).mp ((decLen_iff_exists_decEnd (by omega)).mpr ⟨_, inv.dec_wit⟩)
      · have h2 := inv.no_dec
        rw [decLen_ofFn_iff] at h2
        omega
    have huniv : st.row ∪ st.colTail = Finset.univ := by
      rw [inv.elems]
      ext x
      simp only [List.mem_toFinset, mem_univ, iff_true, List.mem_ofFn]
      exact ⟨π⁻¹ x, by simp⟩
    have h0R : (0 : Fin (m + 1)) ∈ st.row := by
      by_contra h0not
      have h0B : (0 : Fin (m + 1)) ∈ st.colTail := by
        have : (0 : Fin (m + 1)) ∈ st.row ∪ st.colTail := huniv ▸ mem_univ 0
        rcases mem_union.mp this with h | h
        · exact (h0not h).elim
        · exact h
      have hlt := inv.valid.2.2 0 h0B inv.valid.1
      exact not_lt_of_ge (Fin.zero_le _) hlt
    exact ⟨hlis_eq, hlds_eq, h0R, huniv⟩
  -- Construct explicit bijection via Finset.card_bij
  refine Finset.card_bij
    (fun π hπ =>
      let st := (Classical.choose (hrun_some π hπ))
      let qs := (Classical.choose (Classical.choose_spec (hrun_some π hπ)))
      have hinv : HookInv (List.ofFn π) st qs :=
        (Classical.choose_spec (Classical.choose_spec (hrun_some π hπ))).2
      have hqlen : qs.length = m := by
        have := hinv.qlen; simp at this; exact this
      (st.row.erase 0, bitsToFinset qs hqlen))
    ?_ ?_ ?_
  · -- Maps S into T
    intro π hπ
    set st := Classical.choose (hrun_some π hπ)
    set qs := Classical.choose (Classical.choose_spec (hrun_some π hπ))
    have hinv : HookInv (List.ofFn π) st qs :=
      (Classical.choose_spec (Classical.choose_spec (hrun_some π hπ))).2
    have hqlen : qs.length = m := by have := hinv.qlen; simp at this; exact this
    obtain ⟨hlis_eq, _, h0R, _⟩ := hinv_lis π st qs hinv
    have hlis : lis π = j + 1 := (mem_filter.mp hπ).2.2
    simp only [T, mem_product, mem_powersetCard, nonZero]
    refine ⟨⟨?_, ?_⟩, ⟨Finset.subset_univ _, ?_⟩⟩
    · intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    · rw [Finset.card_erase_of_mem h0R, hlis_eq, hlis]; omega
    · rw [card_bitsToFinset qs hqlen]
      have := hinv.qtrue
      omega
  · -- Injectivity on S
    intro π₁ hπ₁ π₂ hπ₂ heq
    let st₁ := Classical.choose (hrun_some π₁ hπ₁)
    let qs₁ := Classical.choose (Classical.choose_spec (hrun_some π₁ hπ₁))
    have h1 : hookRun (List.ofFn π₁) = some (st₁, qs₁) ∧ HookInv (List.ofFn π₁) st₁ qs₁ :=
      Classical.choose_spec (Classical.choose_spec (hrun_some π₁ hπ₁))
    let st₂ := Classical.choose (hrun_some π₂ hπ₂)
    let qs₂ := Classical.choose (Classical.choose_spec (hrun_some π₂ hπ₂))
    have h2 : hookRun (List.ofFn π₂) = some (st₂, qs₂) ∧ HookInv (List.ofFn π₂) st₂ qs₂ :=
      Classical.choose_spec (Classical.choose_spec (hrun_some π₂ hπ₂))
    have hqlen₁ : qs₁.length = m := by have := h1.2.qlen; simp at this; exact this
    have hqlen₂ : qs₂.length = m := by have := h2.2.qlen; simp at this; exact this
    obtain ⟨_, _, h0R₁, huniv₁⟩ := hinv_lis π₁ st₁ qs₁ h1.2
    obtain ⟨_, _, h0R₂, huniv₂⟩ := hinv_lis π₂ st₂ qs₂ h2.2
    have hrow_er : st₁.row.erase 0 = st₂.row.erase 0 := congrArg Prod.fst heq
    have hbits_eq : bitsToFinset qs₁ hqlen₁ = bitsToFinset qs₂ hqlen₂ := congrArg Prod.snd heq
    have hrow_eq : st₁.row = st₂.row := by
      rw [← Finset.insert_erase h0R₁, ← Finset.insert_erase h0R₂, hrow_er]
    have hcol_eq : st₁.colTail = st₂.colTail := by
      ext x
      have hx1 : x ∈ st₁.row ∪ st₁.colTail := huniv₁ ▸ mem_univ x
      have hx2 : x ∈ st₂.row ∪ st₂.colTail := huniv₂ ▸ mem_univ x
      constructor
      · intro hxB1
        have hxnotR1 : x ∉ st₁.row := Finset.disjoint_right.mp h1.2.valid.2.1 hxB1
        have hxnotR2 : x ∉ st₂.row := hrow_eq ▸ hxnotR1
        rcases mem_union.mp hx2 with h | h
        · exact (hxnotR2 h).elim
        · exact h
      · intro hxB2
        have hxnotR2 : x ∉ st₂.row := Finset.disjoint_right.mp h2.2.valid.2.1 hxB2
        have hxnotR1 : x ∉ st₁.row := hrow_eq.symm ▸ hxnotR2
        rcases mem_union.mp hx1 with h | h
        · exact (hxnotR1 h).elim
        · exact h
    have hst_eq : st₁ = st₂ := by
      rcases st₁ with ⟨r₁, c₁⟩; rcases st₂ with ⟨r₂, c₂⟩
      simp only [HookState.mk.injEq] at hrow_eq hcol_eq ⊢
      exact ⟨hrow_eq, hcol_eq⟩
    have hqs_eq : qs₁ = qs₂ := by
      rw [← finsetToBits_bitsToFinset qs₁ hqlen₁, ← finsetToBits_bitsToFinset qs₂ hqlen₂, hbits_eq]
    have hu1 : hookUnrun st₁ qs₁ = some (List.ofFn π₁) :=
      hookUnrun_hookRun (by simp) (List.nodup_ofFn.mpr π₁.injective) h1.1
    have hu2 : hookUnrun st₂ qs₂ = some (List.ofFn π₂) :=
      hookUnrun_hookRun (by simp) (List.nodup_ofFn.mpr π₂.injective) h2.1
    rw [hst_eq, hqs_eq] at hu1
    have hlist_eq : List.ofFn π₁ = List.ofFn π₂ := Option.some.inj (hu1.symm.trans hu2)
    ext i
    have := congrArg (fun l => l[i.val]?) hlist_eq
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at this
    exact congrArg Fin.val this
  · -- Surjectivity onto T
    rintro ⟨R₀, Q⟩ hRQ
    simp only [T, mem_product, mem_powersetCard, nonZero] at hRQ
    rcases hRQ with ⟨⟨hR₀sub, hR₀card⟩, ⟨_, hQcard⟩⟩
    have h0notR₀ : (0 : Fin (m + 1)) ∉ R₀ := fun h => (mem_erase.mp (hR₀sub h)).1 rfl
    let st : HookState (Fin (m + 1)) := { row := insert 0 R₀, colTail := nonZero \ R₀ }
    let qs : List Bool := finsetToBits Q
    have hv : st.Valid := by
      refine ⟨⟨0, mem_insert_self _ _⟩, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxR hxB
        rcases mem_sdiff.mp hxB with ⟨hxnz, hxnotR₀⟩
        rcases mem_insert.mp hxR with rfl | hxR₀
        · exact (mem_erase.mp hxnz).1 rfl
        · exact hxnotR₀ hxR₀
      · intro c hc hne
        have hmin0 : st.row.min' hne = 0 :=
          le_antisymm (Finset.min'_le _ 0 (mem_insert_self _ _)) (Fin.zero_le _)
        rw [hmin0]
        have hc0 : c ≠ 0 := (mem_erase.mp (mem_sdiff.mp hc).1).1
        exact Fin.pos_of_ne_zero hc0
    have hrow_card : st.row.card = j + 1 := by
      simp [st, Finset.card_insert_of_notMem h0notR₀, hR₀card]
    have hcol_card : st.colTail.card = m - j := by
      simp only [st, Finset.card_sdiff_of_subset hR₀sub, nonZero,
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, hR₀card]
      omega
    have htrue : qs.count true + 1 = st.row.card := by
      rw [count_true_finsetToBits, hQcard, hrow_card]
    have hfalse : qs.count false = st.colTail.card := by
      rw [count_false_finsetToBits, hQcard, hcol_card]
    obtain ⟨L, _, _, hnd, hlen, hfin, hrun⟩ := hookRun_hookUnrun hv htrue hfalse
    have hlen' : L.length = m + 1 := by simp [qs, finsetToBits] at hlen; exact hlen
    let π : Equiv.Perm (Fin (m + 1)) := permOfNodupList L hlen' hnd
    have hofFn : List.ofFn π = L := ofFn_permOfNodupList L hlen' hnd
    have hinv : HookInv (List.ofFn π) st qs := by
      have hspec := hookRun_spec (L := List.ofFn π) (by simp) (List.nodup_ofFn.mpr π.injective)
      rw [hofFn, hrun] at hspec
      rwa [hofFn]
    obtain ⟨hlis_eq, hlds_eq, _, _⟩ := hinv_lis π st qs hinv
    have hjle : j ≤ m := by
      have : Q.card ≤ (Finset.univ : Finset (Fin m)).card := Q.card_le_univ
      simp [hQcard] at this
      exact this
    have hπS : π ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      rw [← hlis_eq, ← hlds_eq, hrow_card, hcol_card]
      exact ⟨by omega, rfl⟩
    refine ⟨π, hπS, ?_⟩
    let st' := Classical.choose (hrun_some π hπS)
    let qs' := Classical.choose (Classical.choose_spec (hrun_some π hπS))
    have hrun' : hookRun (List.ofFn π) = some (st', qs') :=
      (Classical.choose_spec (Classical.choose_spec (hrun_some π hπS))).1
    have hrun'' : hookRun L = some (st', qs') := hofFn ▸ hrun'
    have hpair : (st', qs') = (st, qs) := Option.some.inj (hrun''.symm.trans hrun)
    have hst' : st' = st := congrArg Prod.fst hpair
    have hqs' : qs' = qs := congrArg Prod.snd hpair
    apply Prod.ext
    · dsimp only
      change st'.row.erase 0 = R₀
      rw [hst']
      exact Finset.erase_insert h0notR₀
    · dsimp only
      have hlen_qs' : qs'.length = m := by rw [hqs']; simp [qs, finsetToBits]
      change bitsToFinset qs' _ = Q
      have : ∀ h : qs'.length = m, bitsToFinset qs' h = bitsToFinset qs (by simp [qs, finsetToBits]) := by
        intro h; congr 1
      rw [this]
      exact bitsToFinset_finsetToBits Q

end SkewMergedLIS
