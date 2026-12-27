module

public import KCrossing.Switches
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum

/-!
# Odd-Switch Endpoint-Guard Reduction (Lemma 4 and Odd Hardness Theorem)

This module formalizes the original endpoint-guard construction proving NP-completeness of
`(2 * r + 1)`-switch binary matrix recognition for every fixed `r ≥ 2` (and valid as an exact
reduction for every `r : ℕ`, in particular every `r ≥ 1`):

1. **Endpoint-Guard Lemma (Lemma 4, `endpoint_guard_iff`)**: Given two distinct marked rows
   `s, t` and a disjoint `(2 * r + 3)`-element test pool `Q`, the `2 * Nat.choose (2 * r + 3) r`
   guard columns supported on `{a} ∪ S` (`a ∈ {s, t}`, `S ⊆ Q`, `|S| = r`) all have at most
   `2 * r + 1` linear switches under a row permutation `π` if and only if `π` places `{s, t}` at
   the two endpoints `{0, N - 1}`.
   In fact, whenever `a ∈ {s, t}` is placed in the interior of `π`, we constructively exhibit an
   `r`-subset `S ⊆ Q` whose guard column has *exact* switch count `2 * r + 2`
   (`exists_violating_guard_of_interior`).
2. **Augmented Matrix Construction (`oddGuardMatrix`)**: Pads an `n × m` binary matrix `M` with
   all-zero rows to `P = max n (2 * r + 3)` rows, appends two marked rows `s, t` (zero on all
   original columns), and appends the `2 * Nat.choose (2 * r + 3) r` guard columns on the first
   `2 * r + 3` rows as test pool `Q`.
3. **Odd-Switch Reduction Theorem (`odd_switch_reduction`)**: For every `r : ℕ` (in particular
   every `r ≥ 1`) and every `M : BinaryMatrix n m`, `M` has a linear `r`-one-run row order if
   and only if `oddGuardMatrix r M` has a `(2 * r + 1)`-switch row order, with exact dimensions
   `(max n (2 * r + 3) + 2) × (m + 2 * Nat.choose (2 * r + 3) r)`.
-/

@[expose] public section

namespace KCrossing

/-! ## Part 1: Abstract Endpoint-Guard Lemma (Lemma 4) -/

/-- Guard column indicator supported on `{a} ∪ S`. -/
def guardColumn {N : ℕ} (a : Fin N) (S : Finset (Fin N)) (x : Fin N) : Bool :=
  decide (x = a ∨ x ∈ S)

/-- A row permutation `π` places `{s, t}` at the two endpoints `{0, N - 1}`. -/
def placesAtEndpoints {N : ℕ} (hN : 0 < N) (s t : Fin N) (π : Equiv.Perm (Fin N)) : Prop :=
  ({π ⟨0, hN⟩, π ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩} : Finset (Fin N)) = {s, t}

theorem placesAtEndpoints_iff {N : ℕ} (hN : 0 < N) {s t : Fin N} (hst : s ≠ t)
    (π : Equiv.Perm (Fin N)) :
    placesAtEndpoints hN s t π ↔
      (π ⟨0, hN⟩ = s ∧ π ⟨N - 1, by omega⟩ = t) ∨
        (π ⟨0, hN⟩ = t ∧ π ⟨N - 1, by omega⟩ = s) := by
  unfold placesAtEndpoints
  constructor
  · intro heq
    have hs : s ∈ ({π ⟨0, hN⟩, π ⟨N - 1, by omega⟩} : Finset (Fin N)) := by
      rw [heq]; simp
    have ht : t ∈ ({π ⟨0, hN⟩, π ⟨N - 1, by omega⟩} : Finset (Fin N)) := by
      rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with hs0 | hs1
    · rcases ht with ht0 | ht1
      · exact absurd (hs0.trans ht0.symm) hst
      · left; exact ⟨hs0.symm, ht1.symm⟩
    · rcases ht with ht0 | ht1
      · right; exact ⟨ht0.symm, hs1.symm⟩
      · exact absurd (hs1.trans ht1.symm) hst
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [h0, h1]
    · rw [h0, h1, Finset.pair_comm]

/-- Helper: cardinality of the `true` positions of `guardColumn a S ∘ π` is `r + 1` when
    `a ∉ S` and `S.card = r`. -/
private theorem card_true_guardColumn {N r : ℕ} (a : Fin N) (S : Finset (Fin N))
    (haS : a ∉ S) (hScard : S.card = r) (π : Equiv.Perm (Fin N)) :
    ((Finset.univ : Finset (Fin N)).filter (fun i => guardColumn a S (π i) = true)).card =
      r + 1 := by
  have hbij :
      ((Finset.univ : Finset (Fin N)).filter (fun i => guardColumn a S (π i) = true)).card =
        (insert a S).card := by
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, guardColumn,
        decide_eq_true_eq] at hi
      simpa only [Finset.mem_insert] using hi
    · intro i₁ _ i₂ _ h
      exact π.injective h
    · intro x hx
      refine ⟨π.symm x, ?_, π.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, guardColumn,
        decide_eq_true_eq, Equiv.apply_symm_apply]
      simpa only [Finset.mem_insert] using hx
  rw [hbij, Finset.card_insert_of_notMem haS, hScard]

/-- **Lemma 4 (Sufficiency)**: If `π` places `{s, t}` at the two endpoints `{0, N - 1}`, then
    every guard column supported on `{a} ∪ S` (`a ∈ {s, t}`, `S ⊆ Q`, `S.card = r`) has at most
    `2 * r + 1` linear switches. -/
theorem endpoint_guard_sufficiency {r N : ℕ} (hN : 0 < N)
    {s t : Fin N} {Q : Finset (Fin N)} (hsQ : s ∉ Q) (htQ : t ∉ Q)
    (π : Equiv.Perm (Fin N)) (hend : placesAtEndpoints hN s t π)
    (a : Fin N) (ha : a ∈ ({s, t} : Finset (Fin N)))
    (S : Finset (Fin N)) (hSQ : S ⊆ Q) (hScard : S.card = r) :
    linearSwitches (fun i => guardColumn a S (π i)) ≤ 2 * r + 1 := by
  let w : Fin N → Bool := fun i => guardColumn a S (π i)
  have haS : a ∉ S := by
    intro hmem
    have haQ : a ∈ Q := hSQ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hsQ haQ
    · exact htQ haQ
  have hruns : linearOneRuns w ≤ r + 1 := by
    calc
      linearOneRuns w ≤ ((Finset.univ : Finset (Fin N)).filter (fun i => w i = true)).card :=
        linearOneRuns_le_card_ones w
      _ = r + 1 := card_true_guardColumn a S haS hScard π
  have ha_end : a ∈ ({π ⟨0, hN⟩, π ⟨N - 1, by omega⟩} : Finset (Fin N)) := by
    rw [hend]; exact ha
  have hend_ge : 1 ≤ boolNat (w ⟨0, hN⟩) + boolNat (w ⟨N - 1, by omega⟩) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_end
    rcases ha_end with h0 | h1
    · have hw0 : w ⟨0, hN⟩ = true := by
        simp only [w, guardColumn, h0, true_or, decide_true]
      rw [hw0, boolNat_true]
      omega
    · have hw1 : w ⟨N - 1, by omega⟩ = true := by
        simp only [w, guardColumn, h1, true_or, decide_true]
      rw [hw1, boolNat_true]
      omega
  have hid := linearSwitches_add_endpoints hN w
  change linearSwitches w ≤ 2 * r + 1
  omega

/-- **Lemma 4 (Constructive Violation Witness)**: If a marked row `a ∉ Q` lies strictly in the
    interior of `π` and `Q.card = 2 * r + 3`, then there exists an `r`-subset `S ⊆ Q` whose guard
    column has *exactly* `2 * r + 2` linear switches under `π`. -/
theorem exists_violating_guard_of_interior {r N : ℕ} (hN : 0 < N)
    {a : Fin N} {Q : Finset (Fin N)} (haQ : a ∉ Q) (hQ : Q.card = 2 * r + 3)
    (π : Equiv.Perm (Fin N))
    (hnot0 : π ⟨0, hN⟩ ≠ a) (hnotLast : π ⟨N - 1, by omega⟩ ≠ a) :
    ∃ S : Finset (Fin N), S ⊆ Q ∧ S.card = r ∧
      linearSwitches (fun i => guardColumn a S (π i)) = 2 * r + 2 := by
  let p : Fin N := π.symm a
  have hp_ne_zero : p.val ≠ 0 := by
    intro h0
    have hpeq : p = ⟨0, hN⟩ := Fin.ext h0
    have : π ⟨0, hN⟩ = a := by rw [← hpeq]; exact π.apply_symm_apply a
    exact hnot0 this
  have hp_ne_last : p.val ≠ N - 1 := by
    intro h1
    have hpeq : p = ⟨N - 1, by omega⟩ := Fin.ext h1
    have : π ⟨N - 1, by omega⟩ = a := by rw [← hpeq]; exact π.apply_symm_apply a
    exact hnotLast this
  have hp_gt : 0 < p.val := by omega
  have hp_lt : p.val + 1 < N := by omega
  -- Pull `Q` back to position space `Fin N` via `π.symm`.
  let Qpos : Finset (Fin N) := Q.map π.symm.toEmbedding
  have hQpos_card : Qpos.card = 2 * r + 3 := by
    rw [Finset.card_map, hQ]
  have hp_not_Qpos : p ∉ Qpos := by
    intro hp_mem
    simp only [Qpos, Finset.mem_map, Equiv.coe_toEmbedding] at hp_mem
    rcases hp_mem with ⟨q, hqQ, hqp⟩
    have hqa : q = a := π.symm.injective hqp
    rw [hqa] at hqQ
    exact haQ hqQ
  -- Exclude the two endpoints and the two immediate neighbors of `p`.
  let e0 : Fin N := ⟨0, hN⟩
  let eLast : Fin N := ⟨N - 1, by omega⟩
  let pPrev : Fin N := ⟨p.val - 1, by omega⟩
  let pNext : Fin N := ⟨p.val + 1, by omega⟩
  let B : Finset (Fin N) := {e0, eLast, pPrev, pNext}
  have hB_card : B.card ≤ 4 := by
    calc
      B.card ≤ ({eLast, pPrev, pNext} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({pPrev, pNext} : Finset (Fin N)).card + 1) + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ (({pNext} : Finset (Fin N)).card + 1 + 1) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  let Rpos : Finset (Fin N) := Qpos \ B
  have hRpos_card : 2 * r + 3 ≤ Rpos.card + 4 := by
    have hsub : Rpos.card + (Qpos ∩ B).card = Qpos.card := Finset.card_sdiff_add_card_inter Qpos B
    have hinter : (Qpos ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  -- Order `Rpos` increasingly via `Finset.orderEmbOfFin` and pick alternate elements `0, 2, ..., 2r-2`.
  let emb : Fin Rpos.card ↪o Fin N := Rpos.orderEmbOfFin rfl
  let pick : Fin r ↪ Fin N :=
    ⟨fun j => emb ⟨2 * j.val, by omega⟩, by
      intro j₁ j₂ h
      have hidx := emb.injective h
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      exact Fin.ext (by omega)⟩
  let Spos : Finset (Fin N) := Finset.univ.map pick
  have hSpos_card : Spos.card = r := by
    simp [Spos]
  have hSpos_sub_Rpos : Spos ⊆ Rpos := by
    intro x hx
    simp only [Spos, Finset.mem_map, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩
    exact Rpos.orderEmbOfFin_mem rfl ⟨2 * j.val, by omega⟩
  have hSpos_sub_Qpos : Spos ⊆ Qpos := hSpos_sub_Rpos.trans Finset.sdiff_subset
  have hSpos_disj_B : ∀ x ∈ Spos, x ∉ B := fun x hx =>
    (Finset.mem_sdiff.mp (hSpos_sub_Rpos hx)).2
  have hp_not_Spos : p ∉ Spos := fun hpS => hp_not_Qpos (hSpos_sub_Qpos hpS)
  -- Key separation: elements of `Spos` are pairwise nonadjacent in `Fin N`.
  have hSpos_nonadj : ∀ x ∈ Spos, ∀ y ∈ Spos, x.val + 1 ≠ y.val := by
    intro x hx y hy hsucc
    simp only [Spos, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨j₁, rfl⟩
    rcases hy with ⟨j₂, rfl⟩
    change (emb ⟨2 * j₁.val, by omega⟩).val + 1 = (emb ⟨2 * j₂.val, by omega⟩).val at hsucc
    have hlt_val : (emb ⟨2 * j₁.val, by omega⟩).val < (emb ⟨2 * j₂.val, by omega⟩).val := by omega
    have hlt_idx : (⟨2 * j₁.val, by omega⟩ : Fin Rpos.card) < ⟨2 * j₂.val, by omega⟩ :=
      emb.lt_iff_lt.mp hlt_val
    have hj_lt : j₁.val < j₂.val := by
      change 2 * j₁.val < 2 * j₂.val at hlt_idx
      omega
    have hmid_lt : 2 * j₁.val + 1 < Rpos.card := by omega
    have h1 : (emb ⟨2 * j₁.val, by omega⟩).val < (emb ⟨2 * j₁.val + 1, hmid_lt⟩).val :=
      emb.lt_iff_lt.mpr (show (⟨2 * j₁.val, by omega⟩ : Fin Rpos.card) < ⟨2 * j₁.val + 1, hmid_lt⟩
        by change 2 * j₁.val < 2 * j₁.val + 1; omega)
    have h2 : (emb ⟨2 * j₁.val + 1, hmid_lt⟩).val < (emb ⟨2 * j₂.val, by omega⟩).val :=
      emb.lt_iff_lt.mpr (show (⟨2 * j₁.val + 1, hmid_lt⟩ : Fin Rpos.card) < ⟨2 * j₂.val, by omega⟩
        by change 2 * j₁.val + 1 < 2 * j₂.val; omega)
    omega
  -- Map `Spos` forward to row space `S ⊆ Q`.
  let S : Finset (Fin N) := Spos.map π.toEmbedding
  have hSQ : S ⊆ Q := by
    intro x hx
    simp only [S, Finset.mem_map, Equiv.coe_toEmbedding] at hx
    rcases hx with ⟨i, hiSpos, rfl⟩
    have hiQpos := hSpos_sub_Qpos hiSpos
    simp only [Qpos, Finset.mem_map, Equiv.coe_toEmbedding] at hiQpos
    rcases hiQpos with ⟨q, hqQ, hqi⟩
    have hxq : π i = q := by rw [← hqi]; exact π.apply_symm_apply q
    rwa [hxq]
  have hScard : S.card = r := by
    rw [Finset.card_map, hSpos_card]
  have haS : a ∉ S := fun haS => haQ (hSQ haS)
  refine ⟨S, hSQ, hScard, ?_⟩
  let w : Fin N → Bool := fun i => guardColumn a S (π i)
  have hw_iff : ∀ i : Fin N, w i = true ↔ i ∈ insert p Spos := by
    intro i
    simp only [w, guardColumn, decide_eq_true_eq, Finset.mem_insert, S, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro (hπa | ⟨j, hjS, hjπ⟩)
      · left; exact (Equiv.eq_symm_apply π).mpr hπa
      · right; rwa [← π.injective hjπ]
    · rintro (rfl | hiS)
      · left; exact π.apply_symm_apply a
      · right; exact ⟨i, hiS, rfl⟩
  -- Endpoints of `w` are both `false`.
  have hw0 : w ⟨0, hN⟩ = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hmem := (hw_iff ⟨0, hN⟩).mp ht
    simp only [Finset.mem_insert] at hmem
    rcases hmem with h0p | h0S
    · exact hp_ne_zero (congrArg Fin.val h0p).symm
    · exact hSpos_disj_B e0 h0S (by simp [B])
  have hwLast : w ⟨N - 1, by omega⟩ = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hmem := (hw_iff ⟨N - 1, by omega⟩).mp ht
    simp only [Finset.mem_insert] at hmem
    rcases hmem with hLp | hLS
    · exact hp_ne_last (congrArg Fin.val hLp).symm
    · exact hSpos_disj_B eLast hLS (by simp [B])
  -- Every element of `insert p Spos` is an isolated interior `1`, hence a `1`-run start.
  have hsub_runs : insert p Spos ⊆
      (Finset.univ : Finset (Fin N)).filter (fun i => isLinearRunStart w i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hw_iff i).mpr hi, fun hpos => ?_⟩
    apply Bool.eq_false_iff.mpr
    intro hprev_true
    have hprev_mem := (hw_iff ⟨i.val - 1, by omega⟩).mp hprev_true
    simp only [Finset.mem_insert] at hi hprev_mem
    rcases hi with rfl | hiS
    · rcases hprev_mem with hp_eq | hp_prev_S
      · have := congrArg Fin.val hp_eq
        dsimp only at this
        omega
      · exact hSpos_disj_B pPrev hp_prev_S (by simp [B])
    · rcases hprev_mem with hprev_p | hprev_S
      · have hi_eq : i = pNext := by
          ext
          have := congrArg Fin.val hprev_p
          dsimp only [pNext] at this ⊢
          omega
        rw [hi_eq] at hiS
        exact hSpos_disj_B pNext hiS (by simp [B])
      · exact hSpos_nonadj ⟨i.val - 1, by omega⟩ hprev_S i hiS (by dsimp only; omega)
  have hruns_ge : r + 1 ≤ linearOneRuns w := by
    calc
      r + 1 = (insert p Spos).card := by rw [Finset.card_insert_of_notMem hp_not_Spos, hSpos_card]
      _ ≤ linearOneRuns w := Finset.card_le_card hsub_runs
  have hruns_le : linearOneRuns w ≤ r + 1 := by
    calc
      linearOneRuns w ≤ ((Finset.univ : Finset (Fin N)).filter (fun i => w i = true)).card :=
        linearOneRuns_le_card_ones w
      _ = r + 1 := card_true_guardColumn a S haS hScard π
  have hsw := linearSwitches_eq_two_mul_linearOneRuns_of_false_endpoints hN w hw0 hwLast
  change linearSwitches w = 2 * r + 2
  omega

/-- **Lemma 4 (Necessity)**: If every guard column on `{a} ∪ S` (`a ∈ {s, t}`, `S ⊆ Q`, `|S| = r`)
    has at most `2 * r + 1` linear switches under `π`, then `π` places `{s, t}` at `{0, N - 1}`. -/
theorem endpoint_guard_necessity {r N : ℕ} (hN : 0 < N)
    {s t : Fin N} (hst : s ≠ t) {Q : Finset (Fin N)}
    (hsQ : s ∉ Q) (htQ : t ∉ Q) (hQ : Q.card = 2 * r + 3)
    (π : Equiv.Perm (Fin N))
    (hguard : ∀ a ∈ ({s, t} : Finset (Fin N)), ∀ S ⊆ Q, S.card = r →
      linearSwitches (fun i => guardColumn a S (π i)) ≤ 2 * r + 1) :
    placesAtEndpoints hN s t π := by
  by_contra hnot
  rw [placesAtEndpoints_iff hN hst] at hnot
  have hex : ∃ a ∈ ({s, t} : Finset (Fin N)), π ⟨0, hN⟩ ≠ a ∧ π ⟨N - 1, by omega⟩ ≠ a := by
    by_cases hs0 : π ⟨0, hN⟩ = s
    · by_cases ht1 : π ⟨N - 1, by omega⟩ = t
      · exact absurd (Or.inl ⟨hs0, ht1⟩) hnot
      · refine ⟨t, by simp, ?_, ht1⟩
        rw [hs0]; exact hst
    · by_cases hs1 : π ⟨N - 1, by omega⟩ = s
      · by_cases ht0 : π ⟨0, hN⟩ = t
        · exact absurd (Or.inr ⟨ht0, hs1⟩) hnot
        · refine ⟨t, by simp, ht0, ?_⟩
          rw [hs1]; exact hst
      · exact ⟨s, by simp, hs0, hs1⟩
  rcases hex with ⟨a, ha_mem, ha0, haLast⟩
  have haQ : a ∉ Q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases ha_mem with rfl | rfl
    · exact hsQ
    · exact htQ
  obtain ⟨S, hSQ, hScard, hviol⟩ :=
    exists_violating_guard_of_interior hN haQ hQ π ha0 haLast
  have hle := hguard a ha_mem S hSQ hScard
  omega

/-- **Endpoint-Guard Lemma (Lemma 4, full iff)**: A row permutation `π` gives every guard column
    at most `2 * r + 1` linear switches if and only if `π` places `{s, t}` at `{0, N - 1}`. -/
theorem endpoint_guard_iff {r N : ℕ} (hN : 0 < N)
    {s t : Fin N} (hst : s ≠ t) {Q : Finset (Fin N)}
    (hsQ : s ∉ Q) (htQ : t ∉ Q) (hQ : Q.card = 2 * r + 3)
    (π : Equiv.Perm (Fin N)) :
    (∀ a ∈ ({s, t} : Finset (Fin N)), ∀ S ⊆ Q, S.card = r →
      linearSwitches (fun i => guardColumn a S (π i)) ≤ 2 * r + 1) ↔
    placesAtEndpoints hN s t π :=
  ⟨endpoint_guard_necessity hN hst hsQ htQ hQ π,
   fun hend a ha S hSQ hScard =>
     endpoint_guard_sufficiency hN hsQ htQ π hend a ha S hSQ hScard⟩

/-! ## Part 2: The Odd-Switch Augmented Matrix Construction -/

/-- Size of the test pool `Q`: `2 * r + 3`. -/
def oddGuardPoolSize (r : ℕ) : ℕ := 2 * r + 3

/-- Number of data+padding rows before adding the two marked rows `s, t`. -/
def oddGuardBaseRows (r n : ℕ) : ℕ := max n (2 * r + 3)

/-- Total number of rows in `oddGuardMatrix r M`: `max n (2 * r + 3) + 2`. -/
def oddGuardRows (r n : ℕ) : ℕ := max n (2 * r + 3) + 2

/-- Number of auxiliary guard columns: `2 * Nat.choose (2 * r + 3) r`. -/
def oddGuardColCount (r : ℕ) : ℕ := 2 * Nat.choose (2 * r + 3) r

/-- Total number of columns in `oddGuardMatrix r M`: `m + 2 * Nat.choose (2 * r + 3) r`. -/
def oddGuardCols (r m : ℕ) : ℕ := m + 2 * Nat.choose (2 * r + 3) r

theorem oddGuardRows_pos (r n : ℕ) : 0 < oddGuardRows r n := by
  unfold oddGuardRows; omega

theorem oddGuardRows_le (r n : ℕ) : oddGuardRows r n ≤ n + 2 * r + 5 := by
  unfold oddGuardRows; omega

/-- First marked row `s`, at index `max n (2 * r + 3)`. -/
def markedRowS (r n : ℕ) : Fin (oddGuardRows r n) :=
  ⟨oddGuardBaseRows r n, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩

/-- Second marked row `t`, at index `max n (2 * r + 3) + 1`. -/
def markedRowT (r n : ℕ) : Fin (oddGuardRows r n) :=
  ⟨oddGuardBaseRows r n + 1, Nat.lt_succ_self (oddGuardBaseRows r n + 1)⟩

theorem markedRowS_ne_markedRowT (r n : ℕ) : markedRowS r n ≠ markedRowT r n := by
  intro h
  have := congrArg Fin.val h
  simp only [markedRowS, markedRowT] at this
  omega

/-- Embedding of the `(2 * r + 3)`-row test pool into `Fin (oddGuardRows r n)`. -/
def testPoolEmb (r n : ℕ) : Fin (2 * r + 3) ↪ Fin (oddGuardRows r n) where
  toFun i := ⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.isLt (Nat.le_max_right n (2 * r + 3))) (Nat.le_add_right _ 2)⟩
  inj' i₁ i₂ h := Fin.ext (by simpa using congrArg Fin.val h)

/-- The `(2 * r + 3)`-element test pool `Q ⊆ Fin (oddGuardRows r n)`. -/
def testPoolQ (r n : ℕ) : Finset (Fin (oddGuardRows r n)) :=
  Finset.univ.map (testPoolEmb r n)

theorem card_testPoolQ (r n : ℕ) : (testPoolQ r n).card = 2 * r + 3 := by
  simp [testPoolQ]

theorem markedRowS_notMem_testPoolQ (r n : ℕ) : markedRowS r n ∉ testPoolQ r n := by
  simp only [testPoolQ, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
  intro i hi
  have hval : i.val = max n (2 * r + 3) := congrArg Fin.val hi
  have hi_lt : i.val < 2 * r + 3 := i.isLt
  omega

theorem markedRowT_notMem_testPoolQ (r n : ℕ) : markedRowT r n ∉ testPoolQ r n := by
  simp only [testPoolQ, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
  intro i hi
  have hval : i.val = max n (2 * r + 3) + 1 := congrArg Fin.val hi
  have hi_lt : i.val < 2 * r + 3 := i.isLt
  omega

/-- Index type for the `2 * Nat.choose (2 * r + 3) r` guard columns:
    a marked-row selector `Bool` (`false = s`, `true = t`) paired with an `r`-subset of
    `Fin (2 * r + 3)`. -/
abbrev GuardColIndex (r : ℕ) :=
  Bool × { S : Finset (Fin (2 * r + 3)) //
    S ∈ (Finset.univ : Finset (Fin (2 * r + 3))).powersetCard r }

/-- Exact cardinality of the guard column index type: `2 * Nat.choose (2 * r + 3) r`. -/
theorem card_guardColIndex (r : ℕ) :
    Fintype.card (GuardColIndex r) = oddGuardColCount r := by
  unfold GuardColIndex oddGuardColCount
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact total column count of the augmented matrix: `m + 2 * Nat.choose (2 * r + 3) r`. -/
theorem card_oddGuardColSum (r m : ℕ) :
    Fintype.card (Fin m ⊕ GuardColIndex r) = oddGuardCols r m := by
  rw [Fintype.card_sum, Fintype.card_fin, card_guardColIndex]
  rfl

/-- Structured augmented matrix with column index `Fin m ⊕ GuardColIndex r`. -/
def oddGuardMatrixStructured (r : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    Fin (oddGuardRows r n) → (Fin m ⊕ GuardColIndex r) → Bool
  | x, Sum.inl j => if h : x.val < n then M ⟨x.val, h⟩ j else false
  | x, Sum.inr (b, S) =>
      let a := if b then markedRowT r n else markedRowS r n
      guardColumn a (S.val.map (testPoolEmb r n)) x

/-- Bijection reindexing `Fin m ⊕ GuardColIndex r` to `Fin (oddGuardCols r m)`. -/
noncomputable def oddGuardColEquiv (r m : ℕ) :
    (Fin m ⊕ GuardColIndex r) ≃ Fin (oddGuardCols r m) :=
  Fintype.equivFinOfCardEq (card_oddGuardColSum r m)

/-- The odd-switch augmented binary matrix `oddGuardMatrix r M` of exact dimensions
    `(max n (2 * r + 3) + 2) × (m + 2 * Nat.choose (2 * r + 3) r)`. -/
noncomputable def oddGuardMatrix (r : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    BinaryMatrix (oddGuardRows r n) (oddGuardCols r m) :=
  fun x c => oddGuardMatrixStructured r M x ((oddGuardColEquiv r m).symm c)

/-! ## Part 3: The Odd-Switch Reduction Theorem -/

/-- Helper: every `r`-subset of `testPoolQ r n` comes from an element of
    `Finset.univ.powersetCard r` under `testPoolEmb r n`. -/
private theorem subset_testPoolQ_eq_map {r n : ℕ} {S : Finset (Fin (oddGuardRows r n))}
    (hSQ : S ⊆ testPoolQ r n) (hScard : S.card = r) :
    ∃ T : { T : Finset (Fin (2 * r + 3)) //
        T ∈ (Finset.univ : Finset (Fin (2 * r + 3))).powersetCard r },
      T.val.map (testPoolEmb r n) = S := by
  let T0 : Finset (Fin (2 * r + 3)) :=
    Finset.univ.filter (fun i => testPoolEmb r n i ∈ S)
  have hmap : T0.map (testPoolEmb r n) = S := by
    ext x
    simp only [Finset.mem_map, T0, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiS, rfl⟩; exact hiS
    · intro hxS
      have hxQ := hSQ hxS
      simp only [testPoolQ, Finset.mem_map, Finset.mem_univ, true_and] at hxQ
      rcases hxQ with ⟨i, rfl⟩
      exact ⟨i, hxS, rfl⟩
  have hT0_card : T0.card = r := by
    have := Finset.card_map (testPoolEmb r n) (s := T0)
    rw [hmap, hScard] at this
    exact this.symm
  refine ⟨⟨T0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT0_card⟩⟩, hmap⟩

/-- Helper: for any permutation `π`, satisfying the switch bound `2 * r + 1` on all guard
    columns of `oddGuardMatrixStructured r M` is equivalent to placing `{s, t}` at the endpoints. -/
theorem oddGuardStructured_guards_iff {r n m : ℕ} (M : BinaryMatrix n m)
    (π : Equiv.Perm (Fin (oddGuardRows r n))) :
    (∀ g : GuardColIndex r,
      linearSwitches (fun i => oddGuardMatrixStructured r M (π i) (Sum.inr g)) ≤ 2 * r + 1) ↔
    placesAtEndpoints (oddGuardRows_pos r n) (markedRowS r n) (markedRowT r n) π := by
  rw [← endpoint_guard_iff (oddGuardRows_pos r n) (markedRowS_ne_markedRowT r n)
    (markedRowS_notMem_testPoolQ r n) (markedRowT_notMem_testPoolQ r n) (card_testPoolQ r n) π]
  constructor
  · intro h a ha S hSQ hScard
    obtain ⟨T, hTmap⟩ := subset_testPoolQ_eq_map hSQ hScard
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · have hg := h (false, T)
      simpa only [oddGuardMatrixStructured, Bool.false_eq_true, ↓reduceIte, hTmap] using hg
    · have hg := h (true, T)
      simpa only [oddGuardMatrixStructured, ↓reduceIte, hTmap] using hg
  · intro h ⟨b, T⟩
    have hTsub : T.val.map (testPoolEmb r n) ⊆ testPoolQ r n := by
      intro x hx
      simp only [Finset.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      simp only [testPoolQ, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
    have hTcard : (T.val.map (testPoolEmb r n)).card = r := by
      rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp T.property).2
    cases b
    · simpa only [oddGuardMatrixStructured, Bool.false_eq_true, ↓reduceIte] using
        h (markedRowS r n) (by simp) (T.val.map (testPoolEmb r n)) hTsub hTcard
    · simpa only [oddGuardMatrixStructured, ↓reduceIte] using
        h (markedRowT r n) (by simp) (T.val.map (testPoolEmb r n)) hTsub hTcard

/-- Forward-direction row permutation: puts `s` at `0`, then `σ` on `1..n`, then padding rows
    `n+1..P`, and finally `t` at `P + 1`. -/
def oddGuardForwardPerm {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (oddGuardRows r n)) :=
  have hnP : n ≤ oddGuardBaseRows r n := le_max_left n (2 * r + 3)
  have hrows : oddGuardRows r n = oddGuardBaseRows r n + 2 := rfl
  { toFun := fun i =>
      if h0 : i.val = 0 then markedRowS r n
      else if hlast : i.val = oddGuardBaseRows r n + 1 then markedRowT r n
      else if hn : i.val - 1 < n then ⟨(σ ⟨i.val - 1, hn⟩).val, by omega⟩
      else ⟨i.val - 1, by have := i.isLt; omega⟩
    invFun := fun x =>
      if hS : x.val = oddGuardBaseRows r n then ⟨0, oddGuardRows_pos r n⟩
      else if hT : x.val = oddGuardBaseRows r n + 1 then ⟨oddGuardBaseRows r n + 1, by omega⟩
      else if hn : x.val < n then ⟨(σ.symm ⟨x.val, hn⟩).val + 1, by omega⟩
      else ⟨x.val + 1, by have := x.isLt; omega⟩
    left_inv := fun i => by
      have hi_lt : i.val < oddGuardBaseRows r n + 2 := i.isLt
      by_cases h0 : i.val = 0
      · dsimp only
        rw [dite_eq_left h0]
        have hS : (markedRowS r n).val = oddGuardBaseRows r n := rfl
        rw [dite_eq_left hS]
        exact Fin.ext h0.symm
      · by_cases hlast : i.val = oddGuardBaseRows r n + 1
        · dsimp only
          rw [dite_eq_right h0, dite_eq_left hlast]
          have hne : (markedRowT r n).val ≠ oddGuardBaseRows r n := by
            change oddGuardBaseRows r n + 1 ≠ oddGuardBaseRows r n; omega
          have hT : (markedRowT r n).val = oddGuardBaseRows r n + 1 := rfl
          rw [dite_eq_right hne, dite_eq_left hT]
          exact Fin.ext hlast.symm
        · by_cases hn : i.val - 1 < n
          · have hlt : (σ ⟨i.val - 1, hn⟩).val < n := (σ ⟨i.val - 1, hn⟩).isLt
            have hneP : (σ ⟨i.val - 1, hn⟩).val ≠ oddGuardBaseRows r n := by omega
            have hneP1 : (σ ⟨i.val - 1, hn⟩).val ≠ oddGuardBaseRows r n + 1 := by omega
            simp only [h0, hlast, hn, hlt, hneP, hneP1, ↓reduceDIte]
            ext
            dsimp only
            have heta : (⟨(σ ⟨i.val - 1, hn⟩).val, hlt⟩ : Fin n) = σ ⟨i.val - 1, hn⟩ :=
              Fin.eta _ _
            rw [heta, Equiv.symm_apply_apply]
            dsimp only
            omega
          · have hneP : i.val - 1 ≠ oddGuardBaseRows r n := by omega
            have hneP1 : i.val - 1 ≠ oddGuardBaseRows r n + 1 := by omega
            simp only [h0, hlast, hn, hneP, hneP1, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega)
    right_inv := fun x => by
      have hx_lt : x.val < oddGuardBaseRows r n + 2 := x.isLt
      by_cases hS : x.val = oddGuardBaseRows r n
      · dsimp only
        rw [dite_eq_left hS, dite_eq_left rfl]
        exact Fin.ext hS.symm
      · by_cases hT : x.val = oddGuardBaseRows r n + 1
        · dsimp only
          rw [dite_eq_right hS, dite_eq_left hT]
          have hne0 : oddGuardBaseRows r n + 1 ≠ 0 := by omega
          rw [dite_eq_right hne0, dite_eq_left rfl]
          exact Fin.ext hT.symm
        · by_cases hn : x.val < n
          · have hval_lt : (σ.symm ⟨x.val, hn⟩).val < n := (σ.symm ⟨x.val, hn⟩).isLt
            have hne0 : (σ.symm ⟨x.val, hn⟩).val + 1 ≠ 0 := by omega
            have hneLast : (σ.symm ⟨x.val, hn⟩).val + 1 ≠ oddGuardBaseRows r n + 1 := by omega
            have hsub_lt : (σ.symm ⟨x.val, hn⟩).val + 1 - 1 < n := by omega
            simp only [hS, hT, hn, hne0, hneLast, hsub_lt, ↓reduceDIte]
            ext
            dsimp only
            have hsub : (⟨(σ.symm ⟨x.val, hn⟩).val + 1 - 1, hsub_lt⟩ : Fin n) =
                σ.symm ⟨x.val, hn⟩ := Fin.ext (by dsimp only; omega)
            rw [hsub, Equiv.apply_symm_apply]
          · have hne0 : x.val + 1 ≠ 0 := by omega
            have hneLast : x.val + 1 ≠ oddGuardBaseRows r n + 1 := by omega
            have hnotn : ¬(x.val + 1 - 1 < n) := by omega
            simp only [hS, hT, hn, hne0, hneLast, hnotn, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega) }

/-- **Odd-Switch Reduction Theorem**: For every `r : ℕ` (in particular every `r ≥ 1`, and for
    NP-completeness every fixed `r ≥ 2`) and every binary matrix `M : BinaryMatrix n m`,
    `M` has a linear `r`-one-run row order if and only if `oddGuardMatrix r M` has a
    `(2 * r + 1)`-switch row order. -/
theorem odd_switch_reduction (r : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (oddGuardMatrix r M) (2 * r + 1) := by
  -- First translate `HasLinearSwitchOrder (oddGuardMatrix r M)` to structured columns.
  have hcol_iff : ∀ π : Equiv.Perm (Fin (oddGuardRows r n)),
      (∀ c : Fin (oddGuardCols r m),
        linearSwitches (fun i => oddGuardMatrix r M (π i) c) ≤ 2 * r + 1) ↔
      ((∀ j : Fin m,
        linearSwitches (fun i => oddGuardMatrixStructured r M (π i) (Sum.inl j)) ≤ 2 * r + 1) ∧
       (∀ g : GuardColIndex r,
        linearSwitches (fun i => oddGuardMatrixStructured r M (π i) (Sum.inr g)) ≤ 2 * r + 1)) := by
    intro π
    constructor
    · intro h
      refine ⟨fun j => ?_, fun g => ?_⟩
      · have hj := h (oddGuardColEquiv r m (Sum.inl j))
        simpa only [oddGuardMatrix, Equiv.symm_apply_apply] using hj
      · have hg := h (oddGuardColEquiv r m (Sum.inr g))
        simpa only [oddGuardMatrix, Equiv.symm_apply_apply] using hg
    · rintro ⟨hdata, hguard⟩ c
      cases hc : (oddGuardColEquiv r m).symm c with
      | inl j =>
        simpa only [oddGuardMatrix, hc] using hdata j
      | inr g =>
        simpa only [oddGuardMatrix, hc] using hguard g
  constructor
  · -- Forward direction: linear `r`-one-run order `σ` → `(2 * r + 1)`-switch order `oddGuardForwardPerm σ`.
    rintro ⟨σ, hσ⟩
    let π := oddGuardForwardPerm (r := r) σ
    refine ⟨π, (hcol_iff π).mpr ⟨?_, ?_⟩⟩
    · intro j
      have hnP : n ≤ oddGuardBaseRows r n := le_max_left n (2 * r + 3)
      have hrows : oddGuardRows r n = oddGuardBaseRows r n + 2 := rfl
      let w : Fin (oddGuardBaseRows r n + 2) → Bool :=
        fun i => oddGuardMatrixStructured r M (π i) (Sum.inl j)
      have hw0 : w ⟨0, by omega⟩ = false := by
        have hπ0 : π (⟨0, by omega⟩ : Fin (oddGuardBaseRows r n + 2)) = markedRowS r n := by
          simp [π, oddGuardForwardPerm]
        have hnotlt : ¬(markedRowS r n).val < n := by
          change ¬oddGuardBaseRows r n < n; omega
        dsimp only [w]
        rw [hπ0]
        simp only [oddGuardMatrixStructured, hnotlt, ↓reduceDIte]
      have hpad : ∀ i : Fin (oddGuardBaseRows r n + 2), n + 1 ≤ i.val → w i = false := by
        intro i hi
        have hnotlt : ¬(π i).val < n := by
          have hne0 : i.val ≠ 0 := by omega
          by_cases hlast : i.val = oddGuardBaseRows r n + 1
          · have hπi : π i = markedRowT r n := by
              change (if h0 : i.val = 0 then markedRowS r n
                else if hl : i.val = oddGuardBaseRows r n + 1 then markedRowT r n
                else _) = markedRowT r n
              rw [dite_eq_right hne0, dite_eq_left hlast]
            rw [hπi]
            change ¬(oddGuardBaseRows r n + 1 < n)
            omega
          · have hnotn : ¬(i.val - 1 < n) := by omega
            have hπi : π i = ⟨i.val - 1, by
                have := i.isLt
                exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) this⟩ := by
              simp only [π, oddGuardForwardPerm, Equiv.coe_fn_mk, hne0, hlast, hnotn, ↓reduceDIte]
            rw [hπi]
            dsimp only
            omega
        dsimp only [w]
        simp only [oddGuardMatrixStructured, hnotlt, ↓reduceDIte]
      have hwLast : w ⟨oddGuardBaseRows r n + 2 - 1, by omega⟩ = false :=
        hpad ⟨oddGuardBaseRows r n + 2 - 1, by omega⟩ (by dsimp only; omega)
      have hsw := linearSwitches_eq_two_mul_linearOneRuns_of_false_endpoints
        (by omega : 0 < oddGuardBaseRows r n + 2) w hw0 hwLast
      have hruns := linearOneRuns_framed_false hnP w hw0 hpad
      have hinner : (fun i : Fin n => w ⟨i.val + 1, by omega⟩) = (fun i : Fin n => M (σ i) j) := by
        ext i
        have hne0 : i.val + 1 ≠ 0 := by omega
        have hneLast : i.val + 1 ≠ oddGuardBaseRows r n + 1 := by omega
        have hsub : i.val + 1 - 1 < n := by omega
        have hπi : π (⟨i.val + 1, by omega⟩ : Fin (oddGuardBaseRows r n + 2)) =
            ⟨(σ i).val, by unfold oddGuardRows; omega⟩ := by
          have hstep : π (⟨i.val + 1, by omega⟩ : Fin (oddGuardBaseRows r n + 2)) =
              ⟨(σ ⟨i.val + 1 - 1, hsub⟩).val, by unfold oddGuardRows; omega⟩ := by
            simp only [π, oddGuardForwardPerm, Equiv.coe_fn_mk, hne0, hneLast, hsub, ↓reduceDIte]
          rw [hstep]
          ext
          dsimp only
          have hi : (⟨i.val + 1 - 1, hsub⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rw [hi]
        have hlt : (⟨(σ i).val, by unfold oddGuardRows; omega⟩ : Fin (oddGuardRows r n)).val < n :=
          (σ i).isLt
        dsimp only [w]
        rw [hπi]
        simp only [oddGuardMatrixStructured, hlt, ↓reduceDIte]
      change linearSwitches w ≤ 2 * r + 1
      rw [hsw, hruns, hinner]
      have hσj := hσ j
      omega
    · rw [oddGuardStructured_guards_iff]
      rw [placesAtEndpoints_iff (oddGuardRows_pos r n) (markedRowS_ne_markedRowT r n)]
      left
      constructor
      · simp [π, oddGuardForwardPerm]
      · have hlast : oddGuardRows r n - 1 = oddGuardBaseRows r n + 1 := by
          unfold oddGuardRows oddGuardBaseRows; omega
        simp [π, oddGuardForwardPerm, hlast]
  · -- Backward direction: `(2 * r + 1)`-switch order `π` → linear `r`-one-run order `σ`.
    rintro ⟨π, hπ⟩
    obtain ⟨hdata, hguard⟩ := (hcol_iff π).mp hπ
    have hend : placesAtEndpoints (oddGuardRows_pos r n) (markedRowS r n) (markedRowT r n) π :=
      (oddGuardStructured_guards_iff M π).mp hguard
    -- Extract the induced relative ordering of the `n` original rows.
    let origPos : Finset (Fin (oddGuardRows r n)) :=
      Finset.univ.filter (fun i => (π i).val < n)
    have horig_card : origPos.card = n := by
      have hbij : origPos.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun i hi => ⟨(π i).val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h
          exact π.injective (Fin.ext (by simpa using congrArg Fin.val h))
        · intro x _
          have hxlt : x.val < oddGuardRows r n := by unfold oddGuardRows; omega
          refine ⟨π.symm ⟨x.val, hxlt⟩, ?_, ?_⟩
          · simp only [origPos, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.apply_symm_apply]
            exact x.isLt
          · ext
            simp only [Equiv.apply_symm_apply]
      simpa using hbij
    let f : Fin n ↪o Fin (oddGuardRows r n) := origPos.orderEmbOfFin horig_card
    have hf_lt : ∀ i : Fin n, (π (f i)).val < n := fun i =>
      (Finset.mem_filter.mp (origPos.orderEmbOfFin_mem horig_card i)).2
    have hσ_inj : Function.Injective (fun i : Fin n => (⟨(π (f i)).val, hf_lt i⟩ : Fin n)) := by
      intro i₁ i₂ h
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact f.injective (π.injective (Fin.ext hval))
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hσ_inj)
    refine ⟨σ, fun j => ?_⟩
    let w : Fin (oddGuardRows r n) → Bool :=
      fun i => oddGuardMatrixStructured r M (π i) (Sum.inl j)
    -- Endpoints of `π` are `{s, t}`, which are both `≥ n`, so `w 0 = false` and `w (N - 1) = false`.
    have hst_ge : ∀ x ∈ ({markedRowS r n, markedRowT r n} : Finset (Fin (oddGuardRows r n))),
        ¬(x.val < n) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp only [markedRowS, oddGuardBaseRows]; omega
      · simp only [markedRowT, oddGuardBaseRows]; omega
    have hw0 : w ⟨0, oddGuardRows_pos r n⟩ = false := by
      have hmem : π ⟨0, oddGuardRows_pos r n⟩ ∈
          ({markedRowS r n, markedRowT r n} : Finset (Fin (oddGuardRows r n))) := by
        rw [← hend]; simp
      have hnotlt := hst_ge _ hmem
      simp only [w, oddGuardMatrixStructured, hnotlt, ↓reduceDIte]
    have hwLast : w ⟨oddGuardRows r n - 1, by have := oddGuardRows_pos r n; omega⟩ = false := by
      have hmem : π ⟨oddGuardRows r n - 1, by have := oddGuardRows_pos r n; omega⟩ ∈
          ({markedRowS r n, markedRowT r n} : Finset (Fin (oddGuardRows r n))) := by
        rw [← hend]; simp
      have hnotlt := hst_ge _ hmem
      simp only [w, oddGuardMatrixStructured, hnotlt, ↓reduceDIte]
    have hsw := linearSwitches_eq_two_mul_linearOneRuns_of_false_endpoints
      (oddGuardRows_pos r n) w hw0 hwLast
    have hw_runs_le : linearOneRuns w ≤ r := by
      have hdj := hdata j
      change linearSwitches w ≤ 2 * r + 1 at hdj
      omega
    -- Outside `Set.range f`, `π x` is a padding or marked row, so `w x = false`.
    have houtside : ∀ x : Fin (oddGuardRows r n), x ∉ Set.range f → w x = false := by
      intro x hx
      have hnotorig : x ∉ origPos := by
        intro hmem
        have hmem' : x ∈ (origPos : Set (Fin (oddGuardRows r n))) := hmem
        rw [← Finset.range_orderEmbOfFin origPos horig_card] at hmem'
        exact hx hmem'
      have hnotlt : ¬(π x).val < n := by
        simpa only [origPos, Finset.mem_filter, Finset.mem_univ, true_and] using hnotorig
      simp only [w, oddGuardMatrixStructured, hnotlt, ↓reduceDIte]
    have hmono := linearOneRuns_comp_orderEmb_le_of_outside_false w f houtside
    have hword : (fun i : Fin n => M (σ i) j) = (fun i : Fin n => w (f i)) := by
      ext i
      simp only [w, oddGuardMatrixStructured, hf_lt i, ↓reduceDIte, σ, Equiv.ofBijective_apply]
    rw [hword]
    exact hmono.trans hw_runs_le

end KCrossing
