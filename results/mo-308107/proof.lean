import OMAStatements.S_mo_308107

open OMA.S_mo_308107
open scoped BigOperators

namespace OMA.Mo308107

-- Inserting the largest pair at slot s shifts the old positions at and after s.
private def skip (s i : ℕ) : ℕ := if i < s then i else i + 2

private lemma skip_strict (s : ℕ) : StrictMono (skip s) := by
  intro i j h
  unfold skip
  split_ifs <;> omega

private def keep {m : ℕ} (s : Fin (m + 1)) (i : Fin m) : Fin (m + 2) :=
  ⟨skip s i, by have := i.isLt; unfold skip; split_ifs <;> omega⟩

private lemma keep_strict {m : ℕ} (s : Fin (m + 1)) : StrictMono (keep s) :=
  fun _ _ h => skip_strict s h

private lemma keep_avoids {m : ℕ} (s : Fin (m + 1)) (i : Fin m) :
    (keep s i).val ≠ s.val ∧ (keep s i).val ≠ s.val + 1 := by
  change skip s i ≠ s.val ∧ skip s i ≠ s.val + 1
  unfold skip
  split_ifs <;> omega

private lemma keep_covers {m : ℕ} (s : Fin (m + 1)) (j : Fin (m + 2))
    (h₁ : j.val ≠ s.val) (h₂ : j.val ≠ s.val + 1) :
    ∃ i, keep s i = j := by
  have hs := s.isLt
  have hj := j.isLt
  by_cases h : j.val < s.val
  · exact ⟨⟨j.val, by omega⟩, Fin.ext (if_pos h)⟩
  · refine ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩
    change skip s (j.val - 2) = j.val
    rw [skip, if_neg (by omega)]
    omega

private def top (k : ℕ) : Fin (k + 1) := Fin.last k

private def expand {k : ℕ} (w : Fin (2 * k) → Fin k) (s : Fin (2 * k + 1))
    (j : Fin (2 * (k + 1))) : Fin (k + 1) :=
  if h : j.val < s.val then
    (w ⟨j.val, by have := s.isLt; omega⟩).castSucc
  else if h' : s.val + 2 ≤ j.val then
    (w ⟨j.val - 2, by have := j.isLt; omega⟩).castSucc
  else top k

private lemma expand_keep {k : ℕ} (w : Fin (2 * k) → Fin k) (s : Fin (2 * k + 1))
    (i : Fin (2 * k)) :
    expand w s (keep s i) = (w i).castSucc := by
  have hk : (keep s i).val = skip s i := rfl
  by_cases h : i.val < s.val
  · have hh : (keep s i).val = i.val := by rw [hk, skip, if_pos h]
    rw [expand, dif_pos (by omega : (keep s i).val < s.val)]
    congr 2
    exact Fin.ext hh
  · have hh : (keep s i).val = i.val + 2 := by rw [hk, skip, if_neg h]
    rw [expand, dif_neg (by omega : ¬ (keep s i).val < s.val),
      dif_pos (by omega : s.val + 2 ≤ (keep s i).val)]
    congr 2
    exact Fin.ext (by dsimp; omega)

private lemma expand_top_iff {k : ℕ} (w : Fin (2 * k) → Fin k) (s : Fin (2 * k + 1))
    (j : Fin (2 * (k + 1))) :
    expand w s j = top k ↔ j.val = s.val ∨ j.val = s.val + 1 := by
  unfold expand
  split_ifs with h h'
  · have hh := (w ⟨j.val, by have := s.isLt; omega⟩).isLt
    constructor
    · intro he
      have := congrArg Fin.val he
      change (w _).val = k at this
      omega
    · omega
  · have hh := (w ⟨j.val - 2, by have := j.isLt; omega⟩).isLt
    constructor
    · intro he
      have := congrArg Fin.val he
      change (w _).val = k at this
      omega
    · omega
  · simp
    omega

private lemma twice_iff {k : ℕ} (w : Fin (2 * k) → Fin k) (x : Fin k) :
    (Finset.univ.filter (fun i => w i = x)).card = 2 ↔
      ∃ a b, a ≠ b ∧ ∀ i, w i = x ↔ i = a ∨ i = b := by
  classical
  rw [Finset.card_eq_two]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]

private lemma exists_keep {m : ℕ} (s : Fin (m + 1)) (j : Fin (m + 2)) :
    (j.val = s.val ∨ j.val = s.val + 1) ∨ ∃ i, keep s i = j := by
  by_cases h : j.val = s.val ∨ j.val = s.val + 1
  · exact Or.inl h
  · exact Or.inr (keep_covers s j (fun e => h (.inl e)) (fun e => h (.inr e)))

private lemma lift_twice {k : ℕ} (w : Fin (2 * k) → Fin k) (s : Fin (2 * k + 1))
    (x : Fin k) (a b : Fin (2 * k)) (h : ∀ i, w i = x ↔ i = a ∨ i = b) :
    ∀ j, expand w s j = x.castSucc ↔ j = keep s a ∨ j = keep s b := by
  intro j
  rcases exists_keep s j with hj | ⟨i, rfl⟩
  · have hx := x.isLt
    have hne : top k ≠ x.castSucc := by
      intro he
      have := congrArg Fin.val he
      change k = x.val at this
      omega
    have h₁ := keep_avoids s a
    have h₂ := keep_avoids s b
    rw [(expand_top_iff w s j).2 hj]
    simp only [hne, false_iff]
    rintro (rfl | rfl) <;> omega
  · simp only [expand_keep, Fin.castSucc_inj, (keep_strict s).injective.eq_iff, h]

private lemma expand_valid {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : IsStirlingPermutation w) (s : Fin (2 * k + 1)) :
    IsStirlingPermutation (expand w s) := by
  constructor
  · intro x
    rw [twice_iff]
    by_cases hx : x = top k
    · subst x
      let a : Fin (2 * (k + 1)) := ⟨s.val, by have := s.isLt; omega⟩
      let b : Fin (2 * (k + 1)) := ⟨s.val + 1, by have := s.isLt; omega⟩
      refine ⟨a, b, fun e => ?_, fun j => ?_⟩
      · have := congrArg Fin.val e
        change s.val = s.val + 1 at this
        omega
      · rw [expand_top_iff]
        simp only [Fin.ext_iff]
        rfl
    · have hlt : x.val < k := by
        have := x.isLt
        have hne : x.val ≠ k := fun he => hx (Fin.ext he)
        omega
      let y : Fin k := ⟨x.val, hlt⟩
      have he : x = y.castSucc := rfl
      obtain ⟨a, b, hab, h⟩ := (twice_iff w y).1 (hw.1 y)
      rw [he]
      exact ⟨keep s a, keep s b, fun e => hab ((keep_strict s).injective e),
        lift_twice w s y a b h⟩
  · intro i j l hij hjl he
    have hi : expand w s i ≠ top k := by
      intro hit
      have hlt := (expand_top_iff w s l).1 (he ▸ hit)
      have := (expand_top_iff w s i).1 hit
      change i.val < j.val at hij
      change j.val < l.val at hjl
      omega
    have hl : expand w s l ≠ top k := by rwa [← he]
    obtain ⟨a, rfl⟩ := (exists_keep s i).resolve_left (fun h => hi ((expand_top_iff w s i).2 h))
    obtain ⟨c, rfl⟩ := (exists_keep s l).resolve_left (fun h => hl ((expand_top_iff w s l).2 h))
    rw [expand_keep] at he ⊢
    rw [expand_keep, Fin.castSucc_inj] at he
    rcases exists_keep s j with hj | ⟨b, rfl⟩
    · rw [(expand_top_iff w s j).2 hj]
      exact (w a).isLt
    · rw [expand_keep]
      exact hw.2 a b c ((keep_strict s).lt_iff_lt.mp hij) ((keep_strict s).lt_iff_lt.mp hjl) he

private lemma top_pair {k : ℕ} {v : Fin (2 * (k + 1)) → Fin (k + 1)}
    (hv : IsStirlingPermutation v) :
    ∃ s : Fin (2 * k + 1), ∀ j, v j = top k ↔ j.val = s.val ∨ j.val = s.val + 1 := by
  obtain ⟨a, b, hab, h⟩ := (twice_iff v (top k)).1 (hv.1 (top k))
  wlog hlt : a < b generalizing a b
  · obtain ⟨s, hs⟩ := this b a hab.symm (fun i => by rw [h, or_comm]) (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
    exact ⟨s, hs⟩
  have he : b.val = a.val + 1 := by
    by_contra hn
    have h₁ : a.val < b.val := hlt
    let j : Fin (2 * (k + 1)) := ⟨a.val + 1, by have := b.isLt; omega⟩
    have hi : a < j := by change a.val < a.val + 1; omega
    have hj : j < b := by change a.val + 1 < b.val; omega
    have ha := (h a).2 (Or.inl rfl)
    have hb := (h b).2 (Or.inr rfl)
    have htop := hv.2 a j b hi hj (ha.trans hb.symm)
    rw [ha] at htop
    have := (v j).isLt
    change k < (v j).val at htop
    omega
  refine ⟨⟨a.val, by have := b.isLt; omega⟩, fun j => ?_⟩
  rw [h]
  simp only [Fin.ext_iff, he]

private lemma expand_surj {k : ℕ} {v : Fin (2 * (k + 1)) → Fin (k + 1)}
    (hv : IsStirlingPermutation v) :
    ∃ (w : Fin (2 * k) → Fin k) (s : Fin (2 * k + 1)), IsStirlingPermutation w ∧ expand w s = v := by
  obtain ⟨s, hs⟩ := top_pair hv
  have hlt (i : Fin (2 * k)) : (v (keep s i)).val < k := by
    have := (v (keep s i)).isLt
    have hne : (v (keep s i)).val ≠ k := by
      intro he
      exact (keep_avoids s i).elim (fun h₁ h₂ =>
        ((hs _).1 (Fin.ext he)).elim h₁ h₂)
    omega
  let w (i : Fin (2 * k)) : Fin k := ⟨(v (keep s i)).val, hlt i⟩
  have he : expand w s = v := by
    funext j
    rcases exists_keep s j with h | ⟨i, rfl⟩
    · rw [(expand_top_iff w s j).2 h, (hs j).2 h]
    · rw [expand_keep]
      rfl
  refine ⟨w, s, ⟨?_, ?_⟩, he⟩
  · intro x
    have hx : top k ≠ x.castSucc := by
      intro he'
      have hval : k = x.val := congrArg Fin.val he'
      have := x.isLt
      omega
    obtain ⟨a, b, hab, h⟩ := (twice_iff v x.castSucc).1 (hv.1 x.castSucc)
    obtain ⟨i, rfl⟩ := (exists_keep s a).resolve_left (fun ha =>
      hx (((hs a).2 ha).symm.trans ((h a).2 (.inl rfl))))
    obtain ⟨j, rfl⟩ := (exists_keep s b).resolve_left (fun hb =>
      hx (((hs b).2 hb).symm.trans ((h b).2 (.inr rfl))))
    refine (twice_iff w x).2 ⟨i, j, fun e => hab (congrArg (keep s) e), fun l => ?_⟩
    rw [← Fin.castSucc_inj (a := w l) (b := x)]
    change v (keep s l) = x.castSucc ↔ _
    rw [h]
    simp only [(keep_strict s).injective.eq_iff]
  · intro i j l hij hjl h
    exact hv.2 _ _ _ (keep_strict s hij) (keep_strict s hjl) (Fin.ext (congrArg (fun z : Fin k => z.val) h))

private lemma expand_inj {k : ℕ} {w v : Fin (2 * k) → Fin k}
    {s t : Fin (2 * k + 1)} (h : expand w s = expand v t) : w = v ∧ s = t := by
  have hs (j : Fin (2 * (k + 1))) :
      (j.val = s.val ∨ j.val = s.val + 1) ↔ (j.val = t.val ∨ j.val = t.val + 1) := by
    rw [← expand_top_iff w s j, h, expand_top_iff]
  have hst : s = t := by
    have h₁ := (hs ⟨s.val, by have := s.isLt; omega⟩).1 (Or.inl rfl)
    have h₂ := (hs ⟨t.val, by have := t.isLt; omega⟩).2 (Or.inl rfl)
    apply Fin.ext
    dsimp at h₁ h₂
    omega
  subst t
  refine ⟨funext (fun i => ?_), rfl⟩
  have hi := congrFun h (keep s i)
  simpa only [expand_keep, Fin.castSucc_inj] using hi


private def fillers {m : ℕ} (s : Fin (m + 1)) (i : Fin 2) : Fin (m + 2) :=
  ⟨s.val + i.val, by have := s.isLt; have := i.isLt; omega⟩

private noncomputable def slotEquiv {m : ℕ} (s : Fin (m + 1)) : (Fin m ⊕ Fin 2) ≃ Fin (m + 2) :=
  Equiv.ofBijective (Sum.elim (keep s) (fillers s)) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl ((keep_strict s).injective h)
        | inr b =>
          have hd := keep_avoids s a
          have he : (keep s a).val = s.val + b.val := congrArg Fin.val h
          have := b.isLt
          exfalso
          omega
      | inr a =>
        cases b with
        | inl b =>
          have hd := keep_avoids s b
          have he : s.val + a.val = (keep s b).val := congrArg Fin.val h
          have := a.isLt
          exfalso
          omega
        | inr b =>
          have he : s.val + a.val = s.val + b.val := congrArg Fin.val h
          exact congrArg Sum.inr (Fin.ext (by omega))
    · intro j
      rcases exists_keep s j with (h | h) | ⟨i, rfl⟩
      · exact ⟨Sum.inr 0, Fin.ext (by simpa [fillers] using h.symm)⟩
      · exact ⟨Sum.inr 1, Fin.ext (by simpa [fillers] using h.symm)⟩
      · exact ⟨Sum.inl i, rfl⟩)

-- Shift the letters up by one and pad the word with zero at both ends.
private def aug {k : ℕ} (w : Fin (2 * k) → Fin k) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ 2 * k then (w ⟨i - 1, by omega⟩).val + 1 else 0

private def edge {k : ℕ} (w : Fin (2 * k) → Fin k) (j : Fin (2 * k + 1)) : ℕ :=
  if aug w (j.val + 1) < aug w j.val then 1 else 0

private lemma aug_bound {k : ℕ} (w : Fin (2 * k) → Fin k) (i : ℕ) : aug w i ≤ k := by
  unfold aug
  split
  · have := (w ⟨i - 1, by omega⟩).isLt
    omega
  · omega

private lemma aug_keep {k : ℕ} (w : Fin (2 * k) → Fin k)
    (s : Fin (2 * k + 1)) (i : ℕ) (hi : i ≤ 2 * k + 1) :
    aug (expand w s) (skip (s.val + 1) i) = aug w i := by
  have hs := s.isLt
  by_cases h : 0 < i ∧ i ≤ 2 * k
  · let j : Fin (2 * k) := ⟨i - 1, by omega⟩
    have hh : 0 < skip (s.val + 1) i ∧ skip (s.val + 1) i ≤ 2 * (k + 1) := by
      unfold skip
      split_ifs <;> omega
    have hv : skip (s.val + 1) i - 1 = (keep s j).val := by
      change skip (s.val + 1) i - 1 = skip s (i - 1)
      unfold skip
      split_ifs <;> omega
    rw [aug, aug, dif_pos hh, dif_pos h]
    have he : (⟨skip (s.val + 1) i - 1, by omega⟩ : Fin (2 * (k + 1))) = keep s j :=
      Fin.ext hv
    rw [he, expand_keep]
    rfl
  · have hh : ¬ (0 < skip (s.val + 1) i ∧ skip (s.val + 1) i ≤ 2 * (k + 1)) := by
      unfold skip
      split_ifs <;> omega
    rw [aug, aug, dif_neg hh, dif_neg h]

private lemma aug_fill {k : ℕ} (w : Fin (2 * k) → Fin k)
    (s : Fin (2 * k + 1)) (i : ℕ) (hi : i ≤ 1) :
    aug (expand w s) (s.val + i + 1) = k + 1 := by
  have hs := s.isLt
  rw [aug, dif_pos (by omega : 0 < s.val + i + 1 ∧ s.val + i + 1 ≤ 2 * (k + 1))]
  rw [(expand_top_iff w s _).2 (by dsimp; omega)]
  rfl

private lemma edge_keep {k : ℕ} (w : Fin (2 * k) → Fin k)
    (s j : Fin (2 * k + 1)) :
    edge (expand w s) (keep s.castSucc j) = if j = s then 1 else edge w j := by
  change (if aug (expand w s) (skip s j + 1) < aug (expand w s) (skip s j) then 1 else 0) = _
  have hj := j.isLt
  by_cases h : j = s
  · subst j
    rw [if_pos rfl]
    have he : skip s s = s.val + 2 := if_neg (by omega)
    rw [he, show s.val + 2 = s.val + 1 + 1 by omega, aug_fill w s 1 (by omega)]
    have hh : s.val + 1 + 1 + 1 = skip (s.val + 1) (s.val + 1) := if_neg (by omega) |>.symm
    rw [hh, aug_keep w s _ (by omega), if_pos (by have := aug_bound w (s.val + 1); omega)]
  · rw [if_neg h]
    have hn : j.val ≠ s.val := fun e => h (Fin.ext e)
    have h₁ : skip s j = skip (s.val + 1) j := by
      unfold skip
      split_ifs <;> omega
    have h₂ : skip s j + 1 = skip (s.val + 1) (j.val + 1) := by
      unfold skip
      split_ifs <;> omega
    rw [h₂, h₁, aug_keep w s _ (by omega), aug_keep w s _ (by omega)]
    rfl

private lemma edge_fill {k : ℕ} (w : Fin (2 * k) → Fin k)
    (s : Fin (2 * k + 1)) (i : Fin 2) : edge (expand w s) (fillers s.castSucc i) = 0 := by
  fin_cases i
  · change (if aug (expand w s) (s.val + 1) < aug (expand w s) s.val then 1 else 0) = 0
    rw [show s.val + 1 = s.val + 0 + 1 by omega, aug_fill w s 0 (by omega)]
    have h : s.val = skip (s.val + 1) s.val := (if_pos (by omega)).symm
    have hs := s.isLt
    have he : aug (expand w s) s.val = aug w s.val :=
      (congrArg (aug (expand w s)) h).trans (aug_keep w s _ (by omega))
    rw [he, if_neg (by have := aug_bound w s.val; omega)]
  · change (if aug (expand w s) (s.val + 1 + 1) < aug (expand w s) (s.val + 1) then 1 else 0) = 0
    rw [aug_fill w s 1 (by omega), show s.val + 1 = s.val + 0 + 1 by omega,
      aug_fill w s 0 (by omega)]
    simp

private lemma descents_edges {k : ℕ} (w : Fin (2 * k) → Fin k) :
    descents w = ∑ j : Fin (2 * k + 1), edge w j := by
  rw [Fin.sum_univ_castSucc]
  have hlast : edge w (Fin.last (2 * k)) = if k = 0 then 0 else 1 := by
    change (if aug w (2 * k + 1) < aug w (2 * k) then 1 else 0) = _
    have h₁ : aug w (2 * k + 1) = 0 := dif_neg (by omega)
    rw [h₁]
    by_cases h : k = 0
    · subst k
      rfl
    · rw [if_neg h, aug, dif_pos (by omega : 0 < 2 * k ∧ 2 * k ≤ 2 * k)]
      simp
  rw [hlast, descents, add_comm]
  congr 1
  unfold edge
  rw [Finset.sum_boole]
  apply Finset.card_bij (fun ij _ => ij.2)
  · intro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    change aug w (j.val + 1) < aug w j.val
    have hi := i.isLt
    have hj := j.isLt
    rw [aug, aug, dif_pos (by omega : 0 < j.val + 1 ∧ j.val + 1 ≤ 2 * k),
      dif_pos (by have := h.1; omega : 0 < j.val ∧ j.val ≤ 2 * k)]
    have he₁ : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * k)) = j := Fin.ext rfl
    have he₂ : (⟨j.val - 1, by have := h.1; omega⟩ : Fin (2 * k)) = i :=
      Fin.ext (by have := h.1; dsimp; omega)
    rw [he₁, he₂]
    exact Nat.add_lt_add_right h.2 1
  · intro ⟨i, j⟩ h₁ ⟨a, b⟩ h₂ h
    change j = b at h
    subst b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have h₁v : j.val = i.val + 1 := h₁.1
    have h₂v : j.val = a.val + 1 := h₂.1
    refine Prod.ext ?_ rfl
    change i = a
    exact Fin.ext (by omega)
  · intro j h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    change aug w (j.val + 1) < aug w j.val at h
    have hj := j.isLt
    have hpos : 0 < j.val := by
      by_contra hn
      have hh : aug w j.val = 0 := dif_neg (by omega)
      omega
    let i : Fin (2 * k) := ⟨j.val - 1, by omega⟩
    refine ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change j.val = j.val - 1 + 1 ∧ w j < w i
    refine ⟨by omega, ?_⟩
    rw [aug, aug, dif_pos (by omega : 0 < j.val + 1 ∧ j.val + 1 ≤ 2 * k),
      dif_pos (by omega : 0 < j.val ∧ j.val ≤ 2 * k)] at h
    have he₁ : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * k)) = j := Fin.ext rfl
    rw [he₁] at h
    exact Nat.lt_of_add_lt_add_right h

private lemma descents_expand {k : ℕ} (w : Fin (2 * k) → Fin k) (s : Fin (2 * k + 1)) :
    descents (expand w s) = if edge w s = 1 then descents w else descents w + 1 := by
  rw [descents_edges, descents_edges]
  have heq : (∑ j, edge (expand w s) j) =
      ∑ j : Fin (2 * k + 1) ⊕ Fin 2, edge (expand w s) (slotEquiv s.castSucc j) :=
    ((slotEquiv s.castSucc).sum_comp (edge (expand w s))).symm
  rw [heq, Fintype.sum_sum_type]
  change ((∑ j, edge (expand w s) (keep s.castSucc j)) + ∑ j, edge (expand w s) (fillers s.castSucc j)) = _
  simp only [edge_keep, edge_fill, Finset.sum_const_zero, add_zero]
  let S := (Finset.univ : Finset (Fin (2 * k + 1))).erase s
  have hm : s ∈ (Finset.univ : Finset (Fin (2 * k + 1))) := Finset.mem_univ _
  have h₁ := Finset.sum_erase_add (s := Finset.univ)
    (fun j => if j = s then (1 : ℕ) else edge w j) hm
  have h₂ := Finset.sum_erase_add (s := Finset.univ) (edge w) hm
  have he : (∑ j ∈ S, if j = s then (1 : ℕ) else edge w j) = ∑ j ∈ S, edge w j :=
    Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.1 hj).1
  change (∑ j ∈ S, if j = s then (1 : ℕ) else edge w j) + _ = _ at h₁
  rw [he, if_pos rfl] at h₁
  change (∑ j ∈ S, edge w j) + _ = _ at h₂
  change (∑ j : Fin (2 * k + 1), if j = s then (1 : ℕ) else edge w j) = _
  rw [← h₁, ← h₂]
  by_cases h : aug w (s.val + 1) < aug w s.val
  · have hs : edge w s = 1 := if_pos h
    simp [hs]
  · have hs : edge w s = 0 := if_neg h
    simp [hs]


private noncomputable def words (k : ℕ) : Finset (Fin (2 * k) → Fin k) := by
  classical
  exact Finset.univ.filter IsStirlingPermutation

private lemma mem_words {k : ℕ} (w : Fin (2 * k) → Fin k) :
    w ∈ words k ↔ IsStirlingPermutation w := by
  classical
  simp [words]

private def emptyWord : Fin (2 * 0) → Fin 0 := Fin.elim0

private lemma words_zero : words 0 = {emptyWord} := by
  ext w
  rw [mem_words, Finset.mem_singleton]
  constructor
  · intro _
    exact Subsingleton.elim _ _
  · intro _
    exact ⟨fun x => Fin.elim0 x, fun i => Fin.elim0 i⟩

private lemma descents_zero : descents emptyWord = 0 := by
  simp [descents]

private lemma descents_le {k : ℕ} {w : Fin (2 * k) → Fin k} (hw : w ∈ words k) :
    descents w ≤ k := by
  induction k with
  | zero =>
    have he : w = emptyWord := Subsingleton.elim _ _
    rw [he, descents_zero]
  | succ k ih =>
    obtain ⟨v, s, hv, rfl⟩ := expand_surj ((mem_words w).1 hw)
    have h := ih ((mem_words v).2 hv)
    rw [descents_expand]
    split <;> omega

private lemma descents_pos {k : ℕ} (hk : k ≠ 0) (w : Fin (2 * k) → Fin k) :
    0 < descents w := by
  simp [descents, hk]

private lemma edge_count {k : ℕ} (w : Fin (2 * k) → Fin k) :
    (Finset.univ.filter (fun j => edge w j = 1)).card = descents w := by
  rw [descents_edges]
  calc
    _ = ∑ j : Fin (2 * k + 1), if edge w j = 1 then (1 : ℕ) else 0 :=
      (Finset.sum_boole (R := ℕ) (fun j => edge w j = 1) Finset.univ).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold edge
      split <;> simp

private lemma descent_sum_succ {A : Type*} [AddCommMonoid A] (k : ℕ) (g : ℕ → A) :
    (∑ w ∈ words (k + 1), g (descents w)) =
      ∑ w ∈ words k,
        (descents w • g (descents w) + (2 * k + 1 - descents w) • g (descents w + 1)) := by
  classical
  have he :
      (∑ a ∈ (words k) ×ˢ (Finset.univ : Finset (Fin (2*k+1))),
        g (descents (expand a.1 a.2))) = ∑ w ∈ words (k+1), g (descents w) := by
    refine Finset.sum_bij (fun a _ => expand a.1 a.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      exact (mem_words _).2 (expand_valid ((mem_words _).1 (Finset.mem_product.1 ha).1) a.2)
    · intro a ha b hb hab
      exact Prod.ext (expand_inj hab).1 (expand_inj hab).2
    · intro v hv
      obtain ⟨w, s, hw, h⟩ := expand_surj ((mem_words v).1 hv)
      exact ⟨(w, s), Finset.mem_product.2 ⟨(mem_words w).2 hw, Finset.mem_univ _⟩, h⟩
  rw [← he, Finset.sum_product]
  change (∑ w ∈ words k, ∑ s : Fin (2 * k + 1), g (descents (expand w s))) = _
  refine Finset.sum_congr (s₁ := words k) (s₂ := words k) rfl ?_
  intro w hw
  simp only [descents_expand, apply_ite g, Finset.sum_ite, Finset.sum_const, edge_count]
  congr 2
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * k + 1)))) (fun j => edge w j = 1)
  rw [edge_count, Finset.card_univ, Fintype.card_fin] at h
  omega


open Polynomial

-- The shifted binomial polynomials turn the insertion recurrence into a finite difference.
private noncomputable def rise (m : ℕ) (x : ℝ) : ℝ :=
  ∏ r ∈ Finset.range m, (x + (r : ℝ) + 1)

private lemma rise_last (m : ℕ) (x : ℝ) :
    rise (m + 1) x = rise m x * (x + m + 1) := by
  exact Finset.prod_range_succ _ _

private lemma rise_first (m : ℕ) (x : ℝ) :
    rise (m + 1) x = rise m (x + 1) * (x + 1) := by
  unfold rise
  rw [Finset.prod_range_succ']
  push_cast
  simp only [add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  ring

private noncomputable def basis (m d : ℕ) : ℝ[X] :=
  C (1 / (m.factorial : ℝ)) *
    ∏ r ∈ Finset.range m, (X + C ((r : ℝ) + 1 - (d : ℝ)))

private lemma basis_eval (m d : ℕ) (x : ℝ) :
    (basis m d).eval x = rise m (x - d) / (m.factorial : ℝ) := by
  rw [basis, eval_mul, eval_C, eval_prod]
  have h : (∏ r ∈ Finset.range m, (X + C ((r : ℝ) + 1 - (d : ℝ))).eval x) = rise m (x - d) := by
    unfold rise
    apply Finset.prod_congr rfl
    intro r hr
    rw [eval_add, eval_X, eval_C]
    ring
  rw [h]
  ring

private lemma basis_degree (m d : ℕ) : (basis m d).natDegree ≤ m := by
  unfold basis
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp only [natDegree_X_add_C, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    Nat.mul_one, Finset.card_range, le_refl]

private lemma basis_eval_delta (m d : ℕ) (x : ℝ) :
    (basis (m + 1) d).eval (x + 1) - (basis (m + 1) d).eval x =
      (basis m d).eval (x + 1) := by
  simp only [basis_eval]
  rw [rise_last m (x + 1 - d), rise_first m (x - d),
    show x - (d : ℝ) + 1 = x + 1 - d by ring, Nat.factorial_succ]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma basis_eval_last (m d : ℕ) (x : ℝ) :
    (basis (m + 1) d).eval x =
      (basis m d).eval x * (x - d + m + 1) / ((m : ℝ) + 1) := by
  rw [basis_eval, basis_eval, rise_last, Nat.factorial_succ]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma basis_eval_first (m d : ℕ) (x : ℝ) :
    (basis (m + 1) (d + 1)).eval x =
      (basis m d).eval x * (x - d) / ((m : ℝ) + 1) := by
  rw [basis_eval, basis_eval, rise_first, Nat.factorial_succ]
  push_cast
  rw [show x - ((d : ℝ) + 1) + 1 = x - d by ring]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma basis_weight (m d : ℕ) (x : ℝ) :
    (d : ℝ) * (basis (m + 1) d).eval x +
      ((m : ℝ) + 1 - d) * (basis (m + 1) (d + 1)).eval x =
        x * (basis m d).eval x := by
  rw [basis_eval_last, basis_eval_first]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma basis_choose (m d n : ℕ) (hd : d ≤ m) :
    (basis m d).eval (n : ℝ) =
      if d ≤ n then (((n - d + m).choose m : ℕ) : ℝ) else 0 := by
  rw [basis_eval]
  by_cases hn : d ≤ n
  · rw [if_pos hn, ← Nat.cast_sub hn]
    have he : rise m ((n - d : ℕ) : ℝ) = (((n - d + 1).ascFactorial m : ℕ) : ℝ) := by
      rw [rise, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro r hr
      push_cast
      ring
    rw [he, Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀]
    positivity
  · rw [if_neg hn]
    have hz : rise m ((n : ℝ) - d) = 0 := by
      unfold rise
      have hi : d - (n + 1) ∈ Finset.range m := Finset.mem_range.2 (by omega)
      apply Finset.prod_eq_zero hi
      have hh : n + 1 ≤ d := by omega
      push_cast [Nat.cast_sub hh]
      ring
    simp [hz]

private lemma diag_sum (k : ℕ) :
    diagonalPolynomial k = ∑ w ∈ words k, basis (2 * k) (descents w) := by
  classical
  unfold diagonalPolynomial descentPolynomial
  change (∑ d ∈ Finset.range (k + 1),
    C ((∑ w ∈ words k, (X : ℝ[X]) ^ descents w).coeff d / ((2 * k).factorial : ℝ)) *
      ∏ r ∈ Finset.range (2 * k), (X + C ((r : ℝ) + 1 - (d : ℝ)))) = _
  simp only [Polynomial.finsetSum_coeff, coeff_X_pow]
  calc
    _ = ∑ d ∈ Finset.range (k + 1), ∑ w ∈ words k,
          if d = descents w then basis (2 * k) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_div, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w hw
      split_ifs <;> simp [basis]
    _ = ∑ w ∈ words k, basis (2 * k) (descents w) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by have := descents_le hw; omega))]

private lemma diag_degree (k : ℕ) : (diagonalPolynomial k).natDegree ≤ 2 * k := by
  rw [diag_sum, natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro w hw
  exact coeff_eq_zero_of_natDegree_lt ((basis_degree _ _).trans_lt hj)

private lemma diag_zero_eval (k : ℕ) (hk : k ≠ 0) : (diagonalPolynomial k).eval 0 = 0 := by
  rw [diag_sum, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro w hw
  have hd := descents_le hw
  have hp := descents_pos hk w
  simpa only [Nat.cast_zero, if_neg (by omega : ¬ descents w ≤ 0)] using
    basis_choose (2 * k) (descents w) 0 (by omega)

private lemma diag_eval_succ (k : ℕ) (x : ℝ) :
    (diagonalPolynomial (k + 1)).eval x =
      ∑ w ∈ words k,
        ((descents w : ℝ) * (basis (2 * k + 2) (descents w)).eval x +
        (2 * (k : ℝ) + 1 - descents w) * (basis (2 * k + 2) (descents w + 1)).eval x) := by
  rw [diag_sum, eval_finsetSum]
  change (∑ w ∈ words (k + 1), (basis (2 * k + 2) (descents w)).eval x) = _
  rw [descent_sum_succ k (fun d => (basis (2 * k + 2) d).eval x)]
  apply Finset.sum_congr rfl
  intro w hw
  have hd := descents_le hw
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  rfl

private lemma diag_delta (k : ℕ) (x : ℝ) :
    (diagonalPolynomial (k + 1)).eval (x + 1) - (diagonalPolynomial (k + 1)).eval x =
      (x + 1) * (diagonalPolynomial k).eval (x + 1) := by
  rw [diag_eval_succ, diag_eval_succ, diag_sum, eval_finsetSum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  let d := descents w
  change (d : ℝ) * (basis (2 * k + 2) d).eval (x + 1) +
        (2 * (k : ℝ) + 1 - d) * (basis (2 * k + 2) (d + 1)).eval (x + 1) -
      ((d : ℝ) * (basis (2 * k + 2) d).eval x +
        (2 * (k : ℝ) + 1 - d) * (basis (2 * k + 2) (d + 1)).eval x) = _
  rw [show ∀ a b c e f g : ℝ, a * b + c * e - (a * f + c * g) =
      a * (b - f) + c * (e - g) by intros; ring]
  rw [basis_eval_delta (2 * k + 1), basis_eval_delta (2 * k + 1)]
  have he := basis_weight (2 * k) d (x + 1)
  push_cast at he
  exact he

private lemma diag_stirling (k n : ℕ) :
    (diagonalPolynomial k).eval (n : ℝ) = (Nat.stirlingSecond (n + k) n : ℝ) := by
  induction k generalizing n with
  | zero =>
    rw [diag_sum, words_zero, Finset.sum_singleton, descents_zero, Nat.add_zero,
      Nat.stirlingSecond_self]
    simp [basis]
  | succ k ih =>
    induction n with
    | zero =>
      rw [Nat.cast_zero, diag_zero_eval (k + 1) (by omega)]
      simp
    | succ n hn =>
      have he := diag_delta k (n : ℝ)
      rw [← Nat.cast_succ, ih, hn] at he
      have hs : Nat.stirlingSecond (n + 1 + (k + 1)) (n + 1) =
          (n + 1) * Nat.stirlingSecond (n + 1 + k) (n + 1) +
            Nat.stirlingSecond (n + k + 1) n := by
        rw [show n + k + 1 = n + 1 + k by omega]
        exact Nat.stirlingSecond_succ_succ (n + 1 + k) n
      rw [hs]
      push_cast at he ⊢
      change _ - (Nat.stirlingSecond (n + k + 1) n : ℝ) =
        ((n : ℝ) + 1) * (Nat.stirlingSecond (n + 1 + k) (n + 1) : ℝ) at he
      linarith

private lemma basis_hasSum (m d : ℕ) (hd : d ≤ m) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => (basis m d).eval (n : ℝ) * t ^ n)
      (t ^ d / (1 - t) ^ (m + 1)) := by
  have hb (n : ℕ) : (basis m d).eval ((n + d : ℕ) : ℝ) = ((n + m).choose m : ℝ) := by
    rw [basis_choose m d (n + d) hd, if_pos (by omega : d ≤ n + d), Nat.add_sub_cancel]
  have hg := hasSum_choose_mul_geometric_of_norm_lt_one m (r := t) (by simpa using ht)
  have hv : (1 / (1 - t) ^ (m + 1)) * t ^ d = t ^ d / (1 - t) ^ (m + 1) := by
    ring
  have hs := hg.mul_right (t ^ d)
  rw [hv] at hs
  have he := (hasSum_nat_add_iff (f := fun n : ℕ => (basis m d).eval (n : ℝ) * t ^ n)
    (g := t ^ d / (1 - t) ^ (m + 1)) d).1 (by simpa only [hb, pow_add, mul_assoc] using hs)

  have hz : (∑ n ∈ Finset.range d, (basis m d).eval (n : ℝ) * t ^ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [basis_choose m d n hd, if_neg (by have := Finset.mem_range.1 hn; omega), zero_mul]
  simpa only [hz, add_zero] using he

private lemma diag_hasSum (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n)
      ((descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1)) := by
  have h := hasSum_sum (s := words k) (fun w hw =>
    basis_hasSum (2 * k) (descents w) (by have := descents_le hw; omega) ht)
  convert h using 1
  · ext n
    rw [← diag_stirling, diag_sum, eval_finsetSum, Finset.sum_mul]
  · unfold descentPolynomial
    change (∑ w ∈ words k, X ^ descents w).eval t / _ = _
    rw [eval_finsetSum, Finset.sum_div]
    simp only [eval_X_pow]

-- These moments give the alternating-sum functional on polynomials.
private noncomputable def moment (j : ℕ) : ℝ :=
  (1 - 2 ^ (j + 1)) * (bernoulli (j + 1) : ℝ) / ((j : ℝ) + 1)

private lemma eta_moment (j : ℕ) :
    etaValue j = (if j = 0 then 1 else 0) - moment j := by
  unfold etaValue
  rw [riemannZeta_neg_nat_eq_bernoulli]
  have he : (((-1 : ℝ) ^ j * moment j : ℝ) : ℂ) =
      (1 - (2 : ℂ) ^ (j + 1)) * ((-1 : ℂ) ^ j * (bernoulli (j + 1) : ℂ) / ((j : ℂ) + 1)) := by
    unfold moment
    push_cast
    ring
  rw [← he, Complex.ofReal_re]
  by_cases hj : j = 0
  · subst j
    norm_num [moment, _root_.bernoulli_one]
  · rw [if_neg hj, zero_sub]
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hzero := bernoulli_eq_zero_of_odd (n := j + 1) ⟨i, by omega⟩ (by omega)
      simp [moment, hzero]
    · have ht : j = 2 * i + 1 := by omega
      have hp : (-1 : ℝ) ^ j = -1 := by
        rw [ht, pow_succ, pow_mul]
        norm_num
      rw [hp, neg_one_mul]

private noncomputable def egf (f : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => f n / (n.factorial : ℝ)

private lemma egf_coeff (f : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (egf f) = f n / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

private lemma egf_mul_coeff (f g : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (egf f * egf g) * (n.factorial : ℝ) =
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : ℝ) * f i * g (n - i) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (egf f) * PowerSeries.coeff j (egf g)) n, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [egf_coeff]
  have hf : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
  rw [← hf]
  have h₁ : (i.factorial : ℝ) ≠ 0 := by positivity
  have h₂ : ((n - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma exp_egf : PowerSeries.exp ℝ = egf (fun _ => 1) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_exp, egf_coeff]
  simp

private lemma exp_square :
    PowerSeries.exp ℝ * PowerSeries.exp ℝ = (PowerSeries.rescale 2) (PowerSeries.exp ℝ) := by
  apply PowerSeries.ext
  intro n
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hf
  rw [PowerSeries.coeff_rescale, exp_egf, egf_mul_coeff, egf_coeff]
  simp only [mul_one]
  rw [← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  field_simp

private lemma moment_egf_mul_X :
    PowerSeries.X * egf moment =
      bernoulliPowerSeries ℝ - (PowerSeries.rescale 2) (bernoulliPowerSeries ℝ) := by
  have hb (i : ℕ) :
      PowerSeries.coeff i (bernoulliPowerSeries ℝ) = (bernoulli i : ℝ) / (i.factorial : ℝ) := by
    simp [bernoulliPowerSeries]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul, sub_self]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, egf_coeff, map_sub, PowerSeries.coeff_rescale, hb,
      moment, Nat.factorial_succ]
    push_cast
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp

private lemma moment_egf_identity : egf moment * (PowerSeries.exp ℝ + 1) = 1 := by
  let E := PowerSeries.exp ℝ
  let B := bernoulliPowerSeries ℝ
  let B₂ := (PowerSeries.rescale 2) B
  have hB : B * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℝ
  have hB₂ : B₂ * (E * E - 1) = (2 : PowerSeries ℝ) * PowerSeries.X := by
    have he := congrArg (PowerSeries.rescale (2 : ℝ)) hB
    simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_ofNat, B₂, E,
      ← exp_square] using he
  have hz : E - 1 ≠ 0 := by
    intro he
    have h := congrArg (PowerSeries.coeff 1) (sub_eq_zero.mp he)
    norm_num [E, PowerSeries.coeff_exp, PowerSeries.coeff_one] at h
  change egf moment * (E + 1) = 1
  apply mul_right_cancel₀ PowerSeries.X_ne_zero
  apply mul_right_cancel₀ hz
  calc
    egf moment * (E + 1) * PowerSeries.X * (E - 1) =
        (PowerSeries.X * egf moment) * (E + 1) * (E - 1) := by ring
    _ = (E + 1) * (B * (E - 1)) - B₂ * (E * E - 1) := by
      rw [moment_egf_mul_X]
      change (B - B₂) * (E + 1) * (E - 1) = _
      ring
    _ = 1 * PowerSeries.X * (E - 1) := by rw [hB, hB₂]; ring

private lemma moment_convolution (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : ℝ) * moment i) + moment n =
      if n = 0 then 1 else 0 := by
  have he := congrArg (fun p => PowerSeries.coeff n p * (n.factorial : ℝ)) moment_egf_identity
  change PowerSeries.coeff n (egf moment * (PowerSeries.exp ℝ + 1)) * (n.factorial : ℝ) =
    PowerSeries.coeff n 1 * (n.factorial : ℝ) at he
  rw [mul_add, mul_one, map_add, add_mul, exp_egf, egf_mul_coeff, egf_coeff,
    div_mul_cancel₀ _ (by positivity), PowerSeries.coeff_one] at he
  simp only [mul_one] at he
  split_ifs at he ⊢ with h
  · subst n
    simpa using he
  · simpa using he

open Polynomial

private noncomputable def momentLin : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun j => moment j • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

private lemma momentLin_sum (p : ℝ[X]) (m : ℕ) (hm : p.natDegree < m) :
    momentLin p = ∑ j ∈ Finset.range m, p.coeff j * moment j := by
  rw [momentLin, Polynomial.lsum_apply, Polynomial.sum_over_range' _ (by simp) m hm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [mul_comm]

private lemma momentLin_monomial (n : ℕ) (a : ℝ) :
    momentLin (monomial n a) = a * moment n := by
  rw [momentLin, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  simp [mul_comm]

private lemma momentLin_shift_pow (n : ℕ) :
    momentLin ((X + 1 : ℝ[X]) ^ n) + momentLin ((X : ℝ[X]) ^ n) =
      ((X : ℝ[X]) ^ n).eval 0 := by
  have h₁ (i : ℕ) : (X : ℝ[X]) ^ i * (n.choose i : ℕ) = monomial i (n.choose i : ℝ) := by
    apply Polynomial.funext
    intro x
    simp [mul_comm]
  have h₂ : (X : ℝ[X]) ^ n = monomial n 1 := by
    apply Polynomial.funext
    intro x
    simp
  rw [add_pow]
  simp only [one_pow, mul_one, h₁, map_sum, momentLin_monomial]
  have he : momentLin ((X : ℝ[X]) ^ n) = moment n := by rw [h₂, momentLin_monomial, one_mul]
  rw [he, eval_X_pow, moment_convolution]
  cases n <;> simp

private lemma momentLin_shift (p : ℝ[X]) :
    momentLin (p.comp (X + 1)) + momentLin p = p.eval 0 := by
  change momentLin (Polynomial.compRingHom (X + 1) p) + momentLin p = p.eval 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add]
    linarith
  | monomial n a =>
    have h : monomial n a = a • (X : ℝ[X]) ^ n := by
      apply Polynomial.funext
      intro x
      simp [smul_eq_C_mul]
    rw [h, smul_eq_C_mul, map_mul]
    change momentLin ((C a).comp (X + 1) * ((X : ℝ[X]) ^ n).comp (X + 1)) +
      momentLin (C a * X ^ n) = _
    rw [C_comp]
    have hx : ((X : ℝ[X]) ^ n).comp (X + 1) = (X + 1) ^ n := by
      apply Polynomial.funext
      intro x
      simp
    rw [hx, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_C_mul, eval_mul, eval_C]
    change a * momentLin ((X + 1) ^ n) + a * momentLin (X ^ n) = a * (X ^ n : ℝ[X]).eval 0
    rw [← mul_add, momentLin_shift_pow]


private lemma basis_shift (m d : ℕ) :
    (basis m (d + 1)).comp (X + 1) = basis m d := by
  apply Polynomial.funext
  intro x
  simp only [eval_comp, eval_add, eval_X, eval_one, basis_eval, Nat.cast_succ]
  rw [show x + 1 - ((d : ℝ) + 1) = x - d by ring]

private lemma basis_sub (m d : ℕ) : basis (m + 1) d - basis (m + 1) (d + 1) = basis m d := by
  apply Polynomial.funext
  intro x
  rw [eval_sub, basis_eval_last, basis_eval_first]
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma moment_basis (m d : ℕ) (hd : d ≤ m) :
    momentLin (basis m d) = (-1 : ℝ) ^ d / 2 ^ (m + 1) := by
  induction m generalizing d with
  | zero =>
    have he : d = 0 := by omega
    subst d
    have h : basis 0 0 = monomial 0 (1 : ℝ) := by simp [basis]
    rw [h, momentLin_monomial]
    norm_num [moment, _root_.bernoulli_one]
  | succ m ih =>
    have hp (d : ℕ) (hd : d ≤ m) :
        momentLin (basis (m + 1) d) = (-1 : ℝ) ^ d / 2 ^ (m + 1 + 1) ∧
        momentLin (basis (m + 1) (d + 1)) = (-1 : ℝ) ^ (d + 1) / 2 ^ (m + 1 + 1) := by
      have hz : (basis (m + 1) (d + 1)).eval 0 = 0 := by
        simpa only [Nat.cast_zero, if_neg (by omega : ¬ d + 1 ≤ 0)] using
          basis_choose (m + 1) (d + 1) 0 (by omega)
      have hs := momentLin_shift (basis (m + 1) (d + 1))
      rw [basis_shift, hz] at hs
      have h := congrArg momentLin (basis_sub m d)
      rw [map_sub, ih d hd] at h
      have h₂ : (-1 : ℝ) ^ d / 2 ^ (m + 1) = 2 * ((-1 : ℝ) ^ d / 2 ^ (m + 1 + 1)) := by
        rw [pow_succ (2 : ℝ) (m + 1)]
        have hn : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp
        <;> ring
      rw [h₂] at h
      refine ⟨by linarith only [hs, h], ?_⟩
      rw [pow_succ (-1 : ℝ), mul_neg_one, neg_div]
      linarith only [hs, h]
    by_cases h : d ≤ m
    · exact (hp d h).1
    · have he : d = m + 1 := by omega
      subst d
      exact (hp m le_rfl).2

private lemma sum_eta (p : ℝ[X]) (m : ℕ) (hm : p.natDegree < m) :
    (∑ j ∈ Finset.range m, p.coeff j * etaValue j) = p.eval 0 - momentLin p := by
  simp only [eta_moment, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)),
    ← momentLin_sum p m hm, coeff_zero_eq_eval_zero]

private lemma diag_eval_neg_one (k : ℕ) :
    (descentPolynomial k).eval (-1) = (2 : ℝ) ^ (2 * k + 1) * momentLin (diagonalPolynomial k) := by
  rw [diag_sum, map_sum, Finset.mul_sum]
  unfold descentPolynomial
  change (∑ w ∈ words k, (X : ℝ[X]) ^ descents w).eval (-1) = _
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [eval_X_pow, moment_basis (2 * k) (descents w) (by have := descents_le hw; omega)]
  have hn : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  field_simp

private lemma diag_eta (k : ℕ) (hk : k ≠ 0) :
    (descentPolynomial k).eval (-1) =
      -(2 : ℝ) ^ (2 * k + 1) *
        (∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * etaValue j) := by
  rw [sum_eta _ _ (by have := diag_degree k; omega), diag_zero_eval k hk, diag_eval_neg_one]
  ring

end OMA.Mo308107

theorem OMA.solution : type_of% @OMA.S_mo_308107.main := by
  intro k hk
  exact ⟨OMA.Mo308107.diag_stirling k, fun t ht => OMA.Mo308107.diag_hasSum k ht,
    OMA.Mo308107.diag_eta k (by omega)⟩
