import OMAStatements.S_mo_334613

open OMA.S_mo_334613 Finset

namespace OMA.Mo334613

section Graph

variable {V : Type*}
variable {E D F : Finset (V × V)} {a b c : V}

lemma link_refl : Linked E a a := fun _ _ => Iff.rfl

lemma link_symm (h : Linked E a b) : Linked E b a := fun P hP => (h P hP).symm

lemma link_trans (h : Linked E a b) (h' : Linked E b c) : Linked E a c :=
  fun P hP => (h P hP).trans (h' P hP)

lemma link_mono (h : Linked D a b) (hDE : D ⊆ E) : Linked E a b :=
  fun P hP => h P (fun x y hxy => hP x y (hDE hxy))

lemma link_edge (h : (a,b) ∈ E) : Linked E a b := fun _ hP => hP a b h

lemma find_crossing {P : V → Prop} (h : Linked E a b) (hab : ¬ (P a ↔ P b)) :
    ∃ e ∈ E, ¬ (P e.1 ↔ P e.2) := by
  classical
  by_contra hn
  apply hab
  apply h P
  intro x y he
  by_contra hp
  exact hn ⟨(x,y), he, hp⟩

lemma no_kept_span (N : V → Finset V) (P : V → Prop) {a b : V} (ha : P a) (hb : ¬ P b)
    (same : ∀ x y, y ∈ N x → (P x ↔ P y)) :
    ¬ ∃ E : Finset (V × V), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2 := by
  rintro ⟨E, hE, hkeep⟩
  have hc : Closed E P := by
    intro x y he
    rcases hkeep (x,y) he with h | h
    · exact same x y h
    · exact (same y x h).symm
  exact hb ((hE a b P hc).mp ha)

variable [DecidableEq V]

lemma sole_crossing {t : V × V} (h : Linked E a b) (hn : ¬ Linked (E.erase t) a b) :
    ¬ (Linked (E.erase t) a t.1 ↔ Linked (E.erase t) a t.2) := by
  have ha : Linked (E.erase t) a a := link_refl
  obtain ⟨e, he, hec⟩ := find_crossing h (P := Linked (E.erase t) a)
    (fun hiff => hn (hiff.mp ha))
  have het : e = t := by
    by_contra hne
    have hl : Linked (E.erase t) e.1 e.2 := link_edge (mem_erase.mpr ⟨hne, he⟩)
    exact hec ⟨fun hx => link_trans hx hl, fun hy => link_trans hy (link_symm hl)⟩
  subst e
  exact hec

-- An essential edge for linking a and b can be replaced by the direct edge.
lemma reroute {t : V × V} (h : Linked D a b)
    (hn : ¬ Linked (D.erase t) a b) (hDE : D ⊆ E) :
    Spans E → Spans (insert (a,b) (E.erase t)) := by
  classical
  intro hE x y P hP
  have hab : P a ↔ P b := hP a b (mem_insert_self _ _)
  have hc : Closed (D.erase t) P := fun u v huv =>
    hP u v (mem_insert_of_mem (erase_subset_erase t hDE huv))
  have ha := sole_crossing h hn
  have hb := sole_crossing (link_symm h) (fun h' => hn (link_symm h'))
  have ht : P t.1 ↔ P t.2 := by
    by_cases h₁ : Linked (D.erase t) a t.1
    · have h₂ : ¬ Linked (D.erase t) b t.1 :=
        fun h' => hn (link_trans h₁ (link_symm h'))
      have h₃ : Linked (D.erase t) b t.2 := by
        by_contra h'
        exact hb ⟨fun q => (h₂ q).elim, fun q => (h' q).elim⟩
      exact ((h₁ P hc).symm.trans hab).trans (h₃ P hc)
    · have h₂ : Linked (D.erase t) a t.2 := by
        by_contra h'
        exact ha ⟨fun q => (h₁ q).elim, fun q => (h' q).elim⟩
      have h₃ : ¬ Linked (D.erase t) b t.2 :=
        fun h' => hn (link_trans h₂ (link_symm h'))
      have h₄ : Linked (D.erase t) b t.1 := by
        by_contra h'
        exact hb ⟨fun q => (h' q).elim, fun q => (h₃ q).elim⟩
      exact ((h₄ P hc).symm.trans hab.symm).trans (h₂ P hc)
  apply hE x y P
  intro u v huv
  by_cases he : (u,v) = t
  · simpa only [← he] using ht
  · exact hP u v (mem_insert_of_mem (mem_erase.mpr ⟨he, huv⟩))

lemma exchange_edge {S : Finset V} (ha : a ∈ S) (hb : b ∉ S) (hE : Spans E) :
    ∃ t ∈ E, ¬ (t.1 ∈ S ↔ t.2 ∈ S) ∧ Spans (insert (a,b) (E.erase t)) := by
  classical
  -- Every edge in a smallest linking subset is essential to that link.
  let choices := E.powerset.filter (fun D => Linked D a b)
  have hchoices : choices.Nonempty :=
    ⟨E, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hE a b⟩⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image choices card hchoices
  obtain ⟨hDE, hlink⟩ := mem_filter.mp hD
  have hsub : D ⊆ E := mem_powerset.mp hDE
  obtain ⟨t, ht, hcross⟩ := find_crossing hlink
    (P := fun x => x ∈ S) (fun he => hb (he.mp ha))
  refine ⟨t, hsub ht, hcross, reroute hlink ?_ hsub hE⟩
  intro hf
  have hm := hmin (D.erase t)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset t D).trans hsub), hf⟩)
  have hc := card_erase_add_one ht
  omega

variable {w : V → V → ℝ} {root : V} {S : Finset V}

lemma prim_vertices (h : Prim w root S F) :
    root ∈ S ∧ (∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) ∧ ∀ x ∈ S, Linked F root x := by
  induction h with
  | start =>
    refine ⟨mem_singleton_self _, ?_, ?_⟩
    · simp
    · intro x hx
      rw [mem_singleton.mp hx]
      exact link_refl
  | @step S F a b prev ha hb light ih =>
    obtain ⟨hr, hend, hlink⟩ := ih
    refine ⟨mem_insert_of_mem hr, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩
      · exact ⟨mem_insert_of_mem (hend e he).1, mem_insert_of_mem (hend e he).2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact link_trans (link_mono (hlink a ha) (subset_insert _ _))
          (link_edge (mem_insert_self _ _))
      · exact link_mono (hlink x hx) (subset_insert _ _)

lemma prim_extend (hsym : ∀ x y, w x y = w y x) (h : Prim w root S F)
    (hE : Spans E) :
    ∃ E', F ⊆ E' ∧ Spans E' ∧ E'.card = E.card ∧ cost w E' ≤ cost w E := by
  classical
  induction h with
  | start => exact ⟨E, empty_subset _, hE, rfl, le_rfl⟩
  | @step S F a b prev ha hb light ih =>
    obtain ⟨D, hFD, hD, hcard, hcost⟩ := ih
    by_cases hab : (a,b) ∈ D
    · exact ⟨D, insert_subset hab hFD, hD, hcard, hcost⟩
    obtain ⟨t, ht, hcross, hspan⟩ := exchange_edge ha hb hD
    have htF : t ∉ F := by
      intro hf
      have hh := (prim_vertices prev).2.1 t hf
      exact hcross ⟨fun _ => hh.2, fun _ => hh.1⟩
    have hlt : w a b ≤ w t.1 t.2 := by
      by_cases h₁ : t.1 ∈ S
      · exact light _ h₁ _ (fun h₂ => hcross ⟨fun _ => h₂, fun _ => h₁⟩)
      · rw [hsym t.1 t.2]
        apply light _ _ _ h₁
        by_contra h₂
        exact hcross ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩
    have hnew : (a,b) ∉ D.erase t := fun hmem => hab (mem_erase.mp hmem).2
    refine ⟨insert (a,b) (D.erase t), ?_, hspan, ?_, ?_⟩
    · apply insert_subset (mem_insert_self _ _)
      intro e he
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun heq => htF (heq ▸ he), hFD he⟩)
    · rw [card_insert_of_notMem hnew, card_erase_add_one ht, hcard]
    · apply le_trans _ hcost
      unfold cost
      rw [sum_insert hnew, ← sum_erase_add D (fun e => w e.1 e.2) ht]
      linarith

lemma prim_optimal [Fintype V] (hsym : ∀ x y, w x y = w y x)
    (h : Prim w root univ F) : MST w F := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hl := (prim_vertices h).2.2
    exact link_trans (link_symm (hl x (mem_univ _))) (hl y (mem_univ _))
  · intro E hE
    obtain ⟨D, hFD, -, hcard, -⟩ := prim_extend hsym h hE
    rw [← hcard]
    exact card_le_card hFD
  · intro E hE he
    obtain ⟨D, hFD, -, hcard, hcost⟩ := prim_extend hsym h hE
    have heq : F = D := eq_of_subset_of_card_le hFD (by rw [hcard, he])
    rwa [heq]

lemma neighbor_outside {C N : Finset V} {x : V} (hx : x ∈ C) (hxN : x ∉ N)
    (hcard : C.card ≤ N.card) : ∃ y ∈ N, y ∉ C := by
  classical
  by_contra! h
  have hle := card_le_card (insert_subset hx h)
  rw [card_insert_of_notMem hxN] at hle
  omega

end Graph

section Greedy

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (w : V → V → ℝ)

lemma light_crossing (S : Finset V) (hS : S.Nonempty) (hSu : S ≠ univ) :
    ∃ a ∈ S, ∃ b ∉ S, ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y := by
  have hC : (univ \ S).Nonempty :=
    sdiff_nonempty.mpr (fun h => hSu (Subset.antisymm (subset_univ _) h))
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hC
  obtain ⟨⟨u,v⟩, huv, hmin⟩ := exists_min_image (S ×ˢ (univ \ S))
    (fun e => w e.1 e.2) ⟨(a,b), mem_product.mpr ⟨ha,hb⟩⟩
  exact ⟨u, (mem_product.mp huv).1, v, (mem_sdiff.mp (mem_product.mp huv).2).2,
    fun x hx y hy => hmin (x,y) (mem_product.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩)⟩

lemma prim_complete (root : V) (Allowed : V → V → Prop)
    (pick : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ a ∈ S, ∃ b ∉ S, Allowed a b ∧ ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y) :
    ∃ T, Prim w root univ T ∧ ∀ e ∈ T, Allowed e.1 e.2 := by
  have extend : ∀ m (S : Finset V) (F : Finset (V × V)),
      Fintype.card V - S.card = m → Prim w root S F →
      (∀ e ∈ F, Allowed e.1 e.2) →
      ∃ T, Prim w root univ T ∧ ∀ e ∈ T, Allowed e.1 e.2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S F hm hp hF
      by_cases hSu : S = univ
      · subst S
        exact ⟨F, hp, hF⟩
      obtain ⟨a, ha, b, hb, hab, hmin⟩ := pick S ⟨root, (prim_vertices hp).1⟩ hSu
      have hcard : (insert b S).card ≤ Fintype.card V := by
        simpa only [card_univ] using card_le_card (subset_univ (insert b S))
      have hlt : Fintype.card V - (insert b S).card < m := by
        rw [card_insert_of_notMem hb] at hcard ⊢
        omega
      refine ih _ hlt _ _ rfl (.step hp ha hb hmin) ?_
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact hab
      · exact hF e he
  apply extend _ {root} ∅ rfl .start
  simp

lemma nearest_light {n k : ℕ} (w : Fin n → Fin n → ℝ) (N : Fin n → Finset (Fin n))
    (hsym : ∀ x y, w x y = w y x) (hN : Nearest w k N) (hk : n / 2 ≤ k)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hSu : S ≠ univ) :
    ∃ a ∈ S, ∃ b ∉ S, Kept N a b ∧ ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y := by
  classical
  obtain ⟨a, ha, b, hb, hmin⟩ := light_crossing w S hS hSu
  by_cases hab : Kept N a b
  · exact ⟨a, ha, b, hb, hab, hmin⟩
  have hab' : b ∉ N a ∧ a ∉ N b := not_or.mp hab
  have hne : b ≠ a := fun h => hb (h ▸ ha)
  -- A vertex on the smaller side has a listed neighbor across the cut.
  by_cases hsmall : S.card ≤ n / 2
  · have hcard : S.card ≤ (N a).card := by rw [(hN a).2.1]; omega
    obtain ⟨y, hy, hyS⟩ := neighbor_outside ha (hN a).1 hcard
    have hle := (hN a).2.2 y hy b hne hab'.1
    exact ⟨a, ha, y, hyS, Or.inl hy, fun x hx z hz => hle.trans (hmin x hx z hz)⟩
  · let C := (univ : Finset (Fin n)) \ S
    have hbC : b ∈ C := mem_sdiff.mpr ⟨mem_univ _, hb⟩
    have hC : C.card = n - S.card := by simp [C, card_sdiff]
    have hcard : C.card ≤ (N b).card := by rw [hC, (hN b).2.1]; omega
    obtain ⟨x, hx, hxC⟩ := neighbor_outside hbC (hN b).1 hcard
    have hxS : x ∈ S := by simpa [C] using hxC
    have hle : w x b ≤ w a b := by
      rw [hsym x b, hsym a b]
      exact (hN b).2.2 x hx a hne.symm hab'.2
    exact ⟨x, hxS, b, hb, Or.inr hx, fun u hu v hv => hle.trans (hmin u hu v hv)⟩

end Greedy

section Clouds

variable {V W : Type*} [DecidableEq V] [LinearOrder W]
variable {w : V → V → W} {N : V → Finset V} {k : ℕ}

lemma excludes_far (hN : Nearest w k N) {x y : V} {C : Finset V}
    (hyC : y ∉ C) (hcard : k ≤ C.card)
    (hclose : ∀ z ∈ C, z ≠ x ∧ w x z < w x y) : y ∉ N x := by
  classical
  intro hy
  have hsub : C ⊆ N x := by
    intro z hz
    by_contra hzn
    obtain ⟨hne, hlt⟩ := hclose z hz
    exact (not_le_of_gt hlt) ((hN x).2.2 y hy z hne hzn)
  have heq : C = N x := eq_of_subset_of_card_le hsub ((hN x).2.1 ▸ hcard)
  exact hyC (heq ▸ hy)

lemma natAbs_closer {a b c B : ℤ} (hab : a - b < B) (hba : b - a < B)
    (hfar : B ≤ a - c ∨ B ≤ c - a) : (a - b).natAbs < (a - c).natAbs := by
  have hB : 0 ≤ B := by omega
  have hnear : (a - b).natAbs < B.natAbs := by
    by_cases h : 0 ≤ a - b
    · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt h hab
    · rw [← Int.natAbs_neg (a - b)]
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
  have hfar' : B.natAbs ≤ (a - c).natAbs := by
    rcases hfar with h | h
    · exact_mod_cast (show (B.natAbs : ℤ) ≤ ((a - c).natAbs : ℤ) by
        rw [Int.natAbs_of_nonneg hB, Int.natAbs_of_nonneg (hB.trans h)]
        exact h)
    · rw [← Int.natAbs_neg (a - c)]
      have hh : B ≤ -(a - c) := by omega
      exact_mod_cast (show (B.natAbs : ℤ) ≤ ((-(a - c)).natAbs : ℤ) by
        rw [Int.natAbs_of_nonneg hB, Int.natAbs_of_nonneg (hB.trans hh)]
        exact hh)
  exact hnear.trans_le hfar'

lemma clouds_line_inj (l r : ℕ) : Function.Injective (@line l r) := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  all_goals
    have ha := a.isLt
    have hb := b.isLt
    simp only [line] at hab
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

lemma clouds_close {l r : ℕ} {x z y : TwoClouds l r}
    (hz : bank z = bank x) (hy : bank y ≠ bank x) : lineWeight x z < lineWeight x y := by
  rcases x with x | x <;> rcases z with z | z <;> rcases y with y | y <;>
    simp [bank] at hz hy
  all_goals
    have hx := x.isLt
    have hz' := z.isLt
    have hy' := y.isLt
    simp only [lineWeight, line]
    apply natAbs_closer (B := (l : ℤ) + r)
    · omega
    · omega
    · first | (left; omega) | (right; omega)

lemma clouds_bank_size {k l r : ℕ} (hl : k < l) (hr : k < r)
    (x : TwoClouds l r) :
    ∃ C : Finset (TwoClouds l r), k ≤ C.card ∧ ∀ z ∈ C, z ≠ x ∧ bank z = bank x := by
  rcases x with x | x
  · let B := univ.map (Function.Embedding.inl : Fin l ↪ TwoClouds l r)
    have hx : Sum.inl x ∈ B := mem_map.mpr ⟨x, mem_univ _, rfl⟩
    refine ⟨B.erase (.inl x), ?_, ?_⟩
    · rw [card_erase_of_mem hx]
      simpa [B] using (show k ≤ l - 1 by omega)
    · intro z hz
      obtain ⟨hne, hzB⟩ := mem_erase.mp hz
      obtain ⟨u, -, rfl⟩ := mem_map.mp hzB
      exact ⟨hne, rfl⟩
  · let B := univ.map (Function.Embedding.inr : Fin r ↪ TwoClouds l r)
    have hx : Sum.inr x ∈ B := mem_map.mpr ⟨x, mem_univ _, rfl⟩
    refine ⟨B.erase (.inr x), ?_, ?_⟩
    · rw [card_erase_of_mem hx]
      simpa [B] using (show k ≤ r - 1 by omega)
    · intro z hz
      obtain ⟨hne, hzB⟩ := mem_erase.mp hz
      obtain ⟨u, -, rfl⟩ := mem_map.mp hzB
      exact ⟨hne, rfl⟩

lemma clouds_disconnected {k l r : ℕ} (hl : k < l) (hr : k < r)
    (N : TwoClouds l r → Finset (TwoClouds l r)) (hN : Nearest lineWeight k N) :
    ¬ ∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2 := by
  let a : TwoClouds l r := .inl ⟨0, by omega⟩
  let b : TwoClouds l r := .inr ⟨0, by omega⟩
  apply no_kept_span N (fun x => bank x = false) (a := a) (b := b) rfl (by simp [b, bank])
  intro x y hy
  have heq : bank y = bank x := by
    by_contra hn
    obtain ⟨C, hcard, hC⟩ := clouds_bank_size hl hr x
    have hyC : y ∉ C := fun h => hn (hC y h).2
    exact excludes_far hN hyC hcard
      (fun z hz => ⟨(hC z hz).1, clouds_close (hC z hz).2 hn⟩) hy
  rw [heq]

end Clouds

section FourteenPoints

open Fourteen

lemma position_mono {x y : Fourteen.V} (h : x.val ≤ y.val) : position x ≤ position y := by
  unfold position
  split_ifs <;> omega

lemma fourteen_trace (j : ℕ) (hj : j ≤ 13) :
    Prim Fourteen.w (0 : Fourteen.V) (initial j) (path j) := by
  induction j with
  | zero =>
    have hI : initial 0 = {(0 : Fourteen.V)} := by
      ext x
      simp only [initial, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      change x.val ≤ 0 ↔ x.val = 0
      omega
    have hP : path 0 = ∅ := by
      ext e
      simp [path]
    rw [hI, hP]
    exact .start
  | succ j ih =>
    let a : Fourteen.V := ⟨j, by omega⟩
    let b : Fourteen.V := ⟨j + 1, by omega⟩
    have hI : initial (j + 1) = insert b (initial j) := by
      ext x
      simp only [initial, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      change x.val ≤ j + 1 ↔ x.val = j + 1 ∨ x.val ≤ j
      omega
    have hP : path (j + 1) = insert (a,b) (path j) := by
      ext e
      obtain ⟨x,y⟩ := e
      simp only [path, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq, Fin.ext_iff]
      change x.val < j + 1 ∧ y.val = x.val + 1 ↔
        (x.val = j ∧ y.val = j + 1) ∨ (x.val < j ∧ y.val = x.val + 1)
      omega
    rw [hI, hP]
    refine .step (ih (by omega)) ?_ ?_ ?_
    · simp [initial, a]
    · simp [initial, b]
    · intro x hx y hy
      simp only [initial, mem_filter, mem_univ, true_and] at hx hy
      have hxa : position x ≤ position a := position_mono hx
      have hby : position b ≤ position y := position_mono (by change j + 1 ≤ y.val; omega)
      have hab : position a ≤ position b := position_mono (by change j ≤ j + 1; omega)
      calc
        Fourteen.w a b = ((position b - position a : ℕ) : ℝ) := by
          simp [Fourteen.w, d, Nat.dist_eq_sub_of_le hab]
        _ ≤ ((position y - position x : ℕ) : ℝ) := by exact_mod_cast (show
          position b - position a ≤ position y - position x by omega)
        _ = Fourteen.w x y := by
          simp [Fourteen.w, d, Nat.dist_eq_sub_of_le (hxa.trans (hab.trans hby))]

lemma fourteen_mst : MST Fourteen.w (path 13) := by
  have hI : initial 13 = univ := by
    ext x
    have hx := x.isLt
    simp [initial, show x.val ≤ 13 by omega]
  have h := fourteen_trace 13 le_rfl
  rw [hI] at h
  exact prim_optimal (fun x y => by simp [Fourteen.w, d, Nat.dist_comm]) h

lemma fourteen_degree (v : Fourteen.V) : (univ.filter (fun u : Fourteen.V =>
    (v,u) ∈ path 13 ∨ (u,v) ∈ path 13)).card ≤ 2 := by
  fin_cases v <;> decide

lemma fourteen_six : Nearest d 6 six := by
  intro x
  refine ⟨by simp [six], ?_, ?_⟩
  · fin_cases x <;> decide
  · intro y hy z hne hz
    have hy' : x.val < 7 ↔ y.val < 7 := (mem_filter.mp hy).2.2
    have hz' : ¬ (x.val < 7 ↔ z.val < 7) :=
      fun h => hz (mem_filter.mpr ⟨mem_univ _, hne, h⟩)
    have hx := x.isLt
    have hyb := y.isLt
    have hzb := z.isLt
    simp only [d, Nat.dist, position]
    split_ifs <;> omega

lemma fourteen_disconnected :
    ¬ ∃ E : Finset (Fourteen.V × Fourteen.V), Spans E ∧ ∀ e ∈ E, Kept six e.1 e.2 := by
  apply no_kept_span six (fun v => v.val < 7) (a := 0) (b := 7) (by decide) (by decide)
  intro x y hy
  exact (mem_filter.mp hy).2.2

end FourteenPoints

end OMA.Mo334613

open OMA.Mo334613

theorem OMA.solution : type_of% @OMA.S_mo_334613.main := by
  refine ⟨?_, ?_, ?_, fourteen_mst, fourteen_degree, fourteen_six, fourteen_disconnected⟩
  · intro n root w hsym
    obtain ⟨T, hT, -⟩ := prim_complete w root (fun _ _ => True) (by
      intro S hS hSu
      obtain ⟨a, ha, b, hb, hmin⟩ := light_crossing w S hS hSu
      exact ⟨a, ha, b, hb, trivial, hmin⟩)
    exact ⟨T, hT, prim_optimal hsym hT⟩
  · intro n root w hsym k N hN hk
    obtain ⟨T, hT, hkeep⟩ := prim_complete w root (Kept N) (nearest_light w N hsym hN hk)
    exact ⟨T, prim_optimal hsym hT, hkeep⟩
  · intro k l r hl hr
    exact ⟨clouds_line_inj l r, fun N hN => clouds_disconnected hl hr N hN⟩
