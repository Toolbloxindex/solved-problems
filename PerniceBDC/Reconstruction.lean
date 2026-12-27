module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.Image
public import Mathlib.Tactic

/-!
# Set-Level 1-Deletion Reconstructibility for Words of Length `n ≥ 3`

This file defines the set `del1Set x` of all length-`(n - 1)` subsequences of a word `x`
over an arbitrary alphabet `α` (without multiplicities) and proves Theorem 1 (`del1Set_injective`):
for every alphabet `α` and every `x, y : List α` with `x.length = y.length` and `3 ≤ x.length`,
`del1Set x = del1Set y → x = y`.
-/

@[expose] public section

namespace PerniceBDC

/-- The set of 1-deletion subsequences of a word `x : List α` (without multiplicities). -/
def del1Set {α : Type*} (x : List α) : Set (List α) :=
  {u | u.length + 1 = x.length ∧ List.Sublist u x}

lemma del1Set_nil {α : Type*} : del1Set ([] : List α) = ∅ := by
  ext u
  simp [del1Set]

lemma del1Set_singleton {α : Type*} (a : α) : del1Set [a] = {[]} := by
  ext u
  simp only [del1Set, Set.mem_ofPred_eq, List.length_singleton, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlen, _⟩
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro rfl
    exact ⟨rfl, List.nil_sublist _⟩

lemma del1Set_cons {α : Type*} (a : α) (xs : List α) :
    del1Set (a :: xs) = {xs} ∪ (fun u => a :: u) '' del1Set xs := by
  ext u
  simp only [del1Set, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨hlen, hsub⟩
    cases hsub with
    | cons _ hsub' =>
      left
      exact hsub'.eq_of_length (by simpa using hlen)
    | cons_cons _ hsub' =>
      right
      refine ⟨_, ⟨?_, hsub'⟩, rfl⟩
      simp only [List.length_cons] at hlen
      omega
  · rintro (rfl | ⟨v, ⟨hlen, hsub⟩, rfl⟩)
    · exact ⟨rfl, List.Sublist.cons a (List.Sublist.refl _)⟩
    · exact ⟨by simp [hlen], List.Sublist.cons_cons a hsub⟩

lemma mem_del1Set_iff_eraseIdx {α : Type*} (x u : List α) :
    u ∈ del1Set x ↔ ∃ i : Fin x.length, x.eraseIdx i.1 = u := by
  induction x generalizing u with
  | nil =>
    simp [del1Set]
  | cons a xs ih =>
    rw [del1Set_cons]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
      · rcases (ih v).mp hv with ⟨i, hi⟩
        exact ⟨i.succ, by simp [List.eraseIdx_cons_succ, hi]⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero =>
        left
        simpa using hi.symm
      | succ j =>
        right
        refine ⟨xs.eraseIdx j.1, (ih _).mpr ⟨j, rfl⟩, ?_⟩
        simpa [List.eraseIdx_cons_succ] using hi

lemma del1Set_nonempty {α : Type*} {x : List α} (hx : 1 ≤ x.length) :
    (del1Set x).Nonempty := by
  cases x with
  | nil => simp at hx
  | cons a xs =>
    refine ⟨xs, ?_⟩
    rw [del1Set_cons]
    exact Or.inl rfl

lemma del1Set_cons_of_head_eq {α : Type*} (a : α) (t : List α) :
    del1Set (a :: a :: t) = (fun u => a :: u) '' del1Set (a :: t) := by
  rw [del1Set_cons]
  ext u
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, or_iff_right_iff_imp]
  rintro rfl
  refine ⟨t, ?_, rfl⟩
  rw [del1Set_cons]
  exact Or.inl rfl

lemma eq_replicate_of_del1Set_subsingleton {α : Type*} {x : List α}
    (hx : 2 ≤ x.length) (hsub : (del1Set x).Subsingleton) :
    ∃ a : α, x = List.replicate x.length a := by
  induction x with
  | nil => simp at hx
  | cons a xs ih =>
    cases xs with
    | nil => simp at hx
    | cons b t =>
      have h1 : b :: t ∈ del1Set (a :: b :: t) := by
        rw [del1Set_cons]; exact Or.inl rfl
      have h2 : a :: t ∈ del1Set (a :: b :: t) := by
        rw [del1Set_cons]
        exact Or.inr ⟨t, by rw [del1Set_cons]; exact Or.inl rfl, rfl⟩
      have hab : b = a := by
        have := hsub h1 h2
        injection this
      subst hab
      cases t with
      | nil =>
        exact ⟨b, rfl⟩
      | cons c t' =>
        have hsub' : (del1Set (b :: c :: t')).Subsingleton := by
          intro u hu v hv
          have hu' : b :: u ∈ del1Set (b :: b :: c :: t') := by
            rw [del1Set_cons]; exact Or.inr ⟨u, hu, rfl⟩
          have hv' : b :: v ∈ del1Set (b :: b :: c :: t') := by
            rw [del1Set_cons]; exact Or.inr ⟨v, hv, rfl⟩
          have heq := hsub hu' hv'
          injection heq
        rcases ih (by simp) hsub' with ⟨d, hd⟩
        have hdb : d = b := by
          have : (b :: c :: t').head? = (List.replicate (b :: c :: t').length d).head? :=
            congrArg List.head? hd
          rw [List.length_cons, List.replicate_succ] at this
          simpa using this.symm
        subst hdb
        refine ⟨d, ?_⟩
        rw [List.length_cons, List.replicate_succ, ← hd]

private lemma del1Set_injective_aux {α : Type*} :
    ∀ (n : ℕ) (x y : List α),
      x.length = n → y.length = n → 3 ≤ n → del1Set x = del1Set y → x = y := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h3; omega
  | succ m ih =>
    intro x y hx hy h3 hdel
    cases x with
    | nil => simp at hx
    | cons a x' =>
      cases y with
      | nil => simp at hy
      | cons b y' =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        cases x' with
        | nil => simp at hx; omega
        | cons a₂ x'' =>
          cases y' with
          | nil => simp at hy; omega
          | cons b₂ y'' =>
            by_cases ha : a₂ = a
            · -- Case 1: `x` starts with `a :: a :: ...`, so every word in `del1Set x` starts with `a`
              subst ha
              have hdx : del1Set (a₂ :: a₂ :: x'') = (fun u => a₂ :: u) '' del1Set (a₂ :: x'') :=
                del1Set_cons_of_head_eq a₂ x''
              have hy'_mem : b₂ :: y'' ∈ del1Set (a₂ :: a₂ :: x'') := by
                rw [hdel, del1Set_cons]; exact Or.inl rfl
              rw [hdx] at hy'_mem
              rcases hy'_mem with ⟨_, _, heq⟩
              have hb2 : b₂ = a₂ := by injection heq with h _; exact h.symm
              subst hb2
              obtain ⟨v, hv⟩ := del1Set_nonempty (x := b₂ :: y'') (by simp)
              have hbv_mem : b :: v ∈ del1Set (b₂ :: b₂ :: x'') := by
                rw [hdel, del1Set_cons]; exact Or.inr ⟨v, hv, rfl⟩
              rw [hdx] at hbv_mem
              rcases hbv_mem with ⟨_, _, heq2⟩
              have hba : b = b₂ := by injection heq2 with h _; exact h.symm
              subst hba
              have hdy : del1Set (b :: b :: y'') = (fun u => b :: u) '' del1Set (b :: y'') :=
                del1Set_cons_of_head_eq b y''
              rw [hdx, hdy] at hdel
              have hsub_del : del1Set (b :: x'') = del1Set (b :: y'') := by
                ext u
                constructor
                · intro hu
                  have : b :: u ∈ (fun w => b :: w) '' del1Set (b :: y'') := by
                    rw [← hdel]; exact ⟨u, hu, rfl⟩
                  rcases this with ⟨w, hw, heqw⟩
                  injection heqw with _ hwu
                  rwa [← hwu]
                · intro hu
                  have : b :: u ∈ (fun w => b :: w) '' del1Set (b :: x'') := by
                    rw [hdel]; exact ⟨u, hu, rfl⟩
                  rcases this with ⟨w, hw, heqw⟩
                  injection heqw with _ hwu
                  rwa [← hwu]
              by_cases hm3 : 3 ≤ m
              · have htail := ih (b :: x'') (b :: y'') hx hy hm3 hsub_del
                rw [htail]
              · -- Here `m = 2`, so `x'' = [c]` and `y'' = [d]`
                have hm2 : m = 2 := by omega
                subst hm2
                cases x'' with
                | nil => simp at hx
                | cons c xr =>
                  cases xr with
                  | cons _ _ => simp at hx
                  | nil =>
                    cases y'' with
                    | nil => simp at hy
                    | cons d yr =>
                      cases yr with
                      | cons _ _ => simp at hy
                      | nil =>
                        have hset : ({[b], [c]} : Set (List α)) = {[b], [d]} := by
                          simpa [del1Set_cons, del1Set_singleton, del1Set_nil,
                            Set.union_singleton] using hsub_del
                        have hcd : c = d := by
                          by_cases hcb : c = b
                          · subst hcb
                            have hd_mem : [d] ∈ ({[c], [c]} : Set (List α)) := by
                              rw [hset]; simp
                            simp at hd_mem
                            exact hd_mem.symm
                          · have hc_mem : [c] ∈ ({[b], [d]} : Set (List α)) := by
                              rw [← hset]; simp
                            simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
                              List.cons.injEq, and_true] at hc_mem
                            rcases hc_mem with h | h
                            · exact absurd h hcb
                            · exact h
                        rw [hcd]
            · -- Case 2: `a₂ ≠ a`, so `a₂ :: x''` is the unique element of `del1Set x` not starting with `a`
              have hb : b₂ ≠ b := by
                intro hbeq
                subst hbeq
                have hdy : del1Set (b₂ :: b₂ :: y'') = (fun u => b₂ :: u) '' del1Set (b₂ :: y'') :=
                  del1Set_cons_of_head_eq b₂ y''
                have hx'_mem : a₂ :: x'' ∈ del1Set (b₂ :: b₂ :: y'') := by
                  rw [← hdel, del1Set_cons]; exact Or.inl rfl
                rw [hdy] at hx'_mem
                rcases hx'_mem with ⟨_, _, heq1⟩
                have ha2b : a₂ = b₂ := by injection heq1 with h _; exact h.symm
                obtain ⟨u, hu⟩ := del1Set_nonempty (x := a₂ :: x'') (by simp)
                have hau_mem : a :: u ∈ del1Set (b₂ :: b₂ :: y'') := by
                  rw [← hdel, del1Set_cons]; exact Or.inr ⟨u, hu, rfl⟩
                rw [hdy] at hau_mem
                rcases hau_mem with ⟨_, _, heq2⟩
                have hab : a = b₂ := by injection heq2 with h _; exact h.symm
                exact ha (ha2b.trans hab.symm)
              by_cases hab : a = b
              · subst hab
                have hx'_in : a₂ :: x'' ∈ del1Set (a :: b₂ :: y'') := by
                  rw [← hdel, del1Set_cons]; exact Or.inl rfl
                rw [del1Set_cons] at hx'_in
                rcases hx'_in with heq | ⟨u, _, heq⟩
                · rw [heq]
                · exfalso
                  injection heq with h _
                  exact ha h.symm
              · -- Subcase `a ≠ b`: all `(a :: u)` for `u ∈ del1Set (a₂ :: x'')` must equal `b₂ :: y''`
                have hall_x : ∀ u ∈ del1Set (a₂ :: x''), a :: u = b₂ :: y'' := by
                  intro u hu
                  have hmem : a :: u ∈ del1Set (b :: b₂ :: y'') := by
                    rw [← hdel, del1Set_cons]; exact Or.inr ⟨u, hu, rfl⟩
                  rw [del1Set_cons] at hmem
                  rcases hmem with heq | ⟨_, _, heq⟩
                  · exact heq
                  · exfalso
                    injection heq with h _
                    exact hab h.symm
                have hall_y : ∀ v ∈ del1Set (b₂ :: y''), b :: v = a₂ :: x'' := by
                  intro v hv
                  have hmem : b :: v ∈ del1Set (a :: a₂ :: x'') := by
                    rw [hdel, del1Set_cons]; exact Or.inr ⟨v, hv, rfl⟩
                  rw [del1Set_cons] at hmem
                  rcases hmem with heq | ⟨_, _, heq⟩
                  · exact heq
                  · exfalso
                    injection heq with h _
                    exact hab h
                have hsub_x' : (del1Set (a₂ :: x'')).Subsingleton := by
                  intro u₁ hu₁ u₂ hu₂
                  have h1 := hall_x u₁ hu₁
                  have h2 := hall_x u₂ hu₂
                  have heq := h1.trans h2.symm
                  injection heq
                have hsub_y' : (del1Set (b₂ :: y'')).Subsingleton := by
                  intro v₁ hv₁ v₂ hv₂
                  have h1 := hall_y v₁ hv₁
                  have h2 := hall_y v₂ hv₂
                  have heq := h1.trans h2.symm
                  injection heq
                have hx'_len : 2 ≤ (a₂ :: x'').length := by omega
                have hy'_len : 2 ≤ (b₂ :: y'').length := by omega
                rcases eq_replicate_of_del1Set_subsingleton hx'_len hsub_x' with ⟨cx, hcx⟩
                rcases eq_replicate_of_del1Set_subsingleton hy'_len hsub_y' with ⟨cy, hcy⟩
                -- Extract `a = b₂` and `cx = cy` from `a :: x'' = b₂ :: y''`
                have hx''_mem : x'' ∈ del1Set (a₂ :: x'') := by
                  rw [del1Set_cons]; exact Or.inl rfl
                have hax'' : a :: x'' = b₂ :: y'' := hall_x x'' hx''_mem
                have hab2 : a = b₂ := by injection hax''
                have hx''y'' : x'' = y'' := by injection hax''
                -- Since `2 ≤ (a₂ :: x'').length`, `x''` is nonempty, say `x'' = c :: xr`
                cases x'' with
                | nil => simp at hx'_len
                | cons c xr =>
                  have hc_eq_a2 : c = a₂ := by
                    have hhead1 : (a₂ :: c :: xr).head? = (List.replicate (a₂ :: c :: xr).length cx).head? :=
                      congrArg List.head? hcx
                    have hget1 : (a₂ :: c :: xr)[1]? = (List.replicate (a₂ :: c :: xr).length cx)[1]? :=
                      congrArg (fun l => l[1]?) hcx
                    rw [List.length_cons, List.replicate_succ] at hhead1
                    rw [List.length_cons, List.length_cons, List.replicate_succ, List.replicate_succ] at hget1
                    simp at hhead1 hget1
                    exact hget1.trans hhead1.symm
                  have hc_eq_b2 : c = b₂ := by
                    rw [← hx''y''] at hcy
                    have hhead2 : (b₂ :: c :: xr).head? = (List.replicate (b₂ :: c :: xr).length cy).head? :=
                      congrArg List.head? hcy
                    have hget2 : (b₂ :: c :: xr)[1]? = (List.replicate (b₂ :: c :: xr).length cy)[1]? :=
                      congrArg (fun l => l[1]?) hcy
                    rw [List.length_cons, List.replicate_succ] at hhead2
                    rw [List.length_cons, List.length_cons, List.replicate_succ, List.replicate_succ] at hget2
                    simp at hhead2 hget2
                    exact hget2.trans hhead2.symm
                  exfalso
                  exact ha (hc_eq_a2.symm.trans (hc_eq_b2.trans hab2.symm))

/-- **Theorem 1 (Set-level 1-deletion reconstructibility):** Over any alphabet `α`, every word
of length `n ≥ 3` is uniquely determined by its set of length-`(n - 1)` subsequences (without
multiplicities). -/
theorem del1Set_injective {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (h3 : 3 ≤ x.length) (hdel : del1Set x = del1Set y) :
    x = y :=
  del1Set_injective_aux x.length x y rfl hlen.symm h3 hdel

end PerniceBDC
