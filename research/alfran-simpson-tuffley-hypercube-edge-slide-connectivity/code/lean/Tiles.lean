import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace CubeSlides

open Finset

/-- Adding a coordinate to vacancies outside its slice gives distinct candidates. -/
theorem refill_candidate {I : Type} [DecidableEq I] (c : I)
    (blanks bad : Finset (Finset I)) (outside : ∀ B ∈ blanks, c ∉ B)
    (more : bad.card < blanks.card) :
    ∃ B ∈ blanks, insert c B ∉ bad := by
  let candidates := blanks.image (insert c)
  have hc : candidates.card = blanks.card := card_image_of_injOn fun a ha b hb hab => by
    have := congrArg (fun s : Finset I => s.erase c) hab
    simpa [outside a ha, outside b hb] using this
  have hmore : bad.card < candidates.card := by rwa [hc]
  obtain ⟨S, hS, hbad⟩ := exists_mem_notMem_of_card_lt_card hmore
  obtain ⟨B, he, rfl⟩ := mem_image.mp hS
  exact ⟨B, he, hbad⟩

section Square

variable {V C : Type} [DecidableEq V]

abbrev Labels (V C : Type) := V → Option C

def swapLabels (f : Labels V C) (x y : V) : Labels V C := f ∘ Equiv.swap x y

def Slide (adj : V → V → Prop) (allows : V → C → Prop)
    (s t : Labels V C) : Prop :=
  ∃ x y c, adj x y ∧ s x = some c ∧ s y = none ∧ allows y c ∧ t = swapLabels s x y

@[simp] theorem change_left (f : Labels V C) (x y : V) : swapLabels f x y x = f y := by
  simp [swapLabels]

@[simp] theorem change_right (f : Labels V C) (x y : V) : swapLabels f x y y = f x := by
  simp [swapLabels]

theorem change_other (f : Labels V C) {x y z : V} (hx : z ≠ x) (hy : z ≠ y) :
    swapLabels f x y z = f z := by
  simp [swapLabels, Equiv.swap_apply_of_ne_of_ne hx hy]

/-- With two vacant auxiliary cells, four legal vacancy slides swap adjacent colors. -/
theorem two_vacancy_square (adj : V → V → Prop) (allows : V → C → Prop)
    (s : Labels V C) (x y low high : V) (i k : C)
    (hxy : x ≠ y) (hxl : x ≠ low) (hxh : x ≠ high)
    (hyl : y ≠ low) (hyh : y ≠ high) (hlh : low ≠ high)
    (hx : s x = some i) (hy : s y = some k) (hl : s low = none) (hh : s high = none)
    (a₁ : adj x low) (a₂ : adj y x) (a₃ : adj low high) (a₄ : adj high y)
    (e₁ : allows low i) (e₂ : allows x k) (e₃ : allows high i) (e₄ : allows y i) :
    Relation.ReflTransGen (Slide adj allows) s (swapLabels s x y) := by
  let s₁ := swapLabels s x low
  let s₂ := swapLabels s₁ y x
  let s₃ := swapLabels s₂ low high
  let s₄ := swapLabels s₃ high y
  have h₁x : s₁ x = none := by simp [s₁, hl]
  have h₁y : s₁ y = some k := by rw [show s₁ y = s y from change_other _ hxy.symm hyl, hy]
  have h₁l : s₁ low = some i := by simp [s₁, hx]
  have h₁h : s₁ high = none := by rw [show s₁ high = s high from
    change_other _ hxh.symm hlh.symm, hh]
  have h₂l : s₂ low = some i := by rw [show s₂ low = s₁ low from
    change_other _ hyl.symm hxl.symm, h₁l]
  have h₂h : s₂ high = none := by rw [show s₂ high = s₁ high from
    change_other _ hyh.symm hxh.symm, h₁h]
  have h₂y : s₂ y = none := by simp [s₂, h₁x]
  have h₂x : s₂ x = some k := by simp [s₂, h₁y]
  have h₃h : s₃ high = some i := by simp [s₃, h₂l]
  have h₃l : s₃ low = none := by simp [s₃, h₂h]
  have h₃y : s₃ y = none := by rw [show s₃ y = s₂ y from change_other _ hyl hyh, h₂y]
  have h₃x : s₃ x = some k := by rw [show s₃ x = s₂ x from change_other _ hxl hxh, h₂x]
  have path : Relation.ReflTransGen (Slide adj allows) s s₄ :=
    (((Relation.ReflTransGen.single ⟨x, low, i, a₁, hx, hl, e₁, rfl⟩).tail
      ⟨y, x, k, a₂, h₁y, h₁x, e₂, rfl⟩).tail
      ⟨low, high, i, a₃, h₂l, h₂h, e₃, rfl⟩).tail
      ⟨high, y, i, a₄, h₃h, h₃y, e₄, rfl⟩
  have final : s₄ = swapLabels s x y := by
    funext z
    by_cases hz : z = x
    · subst z
      rw [change_left, hy]
      exact (change_other _ hxh hxy).trans h₃x
    by_cases hzy : z = y
    · subst z
      simp [s₄, h₃h, hx]
    rw [change_other _ hz hzy]
    by_cases hzl : z = low
    · subst z
      exact ((change_other _ hlh hyl.symm).trans h₃l).trans hl.symm
    by_cases hzh : z = high
    · subst z
      simp [s₄, h₃y, hh]
    exact (change_other _ hzh hzy).trans ((change_other _ hzl hzh).trans
      ((change_other _ hzy hz).trans (change_other _ hz hzl)))
  rwa [final] at path

end Square

section Protected

variable {I : Type} [DecidableEq I]

def cubical (U V : Finset I) : Prop :=
  (∃ i ∉ U, insert i U = V) ∨ (∃ i ∉ V, insert i V = U)

def Supported (f : Labels (Finset I) I) : Prop :=
  ∀ U i, f U = some i → i ∈ U

def RestrictedSlide (blocked : Finset (Finset I)) (s t : Labels (Finset I) I) : Prop :=
  ∃ X Y i, X ∉ blocked ∧ Y ∉ blocked ∧ cubical X Y ∧
    s X = some i ∧ s Y = none ∧ i ∈ Y ∧ t = swapLabels s X Y

abbrev TileReach (blocked : Finset (Finset I)) :=
  Relation.ReflTransGen (RestrictedSlide blocked)

def Vacatable (blocked : Finset (Finset I)) (s : Labels (Finset I) I) (U : Finset I) :
    Prop := ∃ t, TileReach blocked s t ∧ t U = none

private theorem fixed_until_vacant {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} {U : Finset I}
    (noVacancy : ¬ Vacatable blocked s U) (path : TileReach blocked s t) :
    t U = s U := by
  induction path with
  | refl => rfl
  | @tail mid dst initial step ih =>
    obtain ⟨X, Y, i, hXsafe, hYsafe, adj, color, empty, fits, rfl⟩ := step
    by_cases hX : U = X
    · exact (noVacancy ⟨swapLabels mid X Y, initial.tail
        ⟨X, Y, i, hXsafe, hYsafe, adj, color, empty, fits, rfl⟩,
        by simpa [hX] using empty⟩).elim
    by_cases hY : U = Y
    · exact (noVacancy ⟨mid, initial, by simpa [hY] using empty⟩).elim
    exact (change_other _ hX hY).trans ih

/-- Singleton access suffices to clear any target on a protected-free down-set. -/
theorem clear_from_singletons (blocked : Finset (Finset I)) (s : Labels (Finset I) I)
    (legal : Supported s) (target : Finset I) (hne : target.Nonempty)
    (safe : ∀ U ⊆ target, U.Nonempty → U ∉ blocked)
    (singletons : ∀ i ∈ target, Vacatable blocked s {i}) :
    Vacatable blocked s target := by
  have aux : ∀ n : ℕ, ∀ U ⊆ target, U.Nonempty → U.card = n →
      Vacatable blocked s U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hU hUn hc
      by_contra stuck
      have occupied : s U ≠ none := fun h => stuck ⟨s, .refl, h⟩
      cases hlabel : s U with
      | none => exact occupied hlabel
      | some i =>
        have hi : i ∈ U := legal U i hlabel
        by_cases just : U = {i}
        · exact stuck (just ▸ singletons i (hU hi))
        have other : ∃ j ∈ U, j ≠ i := by
          by_contra! h
          apply just
          exact le_antisymm (fun j hj => mem_singleton.mpr (h j hj))
            (singleton_subset_iff.mpr hi)
        obtain ⟨j, hj, hji⟩ := other
        let V := U.erase j
        have hsubset : V ⊆ U := erase_subset j U
        have hiv : i ∈ V := mem_erase.mpr ⟨hji.symm, hi⟩
        have hvn : V.Nonempty := ⟨i, hiv⟩
        have hlt : V.card < n := by
          rw [← hc]
          exact card_erase_lt_of_mem hj
        obtain ⟨t, path, blank⟩ := ih V.card hlt V (hsubset.trans hU) hvn rfl
        have ht : t U = some i := (fixed_until_vacant stuck path).trans hlabel
        have adj : cubical U V := Or.inr ⟨j, notMem_erase j U, insert_erase hj⟩
        have step : RestrictedSlide blocked t (swapLabels t U V) :=
          ⟨U, V, i, safe U hU hUn, safe V (hsubset.trans hU) hvn, adj, ht, blank, hiv, rfl⟩
        exact stuck ⟨_, path.tail step, by simpa using blank⟩
  exact aux target.card target le_rfl hne rfl


theorem restricted_slide_support {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} (hs : Supported s) (h : RestrictedSlide blocked s t) :
    Supported t := by
  obtain ⟨X, Y, i, _, _, _, color, blank, fits, rfl⟩ := h
  intro U c hU
  by_cases hx : U = X
  · subst U
    simp [blank] at hU
  by_cases hy : U = Y
  · subst U
    have hc : i = c := by simpa [color] using hU
    exact hc ▸ fits
  rw [change_other _ hx hy] at hU
  exact hs U c hU

/-- A vacancy can descend along any protected-free Boolean interval. -/
theorem descend_vacancy (blocked : Finset (Finset I)) (s : Labels (Finset I) I)
    (legal : Supported s) (U V : Finset I) (hsub : U ⊆ V)
    (safe : ∀ X, U ⊆ X → X ⊆ V → X ∉ blocked) (empty : s V = none) :
    Vacatable blocked s U := by
  have aux : ∀ n : ℕ, ∀ (V : Finset I) (s : Labels (Finset I) I),
      V.card = n → Supported s → U ⊆ V →
      (∀ X, U ⊆ X → X ⊆ V → X ∉ blocked) → s V = none →
      Vacatable blocked s U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V f hcard hf hUV hs hb
      by_cases hEq : U = V
      · exact ⟨f, .refl, by simpa [hEq] using hb⟩
      have hex : ∃ j ∈ V, j ∉ U := by
        by_contra! h
        exact hEq (le_antisymm hUV h)
      obtain ⟨j, hj, hjU⟩ := hex
      let W := V.erase j
      have hWV : W ⊆ V := erase_subset j V
      have hUW : U ⊆ W := fun x hx =>
        mem_erase.mpr ⟨fun h => hjU (h ▸ hx), hUV hx⟩
      have hlt : W.card < n := by rw [← hcard]; exact card_erase_lt_of_mem hj
      have hsafe : ∀ X, U ⊆ X → X ⊆ W → X ∉ blocked :=
        fun X hUX hXW => hs X hUX (hXW.trans hWV)
      cases hlabel : f W with
      | none => exact ih W.card hlt W f rfl hf hUW hsafe hlabel
      | some c =>
        have hc : c ∈ V := hWV (hf W c hlabel)
        have hadj : cubical W V := Or.inl ⟨j, notMem_erase j V, insert_erase hj⟩
        have hstep : RestrictedSlide blocked f (swapLabels f W V) :=
          ⟨W, V, c, hs W hUW hWV, hs V hUV le_rfl, hadj, hlabel, hb, hc, rfl⟩
        obtain ⟨t, hrest, htarget⟩ :=
          ih W.card hlt W _ rfl (restricted_slide_support hf hstep) hUW hsafe
            (by simpa using hb)
        exact ⟨t, (Relation.ReflTransGen.single hstep).trans hrest, htarget⟩
  exact aux V.card V s rfl legal hsub safe empty

end Protected

#print axioms refill_candidate
#print axioms two_vacancy_square
#print axioms clear_from_singletons
#print axioms descend_vacancy

end CubeSlides
