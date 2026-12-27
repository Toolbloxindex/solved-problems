module

public import AlFranSimpsonTuffley.Exchanges
public import AlFranSimpsonTuffley.Water

@[expose] public section

/-!
# Sliding-Tile Connectivity and Basin Class Connectivity

This module proves the complete constructive sliding-tile connectivity theorem at the improved
threshold `h >= max r_i + 3` (`tiles_connected_of_gap_ge_three`), plus the two small `Q_3`
tile puzzles (`R = (0, 1, 2), h = 4` and `R = (1, 2, 1), h = 3`), and combines them with
`Water` (`leftmost_water_fill`, `irreducible_prefixes`, `vacancy_gap_ge_three`,
`top_hall_inequality`) and `Exchanges.tile_reachable_lift` to establish:
- `basin_class_connected`: for ALL `m >= 4` (i.e. all `n = m + 1 >= 5`, covering `Q_5` and all
  higher dimensions uniformly with ZERO finite-state search!), all upright trees with ordered
  irreducible signature `I` and water-filling lower signature `D` lie in a single component of
  `E(I)`.
- `basin_class_connected_dim4`: the exact same statement for `m = 3` (`Q_4`).
-/

namespace AlFranSimpsonTuffley

open Finset

/-! ### Section 1: Tile configurations, restricted slides, and reversal -/

abbrev Labels (V C : Type) := V → Option C

def swapLabels {V C : Type} [DecidableEq V] (f : Labels V C) (x y : V) : Labels V C :=
  f ∘ Equiv.swap x y

@[simp] theorem swapLabels_left {V C : Type} [DecidableEq V] (f : Labels V C) (x y : V) :
    swapLabels f x y x = f y := by
  simp [swapLabels]

@[simp] theorem swapLabels_right {V C : Type} [DecidableEq V] (f : Labels V C) (x y : V) :
    swapLabels f x y y = f x := by
  simp [swapLabels]

theorem swapLabels_other {V C : Type} [DecidableEq V] (f : Labels V C) {x y z : V}
    (hx : z ≠ x) (hy : z ≠ y) : swapLabels f x y z = f z := by
  simp [swapLabels, Equiv.swap_apply_of_ne_of_ne hx hy]

theorem swapLabels_comm {V C : Type} [DecidableEq V] (f : Labels V C) (x y : V) :
    swapLabels f x y = swapLabels f y x := by
  funext z; simp [swapLabels, Equiv.swap_comm]

theorem swapLabels_self {V C : Type} [DecidableEq V] (f : Labels V C) (x : V) :
    swapLabels f x x = f := by
  funext z; simp [swapLabels]

theorem swapLabels_swapLabels {V C : Type} [DecidableEq V] (f : Labels V C) (x y : V) :
    swapLabels (swapLabels f x y) x y = f := by
  funext z; simp [swapLabels]

def cubical {I : Type} [DecidableEq I] (U V : Finset I) : Prop :=
  (∃ i ∉ U, insert i U = V) ∨ (∃ i ∉ V, insert i V = U)

theorem cubical_symm {I : Type} [DecidableEq I] {U V : Finset I} (h : cubical U V) :
    cubical V U :=
  h.symm

theorem cubical_of_erase {I : Type} [DecidableEq I] {U : Finset I} {i : I} (hi : i ∈ U) :
    cubical U (U.erase i) :=
  Or.inr ⟨i, Finset.notMem_erase i U, Finset.insert_erase hi⟩

theorem cubical_of_insert {I : Type} [DecidableEq I] {U : Finset I} {i : I} (hi : i ∉ U) :
    cubical U (insert i U) :=
  Or.inl ⟨i, hi, rfl⟩

def Supported {I : Type} (f : Labels (Finset I) I) : Prop :=
  ∀ U i, f U = some i → i ∈ U

theorem supported_empty {I : Type} {f : Labels (Finset I) I} (hf : Supported f) :
    f ∅ = none := by
  cases h : f ∅ with
  | none => rfl
  | some c => exact (Finset.notMem_empty c (hf ∅ c h)).elim

def RestrictedSlide {I : Type} [DecidableEq I] (blocked : Finset (Finset I))
    (s t : Labels (Finset I) I) : Prop :=
  ∃ X Y i, X ∉ blocked ∧ Y ∉ blocked ∧ cubical X Y ∧
    s X = some i ∧ s Y = none ∧ i ∈ Y ∧ t = swapLabels s X Y

abbrev TileReach {I : Type} [DecidableEq I] (blocked : Finset (Finset I)) :=
  Relation.ReflTransGen (RestrictedSlide blocked)

def Vacatable {I : Type} [DecidableEq I] (blocked : Finset (Finset I))
    (s : Labels (Finset I) I) (U : Finset I) : Prop :=
  ∃ t, TileReach blocked s t ∧ t U = none

theorem restrictedSlide_mono {I : Type} [DecidableEq I] {b₁ b₂ : Finset (Finset I)}
    (hsub : b₂ ⊆ b₁) {s t : Labels (Finset I) I} (h : RestrictedSlide b₁ s t) :
    RestrictedSlide b₂ s t := by
  obtain ⟨X, Y, i, hX, hY, hadj, hcol, hemp, hfits, rfl⟩ := h
  exact ⟨X, Y, i, fun h => hX (hsub h), fun h => hY (hsub h), hadj, hcol, hemp, hfits, rfl⟩

theorem tileReach_mono {I : Type} [DecidableEq I] {b₁ b₂ : Finset (Finset I)}
    (hsub : b₂ ⊆ b₁) {s t : Labels (Finset I) I} (h : TileReach b₁ s t) :
    TileReach b₂ s t := by
  induction h with
  | refl => exact .refl
  | @tail _ _ _ step ih => exact ih.tail (restrictedSlide_mono hsub step)

theorem restrictedSlide_supported {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} (hs : Supported s) (h : RestrictedSlide blocked s t) :
    Supported t := by
  obtain ⟨X, Y, i, _, _, _, color, blank, fits, rfl⟩ := h
  intro U c hU
  by_cases hx : U = X
  · subst hx; simp [blank] at hU
  by_cases hy : U = Y
  · subst hy; have hc : i = c := (by simpa [color] using hU); exact hc ▸ fits
  rw [swapLabels_other _ hx hy] at hU
  exact hs U c hU

theorem tileReach_supported {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} (hs : Supported s) (h : TileReach blocked s t) :
    Supported t := by
  induction h with
  | refl => exact hs
  | @tail _ _ _ step ih => exact restrictedSlide_supported ih step

theorem restrictedSlide_blocked_eq {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} (h : RestrictedSlide blocked s t) {U : Finset I}
    (hU : U ∈ blocked) : t U = s U := by
  obtain ⟨X, Y, _, hX, hY, _, _, _, _, rfl⟩ := h
  exact swapLabels_other s (fun h => hX (h ▸ hU)) (fun h => hY (h ▸ hU))

theorem tileReach_blocked_eq {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} (h : TileReach blocked s t) {U : Finset I}
    (hU : U ∈ blocked) : t U = s U := by
  induction h with
  | refl => rfl
  | @tail _ _ _ step ih => exact (restrictedSlide_blocked_eq step hU).trans ih

theorem restrictedSlide_symm {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} (hs : Supported s) (h : RestrictedSlide blocked s t) :
    RestrictedSlide blocked t s := by
  obtain ⟨X, Y, i, hX, hY, hadj, hcol, hemp, _, rfl⟩ := h
  refine ⟨Y, X, i, hY, hX, hadj.symm, by simp [hcol], by simp [hemp], hs X i hcol, ?_⟩
  rw [swapLabels_comm, swapLabels_swapLabels]

theorem tileReach_symm {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
    {s t : Labels (Finset I) I} (hs : Supported s) (h : TileReach blocked s t) :
    TileReach blocked t s := by
  induction h with
  | refl => exact .refl
  | @tail mid dst init step ih =>
    exact (Relation.ReflTransGen.single
      (restrictedSlide_symm (tileReach_supported hs init) step)).trans ih

/-- Replaying the reverse of a `blocked`-avoiding path `s₀ →* s₁` starting from any state `s₂`
that agrees with `s₁` outside `blocked` restores every cell outside `blocked` to `s₀` while
leaving `blocked` completely untouched (equal to `s₂`). -/
theorem tileReach_reverse_outside {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
    {s₀ s₁ : Labels (Finset I) I} (hs₀ : Supported s₀) (path : TileReach blocked s₀ s₁) :
    ∀ s₂ : Labels (Finset I) I, (∀ U, U ∉ blocked → s₂ U = s₁ U) →
      ∃ s₃ : Labels (Finset I) I, TileReach blocked s₂ s₃ ∧
        (∀ U, U ∈ blocked → s₃ U = s₂ U) ∧
        (∀ U, U ∉ blocked → s₃ U = s₀ U) := by
  induction path with
  | refl =>
    intro s₂ hagree
    exact ⟨s₂, .refl, fun _ _ => rfl, hagree⟩
  | @tail mid dst init step ih =>
    intro s₂ hagree
    obtain ⟨X, Y, i, hX, hY, hadj, hcol, hemp, _, rfl⟩ := step
    have hmid_sup : Supported mid := tileReach_supported hs₀ init
    have hiX : i ∈ X := hmid_sup X i hcol
    have hs₂Y : s₂ Y = some i := by rw [hagree Y hY, swapLabels_right, hcol]
    have hs₂X : s₂ X = none := by rw [hagree X hX, swapLabels_left, hemp]
    have hrev : RestrictedSlide blocked s₂ (swapLabels s₂ Y X) :=
      ⟨Y, X, i, hY, hX, hadj.symm, hs₂Y, hs₂X, hiX, rfl⟩
    have hagree' : ∀ U, U ∉ blocked → swapLabels s₂ Y X U = mid U := by
      intro U hU
      by_cases hUX : U = X
      · subst hUX; rw [swapLabels_right, hs₂Y, hcol]
      by_cases hUY : U = Y
      · subst hUY; rw [swapLabels_left, hs₂X, hemp]
      rw [swapLabels_other _ hUY hUX, hagree U hU, swapLabels_other _ hUX hUY]
    obtain ⟨s₃, hreach, hblk, hout⟩ := ih (swapLabels s₂ Y X) hagree'
    refine ⟨s₃, (Relation.ReflTransGen.single hrev).trans hreach, ?_, hout⟩
    intro U hU
    rw [hblk U hU, swapLabels_other s₂ (fun h => hY (by rw [← h]; exact hU))
      (fun h => hX (by rw [← h]; exact hU))]

/-- Adding coordinate `c` to vacancies lacking `c` gives distinct candidates. -/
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

/-- With two vacant auxiliary cells, four legal slides swap adjacent colors `i, k` at `x, y`. -/
theorem two_vacancy_square {I : Type} [DecidableEq I] (blocked : Finset (Finset I))
    (s : Labels (Finset I) I) (x y low high : Finset I) (i k : I)
    (hx_ok : x ∉ blocked) (hy_ok : y ∉ blocked) (hl_ok : low ∉ blocked) (hh_ok : high ∉ blocked)
    (hxy : x ≠ y) (hxl : x ≠ low) (hxh : x ≠ high)
    (hyl : y ≠ low) (hyh : y ≠ high) (hlh : low ≠ high)
    (hx : s x = some i) (hy : s y = some k) (hl : s low = none) (hh : s high = none)
    (a₁ : cubical x low) (a₂ : cubical y x) (a₃ : cubical low high) (a₄ : cubical high y)
    (e₁ : i ∈ low) (e₂ : k ∈ x) (e₃ : i ∈ high) (e₄ : i ∈ y) :
    TileReach blocked s (swapLabels s x y) := by
  let s₁ := swapLabels s x low
  let s₂ := swapLabels s₁ y x
  let s₃ := swapLabels s₂ low high
  let s₄ := swapLabels s₃ high y
  have h₁x : s₁ x = none := by simp [s₁, hl]
  have h₁y : s₁ y = some k := by rw [show s₁ y = s y from swapLabels_other _ hxy.symm hyl, hy]
  have h₁l : s₁ low = some i := by simp [s₁, hx]
  have h₁h : s₁ high = none := by rw [show s₁ high = s high from
    swapLabels_other _ hxh.symm hlh.symm, hh]
  have h₂l : s₂ low = some i := by rw [show s₂ low = s₁ low from
    swapLabels_other _ hyl.symm hxl.symm, h₁l]
  have h₂h : s₂ high = none := by rw [show s₂ high = s₁ high from
    swapLabels_other _ hyh.symm hxh.symm, h₁h]
  have h₂y : s₂ y = none := by simp [s₂, h₁x]
  have h₂x : s₂ x = some k := by simp [s₂, h₁y]
  have h₃h : s₃ high = some i := by simp [s₃, h₂l]
  have h₃l : s₃ low = none := by simp [s₃, h₂h]
  have h₃y : s₃ y = none := by rw [show s₃ y = s₂ y from swapLabels_other _ hyl hyh, h₂y]
  have h₃x : s₃ x = some k := by rw [show s₃ x = s₂ x from swapLabels_other _ hxl hxh, h₂x]
  have path : TileReach blocked s s₄ :=
    (((Relation.ReflTransGen.single ⟨x, low, i, hx_ok, hl_ok, a₁, hx, hl, e₁, rfl⟩).tail
      ⟨y, x, k, hy_ok, hx_ok, a₂, h₁y, h₁x, e₂, rfl⟩).tail
      ⟨low, high, i, hl_ok, hh_ok, a₃, h₂l, h₂h, e₃, rfl⟩).tail
      ⟨high, y, i, hh_ok, hy_ok, a₄, h₃h, h₃y, e₄, rfl⟩
  have final : s₄ = swapLabels s x y := by
    funext z
    by_cases hz : z = x
    · subst hz
      rw [swapLabels_left, hy]
      exact (swapLabels_other _ hxh hxy).trans h₃x
    by_cases hzy : z = y
    · subst hzy
      simp [s₄, h₃h, hx]
    rw [swapLabels_other _ hz hzy]
    by_cases hzl : z = low
    · subst hzl
      exact ((swapLabels_other _ hlh hyl.symm).trans h₃l).trans hl.symm
    by_cases hzh : z = high
    · subst hzh
      simp [s₄, h₃y, hh]
    exact (swapLabels_other _ hzh hzy).trans ((swapLabels_other _ hzl hzh).trans
      ((swapLabels_other _ hzy hz).trans (swapLabels_other _ hz hzl)))
  rwa [final] at path

private theorem fixed_until_vacant {I : Type} [DecidableEq I] {blocked : Finset (Finset I)}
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
    exact (swapLabels_other _ hX hY).trans ih

/-- Singleton access suffices to clear any target on a protected-free down-set. -/
theorem clear_from_singletons {I : Type} [DecidableEq I] (blocked : Finset (Finset I))
    (s : Labels (Finset I) I) (legal : Supported s) (target : Finset I) (hne : target.Nonempty)
    (safe : ∀ U ⊆ target, U.Nonempty → U ∉ blocked)
    (singletons : ∀ i ∈ target, Vacatable blocked s {i}) :
    Vacatable blocked s target := by
  have aux : ∀ n : ℕ, ∀ U ⊆ target, U.Nonempty → U.card = n →
      Vacatable blocked s U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hU hUn hc
      by_contra stuck
      cases hlabel : s U with
      | none => exact stuck ⟨s, .refl, hlabel⟩
      | some i =>
        have hi : i ∈ U := legal U i hlabel
        by_cases just : U = {i}
        · exact stuck (just ▸ singletons i (hU hi))
        have other : ∃ j ∈ U, j ≠ i := by
          by_contra h
          push Not at h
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

/-- A vacancy can descend along any protected-free Boolean interval `[U, V]`. -/
theorem descend_vacancy {I : Type} [DecidableEq I] (blocked : Finset (Finset I))
    (s : Labels (Finset I) I) (legal : Supported s) (U V : Finset I) (hsub : U ⊆ V)
    (safe : ∀ X, U ⊆ X → X ⊆ V → X ∉ blocked) (empty : s V = none) :
    Vacatable blocked s U := by
  have aux : ∀ n : ℕ, ∀ (V : Finset I) (s : Labels (Finset I) I),
      V.card = n → Supported s → U ⊆ V →
      (∀ X, U ⊆ X → X ⊆ V → X ∉ blocked) → s V = none →
      Vacatable blocked s U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro V f hcard hf hUV hs hb
      by_cases hEq : U = V
      · exact ⟨f, .refl, by simpa [hEq] using hb⟩
      have hex : ∃ j ∈ V, j ∉ U := by
        by_contra h
        push Not at h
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
          ih W.card hlt W _ rfl (restrictedSlide_supported hf hstep) hUW hsafe
            (by simpa using hb)
        exact ⟨t, (Relation.ReflTransGen.single hstep).trans hrest, htarget⟩
  exact aux V.card V s rfl legal hsub safe empty

/-! ### Section 2: Quotas and Improved Lemma 3 (`h >= max r_i + 3`) -/

section Quotas

variable {m : ℕ}

def tileQuota (s : Labels (Vertex m) (Fin m)) (c : Fin m) : ℕ :=
  (Finset.univ.filter (fun v : Vertex m => s v = some c)).card

def vacCount (s : Labels (Vertex m) (Fin m)) : ℕ :=
  (Finset.univ.filter (fun v : Vertex m => v.Nonempty ∧ s v = none)).card

theorem swapLabels_tileQuota (s : Labels (Vertex m) (Fin m)) (x y : Vertex m) (c : Fin m) :
    tileQuota (swapLabels s x y) c = tileQuota s c := by
  classical
  unfold tileQuota
  refine Finset.card_bij (fun v _ => Equiv.swap x y v) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  · intro u _ v _ h; exact (Equiv.swap x y).injective h
  · intro v hv
    refine ⟨Equiv.swap x y v, ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change s (Equiv.swap x y (Equiv.swap x y v)) = some c
      simpa using (Finset.mem_filter.mp hv).2⟩

theorem swapLabels_vacCount (s : Labels (Vertex m) (Fin m)) {x y : Vertex m}
    (hx : x.Nonempty) (hy : y.Nonempty) :
    vacCount (swapLabels s x y) = vacCount s := by
  classical
  unfold vacCount
  refine Finset.card_bij (fun v _ => Equiv.swap x y v) ?_ ?_ ?_
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv'.2⟩
    by_cases h1 : v = x
    · subst h1; simpa using hy
    by_cases h2 : v = y
    · subst h2; simpa using hx
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hv'.1
  · intro u _ v _ h; exact (Equiv.swap x y).injective h
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine ⟨Equiv.swap x y v, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by
      change s (Equiv.swap x y (Equiv.swap x y v)) = none; simpa using hv'.2⟩
    by_cases h1 : v = x
    · subst h1; simpa using hy
    by_cases h2 : v = y
    · subst h2; simpa using hx
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hv'.1

theorem restrictedSlide_tileQuota {blocked : Finset (Vertex m)}
    {s t : Labels (Vertex m) (Fin m)} (h : RestrictedSlide blocked s t) (c : Fin m) :
    tileQuota t c = tileQuota s c := by
  obtain ⟨X, Y, _, _, _, _, _, _, _, rfl⟩ := h
  exact swapLabels_tileQuota s X Y c

theorem restrictedSlide_vacCount {blocked : Finset (Vertex m)}
    {s t : Labels (Vertex m) (Fin m)} (hs : Supported s) (h : RestrictedSlide blocked s t) :
    vacCount t = vacCount s := by
  obtain ⟨X, Y, i, _, _, _, hcol, _, hfits, rfl⟩ := h
  exact swapLabels_vacCount s ⟨i, hs X i hcol⟩ ⟨i, hfits⟩

theorem tileReach_tileQuota {blocked : Finset (Vertex m)}
    {s t : Labels (Vertex m) (Fin m)} (h : TileReach blocked s t) (c : Fin m) :
    tileQuota t c = tileQuota s c := by
  induction h with
  | refl => rfl
  | @tail _ _ _ step ih => exact (restrictedSlide_tileQuota step c).trans ih

theorem tileReach_vacCount {blocked : Finset (Vertex m)}
    {s t : Labels (Vertex m) (Fin m)} (hs : Supported s) (h : TileReach blocked s t) :
    vacCount t = vacCount s := by
  induction h with
  | refl => rfl
  | @tail _ _ init step ih =>
    exact (restrictedSlide_vacCount (tileReach_supported hs init) step).trans ih

/-- Descend a vacancy `B` containing `c` (`c ≠ k`) to `{c}`, avoiding `{X, Y}` (and also
avoiding `H = Y.erase k` when `avoidH = true`, provided `|H| ≥ 2` and `s Y ≠ none`). -/
private theorem descend_to_singleton_avoiding
    (s : Labels (Vertex m) (Fin m)) (hs : Supported s)
    (X Y H : Vertex m) (k c : Fin m) (hck : c ≠ k)
    (hkX : k ∈ X) (hkY : k ∈ Y) (hYocc : s Y ≠ none)
    (hHY : insert k H = Y) (hHcard : 2 ≤ H.card)
    (avoidH : Bool)
    (B : Vertex m) (hcB : c ∈ B) (hBvac : s B = none)
    (hBnot : B ∉ (if avoidH then ({X, Y, H} : Finset (Vertex m)) else {X, Y})) :
    Vacatable (if avoidH then ({X, Y, H} : Finset (Vertex m)) else {X, Y}) s {c} := by
  classical
  let blk : Finset (Vertex m) := if avoidH then {X, Y, H} else {X, Y}
  -- Step A: Remove k from B if k ∈ B, obtaining a k-free vacancy V₁ containing c outside blk.
  have hstepA : ∃ (s₁ : Labels (Vertex m) (Fin m)) (V₁ : Vertex m),
      TileReach blk s s₁ ∧ Supported s₁ ∧ c ∈ V₁ ∧ k ∉ V₁ ∧ V₁ ∉ blk ∧ s₁ V₁ = none := by
    by_cases hkB : k ∈ B
    · let B' := B.erase k
      have hcB' : c ∈ B' := Finset.mem_erase.mpr ⟨hck, hcB⟩
      have hkB' : k ∉ B' := Finset.notMem_erase k B
      have hB'_not_blk : B' ∉ blk := by
        intro hmem
        by_cases ha : avoidH
        · simp only [blk, ha, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | hEq
          · exact hkB' hkX
          · exact hkB' hkY
          · have hBY : B = Y := by
              rw [← hHY, ← hEq, Finset.insert_erase hkB]
            exact hYocc (hBY ▸ hBvac)
        · simp only [blk, ha, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hkB' hkX
          · exact hkB' hkY
      cases hB'val : s B' with
      | none => exact ⟨s, B', .refl, hs, hcB', hkB', hB'_not_blk, hB'val⟩
      | some d =>
        have hdB : d ∈ B := Finset.erase_subset k B (hs B' d hB'val)
        have hstep : RestrictedSlide blk s (swapLabels s B' B) :=
          ⟨B', B, d, hB'_not_blk, hBnot, cubical_symm (cubical_of_erase hkB),
            hB'val, hBvac, hdB, rfl⟩
        exact ⟨swapLabels s B' B, B', Relation.ReflTransGen.single hstep,
          restrictedSlide_supported hs hstep, hcB', hkB', hB'_not_blk, by simp [hBvac]⟩
    · exact ⟨s, B, .refl, hs, hcB, hkB, hBnot, hBvac⟩
  obtain ⟨s₁, V₁, hpathA, hs₁, hcV₁, hkV₁, hV₁_not, hV₁_vac⟩ := hstepA
  -- Step B: If avoidH = true and H ⊆ V₁, drop one element u ∈ H \ {c} so H ⊄ V₂.
  have hstepB : ∃ (s₂ : Labels (Vertex m) (Fin m)) (V₂ : Vertex m),
      TileReach blk s₁ s₂ ∧ Supported s₂ ∧ c ∈ V₂ ∧ k ∉ V₂ ∧
      (avoidH = true → ¬ (H ⊆ V₂)) ∧ s₂ V₂ = none := by
    by_cases hneed : avoidH = true ∧ H ⊆ V₁
    · obtain ⟨ha, hHV₁⟩ := hneed
      have hex_u : ∃ u ∈ H, u ≠ c := by
        by_contra h
        push Not at h
        have hsub : H ⊆ {c} := fun u hu => Finset.mem_singleton.mpr (h u hu)
        have hle := Finset.card_le_card hsub
        simp at hle
        omega
      obtain ⟨u, huH, huc⟩ := hex_u
      let V₂ := V₁.erase u
      have huV₁ : u ∈ V₁ := hHV₁ huH
      have hcV₂ : c ∈ V₂ := Finset.mem_erase.mpr ⟨huc.symm, hcV₁⟩
      have hkV₂ : k ∉ V₂ := fun h => hkV₁ (Finset.erase_subset u V₁ h)
      have hnotHV₂ : ¬ (H ⊆ V₂) := fun h => Finset.notMem_erase u V₁ (h huH)
      have hV₂_not : V₂ ∉ blk := by
        simp only [blk, ha, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        rintro (hEq | hEq | hEq)
        · exact hkV₂ (hEq ▸ hkX)
        · exact hkV₂ (hEq ▸ hkY)
        · exact hnotHV₂ (hEq ▸ Finset.Subset.refl H)
      cases hV₂val : s₁ V₂ with
      | none => exact ⟨s₁, V₂, .refl, hs₁, hcV₂, hkV₂, fun _ => hnotHV₂, hV₂val⟩
      | some d =>
        have hdV₁ : d ∈ V₁ := Finset.erase_subset u V₁ (hs₁ V₂ d hV₂val)
        have hstep : RestrictedSlide blk s₁ (swapLabels s₁ V₂ V₁) :=
          ⟨V₂, V₁, d, hV₂_not, hV₁_not, cubical_symm (cubical_of_erase huV₁),
            hV₂val, hV₁_vac, hdV₁, rfl⟩
        exact ⟨swapLabels s₁ V₂ V₁, V₂, Relation.ReflTransGen.single hstep,
          restrictedSlide_supported hs₁ hstep, hcV₂, hkV₂, fun _ => hnotHV₂, by simp [hV₁_vac]⟩
    · refine ⟨s₁, V₁, .refl, hs₁, hcV₁, hkV₁, fun ha hsub => hneed ⟨ha, hsub⟩, hV₁_vac⟩
  obtain ⟨s₂, V₂, hpathB, hs₂, hcV₂, hkV₂, hnoH, hV₂_vac⟩ := hstepB
  -- Step C: Descend V₂ to {c} along the protected-free Boolean interval [{c}, V₂]!
  have hsafe : ∀ W, {c} ⊆ W → W ⊆ V₂ → W ∉ blk := by
    intro W _ hWV₂ hmem
    by_cases ha : avoidH
    · simp only [blk, ha, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hkV₂ (hWV₂ hkX)
      · exact hkV₂ (hWV₂ hkY)
      · exact hnoH ha hWV₂
    · simp only [blk, ha, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hkV₂ (hWV₂ hkX)
      · exact hkV₂ (hWV₂ hkY)
  obtain ⟨s₃, hpathC, hvac⟩ := descend_vacancy blk s₂ hs₂ {c} V₂
    (Finset.singleton_subset_iff.mpr hcV₂) hsafe hV₂_vac
  exact ⟨s₃, (hpathA.trans hpathB).trans hpathC, hvac⟩

/-- Adjacent color swap under the improved vacancy threshold `h >= max r_c + 3`! -/
theorem adj_swap_colors_of_gap_ge_three
    (s : Labels (Vertex m) (Fin m)) (hs : Supported s)
    (hgap : ∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s)
    {X Y : Vertex m} {e i k : Fin m}
    (heX : e ∉ X) (hY : Y = insert e X)
    (hik : i ≠ k) (hX : s X = some i) (hYval : s Y = some k)
    (hkX : k ∈ X) :
    TileReach ∅ s (swapLabels s X Y) := by
  classical
  have hiX : i ∈ X := hs X i hX
  have hiY : i ∈ Y := by rw [hY]; exact Finset.mem_insert_of_mem hiX
  have hkY : k ∈ Y := by rw [hY]; exact Finset.mem_insert_of_mem hkX
  let L := X.erase k
  let H := Y.erase k
  have hiL : i ∈ L := Finset.mem_erase.mpr ⟨hik, hiX⟩
  have hLne : L.Nonempty := ⟨i, hiL⟩
  have heL : e ∉ L := fun h => heX (Finset.erase_subset k X h)
  have hke : k ≠ e := fun h => heX (h ▸ hkX)
  have hHL : H = insert e L := by
    dsimp only [H, L]; rw [hY]; ext u
    by_cases huk : u = k <;> by_cases hue : u = e <;> simp [huk, hue, hke, hke.symm]
  have hHne : H.Nonempty := ⟨i, by rw [hHL]; exact Finset.mem_insert_of_mem hiL⟩
  have hHcard : 2 ≤ H.card := by
    rw [hHL, Finset.card_insert_of_notMem heL]
    have := Finset.card_pos.mpr hLne
    omega
  have hHY : insert k H = Y := Finset.insert_erase hkY
  have hXY : X ≠ Y := fun h => heX (h ▸ hY ▸ Finset.mem_insert_self e X)
  have hXL : X ≠ L := fun h => by have : k ∈ L := h ▸ hkX; exact Finset.notMem_erase k X this
  have hXH : X ≠ H := fun h => by have : k ∈ H := h ▸ hkX; exact Finset.notMem_erase k Y this
  have hYL : Y ≠ L := fun h => by have : k ∈ L := h ▸ hkY; exact Finset.notMem_erase k X this
  have hYH : Y ≠ H := fun h => by have : k ∈ H := h ▸ hkY; exact Finset.notMem_erase k Y this
  have hLH : L ≠ H := fun h => heL (h ▸ hHL ▸ Finset.mem_insert_self e L)
  have hkH : k ∉ H := Finset.notMem_erase k Y
  have hkL : k ∉ L := Finset.notMem_erase k X
  -- Step 1: Vacate H while avoiding {X, Y}!
  have hclearH : Vacatable ({X, Y} : Finset (Vertex m)) s H := by
    apply clear_from_singletons {X, Y} s hs H hHne
    · intro U hUH _ hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hkH (hUH hkX)
      · exact hkH (hUH hkY)
    · intro c hcH
      have hck : c ≠ k := fun h => hkH (h ▸ hcH)
      cases hsc : s {c} with
      | none => exact ⟨s, .refl, hsc⟩
      | some c' =>
        have hc' : c' = c := Finset.mem_singleton.mp (hs {c} c' hsc)
        subst c'
        let blanks := Finset.univ.filter (fun B : Vertex m => B.Nonempty ∧ s B = none)
        have hblanks_card : blanks.card = vacCount s := rfl
        have hblanks_not_XY : ∀ B ∈ blanks, B ∉ ({X, Y} : Finset (Vertex m)) := by
          intro B hB hmem
          have hBvac : s B = none := (Finset.mem_filter.mp hB).2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · rw [hX] at hBvac; cases hBvac
          · rw [hYval] at hBvac; cases hBvac
        by_cases hex : ∃ B ∈ blanks, c ∈ B
        · obtain ⟨B, hB, hcB⟩ := hex
          have hdesc := descend_to_singleton_avoiding s hs X Y H k c hck hkX hkY
            (by rw [hYval]; simp) hHY hHcard false B hcB (Finset.mem_filter.mp hB).2.2
            (by simpa using hblanks_not_XY B hB)
          simpa using hdesc
        · push Not at hex
          let cOther := Finset.univ.filter (fun W : Vertex m => W ≠ {c} ∧ s W = some c)
          let bad := cOther ∪ {X, Y}
          have hcOther_card : cOther.card + 1 = tileQuota s c := by
            have hmem_sing : ({c} : Vertex m) ∈ Finset.univ.filter (fun W : Vertex m => s W = some c) := by
              simp [hsc]
            have hEq : cOther = (Finset.univ.filter (fun W : Vertex m => s W = some c)).erase {c} := by
              ext W; simp [cOther, and_comm]
            rw [hEq]
            exact Finset.card_erase_add_one hmem_sing
          have hbad_lt : bad.card < blanks.card := by
            have h1 : bad.card ≤ cOther.card + ({X, Y} : Finset (Vertex m)).card :=
              Finset.card_union_le _ _
            have h2 : ({X, Y} : Finset (Vertex m)).card ≤ 2 := Finset.card_le_two
            have h3 := hgap c
            rw [hblanks_card]
            omega
          obtain ⟨B, hB, hW_not_bad⟩ := refill_candidate c blanks bad hex hbad_lt
          let W := insert c B
          have hBvac : s B = none := (Finset.mem_filter.mp hB).2.2
          have hBnot : B ∉ ({X, Y} : Finset (Vertex m)) := hblanks_not_XY B hB
          have hWnot : W ∉ ({X, Y} : Finset (Vertex m)) := fun h =>
            hW_not_bad (Finset.mem_union_right _ h)
          have hW_ne_sing : W ≠ {c} := by
            intro hEq
            obtain ⟨u, huB⟩ := (Finset.mem_filter.mp hB).2.1
            have huW : u ∈ W := Finset.mem_insert_of_mem huB
            rw [hEq, Finset.mem_singleton] at huW
            exact hex B hB (huW ▸ huB)
          cases hWval : s W with
          | none =>
            have hW_in_blanks : W ∈ blanks := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨c, Finset.mem_insert_self c B⟩, hWval⟩
            exact (hex W hW_in_blanks (Finset.mem_insert_self c B)).elim
          | some d =>
            have hdc : d ≠ c := fun hEq => by
              subst hEq
              exact hW_not_bad (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_ne_sing, hWval⟩))
            have hdB : d ∈ B := by
              have hdW := hs W d hWval
              rcases Finset.mem_insert.mp hdW with rfl | hdB
              · exact (hdc rfl).elim
              · exact hdB
            have hstep : RestrictedSlide ({X, Y} : Finset (Vertex m)) s (swapLabels s W B) :=
              ⟨W, B, d, hWnot, hBnot, cubical_symm (cubical_of_insert (hex B hB)),
                hWval, hBvac, hdB, rfl⟩
            have hYocc' : swapLabels s W B Y ≠ none := by
              rw [swapLabels_other _ (fun h => hWnot (by simp [h])) (fun h => hBnot (by simp [h])), hYval]
              simp
            have hdesc := descend_to_singleton_avoiding (swapLabels s W B)
              (restrictedSlide_supported hs hstep) X Y H k c hck hkX hkY hYocc' hHY hHcard false
              W (Finset.mem_insert_self c B) (by simp [hBvac]) (by simpa using hWnot)
            obtain ⟨t_end, hreach, hvac⟩ := by simpa using hdesc
            exact ⟨t_end, (Relation.ReflTransGen.single hstep).trans hreach, hvac⟩
  obtain ⟨t, hpath1, htH⟩ := hclearH
  have ht_sup : Supported t := tileReach_supported hs hpath1
  have htX : t X = some i := (tileReach_blocked_eq hpath1 (by simp)).trans hX
  have htY : t Y = some k := (tileReach_blocked_eq hpath1 (by simp)).trans hYval
  have ht_gap : ∀ c : Fin m, tileQuota t c + 3 ≤ vacCount t := fun c => by
    rw [tileReach_tileQuota hpath1 c, tileReach_vacCount hs hpath1]; exact hgap c
  -- Step 2: From t (with H vacant), reach swapLabels t X Y avoiding nothing (actually preserving
  -- every cell outside {X, Y}!), either by clearing L avoiding {X, Y, H} OR by the direct
  -- surjective shortcut using two_vacancy_square on (X, Y, X.erase c, Y.erase c)!
  have hswap_t : TileReach ∅ t (swapLabels t X Y) := by
    by_cases hall : ∀ c ∈ L, Vacatable ({X, Y, H} : Finset (Vertex m)) t {c}
    · -- Standard branch: clear L avoiding {X, Y, H}, swap (X, Y) via L and H, reverse L-clearing!
      have hclearL : Vacatable ({X, Y, H} : Finset (Vertex m)) t L := by
        apply clear_from_singletons {X, Y, H} t ht_sup L hLne
        · intro U hUL _ hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact hkL (hUL hkX)
          · exact hkL (hUL hkY)
          · exact heL (hUL (by rw [hHL]; exact Finset.mem_insert_self e L))
        · exact hall
      obtain ⟨t₂, hpath2, ht₂L⟩ := hclearL
      have ht₂X : t₂ X = some i := (tileReach_blocked_eq hpath2 (by simp)).trans htX
      have ht₂Y : t₂ Y = some k := (tileReach_blocked_eq hpath2 (by simp)).trans htY
      have ht₂H : t₂ H = none := (tileReach_blocked_eq hpath2 (by simp)).trans htH
      have hsq : TileReach ∅ t₂ (swapLabels t₂ X Y) :=
        two_vacancy_square ∅ t₂ X Y L H i k
          (by simp) (by simp) (by simp) (by simp)
          hXY hXL hXH hYL hYH hLH
          ht₂X ht₂Y ht₂L ht₂H
          (cubical_of_erase hkX) (cubical_symm (cubical_of_insert heX |> fun h => hY ▸ h))
          (hHL ▸ cubical_of_insert heL) (cubical_symm (cubical_of_erase hkY))
          hiL hkX (by rw [hHL]; exact Finset.mem_insert_of_mem hiL) hiY
      -- Reverse hpath2 from swapLabels t₂ X Y!
      have hagree : ∀ U, U ∉ ({X, Y, H} : Finset (Vertex m)) → swapLabels t₂ X Y U = t₂ U := by
        intro U hU
        exact swapLabels_other _ (fun h => hU (by simp [h])) (fun h => hU (by simp [h]))
      obtain ⟨t₃, hrev2, hblk3, hout3⟩ := tileReach_reverse_outside ht_sup hpath2 (swapLabels t₂ X Y) hagree
      have ht₃_eq : t₃ = swapLabels t X Y := by
        funext U
        by_cases hUX : U = X
        · subst U; rw [hblk3 X (by simp), swapLabels_left, ht₂Y, swapLabels_left, htY]
        by_cases hUY : U = Y
        · subst U; rw [hblk3 Y (by simp), swapLabels_right, ht₂X, swapLabels_right, htX]
        by_cases hUH : U = H
        · subst U
          rw [hblk3 H (by simp), swapLabels_other _ hXH.symm hYH.symm, ht₂H,
            swapLabels_other _ hXH.symm hYH.symm, htH]
        have hUnot : U ∉ ({X, Y, H} : Finset (Vertex m)) := by simp [hUX, hUY, hUH]
        rw [hout3 U hUnot, swapLabels_other _ hUX hUY]
      rw [← ht₃_eq]
      exact (tileReach_mono (Finset.empty_subset _) hpath2).trans
        (hsq.trans (tileReach_mono (Finset.empty_subset _) hrev2))
    · -- Tight shortcut branch: some c ∈ L fails Vacatable {X, Y, H} t {c}!
      push Not at hall
      obtain ⟨c, hcL, hnotvac⟩ := hall
      have hck : c ≠ k := fun h => hkL (h ▸ hcL)
      have hcX : c ∈ X := Finset.erase_subset k X hcL
      have hcY : c ∈ Y := by rw [hY]; exact Finset.mem_insert_of_mem hcX
      have hce : c ≠ e := fun h => heL (h ▸ hcL)
      have htc_occ : t {c} = some c := by
        cases h : t {c} with
        | none => exact (hnotvac ⟨t, .refl, h⟩).elim
        | some c' =>
          have hc' : c' = c := Finset.mem_singleton.mp (ht_sup {c} c' h)
          exact congrArg some hc'
      let blanks := (Finset.univ.filter (fun B : Vertex m => B.Nonempty ∧ t B = none)).erase H
      have hH_in_vac : H ∈ Finset.univ.filter (fun B : Vertex m => B.Nonempty ∧ t B = none) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHne, htH⟩
      have hblanks_card : blanks.card + 1 = vacCount t :=
        Finset.card_erase_add_one hH_in_vac
      have hblanks_not_blk : ∀ B ∈ blanks, B ∉ ({X, Y, H} : Finset (Vertex m)) := by
        intro B hB hmem
        have hBH : B ≠ H := (Finset.mem_erase.mp hB).1
        have hBvac : t B = none := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)).2.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · rw [htX] at hBvac; cases hBvac
        · rw [htY] at hBvac; cases hBvac
        · exact hBH rfl
      -- No B ∈ blanks contains c (else descend_to_singleton_avoiding gives Vacatable!).
      have hno_c : ∀ B ∈ blanks, c ∉ B := by
        intro B hB hcB
        have hdesc := descend_to_singleton_avoiding t ht_sup X Y H k c hck hkX hkY
          (by rw [htY]; simp) hHY hHcard true B hcB
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)).2.2
          (by simpa using hblanks_not_blk B hB)
        exact hnotvac (by simpa using hdesc)
      let cOther := Finset.univ.filter (fun W : Vertex m => W ≠ {c} ∧ t W = some c)
      let bad := cOther ∪ {X, Y, H}
      have hcOther_card : cOther.card + 1 = tileQuota t c := by
        have hmem_sing : ({c} : Vertex m) ∈ Finset.univ.filter (fun W : Vertex m => t W = some c) := by
          simp [htc_occ]
        have hEq : cOther = (Finset.univ.filter (fun W : Vertex m => t W = some c)).erase {c} := by
          ext W; simp [cOther, and_comm]
        rw [hEq]
        exact Finset.card_erase_add_one hmem_sing
      -- Every candidate insert c B (B ∈ blanks) MUST lie in bad!
      have hcand_sub_bad : blanks.image (insert c) ⊆ bad := by
        intro W hW
        by_contra hW_not_bad
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hW
        have hBvac : t B = none := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)).2.2
        have hBnot : B ∉ ({X, Y, H} : Finset (Vertex m)) := hblanks_not_blk B hB
        have hWnot : insert c B ∉ ({X, Y, H} : Finset (Vertex m)) := fun h =>
          hW_not_bad (Finset.mem_union_right _ h)
        have hW_ne_sing : insert c B ≠ {c} := by
          intro hEq
          obtain ⟨u, huB⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)).2.1
          have huW : u ∈ insert c B := Finset.mem_insert_of_mem huB
          rw [hEq, Finset.mem_singleton] at huW
          exact hno_c B hB (huW ▸ huB)
        cases hWval : t (insert c B) with
        | none =>
          have hW_in_blanks : insert c B ∈ blanks := by
            rw [Finset.mem_erase]
            refine ⟨fun h => hWnot (by simp [h]), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨c, Finset.mem_insert_self c B⟩, hWval⟩⟩
          exact hno_c _ hW_in_blanks (Finset.mem_insert_self c B)
        | some d =>
          have hdc : d ≠ c := fun hEq => by
            subst hEq
            exact hW_not_bad (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_ne_sing, hWval⟩))
          have hdB : d ∈ B := by
            rcases Finset.mem_insert.mp (ht_sup _ d hWval) with rfl | hdB
            · exact (hdc rfl).elim
            · exact hdB
          have hstep : RestrictedSlide ({X, Y, H} : Finset (Vertex m)) t
              (swapLabels t (insert c B) B) :=
            ⟨insert c B, B, d, hWnot, hBnot, cubical_symm (cubical_of_insert (hno_c B hB)),
              hWval, hBvac, hdB, rfl⟩
          have hYocc' : swapLabels t (insert c B) B Y ≠ none := by
            rw [swapLabels_other _ (fun h => hWnot (by simp [h])) (fun h => hBnot (by simp [h])), htY]
            simp
          have hdesc := descend_to_singleton_avoiding (swapLabels t (insert c B) B)
            (restrictedSlide_supported ht_sup hstep) X Y H k c hck hkX hkY hYocc' hHY hHcard true
            (insert c B) (Finset.mem_insert_self c B) (by simp [hBvac]) (by simpa using hWnot)
          obtain ⟨t_end, hreach, hvac⟩ := by simpa using hdesc
          exact hnotvac ⟨t_end, (Relation.ReflTransGen.single hstep).trans hreach, hvac⟩
      have hcand_card : (blanks.image (insert c)).card = blanks.card :=
        Finset.card_image_of_injOn fun a ha b hb hab => by
          have := congrArg (fun u : Vertex m => u.erase c) hab
          simpa [hno_c a ha, hno_c b hb] using this
      -- If c = i, then X ∈ cOther, so bad.card ≤ r_c + 1 < r_c + 2 ≤ blanks.card: contradiction!
      have hci : c ≠ i := by
        intro hEq; subst hEq
        have hX_in : X ∈ cOther := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, htX⟩
          intro hXsing; exact hik.symm (Finset.mem_singleton.mp (hXsing ▸ hkX))
        have hbad_eq : bad = cOther ∪ {Y, H} := by
          ext W; simp only [bad, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | rfl | rfl | rfl)
            · exact Or.inl h
            · exact Or.inl hX_in
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (h | rfl | rfl)
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
        have h1 : bad.card ≤ cOther.card + ({Y, H} : Finset (Vertex m)).card := by
          rw [hbad_eq]; exact Finset.card_union_le _ _
        have h2 : ({Y, H} : Finset (Vertex m)).card ≤ 2 := Finset.card_le_two
        have h3 := Finset.card_le_card hcand_sub_bad
        rw [hcand_card] at h3
        have h4 := ht_gap c
        omega
      -- Therefore bad.card ≤ blanks.card, so blanks.image (insert c) = bad!
      have hbad_le : bad.card ≤ (blanks.image (insert c)).card := by
        have h1 : bad.card ≤ cOther.card + ({X, Y, H} : Finset (Vertex m)).card :=
          Finset.card_union_le _ _
        have h2 : ({X, Y, H} : Finset (Vertex m)).card ≤ 3 := by
          calc ({X, Y, H} : Finset (Vertex m)).card
              ≤ ({Y, H} : Finset (Vertex m)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        have h4 := ht_gap c
        rw [hcand_card]; omega
      have hcand_eq_bad : blanks.image (insert c) = bad :=
        Finset.eq_of_subset_of_card_le hcand_sub_bad hbad_le
      -- Extract B_X = X.erase c and B_Y = Y.erase c from X, Y ∈ bad = blanks.image (insert c)!
      have hX_in_cand : X ∈ blanks.image (insert c) := by
        rw [hcand_eq_bad]; exact Finset.mem_union_right _ (by simp)
      have hY_in_cand : Y ∈ blanks.image (insert c) := by
        rw [hcand_eq_bad]; exact Finset.mem_union_right _ (by simp)
      obtain ⟨Bx, hBx_mem, hBx_eq⟩ := Finset.mem_image.mp hX_in_cand
      obtain ⟨By, hBy_mem, hBy_eq⟩ := Finset.mem_image.mp hY_in_cand
      have hBx_val : Bx = X.erase c := by
        rw [← hBx_eq, Finset.erase_insert (hno_c Bx hBx_mem)]
      have hBy_val : By = Y.erase c := by
        rw [← hBy_eq, Finset.erase_insert (hno_c By hBy_mem)]
      have hBx_vac : t Bx = none := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hBx_mem)).2.2
      have hBy_vac : t By = none := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hBy_mem)).2.2
      have hBy_ins : insert e Bx = By := by
        rw [hBx_val, hBy_val, hY]
        ext u; by_cases huc : u = c <;> by_cases hue : u = e <;>
          simp [huc, hue, hce, hce.symm]
      have heBx : e ∉ Bx := by rw [hBx_val]; exact fun h => heX (Finset.erase_subset c X h)
      have hiBx : i ∈ Bx := by rw [hBx_val]; exact Finset.mem_erase.mpr ⟨hci.symm, hiX⟩
      have hiBy : i ∈ By := by rw [hBy_val]; exact Finset.mem_erase.mpr ⟨hci.symm, hiY⟩
      -- Fire two_vacancy_square directly on (X, Y, Bx, By)!
      exact two_vacancy_square ∅ t X Y Bx By i k
        (by simp) (by simp) (by simp) (by simp)
        hXY
        (fun h => hno_c Bx hBx_mem (h ▸ hcX))
        (fun h => hno_c By hBy_mem (h ▸ hcX))
        (fun h => hno_c Bx hBx_mem (h ▸ hcY))
        (fun h => hno_c By hBy_mem (h ▸ hcY))
        (fun h => heBx (h ▸ hBy_ins ▸ Finset.mem_insert_self e Bx))
        htX htY hBx_vac hBy_vac
        (hBx_val ▸ cubical_of_erase hcX)
        (cubical_symm (hY ▸ cubical_of_insert heX))
        (hBy_ins ▸ cubical_of_insert heBx)
        (cubical_symm (hBy_val ▸ cubical_of_erase hcY))
        hiBx hkX hiBy hiY
  -- Step 3: Reverse Step 1 from swapLabels t X Y to reach swapLabels s X Y!
  have hagree1 : ∀ U, U ∉ ({X, Y} : Finset (Vertex m)) → swapLabels t X Y U = t U := by
    intro U hU
    exact swapLabels_other _ (fun h => hU (by simp [h])) (fun h => hU (by simp [h]))
  obtain ⟨s_end, hrev1, hblk1, hout1⟩ := tileReach_reverse_outside hs hpath1 (swapLabels t X Y) hagree1
  have hs_end_eq : s_end = swapLabels s X Y := by
    funext U
    by_cases hUX : U = X
    · subst U; rw [hblk1 X (by simp), swapLabels_left, htY, swapLabels_left, hYval]
    by_cases hUY : U = Y
    · subst U; rw [hblk1 Y (by simp), swapLabels_right, htX, swapLabels_right, hX]
    have hUnot : U ∉ ({X, Y} : Finset (Vertex m)) := by simp [hUX, hUY]
    rw [hout1 U hUnot, swapLabels_other _ hUX hUY]
  rw [← hs_end_eq]
  exact (tileReach_mono (Finset.empty_subset _) hpath1).trans
    (hswap_t.trans (tileReach_mono (Finset.empty_subset _) hrev1))

/-- Eligibility of an optional label `o` at cell `U`: `none` is allowed everywhere,
`some c` is allowed iff `c ∈ U`. -/
def Allows (U : Vertex m) : Option (Fin m) → Prop
  | none => True
  | some c => c ∈ U

theorem allows_of_subset {U V : Vertex m} (hsub : U ⊆ V) {o : Option (Fin m)} (h : Allows U o) :
    Allows V o := by
  cases o with
  | none => trivial
  | some c => exact hsub h

/-- Any adjacent eligible swap (`X ⊂ Y` or `Y ⊂ X`, colors or vacancy) is reachable when
`h >= max r_c + 3`. -/
theorem adj_swap_eligible_of_gap_ge_three
    (s : Labels (Vertex m) (Fin m)) (hs : Supported s)
    (hgap : ∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s)
    {X Y : Vertex m} (hadj : cubical X Y)
    (hXY : Allows Y (s X)) (hYX : Allows X (s Y)) :
    TileReach ∅ s (swapLabels s X Y) := by
  cases hX : s X with
  | none =>
    cases hY : s Y with
    | none =>
      have hEq : swapLabels s X Y = s := by
        funext z
        by_cases h1 : z = X
        · subst h1; simp [hX, hY]
        by_cases h2 : z = Y
        · subst h2; simp [hX, hY]
        exact swapLabels_other s h1 h2
      rw [hEq]
    | some k =>
      rw [hY] at hYX
      rw [swapLabels_comm]
      exact Relation.ReflTransGen.single ⟨Y, X, k, by simp, by simp, hadj.symm, hY, hX, hYX, rfl⟩
  | some i =>
    cases hY : s Y with
    | none =>
      rw [hX] at hXY
      exact Relation.ReflTransGen.single ⟨X, Y, i, by simp, by simp, hadj, hX, hY, hXY, rfl⟩
    | some k =>
      by_cases hik : i = k
      · subst hik
        have hEq : swapLabels s X Y = s := by
          funext z
          by_cases h1 : z = X
          · subst h1; simp [hX, hY]
          by_cases h2 : z = Y
          · subst h2; simp [hX, hY]
          exact swapLabels_other s h1 h2
        rw [hEq]
      · rw [hX] at hXY; rw [hY] at hYX
        rcases hadj with ⟨e, heX, rfl⟩ | ⟨e, heY, rfl⟩
        · exact adj_swap_colors_of_gap_ge_three s hs hgap heX rfl hik hX hY hYX
        · rw [swapLabels_comm]
          exact adj_swap_colors_of_gap_ge_three s hs hgap heY rfl (Ne.symm hik) hY hX hXY

/-- Any comparable eligible swap (`U ⊆ V`, properly generalized over `s`). -/
theorem comparable_swap_eligible
    {U V : Vertex m} (hsub : U ⊆ V) :
    ∀ (s : Labels (Vertex m) (Fin m)), Supported s →
      (∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s) →
      Allows V (s U) → Allows U (s V) →
      TileReach ∅ s (swapLabels s U V) := by
  classical
  suffices ∀ d : ℕ, ∀ (V : Vertex m) (s : Labels (Vertex m) (Fin m)),
      (V \ U).card = d → U ⊆ V → Supported s →
      (∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s) →
      Allows V (s U) → Allows U (s V) →
      TileReach ∅ s (swapLabels s U V) by
    intro s hs hgap hUV hVU
    exact this (V \ U).card V s rfl hsub hs hgap hUV hVU
  intro d
  induction d with
  | zero =>
    intro V s hcard hUV' _ _ _ _
    have hEq : U = V := Finset.Subset.antisymm hUV'
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    subst hEq; rw [swapLabels_self]
  | succ d ih =>
    intro V s hcard hUV' hs hgap _ hVU'
    have hne : (V \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    have heV : e ∈ V := (Finset.mem_sdiff.mp he).1
    have heU : e ∉ U := (Finset.mem_sdiff.mp he).2
    let W := V.erase e
    have hUW : U ⊆ W := fun x hx => Finset.mem_erase.mpr ⟨fun h => heU (h ▸ hx), hUV' hx⟩
    have hWV : W ⊆ V := Finset.erase_subset e V
    have hcardW : (W \ U).card = d := by
      have hEq : W \ U = (V \ U).erase e := by
        ext x; simp only [W, Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [hEq, Finset.card_erase_of_mem he, hcard]; omega
    have hWV_adj : cubical W V := cubical_symm (cubical_of_erase heV)
    have hW_ne_V : W ≠ V := fun h => by have : e ∈ W := h.symm ▸ heV; exact Finset.notMem_erase e V this
    have hU_ne_V : U ≠ V := fun h => heU (h ▸ heV)
    have h1_WV : Allows V (s W) := by
      cases h : s W with
      | none => trivial
      | some c => exact hWV (hs W c h)
    have h1_VW : Allows W (s V) := allows_of_subset hUW hVU'
    -- Step 1: swap (W, V)
    let s₁ := swapLabels s W V
    have hstep1 : TileReach ∅ s s₁ :=
      adj_swap_eligible_of_gap_ge_three s hs hgap hWV_adj h1_WV h1_VW
    by_cases hUW_eq : U = W
    · subst hUW_eq; exact hstep1
    have hs₁ : Supported s₁ := tileReach_supported hs hstep1
    have hgap₁ : ∀ c : Fin m, tileQuota s₁ c + 3 ≤ vacCount s₁ := fun c => by
      rw [tileReach_tileQuota hstep1 c, tileReach_vacCount hs hstep1]; exact hgap c
    have hs₁U : s₁ U = s U := swapLabels_other s hUW_eq hU_ne_V
    have hs₁W : s₁ W = s V := swapLabels_left s W V
    have hs₁V : s₁ V = s W := swapLabels_right s W V
    have h2_UW : Allows W (s₁ U) := by
      rw [hs₁U]; cases h : s U with | none => trivial | some c => exact hUW (hs U c h)
    have h2_WU : Allows U (s₁ W) := by rw [hs₁W]; exact hVU'
    -- Step 2: swap (U, W) in s₁
    let s₂ := swapLabels s₁ U W
    have hstep2 : TileReach ∅ s₁ s₂ := ih W s₁ hcardW hUW hs₁ hgap₁ h2_UW h2_WU
    have hs₂ : Supported s₂ := tileReach_supported hs₁ hstep2
    have hgap₂ : ∀ c : Fin m, tileQuota s₂ c + 3 ≤ vacCount s₂ := fun c => by
      rw [tileReach_tileQuota hstep2 c, tileReach_vacCount hs₁ hstep2]; exact hgap₁ c
    have hs₂W : s₂ W = s U := by dsimp only [s₂]; rw [swapLabels_right, hs₁U]
    have hs₂V : s₂ V = s W := by dsimp only [s₂]; rw [swapLabels_other _ hU_ne_V.symm hW_ne_V.symm, hs₁V]
    have h3_WV : Allows V (s₂ W) := by
      rw [hs₂W]; cases h : s U with | none => trivial | some c => exact hUV' (hs U c h)
    have h3_VW : Allows W (s₂ V) := by
      rw [hs₂V]; cases h : s W with | none => trivial | some c => exact hs W c h
    -- Step 3: swap (W, V) in s₂
    let s₃ := swapLabels s₂ W V
    have hstep3 : TileReach ∅ s₂ s₃ :=
      adj_swap_eligible_of_gap_ge_three s₂ hs₂ hgap₂ hWV_adj h3_WV h3_VW
    have hs₃_eq : s₃ = swapLabels s U V := by
      funext z
      dsimp only [s₃]
      by_cases hzU : z = U
      · subst z
        rw [swapLabels_other _ hUW_eq hU_ne_V]; dsimp only [s₂]; rw [swapLabels_left, hs₁W, swapLabels_left]
      by_cases hzV : z = V
      · subst z
        rw [swapLabels_right, hs₂W, swapLabels_right]
      by_cases hzW : z = W
      · subst z
        rw [swapLabels_left, hs₂V, swapLabels_other _ (Ne.symm hUW_eq) hW_ne_V]
      rw [swapLabels_other _ hzW hzV]; dsimp only [s₂]; rw [swapLabels_other _ hzU hzW]
      dsimp only [s₁]; rw [swapLabels_other _ hzW hzV, swapLabels_other _ hzU hzV]
    rw [← hs₃_eq]
    exact hstep1.trans (hstep2.trans hstep3)

/-- Any eligible swap between ANY two cells `U, V` (comparable or incomparable!) is reachable
under `h >= max r_c + 3`! -/
theorem swap_any_eligible_of_gap_ge_three
    (s : Labels (Vertex m) (Fin m)) (hs : Supported s)
    (hgap : ∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s)
    (U V : Vertex m) (hUV : Allows V (s U)) (hVU : Allows U (s V)) :
    TileReach ∅ s (swapLabels s U V) := by
  classical
  by_cases hboth_none : s U = none ∧ s V = none
  · have hEq : swapLabels s U V = s := by
      funext z
      by_cases h1 : z = U
      · subst h1; simp [hboth_none.1, hboth_none.2]
      by_cases h2 : z = V
      · subst h2; simp [hboth_none.1, hboth_none.2]
      exact swapLabels_other s h1 h2
    rw [hEq]
  by_cases hUV_eq : U = V
  · subst hUV_eq; rw [swapLabels_self]
  let M := U ∩ V
  have hMU : M ⊆ U := Finset.inter_subset_left
  have hMV : M ⊆ V := Finset.inter_subset_right
  have hM_U : Allows M (s U) := by
    cases h : s U with
    | none => trivial
    | some c => exact Finset.mem_inter.mpr ⟨hs U c h, by rwa [h] at hUV⟩
  have hM_V : Allows M (s V) := by
    cases h : s V with
    | none => trivial
    | some c => exact Finset.mem_inter.mpr ⟨by rwa [h] at hVU, hs V c h⟩
  have hU_M : Allows U (s M) := by
    cases h : s M with
    | none => trivial
    | some c => exact hMU (hs M c h)
  have hV_M : Allows V (s M) := by
    cases h : s M with
    | none => trivial
    | some c => exact hMV (hs M c h)
  by_cases hM_eq_U : M = U
  · exact comparable_swap_eligible (hM_eq_U ▸ hMV) s hs hgap hUV hVU
  by_cases hM_eq_V : M = V
  · rw [swapLabels_comm]
    exact comparable_swap_eligible (hM_eq_V ▸ hMU) s hs hgap hVU hUV
  -- Strictly incomparable: 3 comparable swaps (M, U), (M, V), (M, U)!
  let s₁ := swapLabels s M U
  have hstep1 : TileReach ∅ s s₁ := comparable_swap_eligible hMU s hs hgap hU_M hM_U
  have hs₁ : Supported s₁ := tileReach_supported hs hstep1
  have hgap₁ : ∀ c : Fin m, tileQuota s₁ c + 3 ≤ vacCount s₁ := fun c => by
    rw [tileReach_tileQuota hstep1 c, tileReach_vacCount hs hstep1]; exact hgap c
  have hs₁M : s₁ M = s U := swapLabels_left s M U
  have hs₁U : s₁ U = s M := swapLabels_right s M U
  have hs₁V : s₁ V = s V := swapLabels_other s (Ne.symm hM_eq_V) (Ne.symm hUV_eq)
  let s₂ := swapLabels s₁ M V
  have hstep2 : TileReach ∅ s₁ s₂ :=
    comparable_swap_eligible hMV s₁ hs₁ hgap₁ (hs₁M ▸ hUV) (hs₁V ▸ hM_V)
  have hs₂ : Supported s₂ := tileReach_supported hs₁ hstep2
  have hgap₂ : ∀ c : Fin m, tileQuota s₂ c + 3 ≤ vacCount s₂ := fun c => by
    rw [tileReach_tileQuota hstep2 c, tileReach_vacCount hs₁ hstep2]; exact hgap₁ c
  have hs₂M : s₂ M = s V := by dsimp only [s₂]; rw [swapLabels_left, hs₁V]
  have hs₂U : s₂ U = s M := by dsimp only [s₂]; rw [swapLabels_other _ (Ne.symm hM_eq_U) hUV_eq, hs₁U]
  have hs₂V : s₂ V = s U := by dsimp only [s₂]; rw [swapLabels_right, hs₁M]
  let s₃ := swapLabels s₂ M U
  have hstep3 : TileReach ∅ s₂ s₃ :=
    comparable_swap_eligible hMU s₂ hs₂ hgap₂ (hs₂M ▸ hVU) (hs₂U ▸ by
      cases h : s M with | none => trivial | some c => exact hs M c h)
  have hs₃_eq : s₃ = swapLabels s U V := by
    funext z
    dsimp only [s₃]
    by_cases hzU : z = U
    · subst z; rw [swapLabels_right, hs₂M, swapLabels_left]
    by_cases hzV : z = V
    · subst z; rw [swapLabels_other _ (Ne.symm hM_eq_V) (Ne.symm hUV_eq), hs₂V, swapLabels_right]
    by_cases hzM : z = M
    · subst z; rw [swapLabels_left, hs₂U, swapLabels_other _ hM_eq_U hM_eq_V]
    rw [swapLabels_other _ hzM hzU]; dsimp only [s₂]; rw [swapLabels_other _ hzM hzV]
    dsimp only [s₁]; rw [swapLabels_other _ hzM hzU, swapLabels_other _ hzU hzV]
  rw [← hs₃_eq]
  exact hstep1.trans (hstep2.trans hstep3)

/-- Rotate a discrepancy cycle `(v₀, ..., v_{L-1})` starting from a vacant cell `v₀`
(where `s v₀ = none` and for each `p`, `s v_{(p+1)%L} = t v_p` and `v_p` accepts `t v_p`),
producing a state where every `v_p` matches `t v_p` and all cells outside the cycle are unchanged. -/
private theorem resolve_vacancy_cycle
    (s t : Labels (Vertex m) (Fin m)) (hs : Supported s) (ht : Supported t)
    (hgap : ∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s)
    (cyc : List (Vertex m)) (hlen : 2 ≤ cyc.length) (hnodup : cyc.Nodup)
    (hstep_lbl : ∀ (p : ℕ) (hp : p < cyc.length),
      s (cyc[(p + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = t (cyc[p]'hp))
    (hstart_none : s (cyc[0]'(by omega)) = none) :
    ∃ s' : Labels (Vertex m) (Fin m), TileReach ∅ s s' ∧
      (∀ v ∈ cyc, s' v = t v) ∧
      (∀ v, v ∉ cyc → s' v = s v) := by
  classical
  -- Induct on prefix k = 0, ..., cyc.length - 1: after k swaps, cyc[0..k-1] match t,
  -- cyc[k] holds none, and all other cells hold their original s-value!
  have hpref : ∀ (k : ℕ), (hk : k < cyc.length) →
      ∃ sk : Labels (Vertex m) (Fin m), TileReach ∅ s sk ∧
        (∀ (j : ℕ) (hj : j < k), sk (cyc[j]'(Nat.lt_trans hj hk)) = t (cyc[j]'(Nat.lt_trans hj hk))) ∧
        sk (cyc[k]'hk) = none ∧
        (∀ (j : ℕ) (hj : j < cyc.length), k < j → sk (cyc[j]'hj) = s (cyc[j]'hj)) ∧
        (∀ v, v ∉ cyc → sk v = s v) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨s, .refl, fun _ hj => (Nat.not_lt_zero _ hj).elim, hstart_none,
        fun _ _ _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k < cyc.length := Nat.lt_of_succ_lt hk
      obtain ⟨sk, hreach_k, hdone_k, hvac_k, hrest_k, hout_k⟩ := ih hk'
      have hsk_sup : Supported sk := tileReach_supported hs hreach_k
      have hsk_gap : ∀ c : Fin m, tileQuota sk c + 3 ≤ vacCount sk := fun c => by
        rw [tileReach_tileQuota hreach_k c, tileReach_vacCount hs hreach_k]; exact hgap c
      let u := cyc[k]'hk'
      let w := cyc[k + 1]'hk
      have huw : u ≠ w := fun hEq => by
        have hfin : (⟨k, hk'⟩ : Fin cyc.length) = ⟨k + 1, hk⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) hEq
        have := Fin.mk.inj hfin; omega
      have hsk_w : sk w = t u := by
        rw [hrest_k (k + 1) hk (Nat.lt_succ_self k)]
        have hmod : (k + 1) % cyc.length = k + 1 := Nat.mod_eq_of_lt hk
        have := hstep_lbl k hk'
        simpa [u, w, hmod] using this
      have hallow_u : Allows u (sk w) := by
        rw [hsk_w]
        cases h : t u with
        | none => trivial
        | some c => exact ht u c h
      have hallow_w : Allows w (sk u) := by rw [hvac_k]; trivial
      have hswap : TileReach ∅ sk (swapLabels sk u w) :=
        swap_any_eligible_of_gap_ge_three sk hsk_sup hsk_gap u w hallow_w hallow_u
      refine ⟨swapLabels sk u w, hreach_k.trans hswap, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; change swapLabels sk u w u = t u; rw [swapLabels_left, hsk_w]
        · have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
          have hne_u : cyc[j]'(Nat.lt_trans hj hk) ≠ u := fun hEq => by
            have hfin : (⟨j, Nat.lt_trans hj hk⟩ : Fin cyc.length) = ⟨k, hk'⟩ :=
              (List.nodup_iff_injective_getElem.mp hnodup) hEq
            have := Fin.mk.inj hfin; omega
          have hne_w : cyc[j]'(Nat.lt_trans hj hk) ≠ w := fun hEq => by
            have hfin : (⟨j, Nat.lt_trans hj hk⟩ : Fin cyc.length) = ⟨k + 1, hk⟩ :=
              (List.nodup_iff_injective_getElem.mp hnodup) hEq
            have := Fin.mk.inj hfin; omega
          rw [swapLabels_other _ hne_u hne_w]
          exact hdone_k j hjlt
      · change swapLabels sk u w w = none; rw [swapLabels_right, hvac_k]
      · intro j hj hgt
        have hne_u : cyc[j]'hj ≠ u := fun hEq => by
          have hfin : (⟨j, hj⟩ : Fin cyc.length) = ⟨k, hk'⟩ :=
            (List.nodup_iff_injective_getElem.mp hnodup) hEq
          have := Fin.mk.inj hfin; omega
        have hne_w : cyc[j]'hj ≠ w := fun hEq => by
          have hfin : (⟨j, hj⟩ : Fin cyc.length) = ⟨k + 1, hk⟩ :=
            (List.nodup_iff_injective_getElem.mp hnodup) hEq
          have := Fin.mk.inj hfin; omega
        rw [swapLabels_other _ hne_u hne_w]
        exact hrest_k j hj (Nat.lt_trans (Nat.lt_succ_self k) hgt)
      · intro v hv
        have hne_u : v ≠ u := fun h => hv (h ▸ List.getElem_mem hk')
        have hne_w : v ≠ w := fun h => hv (h ▸ List.getElem_mem hk)
        rw [swapLabels_other _ hne_u hne_w]
        exact hout_k v hv
  have hlast : cyc.length - 1 < cyc.length := by omega
  obtain ⟨s', hreach, hdone, hvac_last, _, hout⟩ := hpref (cyc.length - 1) hlast
  refine ⟨s', hreach, ?_, hout⟩
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  by_cases hjlast : j < cyc.length - 1
  · exact hdone j hjlast
  · have hj_eq : j = cyc.length - 1 := by omega
    subst hj_eq
    rw [hvac_last]
    have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
      have h1 : cyc.length - 1 + 1 = cyc.length := by omega
      rw [h1, Nat.mod_self]
    have hst := hstep_lbl (cyc.length - 1) hlast
    have h0 : s (cyc[(cyc.length - 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = none := by
      simpa [hmod] using hstart_none
    exact hst.symm.trans h0 |>.symm

/-- Extract a simple discrepancy cycle from any mismatched state with matching quotas. -/
private theorem exists_discrepancy_cycle
    (s t : Labels (Vertex m) (Fin m)) (hs : Supported s) (ht : Supported t)
    (hquota : ∀ c : Fin m, tileQuota s c = tileQuota t c)
    (hvac : vacCount s = vacCount t)
    (hne : s ≠ t) :
    ∃ cyc : List (Vertex m), 2 ≤ cyc.length ∧ cyc.Nodup ∧
      (∀ v ∈ cyc, s v ≠ t v) ∧
      (∀ (p : ℕ) (hp : p < cyc.length),
        s (cyc[(p + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = t (cyc[p]'hp)) := by
  classical
  -- First, for every optional label o, #{v | s v = o} = #{v | t v = o}!
  have hcount_eq : ∀ o : Option (Fin m),
      (Finset.univ.filter (fun v : Vertex m => s v = o)).card =
      (Finset.univ.filter (fun v : Vertex m => t v = o)).card := by
    intro o
    cases o with
    | some c => exact hquota c
    | none =>
      have hs0 : s ∅ = none := supported_empty hs
      have ht0 : t ∅ = none := supported_empty ht
      have hs_eq : Finset.univ.filter (fun v : Vertex m => s v = none) =
          insert ∅ (Finset.univ.filter (fun v : Vertex m => v.Nonempty ∧ s v = none)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hv : v = ∅
        · subst hv; simp [hs0]
        · simp [hv, Finset.ne_empty_iff_nonempty.mp hv]
      have ht_eq : Finset.univ.filter (fun v : Vertex m => t v = none) =
          insert ∅ (Finset.univ.filter (fun v : Vertex m => v.Nonempty ∧ t v = none)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hv : v = ∅
        · subst hv; simp [ht0]
        · simp [hv, Finset.ne_empty_iff_nonempty.mp hv]
      rw [hs_eq, ht_eq,
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp)]
      exact congrArg (· + 1) hvac
  -- Hence every mismatched cell v (s v ≠ t v) has a mismatched successor w with s w = t v!
  have hnext : ∀ v : Vertex m, s v ≠ t v → ∃ w : Vertex m, s w = t v ∧ s w ≠ t w := by
    intro v hv
    let o := t v
    let A := Finset.univ.filter (fun u : Vertex m => s u = o ∧ t u ≠ o)
    let B := Finset.univ.filter (fun u : Vertex m => t u = o ∧ s u ≠ o)
    let C := Finset.univ.filter (fun u : Vertex m => s u = o ∧ t u = o)
    have hSA : Finset.univ.filter (fun u : Vertex m => s u = o) = A ∪ C := by
      ext u; simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases htu : t u = o <;> simp [htu]
    have hTB : Finset.univ.filter (fun u : Vertex m => t u = o) = B ∪ C := by
      ext u; simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hsu : s u = o <;> simp [hsu]
    have hdisjA : Disjoint A C := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1.2 h2.2)
    have hdisjB : Disjoint B C := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1.2 h2.1)
    have hAB : A.card = B.card := by
      have hc := hcount_eq o
      rw [hSA, hTB, Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjB] at hc
      omega
    have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hv⟩
    have hApos : 0 < A.card := by rw [hAB]; exact Finset.card_pos.mpr ⟨v, hvB⟩
    obtain ⟨w, hwA⟩ := Finset.card_pos.mp hApos
    have hw := (Finset.mem_filter.mp hwA).2
    exact ⟨w, hw.1, fun hEq => hw.2 (hEq.symm.trans hw.1)⟩
  -- Pick a starting mismatched cell v₀ and follow `step` until first repeat!
  have hex0 : ∃ v : Vertex m, s v ≠ t v := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨v₀, hv₀⟩ := hex0
  let nextFn : { v : Vertex m // s v ≠ t v } → { v : Vertex m // s v ≠ t v } :=
    fun ⟨v, hv⟩ => ⟨Classical.choose (hnext v hv), (Classical.choose_spec (hnext v hv)).2⟩
  have hnext_lbl : ∀ x : { v : Vertex m // s v ≠ t v }, s (nextFn x).1 = t x.1 :=
    fun ⟨v, hv⟩ => (Classical.choose_spec (hnext v hv)).1
  let seq : ℕ → { v : Vertex m // s v ≠ t v } := fun n => nextFn^[n] ⟨v₀, hv₀⟩
  have hseq_step : ∀ n : ℕ, s (seq (n + 1)).1 = t (seq n).1 := by
    intro n; simp only [seq, Function.iterate_succ_apply']; exact hnext_lbl (seq n)
  -- By pigeonhole on Fintype { v // s v ≠ t v }, seq repeats!
  have hrep : ∃ i j : ℕ, i < j ∧ seq i = seq j := by
    by_contra h
    push Not at h
    have hinj : Function.Injective seq := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact (h a b hlt hab).elim
      · rfl
      · exact (h b a hgt hab.symm).elim
    exact absurd (Finite.of_injective seq hinj) Infinite.not_finite
  -- Take minimal j with ∃ i < j, seq i = seq j!
  let P : ℕ → Prop := fun j => ∃ i < j, seq i = seq j
  have hP : ∃ j, P j := by obtain ⟨i, j, hij, hEq⟩ := hrep; exact ⟨j, i, hij, hEq⟩
  let j₀ := Nat.find hP
  have hj₀_spec : ∃ i < j₀, seq i = seq j₀ := Nat.find_spec hP
  have hj₀_min : ∀ j' < j₀, ∀ i' < j', seq i' ≠ seq j' := fun j' hj' i' hi' hEq =>
    Nat.find_min hP hj' ⟨i', hi', hEq⟩
  obtain ⟨i₀, hi₀_lt, hseq_eq⟩ := hj₀_spec
  let len := j₀ - i₀
  have hlen_ge_2 : 2 ≤ len := by
    have hpos : 1 ≤ len := by omega
    by_contra hlt2
    have hlen1 : len = 1 := by omega
    have hj_eq : j₀ = i₀ + 1 := by omega
    have h1 := hseq_step i₀
    rw [← hj_eq, ← hseq_eq] at h1
    exact (seq i₀).2 h1
  let cyc : List (Vertex m) := (List.range len).map (fun p => (seq (i₀ + p)).1)
  have hcyc_len : cyc.length = len := by simp [cyc]
  have hcyc_get : ∀ (p : ℕ) (hp : p < cyc.length), cyc[p]'hp = (seq (i₀ + p)).1 := by
    intro p hp; simp [cyc]
  refine ⟨cyc, by omega, ?_, ?_, ?_⟩
  · -- Nodup: all seq (i₀ + p) for 0 ≤ p < len are distinct by minimality of j₀!
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    apply Fin.ext
    dsimp only at hEq ⊢
    rw [hcyc_get a ha, hcyc_get b hb] at hEq
    have hseqEq : seq (i₀ + a) = seq (i₀ + b) := Subtype.ext hEq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hj₀_min (i₀ + b) (by omega) (i₀ + a) (by omega) hseqEq).elim
    · rfl
    · exact (hj₀_min (i₀ + a) (by omega) (i₀ + b) (by omega) hseqEq.symm).elim
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [hcyc_get p hp]
    exact (seq (i₀ + p)).2
  · intro p hp
    rw [hcyc_get ((p + 1) % cyc.length) (Nat.mod_lt _ (by omega)), hcyc_get p hp]
    by_cases hlast : p + 1 < cyc.length
    · rw [Nat.mod_eq_of_lt hlast, ← Nat.add_assoc]
      exact hseq_step (i₀ + p)
    · have hp_eq : p + 1 = len := by omega
      have hmod : (p + 1) % cyc.length = 0 := by rw [hcyc_len, hp_eq, Nat.mod_self]
      rw [hmod, Nat.add_zero]
      have hidx : i₀ + p + 1 = j₀ := by omega
      have h1 := hseq_step (i₀ + p)
      rw [hidx, ← hseq_eq] at h1
      exact h1

/-- Rotate a cycle list by `k` steps preserving length, nodup, membership, and cyclic labels. -/
private theorem rotate_cycle {α : Type*} (l : List α) (k : ℕ) :
    (l.rotate k).length = l.length ∧
    (l.Nodup → (l.rotate k).Nodup) ∧
    (∀ x, x ∈ l.rotate k ↔ x ∈ l) ∧
    (∀ (p : ℕ) (hp : p < (l.rotate k).length),
      (l.rotate k)[p]'hp = l[(p + k) % l.length]'(Nat.mod_lt _ (by rw [List.length_rotate] at hp; omega))) := by
  refine ⟨List.length_rotate l k, fun h => List.nodup_rotate.mpr h, fun x => List.mem_rotate, ?_⟩
  intro p hp
  rw [List.getElem_rotate]

/-- Complete constructive sliding-tile connectivity theorem under the improved threshold
`h >= max r_c + 3` (`tiles_connected_of_gap_ge_three`)! -/
theorem tiles_connected_of_gap_ge_three
    (s t : Labels (Vertex m) (Fin m)) (hs : Supported s) (ht : Supported t)
    (hquota : ∀ c : Fin m, tileQuota s c = tileQuota t c)
    (hvac : vacCount s = vacCount t)
    (hgap : ∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s) :
    TileReach ∅ s t := by
  classical
  let diff (f : Labels (Vertex m) (Fin m)) : ℕ :=
    (Finset.univ.filter (fun v : Vertex m => f v ≠ t v)).card
  suffices ∀ d : ℕ, ∀ s : Labels (Vertex m) (Fin m),
      Supported s →
      (∀ c : Fin m, tileQuota s c = tileQuota t c) →
      vacCount s = vacCount t →
      (∀ c : Fin m, tileQuota s c + 3 ≤ vacCount s) →
      diff s ≤ d → TileReach ∅ s t by
    exact this (diff s) s hs hquota hvac hgap le_rfl
  intro d
  induction d with
  | zero =>
    intro s _ _ _ _ hle
    have hEq : s = t := by
      funext v
      by_contra hne
      have hv : v ∈ Finset.univ.filter (fun u : Vertex m => s u ≠ t u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos := Finset.card_pos.mpr ⟨v, hv⟩
      change (Finset.univ.filter (fun u : Vertex m => s u ≠ t u)).card ≤ 0 at hle
      omega
    rw [hEq]
  | succ d ih =>
    intro s hs hquota hvac hgap hle
    by_cases hst : s = t
    · rw [hst]
    obtain ⟨cyc, hlen, hnodup, hmismatch, hstep_lbl⟩ :=
      exists_discrepancy_cycle s t hs ht hquota hvac hst
    -- Helper: once we reach s' agreeing with t on cyc and with s outside cyc, diff strictly drops!
    have hfinish : ∀ s' : Labels (Vertex m) (Fin m), TileReach ∅ s s' →
        (∀ v ∈ cyc, s' v = t v) → (∀ v, v ∉ cyc → s' v = s v) → TileReach ∅ s t := by
      intro s' hreach hmatch hout
      have hsub : Finset.univ.filter (fun v : Vertex m => s' v ≠ t v) ⊆
          (Finset.univ.filter (fun v : Vertex m => s v ≠ t v)).erase (cyc[0]'(by omega)) := by
        intro v hv
        have hne' : s' v ≠ t v := (Finset.mem_filter.mp hv).2
        have hv_not_cyc : v ∉ cyc := fun hmem => hne' (hmatch v hmem)
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun h => hv_not_cyc (h ▸ List.getElem_mem (by omega)), Finset.mem_univ _,
          by rwa [← hout v hv_not_cyc]⟩
      have hv0_in : cyc[0]'(by omega) ∈ Finset.univ.filter (fun v : Vertex m => s v ≠ t v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmismatch _ (List.getElem_mem (by omega))⟩
      have hdiff_le : diff s' ≤ d := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv0_in] at h1
        change diff s' ≤ diff s - 1 at h1
        have hpos := Finset.card_pos.mpr ⟨_, hv0_in⟩
        change 0 < diff s at hpos
        omega
      have hs' : Supported s' := tileReach_supported hs hreach
      have hq' : ∀ c, tileQuota s' c = tileQuota t c := fun c =>
        (tileReach_tileQuota hreach c).trans (hquota c)
      have hv' : vacCount s' = vacCount t := (tileReach_vacCount hs hreach).trans hvac
      have hg' : ∀ c, tileQuota s' c + 3 ≤ vacCount s' := fun c => by
        rw [tileReach_tileQuota hreach c, tileReach_vacCount hs hreach]; exact hgap c
      exact hreach.trans (ih s' hs' hq' hv' hg' hdiff_le)
    -- Case 1: Some cell in cyc is vacant (s (cyc[k]) = none)!
    by_cases hhas_vac : ∃ (k : ℕ) (hk : k < cyc.length), s (cyc[k]'hk) = none
    · obtain ⟨k, hk, hvac_k⟩ := hhas_vac
      let rcyc := cyc.rotate k
      obtain ⟨hrlen, hrnodup, hrmem, hrget⟩ := rotate_cycle cyc k
      have hrlen' : rcyc.length = cyc.length := hrlen
      have hrlen2 : 2 ≤ rcyc.length := by omega
      have hrstep : ∀ (p : ℕ) (hp : p < rcyc.length),
          s (rcyc[(p + 1) % rcyc.length]'(Nat.mod_lt _ (by omega))) = t (rcyc[p]'hp) := by
        intro p hp
        rw [hrget ((p + 1) % rcyc.length) (Nat.mod_lt _ (by omega)), hrget p hp]
        have hmod1 : ((p + 1) % rcyc.length + k) % cyc.length = ((p + k) % cyc.length + 1) % cyc.length := by
          rw [hrlen, Nat.mod_add_mod, Nat.add_right_comm p 1 k, Nat.mod_add_mod]
        have hst := hstep_lbl ((p + k) % cyc.length) (Nat.mod_lt _ (by omega))
        simpa [hmod1] using hst
      have hrstart : s (rcyc[0]'(by omega)) = none := by
        rw [hrget 0 (by omega)]
        simpa [Nat.mod_eq_of_lt hk] using hvac_k
      obtain ⟨s', hreach, hmatch, hout⟩ :=
        resolve_vacancy_cycle s t hs ht hgap rcyc hrlen2 (hrnodup hnodup) hrstep hrstart
      exact hfinish s' hreach (fun v hv => hmatch v ((hrmem v).mpr hv))
        (fun v hv => hout v (fun h => hv ((hrmem v).mp h)))
    · -- Case 2: Every cell in cyc is occupied by a color!
      push Not at hhas_vac
      -- Helper: given an external vacancy B (B ∉ cyc, s_cur B = none) accepting color c₀ at cyc_rot[0],
      -- resolve cyc_rot in-place restoring B to none and leaving all other external cells fixed!
      have hresolve_with_ext : ∀ (s₁ : Labels (Vertex m) (Fin m)) (k : ℕ) (hk : k < cyc.length)
          (B : Vertex m),
          Supported s₁ →
          (∀ c : Fin m, tileQuota s₁ c + 3 ≤ vacCount s₁) →
          (∀ v ∈ cyc, s₁ v = s v) →
          B ∉ cyc → s₁ B = none → Allows B (s₁ (cyc[k]'hk)) →
          ∃ s₂ : Labels (Vertex m) (Fin m), TileReach ∅ s₁ s₂ ∧
            (∀ v ∈ cyc, s₂ v = t v) ∧
            (∀ v, v ∉ cyc → s₂ v = s₁ v) := by
        intro s₁ k hk B hs₁ hgap₁ hagree_cyc hB_not hB_vac hB_allows
        let rcyc := cyc.rotate k
        obtain ⟨hrlen, hrnodup, hrmem, hrget⟩ := rotate_cycle cyc k
        have hrlen' : rcyc.length = cyc.length := hrlen
        have hrlen2 : 2 ≤ rcyc.length := by omega
        let v0 := rcyc[0]'(by omega)
        have hv0_eq : v0 = cyc[k]'hk := by
          dsimp only [v0]; rw [hrget 0 (by omega)]; simp [Nat.mod_eq_of_lt hk]
        have hB_ne_v0 : B ≠ v0 := fun h => hB_not (h ▸ hv0_eq ▸ List.getElem_mem hk)
        -- Step A: swap (B, v0) so v0 becomes vacant and B holds s₁ v0 (= s (cyc[k]))!
        let s₁' := swapLabels s₁ B v0
        have hswapA : TileReach ∅ s₁ s₁' :=
          swap_any_eligible_of_gap_ge_three s₁ hs₁ hgap₁ B v0
            (by rw [hB_vac]; trivial) (hv0_eq.symm ▸ hB_allows)
        have hs₁' : Supported s₁' := tileReach_supported hs₁ hswapA
        have hgap₁' : ∀ c : Fin m, tileQuota s₁' c + 3 ≤ vacCount s₁' := fun c => by
          rw [tileReach_tileQuota hswapA c, tileReach_vacCount hs₁ hswapA]; exact hgap₁ c
        -- Step B: Define auxiliary target t' agreeing with t on rcyc[0..L-2], and none at rcyc[L-1]!
        let vLast := rcyc[rcyc.length - 1]'(by omega)
        let t' : Labels (Vertex m) (Fin m) := fun v => if v = vLast then none else t v
        have ht' : Supported t' := by
          intro U c hU; dsimp only [t'] at hU; split_ifs at hU
          · exact ht U c hU
        have hrstep' : ∀ (p : ℕ) (hp : p < rcyc.length),
            s₁' (rcyc[(p + 1) % rcyc.length]'(Nat.mod_lt _ (by omega))) = t' (rcyc[p]'hp) := by
          intro p hp
          dsimp only [t']
          have hmod1 : ((p + 1) % rcyc.length + k) % cyc.length = ((p + k) % cyc.length + 1) % cyc.length := by
            rw [hrlen, Nat.mod_add_mod, Nat.add_right_comm p 1 k, Nat.mod_add_mod]
          by_cases hplast : p = rcyc.length - 1
          · have hvL : rcyc[p]'hp = vLast := by simp [vLast, hplast]
            rw [ite_eq_left hvL]
            have hmod0 : (p + 1) % rcyc.length = 0 := by
              have : p + 1 = rcyc.length := by omega
              rw [this, Nat.mod_self]
            have hv0' : rcyc[(p + 1) % rcyc.length]'(Nat.mod_lt _ (by omega)) = v0 := by
              simp [v0, hmod0]
            rw [hv0']; dsimp only [s₁']; rw [swapLabels_right, hB_vac]
          · have hne_last : rcyc[p]'hp ≠ vLast := fun hEq => by
              have hfin : (⟨p, hp⟩ : Fin rcyc.length) = ⟨rcyc.length - 1, by omega⟩ :=
                (List.nodup_iff_injective_getElem.mp (hrnodup hnodup)) hEq
              have := Fin.mk.inj hfin; omega
            rw [ite_eq_right hne_last]
            have hmod_lt : (p + 1) % rcyc.length = p + 1 := Nat.mod_eq_of_lt (by omega)
            have hne_B : rcyc[(p + 1) % rcyc.length]'(Nat.mod_lt _ (by omega)) ≠ B := fun h =>
              hB_not ((hrmem _).mp (h ▸ List.getElem_mem _))
            have hne_v0 : rcyc[(p + 1) % rcyc.length]'(Nat.mod_lt _ (by omega)) ≠ v0 := fun hEq => by
              have hfin : (⟨(p + 1) % rcyc.length, Nat.mod_lt _ (by omega)⟩ : Fin rcyc.length) = ⟨0, by omega⟩ :=
                (List.nodup_iff_injective_getElem.mp (hrnodup hnodup)) hEq
              have := Fin.mk.inj hfin; omega
            dsimp only [s₁']
            rw [swapLabels_other _ hne_B hne_v0,
              hagree_cyc _ ((hrmem _).mp (List.getElem_mem _)),
              hrget ((p + 1) % rcyc.length) (Nat.mod_lt _ (by omega)), hrget p hp]
            have hst := hstep_lbl ((p + k) % cyc.length) (Nat.mod_lt _ (by omega))
            simpa [hmod1] using hst
        have hs₁'_v0 : s₁' v0 = none := by dsimp only [s₁']; rw [swapLabels_right, hB_vac]
        obtain ⟨s₂', hreachB, hmatchB, houtB⟩ :=
          resolve_vacancy_cycle s₁' t' hs₁' ht' hgap₁' rcyc hrlen2 (hrnodup hnodup) hrstep' hs₁'_v0
        -- Step C: swap (vLast, B) to restore B to none and place s₁ v0 = t vLast into vLast!
        have hs₂'_sup : Supported s₂' := tileReach_supported hs₁' hreachB
        have hgap₂' : ∀ c : Fin m, tileQuota s₂' c + 3 ≤ vacCount s₂' := fun c => by
          rw [tileReach_tileQuota hreachB c, tileReach_vacCount hs₁' hreachB]; exact hgap₁' c
        have hs₂'_vLast : s₂' vLast = none := by
          rw [hmatchB vLast (List.getElem_mem _)]; simp [t']
        have hs₂'_B : s₂' B = s₁ v0 := by
          rw [houtB B (fun h => hB_not ((hrmem B).mp h))]; dsimp only [s₁']; rw [swapLabels_left]
        have hs₁v0_eq_tvLast : s₁ v0 = t vLast := by
          rw [hagree_cyc v0 ((hrmem v0).mp (List.getElem_mem _))]
          dsimp only [v0, vLast]
          rw [hrget 0 (by omega), hrget (rcyc.length - 1) (by omega)]
          have hmod_last : (cyc.length - 1 + k + 1) % cyc.length = k % cyc.length := by
            have h1 : cyc.length - 1 + k + 1 = cyc.length + k := by omega
            rw [h1, Nat.add_mod_left]
          have hst := hstep_lbl ((cyc.length - 1 + k) % cyc.length) (Nat.mod_lt _ (by omega))
          simp only [Nat.mod_add_mod, hmod_last] at hst
          simpa [hrlen'] using hst
        have hallow_vLast : Allows vLast (s₂' B) := by
          rw [hs₂'_B, hs₁v0_eq_tvLast]
          cases h : t vLast with | none => trivial | some c => exact ht vLast c h
        have hswapC : TileReach ∅ s₂' (swapLabels s₂' vLast B) :=
          swap_any_eligible_of_gap_ge_three s₂' hs₂'_sup hgap₂' vLast B
            (by rw [hs₂'_vLast]; trivial) hallow_vLast
        refine ⟨swapLabels s₂' vLast B, hswapA.trans (hreachB.trans hswapC), ?_, ?_⟩
        · intro v hv
          have hv' : v ∈ rcyc := (hrmem v).mpr hv
          by_cases hvL : v = vLast
          · subst v; rw [swapLabels_left, hs₂'_B, hs₁v0_eq_tvLast]
          · have hvB : v ≠ B := fun h => hB_not (h ▸ hv)
            rw [swapLabels_other _ hvL hvB, hmatchB v hv']
            simp [t', hvL]
        · intro v hv
          have hv' : v ∉ rcyc := fun h => hv ((hrmem v).mp h)
          by_cases hvB : v = B
          · subst v; rw [swapLabels_right, hs₂'_vLast, hB_vac]
          · have hvL : v ≠ vLast := fun h => hv' (h ▸ List.getElem_mem _)
            have hv0 : v ≠ v0 := fun h => hv' (h ▸ List.getElem_mem _)
            rw [swapLabels_other _ hvL hvB, houtB v hv']; dsimp only [s₁']; rw [swapLabels_other _ hvB hv0]
      -- Subcase 2a: Some external vacancy B already accepts some cycle color s (cyc[k])!
      by_cases hex_B : ∃ (B : Vertex m) (k : ℕ) (hk : k < cyc.length),
          B.Nonempty ∧ s B = none ∧ Allows B (s (cyc[k]'hk))
      · obtain ⟨B, k, hk, _, hBvac, hBallows⟩ := hex_B
        have hBnot : B ∉ cyc := fun hmem => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
          exact hhas_vac j hj hBvac
        obtain ⟨s₂, hreach, hmatch, hout⟩ :=
          hresolve_with_ext s k hk B hs hgap (fun _ _ => rfl) hBnot hBvac hBallows
        exact hfinish s₂ hreach hmatch hout
      · -- Subcase 2b: NO vacancy accepts any cycle color! Use refill_candidate for c₀ = s (cyc[0])!
        push Not at hex_B
        cases hc0 : s (cyc[0]'(by omega)) with
        | none => exact (hhas_vac 0 (by omega) hc0).elim
        | some c₀ =>
          let blanks := Finset.univ.filter (fun B : Vertex m => B.Nonempty ∧ s B = none)
          have hno_c0 : ∀ B ∈ blanks, c₀ ∉ B := by
            intro B hB hc0B
            have hB := (Finset.mem_filter.mp hB).2
            exact hex_B B 0 (by omega) hB.1 hB.2 (by rw [hc0]; exact hc0B)
          let bad := Finset.univ.filter (fun W : Vertex m => s W = some c₀)
          have hbad_lt : bad.card < blanks.card := by
            change tileQuota s c₀ < vacCount s
            have := hgap c₀; omega
          obtain ⟨B, hB_mem, hW_not_bad⟩ := refill_candidate c₀ blanks bad hno_c0 hbad_lt
          let W := insert c₀ B
          have hB_spec := (Finset.mem_filter.mp hB_mem).2
          have hB_not_cyc : B ∉ cyc := fun hmem => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
            exact hhas_vac j hj hB_spec.2
          cases hWval : s W with
          | none =>
            have hW_in_blanks : W ∈ blanks := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨c₀, Finset.mem_insert_self c₀ B⟩, hWval⟩
            exact (hno_c0 W hW_in_blanks (Finset.mem_insert_self c₀ B)).elim
          | some d =>
            have hdc0 : d ≠ c₀ := fun hEq => by
              subst hEq; exact hW_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWval⟩)
            have hdB : d ∈ B := by
              rcases Finset.mem_insert.mp (hs W d hWval) with rfl | hdB
              · exact (hdc0 rfl).elim
              · exact hdB
            -- Crucially, W ∉ cyc because d ∈ B would mean B accepts cycle color d!
            have hW_not_cyc : W ∉ cyc := fun hmem => by
              obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
              exact hex_B B j hj hB_spec.1 hB_spec.2 (by
                have h1 : s (cyc[j]'hj) = some d := by rw [hEq]; exact hWval
                rw [h1]; exact hdB)
            -- Preparatory slide: move d from W to B, creating external vacancy W containing c₀!
            let s₁ := swapLabels s W B
            have hprep : RestrictedSlide ∅ s s₁ :=
              ⟨W, B, d, by simp, by simp, cubical_symm (cubical_of_insert (hno_c0 B hB_mem)),
                hWval, hB_spec.2, hdB, rfl⟩
            have hs₁ : Supported s₁ := restrictedSlide_supported hs hprep
            have hgap₁ : ∀ c : Fin m, tileQuota s₁ c + 3 ≤ vacCount s₁ := fun c => by
              rw [restrictedSlide_tileQuota hprep c, restrictedSlide_vacCount hs hprep]; exact hgap c
            have hagree_cyc : ∀ v ∈ cyc, s₁ v = s v := fun v hv =>
              swapLabels_other s (fun h => hW_not_cyc (h ▸ hv)) (fun h => hB_not_cyc (h ▸ hv))
            have hs₁W : s₁ W = none := by dsimp only [s₁]; rw [swapLabels_left, hB_spec.2]
            have hW_allows : Allows W (s₁ (cyc[0]'(by omega))) := by
              rw [hagree_cyc _ (List.getElem_mem _), hc0]; exact Finset.mem_insert_self c₀ B
            obtain ⟨s₂, hreach_cyc, hmatch_cyc, hout_cyc⟩ :=
              hresolve_with_ext s₁ 0 (by omega) W hs₁ hgap₁ hagree_cyc hW_not_cyc hs₁W hW_allows
            -- Undo preparatory slide: move d from B back to W!
            have hs₂B : s₂ B = some d := by
              rw [hout_cyc B hB_not_cyc]; dsimp only [s₁]; rw [swapLabels_right, hWval]
            have hs₂W : s₂ W = none := by rw [hout_cyc W hW_not_cyc, hs₁W]
            have hundo : RestrictedSlide ∅ s₂ (swapLabels s₂ B W) :=
              ⟨B, W, d, by simp, by simp, cubical_of_insert (hno_c0 B hB_mem),
                hs₂B, hs₂W, Finset.mem_insert_of_mem hdB, rfl⟩
            have htotal : TileReach ∅ s (swapLabels s₂ B W) :=
              (Relation.ReflTransGen.single hprep).trans (hreach_cyc.tail hundo)
            refine hfinish (swapLabels s₂ B W) htotal ?_ ?_
            · intro v hv
              rw [swapLabels_other s₂ (fun h => hB_not_cyc (by rw [← h]; exact hv))
                (fun h => hW_not_cyc (by rw [← h]; exact hv))]
              exact hmatch_cyc v hv
            · intro v hv
              by_cases hvB : v = B
              · subst v; rw [swapLabels_left, hs₂W, hB_spec.2]
              by_cases hvW : v = W
              · subst v; rw [swapLabels_right, hs₂B, hWval]
              rw [swapLabels_other _ hvB hvW, hout_cyc v hv]; dsimp only [s₁]
              rw [swapLabels_other _ hvW hvB]

end Quotas

/-! ### Section 3: Bridge between `Labels` and `UpperAssign`, and the two small `Q_3` puzzles -/

/-- Embed `UpperAssign m` into `Labels (Vertex m) (Fin m)` by assigning `∅ ↦ none`. -/
def toLabels {m : ℕ} (g : UpperAssign m) : Labels (Vertex m) (Fin m) :=
  fun v => if hv : v.Nonempty then g.1 ⟨v, hv⟩ else none

theorem toLabels_supported {m : ℕ} (g : UpperAssign m) : Supported (toLabels g) := by
  intro U c hU
  dsimp only [toLabels] at hU
  split_ifs at hU with hne
  exact g.2 ⟨U, hne⟩ c hU

theorem toLabels_injective {m : ℕ} : Function.Injective (@toLabels m) := by
  intro g₁ g₂ hEq
  apply Subtype.ext
  funext ⟨v, hv⟩
  have := congrFun hEq v
  simpa [toLabels, hv] using this

/-- Convert a supported label function back into `UpperAssign m`. -/
def ofLabels {m : ℕ} (s : Labels (Vertex m) (Fin m)) (hs : Supported s) : UpperAssign m :=
  ⟨fun v => s v.1, fun v c hc => hs v.1 c hc⟩

theorem toLabels_ofLabels {m : ℕ} (s : Labels (Vertex m) (Fin m)) (hs : Supported s) :
    toLabels (ofLabels s hs) = s := by
  funext v
  dsimp only [toLabels, ofLabels]
  split_ifs with hv
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hv]
    exact (supported_empty hs).symm

theorem ofLabels_toLabels {m : ℕ} (g : UpperAssign m) :
    ofLabels (toLabels g) (toLabels_supported g) = g :=
  toLabels_injective (toLabels_ofLabels _ _)

theorem tileReach_to_tileReachable {m : ℕ} {g₁ g₂ : UpperAssign m}
    (hreach : TileReach ∅ (toLabels g₁) (toLabels g₂)) :
    TileReachable g₁ g₂ := by
  suffices ∀ s₁ s₂ : Labels (Vertex m) (Fin m),
      (hs₁ : Supported s₁) → (hs₂ : Supported s₂) →
      TileReach ∅ s₁ s₂ → TileReachable (ofLabels s₁ hs₁) (ofLabels s₂ hs₂) by
    have h := this (toLabels g₁) (toLabels g₂) (toLabels_supported g₁) (toLabels_supported g₂) hreach
    rwa [ofLabels_toLabels, ofLabels_toLabels] at h
  intro s₁ s₂ hs₁ _ hpath
  induction hpath with
  | refl => exact .refl
  | @tail mid dst init step ih =>
    have hmid : Supported mid := tileReach_supported hs₁ init
    have hdst : Supported dst := restrictedSlide_supported hmid step
    refine (ih hmid).tail ?_
    obtain ⟨X, Y, c, _, _, hadj, hcol, hemp, hfits, rfl⟩ := step
    have hXne : X.Nonempty := ⟨c, hmid X c hcol⟩
    have hYne : Y.Nonempty := ⟨c, hfits⟩
    have hd : ∃ d : Fin m, Y = flip X d := by
      rcases hadj with ⟨d, hdX, rfl⟩ | ⟨d, hdY, rfl⟩
      · exact ⟨d, by ext i; by_cases h : i = d <;> simp [h, mem_flip, hdX]⟩
      · exact ⟨d, by ext i; by_cases h : i = d <;> simp [h, mem_flip, hdY]⟩
    obtain ⟨d, hdEq⟩ := hd
    refine ⟨⟨X, hXne⟩, ⟨Y, hYne⟩, c, d, hdEq, hcol, hemp, hfits, ?_, ?_, ?_⟩
    · change swapLabels mid X Y X = none; rw [swapLabels_left, hemp]
    · change swapLabels mid X Y Y = some c; rw [swapLabels_right, hcol]
    · intro Z hZX hZY
      exact swapLabels_other mid (fun h => hZX (Subtype.ext h)) (fun h => hZY (Subtype.ext h))

theorem tileQuota_toLabels {m : ℕ} (g : UpperAssign m) (c : Fin m) :
    tileQuota (toLabels g) c =
      (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some c).card := by
  classical
  unfold tileQuota
  refine Finset.card_bij (fun v hv => ⟨v, by
      have hval := (Finset.mem_filter.mp hv).2
      exact ⟨c, toLabels_supported g v c hval⟩⟩) ?_ ?_ ?_
  · intro v hv
    have hval := (Finset.mem_filter.mp hv).2
    have hne : v.Nonempty := ⟨c, toLabels_supported g v c hval⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [toLabels, hne] using hval
  · intro u _ v _ h; exact congrArg Subtype.val h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
    simp [toLabels, v.2, hv]

theorem vacCount_toLabels {m : ℕ} (g : UpperAssign m) :
    vacCount (toLabels g) =
      (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = none).card := by
  classical
  unfold vacCount
  refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
  · intro v hv
    have h := (Finset.mem_filter.mp hv).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [toLabels, h.1] using h.2
  · intro u _ v _ h; exact congrArg Subtype.val h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, ?_⟩, Subtype.ext rfl⟩
    simp [toLabels, v.2, hv]

private theorem eq_of_tileQuota_eq_one {m : ℕ} {f : Labels (Vertex m) (Fin m)} {c : Fin m}
    (hq : tileQuota f c = 1) {U W : Vertex m} (hU : f U = some c) (hW : f W = some c) :
    U = W := by
  classical
  have hle : (Finset.univ.filter (fun V : Vertex m => f V = some c)).card ≤ 1 := by
    unfold tileQuota at hq; omega
  exact Finset.card_le_one.mp hle
    U (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩)
    W (Finset.mem_filter.mpr ⟨Finset.mem_univ W, hW⟩)

private lemma vertex3_ext {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {U V : Vertex 3} (ha : a ∈ U ↔ a ∈ V) (hb : b ∈ U ↔ b ∈ V) (hc : c ∈ U ↔ c ∈ V) :
    U = V := by
  ext i
  have hall : i = a ∨ i = b ∨ i = c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp_all
  rcases hall with rfl | rfl | rfl <;> assumption

/-- Helper for `Q_3`: slide 2 identical tiles of color `c` on the 4-cycle
`{c} -- {c, a} -- {c, a, b} -- {c, b} -- {c}` (with all other cells outside that 4-cycle fixed
and no foreign tiles inside the 4-cycle) to the canonical positions `{c}` and `{c, a}`! -/
private theorem place_two_tiles_on_4cycle
    (s : Labels (Vertex 3) (Fin 3)) (hs : Supported s)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hqc : tileQuota s c = 2)
    (hfree : ∀ W : Vertex 3, c ∈ W → s W = none ∨ s W = some c) :
    ∃ s' : Labels (Vertex 3) (Fin 3), TileReach ∅ s s' ∧
      s' {c} = some c ∧ s' {c, a} = some c ∧
      s' {c, b} = none ∧ s' {c, a, b} = none ∧
      (∀ W : Vertex 3, c ∉ W → s' W = s W) := by
  classical
  let v0 : Vertex 3 := {c}
  let v1 : Vertex 3 := {c, a}
  let v2 : Vertex 3 := {c, a, b}
  let v3 : Vertex 3 := {c, b}
  have hv0c : c ∈ v0 := by simp [v0]
  have hv1c : c ∈ v1 := by simp [v1]
  have hv2c : c ∈ v2 := by simp [v2]
  have hv3c : c ∈ v3 := by simp [v3]
  have hne01 : v0 ≠ v1 := fun h => by have : a ∈ v0 := h ▸ (by simp [v1] : a ∈ v1); simp [v0, hac] at this
  have hne02 : v0 ≠ v2 := fun h => by have : a ∈ v0 := h ▸ (by simp [v2] : a ∈ v2); simp [v0, hac] at this
  have hne03 : v0 ≠ v3 := fun h => by have : b ∈ v0 := h ▸ (by simp [v3] : b ∈ v3); simp [v0, hbc] at this
  have hne12 : v1 ≠ v2 := fun h => by
    have hb1 : b ∈ v1 := h ▸ (by simp [v2] : b ∈ v2)
    simp [v1, hbc, hab.symm] at hb1
  have hne13 : v1 ≠ v3 := fun h => by
    have ha3 : a ∈ v3 := h ▸ (by simp [v1] : a ∈ v1)
    simp [v3, hac, hab] at ha3
  have hne23 : v2 ≠ v3 := fun h => by
    have ha3 : a ∈ v3 := h ▸ (by simp [v2] : a ∈ v2)
    simp [v3, hac, hab] at ha3
  have h01 : cubical v0 v1 := Or.inl ⟨a, by simp [v0, hac], by ext i; simp [v0, v1]; tauto⟩
  have h12 : cubical v1 v2 := Or.inl ⟨b, by simp [v1, hbc, hab.symm], by ext i; simp [v1, v2]; tauto⟩
  have h23 : cubical v2 v3 := Or.inr ⟨a, by simp [v3, hac, hab], by ext i; simp [v2, v3]; tauto⟩
  have h30 : cubical v3 v0 := Or.inr ⟨b, by simp [v0, hbc], by ext i; simp [v3, v0]; tauto⟩
  -- Every subset of Fin 3 containing c is one of v0, v1, v2, v3!
  have h4cells : ∀ W : Vertex 3, c ∈ W → W = v0 ∨ W = v1 ∨ W = v2 ∨ W = v3 := by
    intro W hcW
    by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
    · right; right; left
      exact vertex3_ext hab hac hbc (by simp [v2, haW]) (by simp [v2, hbW]) (by simp [v2, hcW])
    · right; left
      exact vertex3_ext hab hac hbc (by simp [v1, haW]) (by simp [v1, hbW, hbc, hab.symm]) (by simp [v1, hcW])
    · right; right; right
      exact vertex3_ext hab hac hbc (by simp [v3, haW, hac, hab]) (by simp [v3, hbW]) (by simp [v3, hcW])
    · left
      exact vertex3_ext hab hac hbc (by simp [v0, haW, hac]) (by simp [v0, hbW, hbc]) (by simp [v0, hcW])
  -- Count c-tiles among {v0, v1, v2, v3} = 2!
  have hcount : (if s v0 = some c then 1 else 0) + (if s v1 = some c then 1 else 0) +
      (if s v2 = some c then 1 else 0) + (if s v3 = some c then 1 else 0) = 2 := by
    let F := Finset.univ.filter (fun W : Vertex 3 => s W = some c)
    have hFsub : F ⊆ ({v0, v1, v2, v3} : Finset (Vertex 3)) := by
      intro W hW
      have hcW := hs W c (Finset.mem_filter.mp hW).2
      rcases h4cells W hcW with rfl | rfl | rfl | rfl <;> simp
    have hFeq : F = ({v0, v1, v2, v3} : Finset (Vertex 3)).filter (fun W => s W = some c) := by
      ext W; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨hFsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩, fun h => h.2⟩
    have hFcard : F.card = 2 := hqc
    rw [hFeq] at hFcard
    simp only [Finset.filter_insert, Finset.filter_singleton] at hFcard
    have hn0 : v0 ∉ ({v1, v2, v3} : Finset (Vertex 3)) := by simp [hne01, hne02, hne03]
    have hn1 : v1 ∉ ({v2, v3} : Finset (Vertex 3)) := by simp [hne12, hne13]
    have hn2 : v2 ∉ ({v3} : Finset (Vertex 3)) := by simp [hne23]
    split_ifs at hFcard <;> simp_all [Finset.card_insert_of_notMem]
  -- Helper for a single slide of c from x to y inside {v0, v1, v2, v3}
  have hmk : ∀ (f : Labels (Vertex 3) (Fin 3)) (x y : Vertex 3),
      cubical x y → f x = some c → f y = none → c ∈ y →
      TileReach ∅ f (swapLabels f x y) :=
    fun f x y hxy hx hy hcy => Relation.ReflTransGen.single ⟨x, y, c, by simp, by simp, hxy, hx, hy, hcy, rfl⟩
  have hout_swap : ∀ (f : Labels (Vertex 3) (Fin 3)) (x y W : Vertex 3),
      c ∈ x → c ∈ y → c ∉ W → swapLabels f x y W = f W :=
    fun f x y W hcx hcy hcW => swapLabels_other f (fun h => hcW (h ▸ hcx)) (fun h => hcW (h ▸ hcy))
  -- Case split on the 6 possible pairs of {v0, v1, v2, v3} carrying c!
  rcases hfree v0 hv0c with h0 | h0 <;> rcases hfree v1 hv1c with h1 | h1 <;>
    rcases hfree v2 hv2c with h2 | h2 <;> rcases hfree v3 hv3c with h3 | h3 <;>
    simp [h0, h1, h2, h3] at hcount
  · -- {v2, v3}: slide v3->v0, then v2->v1
    let s1 := swapLabels s v3 v0
    let s2 := swapLabels s1 v2 v1
    have p1 : TileReach ∅ s s1 := hmk s v3 v0 h30 h3 h0 hv0c
    have p2 : TileReach ∅ s1 s2 := hmk s1 v2 v1 h12.symm
      (by dsimp only [s1]; rw [swapLabels_other _ hne23 hne02.symm, h2])
      (by dsimp only [s1]; rw [swapLabels_other _ hne13 hne01.symm, h1]) hv1c
    refine ⟨s2, p1.trans p2, ?_, ?_, ?_, ?_, ?_⟩
    · change s2 v0 = some c; dsimp only [s2, s1]; rw [swapLabels_other _ hne02 hne01, swapLabels_right, h3]
    · change s2 v1 = some c; dsimp only [s2, s1]; rw [swapLabels_right, swapLabels_other _ hne23 hne02.symm, h2]
    · change s2 v3 = none; dsimp only [s2, s1]; rw [swapLabels_other _ hne23.symm hne13.symm, swapLabels_left, h0]
    · change s2 v2 = none; dsimp only [s2, s1]; rw [swapLabels_left, swapLabels_other _ hne13 hne01.symm, h1]
    · intro W hW; dsimp only [s2, s1]; rw [hout_swap _ _ _ W hv2c hv1c hW, hout_swap _ _ _ W hv3c hv0c hW]
  · -- {v1, v3}: slide v3->v0
    let s1 := swapLabels s v3 v0
    refine ⟨s1, hmk s v3 v0 h30 h3 h0 hv0c, ?_, ?_, ?_, ?_, ?_⟩
    · change s1 v0 = some c; dsimp only [s1]; rw [swapLabels_right, h3]
    · change s1 v1 = some c; dsimp only [s1]; rw [swapLabels_other _ hne13 hne01.symm, h1]
    · change s1 v3 = none; dsimp only [s1]; rw [swapLabels_left, h0]
    · change s1 v2 = none; dsimp only [s1]; rw [swapLabels_other _ hne23 hne02.symm, h2]
    · intro W hW; exact hout_swap _ _ _ W hv3c hv0c hW
  · -- {v1, v2}: slide v1->v0, then v2->v1
    let s1 := swapLabels s v1 v0
    let s2 := swapLabels s1 v2 v1
    have p1 : TileReach ∅ s s1 := hmk s v1 v0 h01.symm h1 h0 hv0c
    have p2 : TileReach ∅ s1 s2 := hmk s1 v2 v1 h12.symm
      (by dsimp only [s1]; rw [swapLabels_other _ hne12.symm hne02.symm, h2])
      (by dsimp only [s1]; rw [swapLabels_left, h0]) hv1c
    refine ⟨s2, p1.trans p2, ?_, ?_, ?_, ?_, ?_⟩
    · change s2 v0 = some c; dsimp only [s2, s1]; rw [swapLabels_other _ hne02 hne01, swapLabels_right, h1]
    · change s2 v1 = some c; dsimp only [s2, s1]; rw [swapLabels_right, swapLabels_other _ hne12.symm hne02.symm, h2]
    · change s2 v3 = none; dsimp only [s2, s1]; rw [swapLabels_other _ hne23.symm hne13.symm, swapLabels_other _ hne13.symm hne03.symm, h3]
    · change s2 v2 = none; dsimp only [s2, s1]; rw [swapLabels_left, swapLabels_left, h0]
    · intro W hW; dsimp only [s2, s1]; rw [hout_swap _ _ _ W hv2c hv1c hW, hout_swap _ _ _ W hv1c hv0c hW]
  · -- {v0, v3}: slide v3->v2, then v2->v1
    let s1 := swapLabels s v3 v2
    let s2 := swapLabels s1 v2 v1
    have p1 : TileReach ∅ s s1 := hmk s v3 v2 h23.symm h3 h2 hv2c
    have p2 : TileReach ∅ s1 s2 := hmk s1 v2 v1 h12.symm
      (by dsimp only [s1]; rw [swapLabels_right, h3])
      (by dsimp only [s1]; rw [swapLabels_other _ hne13 hne12, h1]) hv1c
    refine ⟨s2, p1.trans p2, ?_, ?_, ?_, ?_, ?_⟩
    · change s2 v0 = some c; dsimp only [s2, s1]; rw [swapLabels_other _ hne02 hne01, swapLabels_other _ hne03 hne02, h0]
    · change s2 v1 = some c; dsimp only [s2, s1]; rw [swapLabels_right, swapLabels_right, h3]
    · change s2 v3 = none; dsimp only [s2, s1]; rw [swapLabels_other _ hne23.symm hne13.symm, swapLabels_left, h2]
    · change s2 v2 = none; dsimp only [s2, s1]; rw [swapLabels_left, swapLabels_other _ hne13 hne12, h1]
    · intro W hW; dsimp only [s2, s1]; rw [hout_swap _ _ _ W hv2c hv1c hW, hout_swap _ _ _ W hv3c hv2c hW]
  · -- {v0, v2}: slide v2->v1
    let s1 := swapLabels s v2 v1
    refine ⟨s1, hmk s v2 v1 h12.symm h2 h1 hv1c, ?_, ?_, ?_, ?_, ?_⟩
    · change s1 v0 = some c; dsimp only [s1]; rw [swapLabels_other _ hne02 hne01, h0]
    · change s1 v1 = some c; dsimp only [s1]; rw [swapLabels_right, h2]
    · change s1 v3 = none; dsimp only [s1]; rw [swapLabels_other _ hne23.symm hne13.symm, h3]
    · change s1 v2 = none; dsimp only [s1]; rw [swapLabels_left, h1]
    · intro W hW; exact hout_swap _ _ _ W hv2c hv1c hW
  · -- {v0, v1}: already canonical!
    exact ⟨s, .refl, h0, h1, h3, h2, fun _ _ => rfl⟩

/-- `Q_3` Puzzle A: ANY two states with `R = (0, 1, 2)` (up to coordinate labeling `a, b, c`)
and `h = 4` are mutually `TileReach`-connected (zero state enumeration, pure constructive!). -/
theorem tiles_connected_dim3_R012
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s t : Labels (Vertex 3) (Fin 3)) (hs : Supported s) (ht : Supported t)
    (hsa : tileQuota s a = 0) (hsb : tileQuota s b = 1) (hsc : tileQuota s c = 2)
    (hta : tileQuota t a = 0) (htb : tileQuota t b = 1) (htc : tileQuota t c = 2) :
    TileReach ∅ s t := by
  classical
  let canon : Labels (Vertex 3) (Fin 3) := fun W =>
    if W = {b} then some b else if W = {c} then some c else if W = {c, a} then some c else none
  have hall : ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by
    intro i; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp_all
  have hto_canon : ∀ f : Labels (Vertex 3) (Fin 3), Supported f →
      tileQuota f a = 0 → tileQuota f b = 1 → tileQuota f c = 2 →
      TileReach ∅ f canon := by
    intro f hf hfa hfb hfc
    have hno_a : ∀ W : Vertex 3, f W ≠ some a := fun W hW => by
      have hpos : 0 < tileQuota f a :=
        Finset.card_pos.mpr ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩
      omega
    -- Step 1: Move the unique b-tile to {b}!
    have hstep1 : ∃ f₁ : Labels (Vertex 3) (Fin 3), TileReach ∅ f f₁ ∧ f₁ {b} = some b := by
      obtain ⟨U, hU⟩ := Finset.card_pos.mp (by omega : 0 < tileQuota f b)
      have hfU : f U = some b := (Finset.mem_filter.mp hU).2
      have hbU : b ∈ U := hf U b hfU
      have huniq_b : ∀ W, f W = some b → W = U := fun W hW => eq_of_tileQuota_eq_one hfb hW hfU
      have hvac_of_not_c : ∀ W : Vertex 3, c ∉ W → W ≠ U → f W = none := by
        intro W hcW hWU
        cases h : f W with
        | none => rfl
        | some d =>
          rcases hall d with hd | hd | hd <;> rw [hd] at h
          · exact (hno_a W h).elim
          · exact (hWU (huniq_b W h)).elim
          · exact (hcW (hf W c h)).elim
      by_cases hU_sing : U = {b}
      · exact ⟨f, .refl, hU_sing ▸ hfU⟩
      have hb_vac : f {b} = none := hvac_of_not_c {b} (by simp [hbc.symm]) (Ne.symm hU_sing)
      by_cases haU : a ∈ U <;> by_cases hcU : c ∈ U
      · have hUeq : U = {a, b, c} :=
          vertex3_ext hab hac hbc (by simp [haU]) (by simp [hbU]) (by simp [hcU])
        have hab_ne_U : ({a, b} : Vertex 3) ≠ U := fun h => by
          rw [hUeq] at h; have : c ∈ ({a, b} : Vertex 3) := h ▸ (by simp : c ∈ ({a, b, c} : Vertex 3))
          simp [hac.symm, hbc.symm] at this
        have hab_vac : f {a, b} = none := hvac_of_not_c {a, b} (by simp [hac.symm, hbc.symm]) hab_ne_U
        have hc1 : cubical U {a, b} := by
          rw [hUeq]; exact Or.inr ⟨c, by simp [hac.symm, hbc.symm], by ext i; simp; tauto⟩
        have hc2 : cubical ({a, b} : Vertex 3) {b} :=
          Or.inr ⟨a, by simp [hab], by ext i; simp⟩
        let f' := swapLabels f U {a, b}
        have s1 : RestrictedSlide ∅ f f' :=
          ⟨U, {a, b}, b, by simp, by simp, hc1, hfU, hab_vac, by simp, rfl⟩
        have hb_ne_ab : ({b} : Vertex 3) ≠ {a, b} := fun h =>
          hab (Finset.mem_singleton.mp (h ▸ (by simp : a ∈ ({a, b} : Vertex 3))))
        have s2 : RestrictedSlide ∅ f' (swapLabels f' {a, b} {b}) :=
          ⟨{a, b}, {b}, b, by simp, by simp, hc2, by simp [f', hfU],
            by dsimp only [f']; rw [swapLabels_other _ (Ne.symm hU_sing) hb_ne_ab, hb_vac], by simp, rfl⟩
        exact ⟨swapLabels f' {a, b} {b}, (Relation.ReflTransGen.single s1).tail s2,
          by simp [f', hfU]⟩
      · have hUeq : U = {a, b} :=
          vertex3_ext hab hac hbc (by simp [haU]) (by simp [hbU]) (by simp [hcU, hac.symm, hbc.symm])
        have hc1 : cubical U {b} := by
          rw [hUeq]; exact Or.inr ⟨a, by simp [hab], by ext i; simp⟩
        exact ⟨swapLabels f U {b}, Relation.ReflTransGen.single
          ⟨U, {b}, b, by simp, by simp, hc1, hfU, hb_vac, by simp, rfl⟩, by simp [hfU]⟩
      · have hUeq : U = {b, c} :=
          vertex3_ext hab hac hbc (by simp [haU, hab, hac]) (by simp [hbU]) (by simp [hcU])
        have hc1 : cubical U {b} := by
          rw [hUeq]; exact Or.inr ⟨c, by simp [hbc.symm], by ext i; simp; tauto⟩
        exact ⟨swapLabels f U {b}, Relation.ReflTransGen.single
          ⟨U, {b}, b, by simp, by simp, hc1, hfU, hb_vac, by simp, rfl⟩, by simp [hfU]⟩
      · exact (hU_sing (vertex3_ext hab hac hbc
          (by simp [haU, hab]) (by simp [hbU]) (by simp [hcU, hbc.symm]))).elim
    obtain ⟨f₁, hreach1, hf₁b⟩ := hstep1
    have hf₁_sup : Supported f₁ := tileReach_supported hf hreach1
    have hf₁a : tileQuota f₁ a = 0 := (tileReach_tileQuota hreach1 a).trans hfa
    have hf₁b_q : tileQuota f₁ b = 1 := (tileReach_tileQuota hreach1 b).trans hfb
    have hf₁c : tileQuota f₁ c = 2 := (tileReach_tileQuota hreach1 c).trans hfc
    -- Step 2: Now f₁ {b} = some b, so EVERY cell containing c is free of a and b!
    have hfree_c : ∀ W : Vertex 3, c ∈ W → f₁ W = none ∨ f₁ W = some c := by
      intro W hcW
      cases h : f₁ W with
      | none => exact Or.inl rfl
      | some d =>
        rcases hall d with hd | hd | hd <;> rw [hd] at h
        · exfalso
          have hpos : 0 < tileQuota f₁ a := Finset.card_pos.mpr ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          omega
        · exfalso
          have hW_eq : W = {b} := eq_of_tileQuota_eq_one hf₁b_q h hf₁b
          exact hbc.symm (Finset.mem_singleton.mp (hW_eq ▸ hcW))
        · exact Or.inr (by rw [hd])
    obtain ⟨f₂, hreach2, hf₂c, hf₂ca, hf₂cb, hf₂cab, hf₂out⟩ :=
      place_two_tiles_on_4cycle f₁ hf₁_sup a b c hab hac hbc hf₁c hfree_c
    have hf₂_eq : f₂ = canon := by
      funext W
      have hf₂_sup : Supported f₂ := tileReach_supported hf₁_sup hreach2
      have hf₂a : tileQuota f₂ a = 0 := (tileReach_tileQuota hreach2 a).trans hf₁a
      have hf₂b_q : tileQuota f₂ b = 1 := (tileReach_tileQuota hreach2 b).trans hf₁b_q
      have hf₂b : f₂ {b} = some b := by rw [hf₂out {b} (by simp [hbc.symm]), hf₁b]
      by_cases hcW : c ∈ W
      · by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
        · have hW : W = {c, a, b} :=
            vertex3_ext hab hac hbc (by simp [haW]) (by simp [hbW]) (by simp [hcW])
          subst W; rw [hf₂cab]
          have h1 : ({c, a, b} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, a, b} : Vertex 3))))
          have h2 : ({c, a, b} : Vertex 3) ≠ {c} := fun h => hac (Finset.mem_singleton.mp (h ▸ (by simp : a ∈ ({c, a, b} : Vertex 3))))
          have h3 : ({c, a, b} : Vertex 3) ≠ {c, a} := fun h => by
            have : b ∈ ({c, a} : Vertex 3) := h ▸ (by simp : b ∈ ({c, a, b} : Vertex 3))
            simp [hbc, hab.symm] at this
          simp [canon, h1, h2, h3]
        · have hW : W = {c, a} :=
            vertex3_ext hab hac hbc (by simp [haW]) (by simp [hbW, hbc, hab.symm]) (by simp [hcW])
          subst W; rw [hf₂ca]
          have h1 : ({c, a} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, a} : Vertex 3))))
          have h2 : ({c, a} : Vertex 3) ≠ {c} := fun h => hac (Finset.mem_singleton.mp (h ▸ (by simp : a ∈ ({c, a} : Vertex 3))))
          simp [canon, h1, h2]
        · have hW : W = {c, b} :=
            vertex3_ext hab hac hbc (by simp [haW, hac, hab]) (by simp [hbW]) (by simp [hcW])
          subst W; rw [hf₂cb]
          have h1 : ({c, b} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, b} : Vertex 3))))
          have h2 : ({c, b} : Vertex 3) ≠ {c} := fun h => hbc (Finset.mem_singleton.mp (h ▸ (by simp : b ∈ ({c, b} : Vertex 3))))
          have h3 : ({c, b} : Vertex 3) ≠ {c, a} := fun h => by
            have : b ∈ ({c, a} : Vertex 3) := h ▸ (by simp : b ∈ ({c, b} : Vertex 3))
            simp [hbc, hab.symm] at this
          simp [canon, h1, h2, h3]
        · have hW : W = {c} :=
            vertex3_ext hab hac hbc (by simp [haW, hac]) (by simp [hbW, hbc]) (by simp [hcW])
          subst W; rw [hf₂c]
          have h1 : ({c} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self c))
          simp [canon, h1]
      · by_cases hWb : W = {b}
        · subst W; rw [hf₂b]; simp [canon]
        · have h1 : W ≠ {c} := fun h => hcW (h ▸ Finset.mem_singleton_self c)
          have h2 : W ≠ {c, a} := fun h => hcW (h ▸ (by simp : c ∈ ({c, a} : Vertex 3)))
          simp only [canon, hWb, h1, h2, ↓reduceIte]
          cases h : f₂ W with
          | none => rfl
          | some d =>
            rcases hall d with hd | hd | hd <;> rw [hd] at h
            · exfalso
              have hpos : 0 < tileQuota f₂ a := Finset.card_pos.mpr ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
              omega
            · exact (hWb (eq_of_tileQuota_eq_one hf₂b_q h hf₂b)).elim
            · exact (hcW (hf₂_sup W c h)).elim
    rw [← hf₂_eq]
    exact hreach1.trans hreach2
  exact (hto_canon s hs hsa hsb hsc).trans
    (tileReach_symm ht (hto_canon t ht hta htb htc))

/-- `Q_3` Puzzle B: ANY two states with `R = (1, 2, 1)` (i.e. quotas `a ↦ 1, b ↦ 1, c ↦ 2`)
and `h = 3` are mutually `TileReach`-connected (pure constructive proof!). -/
theorem tiles_connected_dim3_R121
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s t : Labels (Vertex 3) (Fin 3)) (hs : Supported s) (ht : Supported t)
    (hsa : tileQuota s a = 1) (hsb : tileQuota s b = 1) (hsc : tileQuota s c = 2)
    (hta : tileQuota t a = 1) (htb : tileQuota t b = 1) (htc : tileQuota t c = 2) :
    TileReach ∅ s t := by
  classical
  let canon : Labels (Vertex 3) (Fin 3) := fun W =>
    if W = {a} then some a else if W = {b} then some b
    else if W = {c} then some c else if W = {c, a} then some c else none
  have hall : ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by
    intro i; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp_all
  have hto_canon : ∀ f : Labels (Vertex 3) (Fin 3), Supported f →
      tileQuota f a = 1 → tileQuota f b = 1 → tileQuota f c = 2 →
      TileReach ∅ f canon := by
    intro f hf hfa hfb hfc
    -- Step 1: Move the unique a-tile to {a}!
    have hstep1 : ∃ f₁ : Labels (Vertex 3) (Fin 3), TileReach ∅ f f₁ ∧ f₁ {a} = some a := by
      obtain ⟨U, hU⟩ := Finset.card_pos.mp (by omega : 0 < tileQuota f a)
      have hfU : f U = some a := (Finset.mem_filter.mp hU).2
      have haU : a ∈ U := hf U a hfU
      have huniq_a : ∀ W, f W = some a → W = U := fun W hW => eq_of_tileQuota_eq_one hfa hW hfU
      by_cases hU_sing : U = {a}
      · exact ⟨f, .refl, hU_sing ▸ hfU⟩
      have ha_vac : f {a} = none := by
        cases h : f {a} with
        | none => rfl
        | some d =>
          have hd : d = a := Finset.mem_singleton.mp (hf {a} d h)
          exact (hU_sing (huniq_a {a} (hd ▸ h)).symm).elim
      by_cases hbU : b ∈ U <;> by_cases hcU : c ∈ U
      · have hUeq : U = {a, b, c} :=
          vertex3_ext hab hac hbc (by simp [haU]) (by simp [hbU]) (by simp [hcU])
        have hab_ne_a : ({a, b} : Vertex 3) ≠ {a} := fun h =>
          hab.symm (Finset.mem_singleton.mp (h ▸ (by simp : b ∈ ({a, b} : Vertex 3))))
        have hab_ne_U : ({a, b} : Vertex 3) ≠ U := fun h => by
          rw [hUeq] at h; have : c ∈ ({a, b} : Vertex 3) := h ▸ (by simp : c ∈ ({a, b, c} : Vertex 3))
          simp [hac.symm, hbc.symm] at this
        have hcU_ab : cubical U {a, b} := by
          rw [hUeq]; exact Or.inr ⟨c, by simp [hac.symm, hbc.symm], by ext i; simp; tauto⟩
        have hcab_a : cubical ({a, b} : Vertex 3) {a} :=
          Or.inr ⟨b, by simp [hab.symm], by ext i; simp; tauto⟩
        cases hab_val : f {a, b} with
        | none =>
          let f' := swapLabels f U {a, b}
          have s1 : RestrictedSlide ∅ f f' :=
            ⟨U, {a, b}, a, by simp, by simp, hcU_ab, hfU, hab_val, by simp, rfl⟩
          have s2 : RestrictedSlide ∅ f' (swapLabels f' {a, b} {a}) :=
            ⟨{a, b}, {a}, a, by simp, by simp, hcab_a, by simp [f', hfU],
              by dsimp only [f']; rw [swapLabels_other _ (Ne.symm hU_sing) (Ne.symm hab_ne_a), ha_vac], by simp, rfl⟩
          exact ⟨swapLabels f' {a, b} {a}, (Relation.ReflTransGen.single s1).tail s2, by simp [f', hfU]⟩
        | some d =>
          have hd_eq : d = b := by
            rcases Finset.mem_insert.mp (hf {a, b} d hab_val) with hda | hmem
            · exact (hab_ne_U (huniq_a {a, b} (hda ▸ hab_val))).elim
            · exact Finset.mem_singleton.mp hmem
          subst d
          have hb_ne_ab : ({b} : Vertex 3) ≠ {a, b} := fun h =>
            hab (Finset.mem_singleton.mp (h ▸ (by simp : a ∈ ({a, b} : Vertex 3))))
          have hb_ne_U : ({b} : Vertex 3) ≠ U := fun h =>
            hab (Finset.mem_singleton.mp (h ▸ haU))
          have hb_ne_a : ({b} : Vertex 3) ≠ {a} := fun h =>
            hab.symm (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self b))
          have hb_vac : f {b} = none := by
            cases h : f {b} with
            | none => rfl
            | some x =>
              have hx : x = b := Finset.mem_singleton.mp (hf {b} x h)
              subst x
              exact (hb_ne_ab (eq_of_tileQuota_eq_one hfb h hab_val)).elim
          let f1 := swapLabels f {a, b} {b}
          have s0 : RestrictedSlide ∅ f f1 :=
            ⟨{a, b}, {b}, b, by simp, by simp,
              Or.inr ⟨a, by simp [hab], by ext i; simp⟩, hab_val, hb_vac, by simp, rfl⟩
          have hf1U : f1 U = some a := by
            dsimp only [f1]; rw [swapLabels_other _ (Ne.symm hab_ne_U) (Ne.symm hb_ne_U), hfU]
          have hf1ab : f1 {a, b} = none := by dsimp only [f1]; rw [swapLabels_left, hb_vac]
          have hf1a : f1 {a} = none := by
            dsimp only [f1]; rw [swapLabels_other _ (Ne.symm hab_ne_a) (Ne.symm hb_ne_a), ha_vac]
          let f2 := swapLabels f1 U {a, b}
          have s1 : RestrictedSlide ∅ f1 f2 :=
            ⟨U, {a, b}, a, by simp, by simp, hcU_ab, hf1U, hf1ab, by simp, rfl⟩
          have s2 : RestrictedSlide ∅ f2 (swapLabels f2 {a, b} {a}) :=
            ⟨{a, b}, {a}, a, by simp, by simp, hcab_a, by simp [f2, hf1U],
              by dsimp only [f2]; rw [swapLabels_other _ (Ne.symm hU_sing) (Ne.symm hab_ne_a), hf1a], by simp, rfl⟩
          exact ⟨swapLabels f2 {a, b} {a},
            ((Relation.ReflTransGen.single s0).tail s1).tail s2, by simp [f2, hf1U]⟩
      · have hUeq : U = {a, b} :=
          vertex3_ext hab hac hbc (by simp [haU]) (by simp [hbU]) (by simp [hcU, hac.symm, hbc.symm])
        exact ⟨swapLabels f U {a}, Relation.ReflTransGen.single
          ⟨U, {a}, a, by simp, by simp,
            by rw [hUeq]; exact Or.inr ⟨b, by simp [hab.symm], by ext i; simp; tauto⟩,
            hfU, ha_vac, by simp, rfl⟩, by simp [hfU]⟩
      · have hUeq : U = {a, c} :=
          vertex3_ext hab hac hbc (by simp [haU]) (by simp [hbU, hab.symm, hbc]) (by simp [hcU])
        exact ⟨swapLabels f U {a}, Relation.ReflTransGen.single
          ⟨U, {a}, a, by simp, by simp,
            by rw [hUeq]; exact Or.inr ⟨c, by simp [hac.symm], by ext i; simp; tauto⟩,
            hfU, ha_vac, by simp, rfl⟩, by simp [hfU]⟩
      · exact (hU_sing (vertex3_ext hab hac hbc
          (by simp [haU]) (by simp [hbU, hab.symm]) (by simp [hcU, hac.symm]))).elim
    obtain ⟨f₁, hreach1, hf₁a⟩ := hstep1
    have hf₁_sup : Supported f₁ := tileReach_supported hf hreach1
    have hf₁a_q : tileQuota f₁ a = 1 := (tileReach_tileQuota hreach1 a).trans hfa
    have hf₁b_q : tileQuota f₁ b = 1 := (tileReach_tileQuota hreach1 b).trans hfb
    have hf₁c_q : tileQuota f₁ c = 2 := (tileReach_tileQuota hreach1 c).trans hfc
    -- Step 2: Keeping {a} fixed at a, move the unique b-tile to {b}!
    have hstep2 : ∃ f₂ : Labels (Vertex 3) (Fin 3), TileReach ∅ f₁ f₂ ∧
        f₂ {a} = some a ∧ f₂ {b} = some b := by
      obtain ⟨U, hU⟩ := Finset.card_pos.mp (by omega : 0 < tileQuota f₁ b)
      have hfU : f₁ U = some b := (Finset.mem_filter.mp hU).2
      have hbU : b ∈ U := hf₁_sup U b hfU
      have hU_ne_a : U ≠ {a} := fun h => by rw [h, hf₁a] at hfU; exact hab (Option.some.inj hfU)
      have huniq_a : ∀ W, f₁ W = some a → W = {a} := fun W hW => eq_of_tileQuota_eq_one hf₁a_q hW hf₁a
      have huniq_b : ∀ W, f₁ W = some b → W = U := fun W hW => eq_of_tileQuota_eq_one hf₁b_q hW hfU
      by_cases hU_sing : U = {b}
      · exact ⟨f₁, .refl, hf₁a, hU_sing ▸ hfU⟩
      have hb_vac : f₁ {b} = none := by
        cases h : f₁ {b} with
        | none => rfl
        | some d =>
          have hd : d = b := Finset.mem_singleton.mp (hf₁_sup {b} d h)
          exact (hU_sing (huniq_b {b} (hd ▸ h)).symm).elim
      have hb_ne_a : ({b} : Vertex 3) ≠ {a} := fun h =>
        hab.symm (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self b))
      by_cases haU : a ∈ U <;> by_cases hcU : c ∈ U
      · have hUeq : U = {a, b, c} :=
          vertex3_ext hab hac hbc (by simp [haU]) (by simp [hbU]) (by simp [hcU])
        have hab_ne_a : ({a, b} : Vertex 3) ≠ {a} := fun h =>
          hab.symm (Finset.mem_singleton.mp (h ▸ (by simp : b ∈ ({a, b} : Vertex 3))))
        have hab_ne_b : ({a, b} : Vertex 3) ≠ {b} := fun h =>
          hab (Finset.mem_singleton.mp (h ▸ (by simp : a ∈ ({a, b} : Vertex 3))))
        have hab_ne_U : ({a, b} : Vertex 3) ≠ U := fun h => by
          rw [hUeq] at h; have : c ∈ ({a, b} : Vertex 3) := h ▸ (by simp : c ∈ ({a, b, c} : Vertex 3))
          simp [hac.symm, hbc.symm] at this
        have hab_vac : f₁ {a, b} = none := by
          cases h : f₁ {a, b} with
          | none => rfl
          | some d =>
            rcases hall d with hd | hd | hd <;> rw [hd] at h
            · exact (hab_ne_a (huniq_a {a, b} h)).elim
            · exact (hab_ne_U (huniq_b {a, b} h)).elim
            · have : c ∈ ({a, b} : Vertex 3) := hf₁_sup {a, b} c h
              simp [hac.symm, hbc.symm] at this
        let f' := swapLabels f₁ U {a, b}
        have s1 : RestrictedSlide ∅ f₁ f' :=
          ⟨U, {a, b}, b, by simp, by simp,
            by rw [hUeq]; exact Or.inr ⟨c, by simp [hac.symm, hbc.symm], by ext i; simp; tauto⟩,
            hfU, hab_vac, by simp, rfl⟩
        have s2 : RestrictedSlide ∅ f' (swapLabels f' {a, b} {b}) :=
          ⟨{a, b}, {b}, b, by simp, by simp,
            Or.inr ⟨a, by simp [hab], by ext i; simp⟩,
            by simp [f', hfU],
            by dsimp only [f']; rw [swapLabels_other _ (Ne.symm hU_sing) (Ne.symm hab_ne_b), hb_vac], by simp, rfl⟩
        refine ⟨swapLabels f' {a, b} {b}, (Relation.ReflTransGen.single s1).tail s2, ?_, by simp [f', hfU]⟩
        rw [swapLabels_other _ (Ne.symm hab_ne_a) (Ne.symm hb_ne_a)]
        dsimp only [f']
        rw [swapLabels_other _ (Ne.symm hU_ne_a) (Ne.symm hab_ne_a), hf₁a]
      · have hUeq : U = {a, b} :=
          vertex3_ext hab hac hbc (by simp [haU]) (by simp [hbU]) (by simp [hcU, hac.symm, hbc.symm])
        refine ⟨swapLabels f₁ U {b}, Relation.ReflTransGen.single
          ⟨U, {b}, b, by simp, by simp,
            by rw [hUeq]; exact Or.inr ⟨a, by simp [hab], by ext i; simp⟩,
            hfU, hb_vac, by simp, rfl⟩, ?_, by simp [hfU]⟩
        rw [swapLabels_other _ (Ne.symm hU_ne_a) (Ne.symm hb_ne_a), hf₁a]
      · have hUeq : U = {b, c} :=
          vertex3_ext hab hac hbc (by simp [haU, hab, hac]) (by simp [hbU]) (by simp [hcU])
        refine ⟨swapLabels f₁ U {b}, Relation.ReflTransGen.single
          ⟨U, {b}, b, by simp, by simp,
            by rw [hUeq]; exact Or.inr ⟨c, by simp [hbc.symm], by ext i; simp; tauto⟩,
            hfU, hb_vac, by simp, rfl⟩, ?_, by simp [hfU]⟩
        rw [swapLabels_other _ (Ne.symm hU_ne_a) (Ne.symm hb_ne_a), hf₁a]
      · exact (hU_sing (vertex3_ext hab hac hbc
          (by simp [haU, hab]) (by simp [hbU]) (by simp [hcU, hbc.symm]))).elim
    obtain ⟨f₂, hreach2, hf₂a, hf₂b⟩ := hstep2
    have hf₂_sup : Supported f₂ := tileReach_supported hf₁_sup hreach2
    have hf₂a_q : tileQuota f₂ a = 1 := (tileReach_tileQuota hreach2 a).trans hf₁a_q
    have hf₂b_q : tileQuota f₂ b = 1 := (tileReach_tileQuota hreach2 b).trans hf₁b_q
    have hf₂c_q : tileQuota f₂ c = 2 := (tileReach_tileQuota hreach2 c).trans hf₁c_q
    -- Step 3: Now {a} holds a and {b} holds b, so EVERY cell containing c is free of a and b!
    have hfree_c : ∀ W : Vertex 3, c ∈ W → f₂ W = none ∨ f₂ W = some c := by
      intro W hcW
      cases h : f₂ W with
      | none => exact Or.inl rfl
      | some d =>
        rcases hall d with hd | hd | hd <;> rw [hd] at h
        · exfalso
          have hW_eq : W = {a} := eq_of_tileQuota_eq_one hf₂a_q h hf₂a
          exact hac.symm (Finset.mem_singleton.mp (hW_eq ▸ hcW))
        · exfalso
          have hW_eq : W = {b} := eq_of_tileQuota_eq_one hf₂b_q h hf₂b
          exact hbc.symm (Finset.mem_singleton.mp (hW_eq ▸ hcW))
        · exact Or.inr (by rw [hd])
    obtain ⟨f₃, hreach3, hf₃c, hf₃ca, hf₃cb, hf₃cab, hf₃out⟩ :=
      place_two_tiles_on_4cycle f₂ hf₂_sup a b c hab hac hbc hf₂c_q hfree_c
    have hf₃_eq : f₃ = canon := by
      funext W
      have hf₃_sup : Supported f₃ := tileReach_supported hf₂_sup hreach3
      have hf₃a_q : tileQuota f₃ a = 1 := (tileReach_tileQuota hreach3 a).trans hf₂a_q
      have hf₃b_q : tileQuota f₃ b = 1 := (tileReach_tileQuota hreach3 b).trans hf₂b_q
      have hf₃a : f₃ {a} = some a := by rw [hf₃out {a} (by simp [hac.symm]), hf₂a]
      have hf₃b : f₃ {b} = some b := by rw [hf₃out {b} (by simp [hbc.symm]), hf₂b]
      by_cases hcW : c ∈ W
      · by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
        · have hW : W = {c, a, b} :=
            vertex3_ext hab hac hbc (by simp [haW]) (by simp [hbW]) (by simp [hcW])
          subst W; rw [hf₃cab]
          have h0 : ({c, a, b} : Vertex 3) ≠ {a} := fun h => hac.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, a, b} : Vertex 3))))
          have h1 : ({c, a, b} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, a, b} : Vertex 3))))
          have h2 : ({c, a, b} : Vertex 3) ≠ {c} := fun h => hac (Finset.mem_singleton.mp (h ▸ (by simp : a ∈ ({c, a, b} : Vertex 3))))
          have h3 : ({c, a, b} : Vertex 3) ≠ {c, a} := fun h => by
            have : b ∈ ({c, a} : Vertex 3) := h ▸ (by simp : b ∈ ({c, a, b} : Vertex 3))
            simp [hbc, hab.symm] at this
          simp [canon, h0, h1, h2, h3]
        · have hW : W = {c, a} :=
            vertex3_ext hab hac hbc (by simp [haW]) (by simp [hbW, hbc, hab.symm]) (by simp [hcW])
          subst W; rw [hf₃ca]
          have h0 : ({c, a} : Vertex 3) ≠ {a} := fun h => hac.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, a} : Vertex 3))))
          have h1 : ({c, a} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, a} : Vertex 3))))
          have h2 : ({c, a} : Vertex 3) ≠ {c} := fun h => hac (Finset.mem_singleton.mp (h ▸ (by simp : a ∈ ({c, a} : Vertex 3))))
          simp [canon, h0, h1, h2]
        · have hW : W = {c, b} :=
            vertex3_ext hab hac hbc (by simp [haW, hac, hab]) (by simp [hbW]) (by simp [hcW])
          subst W; rw [hf₃cb]
          have h0 : ({c, b} : Vertex 3) ≠ {a} := fun h => hac.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, b} : Vertex 3))))
          have h1 : ({c, b} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ (by simp : c ∈ ({c, b} : Vertex 3))))
          have h2 : ({c, b} : Vertex 3) ≠ {c} := fun h => hbc (Finset.mem_singleton.mp (h ▸ (by simp : b ∈ ({c, b} : Vertex 3))))
          have h3 : ({c, b} : Vertex 3) ≠ {c, a} := fun h => by
            have : b ∈ ({c, a} : Vertex 3) := h ▸ (by simp : b ∈ ({c, b} : Vertex 3))
            simp [hbc, hab.symm] at this
          simp [canon, h0, h1, h2, h3]
        · have hW : W = {c} :=
            vertex3_ext hab hac hbc (by simp [haW, hac]) (by simp [hbW, hbc]) (by simp [hcW])
          subst W; rw [hf₃c]
          have h0 : ({c} : Vertex 3) ≠ {a} := fun h => hac.symm (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self c))
          have h1 : ({c} : Vertex 3) ≠ {b} := fun h => hbc.symm (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self c))
          simp [canon, h0, h1]
      · by_cases hWa : W = {a}
        · subst W; rw [hf₃a]; simp [canon]
        by_cases hWb : W = {b}
        · subst W; rw [hf₃b]; simp [canon, hWa]
        have h1 : W ≠ {c} := fun h => hcW (h ▸ Finset.mem_singleton_self c)
        have h2 : W ≠ {c, a} := fun h => hcW (h ▸ (by simp : c ∈ ({c, a} : Vertex 3)))
        simp only [canon, hWa, hWb, h1, h2, ↓reduceIte]
        cases h : f₃ W with
        | none => rfl
        | some d =>
          rcases hall d with hd | hd | hd <;> rw [hd] at h
          · exact (hWa (eq_of_tileQuota_eq_one hf₃a_q h hf₃a)).elim
          · exact (hWb (eq_of_tileQuota_eq_one hf₃b_q h hf₃b)).elim
          · exact (hcW (hf₃_sup W c h)).elim
    rw [← hf₃_eq]
    exact hreach1.trans (hreach2.trans hreach3)
  exact (hto_canon s hs hsa hsb hsc).trans
    (tileReach_symm ht (hto_canon t ht hta htb htc))

/-! ### Section 4: Water-filling splitting signature and `basin_class_connected` -/

/-- Water-filling splitting signature `D` for any ordered irreducible signature `I` of `Q_{m+1}`
(`m ≥ 3`), together with its irreducibility, basin property, vacancy gap, and existence of
an upright tree with signature `I` and lower signature `D`. -/
theorem exists_water_splitting_signature {m : ℕ} (hm : 3 ≤ m)
    {I : Fin (m + 1) → ℕ} (hI_mono : Monotone I) (hI_irr : IsIrreducible I) :
    ∃ D : Fin m → ℕ,
      Monotone D ∧
      IsIrreducible D ∧
      (∀ i : Fin m, D i ≤ I i.castSucc) ∧
      (∀ i : Fin m, D i < I i.castSucc → D (Fin.mk (m - 1) (by omega)) - 1 ≤ D i) ∧
      (∀ i : Fin m, I i.castSucc - D i < I (Fin.last m) - 1) ∧
      (4 ≤ m → ∀ i : Fin m, I i.castSucc - D i + 3 ≤ I (Fin.last m) - 1) ∧
      (∃ (f_L : UprightSection m) (g : UpperAssign m),
        signature (uprightTree f_L) = D ∧
        signature (uprightTree (combineUpright f_L g)) = I) := by
  classical
  let a : ℕ → ℕ := fun i => if h : i < m + 1 then I ⟨i, h⟩ else 0
  have ha_mono : OrderedOn (m + 1) a := by
    intro i j hij hjm
    simp only [a, show i < m + 1 by omega, show j < m + 1 by omega, ↓reduceDIte]
    exact hI_mono (Fin.mk_le_mk.mpr hij)
  have hI_sum_all : ∑ k : Fin (m + 1), I k = 2 ^ (m + 1) - 1 := (isIrreducible_iff I).mp hI_irr |>.1
  have ha_sum : ∑ i ∈ Finset.range (m + 1), a i = 2 ^ (m + 1) - 1 := by
    rw [← hI_sum_all]
    symm
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr x.2
    · intro x _ y _ h; exact Fin.ext h
    · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
    · intro x _; dsimp only [a]; rw [dite_eq_left x.2]
  have ha_pref : ∀ k, 1 ≤ k → k ≤ m → 2 ^ k ≤ ∑ i ∈ Finset.range k, a i := by
    intro k hk1 hkm
    let A : Finset (Fin (m + 1)) := Finset.univ.filter (fun x => x.1 < k)
    have hAcard : A.card = k := by
      have hbij : A.card = (Finset.range k).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        · intro x _ y _ h; exact Fin.ext h
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
      simpa using hbij
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hAsub : A ≠ Finset.univ := fun hEq => by
      have := congrArg Finset.card hEq
      simp [hAcard] at this
      omega
    have hge := (isIrreducible_iff I).mp hI_irr |>.2 A hAne hAsub
    rw [hAcard] at hge
    have hsum_eq : ∑ x ∈ A, I x = ∑ i ∈ Finset.range k, a i := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; exact Fin.ext h
      · intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
      · intro x _
        dsimp only [a]; rw [dite_eq_left x.2]
    linarith
  have htarget_le : 2 ^ m - 1 ≤ ∑ i ∈ Finset.range m, a i := by
    have := ha_pref m (by omega) le_rfl
    omega
  obtain ⟨d, _, hd_sum, hd_basin⟩ :=
    leftmost_water_fill (by omega : 0 < m)
      (fun i j hij hjm => ha_mono i j hij (by omega)) htarget_le
  have hd_mono : OrderedOn m d := hd_basin.1
  have hd_pref := irreducible_prefixes hm hd_basin hd_sum
    (fun k hk0 hkm => ha_pref k (by omega) (by omega))
  have hd_gap := (vacancy_gap hm hd_basin hd_sum ha_mono ha_sum).2
  let D : Fin m → ℕ := fun i => d i.1
  have hD_mono : Monotone D := by
    intro i j hij; exact hd_mono i.1 j.1 (Fin.le_iff_val_le_val.mp hij) j.2
  have hD_sum : ∑ i : Fin m, D i = 2 ^ m - 1 := by
    rw [← hd_sum]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr x.2
    · intro x _ y _ h; exact Fin.ext h
    · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
    · intro x _; rfl
  have hD_irr : IsIrreducible D := by
    apply isIrreducible_of_ordered hD_mono hD_sum
    intro k hk1 hkm
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun x : Fin m => x.1 < k), D i =
        ∑ i ∈ Finset.range k, d i := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; exact Fin.ext h
      · intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
      · intro x _; rfl
    rw [hsum_eq]
    exact hd_pref k (by omega) hkm
  have hD_le : ∀ i : Fin m, D i ≤ I i.castSucc := by
    intro i
    have h1 := hd_basin.2.1 i.1 i.2
    dsimp only [a] at h1
    rw [dite_eq_left (show i.1 < m + 1 by omega)] at h1
    exact h1
  have hD_basin_fin : ∀ i : Fin m, D i < I i.castSucc →
      D ⟨m - 1, by omega⟩ - 1 ≤ D i := by
    intro i hlt
    have h1 : d i.1 < a i.1 := by
      dsimp only [a]; rw [dite_eq_left (show i.1 < m + 1 by omega)]; exact hlt
    have h2 := hd_basin.2.2 i.1 i.2 h1 (m - 1) (by omega)
    change d (m - 1) - 1 ≤ d i.1
    omega
  have hD_gap_fin : ∀ i : Fin m, I i.castSucc - D i < I (Fin.last m) - 1 := by
    intro i
    have h1 := (hd_gap i.1 i.2).1
    dsimp only [a] at h1
    rw [dite_eq_left (show i.1 < m + 1 by omega), dite_eq_left (Nat.lt_succ_self m)] at h1
    exact h1
  have hD_gap3 : 4 ≤ m → ∀ i : Fin m, I i.castSucc - D i + 3 ≤ I (Fin.last m) - 1 := by
    intro hm4 i
    have h1 := vacancy_gap_ge_three hm4 hd_basin hd_sum ha_mono ha_sum i.1 i.2
    dsimp only [a] at h1
    rw [dite_eq_left (show i.1 < m + 1 by omega), dite_eq_left (Nat.lt_succ_self m)] at h1
    exact h1
  -- Construct an upright tree (f_L, g) of signature I and lower signature D via Hall's theorem!
  have hex_tree : ∃ (f_L : UprightSection m) (g : UpperAssign m),
      signature (uprightTree f_L) = D ∧
      signature (uprightTree (combineUpright f_L g)) = I := by
    obtain ⟨f_L, hf_L⟩ := exists_uprightTree_of_signature hD_irr.1
    -- Build g using exists_matching_of_hall on Q_{m+1}'s upper-face cells {v : Vertex m // v.Nonempty}
    -- mapped to Fin (m + 1) (color c.castSucc = some c, color Fin.last m = none)!
    let cells : Finset (Vertex (m + 1)) :=
      (Finset.univ.filter (fun v : Vertex m => v.Nonempty)).image castUpper
    let q : Fin (m + 1) → ℕ := fun k =>
      Fin.lastCases (I (Fin.last m) - 1) (fun i => I i.castSucc - D i) k
    have hIlast_pos : 1 ≤ I (Fin.last m) := by
      have h1 := (isIrreducible_iff I).mp hI_irr |>.2 {Fin.last m}
        (Finset.singleton_nonempty _) (fun hEq => by
          have := congrArg Finset.card hEq; simp at this; omega)
      simp at h1; omega
    have hq_sum : ∑ k : Fin (m + 1), q k = cells.card := by
      have hcells_card : cells.card = 2 ^ m - 1 := by
        rw [Finset.card_image_of_injective _ (castUpper_injective m)]
        have hEq : Finset.univ.filter (fun v : Vertex m => v.Nonempty) =
            (Finset.univ : Finset (Vertex m)).erase ∅ := by
          ext v; simp
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset]
        simp
      rw [hcells_card, Fin.sum_univ_castSucc]
      have hq_last : q (Fin.last m) = I (Fin.last m) - 1 := by simp [q]
      have hq_cast : ∀ i : Fin m, q i.castSucc = I i.castSucc - D i := fun i => by simp [q]
      simp only [hq_last, hq_cast]
      have hsumI : ∑ i : Fin m, I i.castSucc + I (Fin.last m) = 2 ^ (m + 1) - 1 := by
        rw [← Fin.sum_univ_castSucc]; exact hI_sum_all
      have hsum_sub : ∑ i : Fin m, (I i.castSucc - D i) + ∑ i : Fin m, D i =
          ∑ i : Fin m, I i.castSucc := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hD_le i)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
      have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega
    -- Verify Hall's condition for (cells, q) using top_hall_inequality!
    have hhall : ∀ F ⊆ cells, F.card ≤ ∑ k ∈ F.biUnion id, q k := by
      intro F hFsub
      by_cases hFne : F.Nonempty
      · let U := F.biUnion id
        have hlast_in_U : Fin.last m ∈ U := by
          obtain ⟨w, hwF⟩ := hFne
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hFsub hwF)
          exact Finset.mem_biUnion.mpr ⟨castUpper v, hwF, last_mem_castUpper v⟩
        let B : Finset (Fin m) := Finset.univ.filter (fun i => i.castSucc ∈ U)
        have hU_eq : U = insert (Fin.last m) (B.image Fin.castSucc) := by
          ext k
          cases k using Fin.lastCases with
          | last => simp [hlast_in_U]
          | cast i =>
            simp only [Finset.mem_insert, Finset.mem_image, Fin.castSucc_ne_last, false_or,
              B, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, hEq⟩ => by
              have := Fin.castSucc_injective m hEq; rwa [← this]⟩
        have hF_card_le : F.card ≤ 2 ^ B.card - 1 := by
          have hsub_pow : F ⊆ (B.powerset.erase ∅).image castUpper := by
            intro w hwF
            obtain ⟨v, hv_ne, rfl⟩ := Finset.mem_image.mp (hFsub hwF)
            refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
            rw [Finset.mem_erase, Finset.mem_powerset]
            refine ⟨Finset.ne_empty_iff_nonempty.mpr (Finset.mem_filter.mp hv_ne).2, fun i hi => ?_⟩
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            refine Finset.mem_biUnion.mpr ⟨castUpper v, hwF, ?_⟩
            unfold castUpper castLower
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          have h1 := Finset.card_le_card hsub_pow
          rw [Finset.card_image_of_injective _ (castUpper_injective m),
            Finset.card_erase_of_mem (Finset.empty_mem_powerset B), Finset.card_powerset] at h1
          exact h1
        have hsum_U : ∑ k ∈ U, q k = (I (Fin.last m) - 1) + ∑ i ∈ B, (I i.castSucc - D i) := by
          rw [hU_eq, Finset.sum_insert (by simp [Fin.castSucc_ne_last]),
            Finset.sum_image (fun x _ y _ h => Fin.castSucc_injective m h)]
          simp [q]
        rw [hsum_U]
        by_cases hBall : B = Finset.univ
        · rw [hBall] at hF_card_le ⊢
          have hsum_all : (I (Fin.last m) - 1) + ∑ i : Fin m, (I i.castSucc - D i) = 2 ^ m - 1 := by
            have hsumI : ∑ i : Fin m, I i.castSucc + I (Fin.last m) = 2 ^ (m + 1) - 1 := by
              rw [← Fin.sum_univ_castSucc]; exact hI_sum_all
            have hsum_sub : ∑ i : Fin m, (I i.castSucc - D i) + ∑ i : Fin m, D i =
                ∑ i : Fin m, I i.castSucc := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hD_le i)
            have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
            have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            omega
          rw [hsum_all]
          simpa using hF_card_le
        · have hB_lt : B.card < m := by
            have hle := Finset.card_le_univ B
            have hne : B.card ≠ m := fun h => hBall (Finset.eq_univ_of_card B (by simpa using h))
            simp at hle; omega
          let c := m - B.card
          have hc_pos : 0 < c := by omega
          have htot : (I (Fin.last m) - 1) + ∑ i : Fin m, (I i.castSucc - D i) = 2 ^ m - 1 := by
            have hsumI : ∑ i : Fin m, I i.castSucc + I (Fin.last m) = 2 ^ (m + 1) - 1 := by
              rw [← Fin.sum_univ_castSucc]; exact hI_sum_all
            have hsum_sub : ∑ i : Fin m, (I i.castSucc - D i) + ∑ i : Fin m, D i =
                ∑ i : Fin m, I i.castSucc := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hD_le i)
            have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
            have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            omega
          have hsplit : ∑ i : Fin m, (I i.castSucc - D i) =
              ∑ i ∈ B, (I i.castSucc - D i) + ∑ i ∈ Bᶜ, (I i.castSucc - D i) :=
            (Finset.sum_add_sum_compl B _).symm
          have hcompl_card : Bᶜ.card = c := by rw [Finset.card_compl, Fintype.card_fin]
          let e := Bᶜ.orderEmbOfFin hcompl_card
          let r : Fin c → ℕ := fun j => I (e j).castSucc - D (e j)
          have hsum_r : ∑ j : Fin c, r j = ∑ i ∈ Bᶜ, (I i.castSucc - D i) := by
            have hmap : Finset.univ.map e.toEmbedding = Bᶜ := Bᶜ.map_orderEmbOfFin_univ hcompl_card
            rw [← hmap, Finset.sum_map]
            rfl
          have htop : 2 ^ B.card ≤ (I (Fin.last m) - 1) + ∑ i ∈ B, (I i.castSucc - D i) := by
            refine top_hall_inequality (b := B.card) (c := c) (h := I (Fin.last m) - 1)
              (inside := ∑ i ∈ B, (I i.castSucc - D i)) hc_pos r (fun j => hD_gap_fin (e j)) ?_
            have hbc : B.card + c = m := by omega
            rw [hbc, hsum_r]; omega
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]; simp
    obtain ⟨ψ, hψ_mem, hψ_cnt⟩ := exists_matching_of_hall cells q hq_sum.symm hhall
    -- Convert ψ into g : UpperAssign m!
    let g : UpperAssign m :=
      ⟨fun v =>
        have hmem : castUpper v.1 ∈ cells :=
          Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
        let d := ψ ⟨castUpper v.1, hmem⟩
        if hd : d = Fin.last m then none else some (d.castPred hd),
      by
        intro v c hc
        dsimp only at hc
        have hmem : castUpper v.1 ∈ cells :=
          Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
        by_cases hd : ψ ⟨castUpper v.1, hmem⟩ = Fin.last m
        · simp [hd] at hc
        · simp only [hd, ↓reduceDIte, Option.some.injEq] at hc
          subst hc
          have h1 := hψ_mem ⟨castUpper v.1, hmem⟩
          unfold castUpper at h1
          rcases Finset.mem_insert.mp h1 with hEq | hlo
          · exact (hd hEq).elim
          · unfold castLower at hlo
            obtain ⟨j, hj, hjEq⟩ := Finset.mem_map.mp hlo
            have hcast : (ψ ⟨castUpper v.1, hmem⟩).castPred hd = j := by
              apply Fin.castSucc_injective m; rw [Fin.castSucc_castPred]; exact hjEq.symm
            rwa [hcast]⟩
    refine ⟨f_L, g, hf_L, ?_⟩
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [combineUpright_signature_last]
      have hcnt_last := hψ_cnt (Fin.last m)
      have hcard_eq : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = none).card =
          (Finset.univ.filter fun x : { w // w ∈ cells } => ψ x = Fin.last m).card := by
        refine Finset.card_bij (fun v _ => ⟨castUpper v.1,
          Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩⟩) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hv ⊢
          have hmem : castUpper v.1 ∈ cells :=
            Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
          by_cases hd : ψ ⟨castUpper v.1, hmem⟩ = Fin.last m
          · exact hd
          · rw [dite_eq_right hd] at hv; cases hv
        · intro u _ v _ hEq
          exact Subtype.ext (castUpper_injective m (congrArg Subtype.val hEq))
        · intro ⟨w, hw⟩ hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          refine ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, hx, ↓reduceDIte]
      rw [hcard_eq, hcnt_last]
      simp only [q, Fin.lastCases_last]
      omega
    | cast i =>
      rw [combineUpright_signature_castSucc, hf_L]
      have hcnt_i := hψ_cnt i.castSucc
      have hcard_eq : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some i).card =
          (Finset.univ.filter fun x : { w // w ∈ cells } => ψ x = i.castSucc).card := by
        refine Finset.card_bij (fun v _ => ⟨castUpper v.1,
          Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩⟩) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hv ⊢
          have hmem : castUpper v.1 ∈ cells :=
            Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
          by_cases hd : ψ ⟨castUpper v.1, hmem⟩ = Fin.last m
          · rw [dite_eq_left hd] at hv; cases hv
          · rw [dite_eq_right hd] at hv
            have hEq := Option.some.inj hv
            rw [← hEq, Fin.castSucc_castPred]
        · intro u _ v _ hEq
          exact Subtype.ext (castUpper_injective m (congrArg Subtype.val hEq))
        · intro ⟨w, hw⟩ hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          refine ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          have hne : ψ ⟨castUpper v, hw⟩ ≠ Fin.last m := hx ▸ Fin.castSucc_ne_last i
          rw [dite_eq_right hne]
          congr 1
          apply Fin.castSucc_injective m
          rw [Fin.castSucc_castPred]; exact hx
      rw [hcard_eq, hcnt_i]
      simp only [q, Fin.lastCases_castSucc]
      exact Nat.add_sub_cancel' (hD_le i)
  exact ⟨D, hD_mono, hD_irr, hD_le, hD_basin_fin, hD_gap_fin, hD_gap3, hex_tree⟩

/-- Helper: given any two upright sections `f₁, f₂ : UprightSection (m + 1)` with the same
signature `I` and same lower signature `D` (`IsIrreducible D`, `EdgeSlideGraphConnected D`),
if `TileReachable (upperPart f₁) (upperPart f₂)` then `SlideReachable (uprightTree f₁) (uprightTree f₂)`. -/
theorem slideReachable_of_same_split_and_tileReachable {m : ℕ}
    {D : Fin m → ℕ} (hD_irr : IsIrreducible D) (hD_conn : EdgeSlideGraphConnected D)
    {f₁ f₂ : UprightSection (m + 1)}
    (hlo₁ : signature (uprightTree (lowerPart f₁)) = D)
    (hlo₂ : signature (uprightTree (lowerPart f₂)) = D)
    (htile : TileReachable (upperPart f₁) (upperPart f₂)) :
    SlideReachable (uprightTree f₁) (uprightTree f₂) := by
  have h1 : combineUpright (lowerPart f₁) (upperPart f₁) = f₁ := combineUpright_eta f₁
  have h2 : combineUpright (lowerPart f₂) (upperPart f₂) = f₂ := combineUpright_eta f₂
  rw [← h1, ← h2]
  -- Step 1: Tile-slide upperPart f₁ to upperPart f₂ with lowerPart f₁ fixed!
  have hstep1 : SlideReachable
      (uprightTree (combineUpright (lowerPart f₁) (upperPart f₁)))
      (uprightTree (combineUpright (lowerPart f₁) (upperPart f₂))) :=
    tile_reachable_lift (lowerPart f₁) (hlo₁.symm ▸ hD_irr) (hlo₁.symm ▸ hD_conn) htile
  -- Step 2: Slide lower face from lowerPart f₁ to lowerPart f₂ via slideReachable_replaceLowerTree!
  let Tmid := uprightTree (combineUpright (lowerPart f₁) (upperPart f₂))
  let Tend := uprightTree (combineUpright (lowerPart f₂) (upperPart f₂))
  have hconn_mid := combineUpright_lower_connected (lowerPart f₁) (upperPart f₂)
  have hconn_end := combineUpright_lower_connected (lowerPart f₂) (upperPart f₂)
  have hLreach : SlideReachable (lowerFaceTree Tmid hconn_mid) (uprightTree (lowerPart f₂)) := by
    rw [combineUpright_lowerFaceTree]
    exact hD_conn (uprightTree (lowerPart f₁)) (uprightTree (lowerPart f₂)) hlo₁ hlo₂
  have hstep2 : SlideReachable Tmid (replaceLowerTree Tmid hconn_mid (uprightTree (lowerPart f₂))) :=
    slideReachable_replaceLowerTree Tmid hconn_mid hLreach
  have hEq : replaceLowerTree Tmid hconn_mid (uprightTree (lowerPart f₂)) = Tend := by
    apply spanningTree_eq_of_parts _ Tend (replaceLowerTree_lower_connected _ _ _) hconn_end
    · rw [replaceLowerTree_lowerFaceTree, combineUpright_lowerFaceTree]
    · rw [replaceLowerTree_upperFaceGraph]
      ext u v
      rw [combineUpright_upperFaceGraph_adj, combineUpright_upperFaceGraph_adj]
    · rw [replaceLowerTree_vertVerts]
      ext u
      rw [combineUpright_vertVerts, combineUpright_vertVerts]
  rw [hEq] at hstep2
  exact hstep1.trans hstep2

/-- Uniform Basin Class Connectivity for ALL `m >= 4` (`n = m + 1 >= 5`, covering `Q_5` and all
higher dimensions with ZERO finite-state search!): all upright trees with signature `I` and
lower signature `D` (where `∀ i, I i.castSucc - D i + 3 ≤ I (Fin.last m) - 1`) lie in a
single component of `E(I)`! -/
theorem basin_class_connected {m : ℕ}
    {I : Fin (m + 1) → ℕ} {D : Fin m → ℕ}
    (hD_irr : IsIrreducible D) (hD_conn : EdgeSlideGraphConnected D)
    (hD_le : ∀ i : Fin m, D i ≤ I i.castSucc)
    (hgap3 : ∀ i : Fin m, I i.castSucc - D i + 3 ≤ I (Fin.last m) - 1)
    {f₁ f₂ : UprightSection (m + 1)}
    (hsig₁ : signature (uprightTree f₁) = I) (hsig₂ : signature (uprightTree f₂) = I)
    (hlo₁ : signature (uprightTree (lowerPart f₁)) = D)
    (hlo₂ : signature (uprightTree (lowerPart f₂)) = D) :
    SlideReachable (uprightTree f₁) (uprightTree f₂) := by
  have hq : ∀ (f : UprightSection (m + 1)),
      signature (uprightTree f) = I → signature (uprightTree (lowerPart f)) = D →
      (∀ c : Fin m, tileQuota (toLabels (upperPart f)) c = I c.castSucc - D c) ∧
      vacCount (toLabels (upperPart f)) = I (Fin.last m) - 1 := by
    intro f hf hlo
    refine ⟨fun c => ?_, ?_⟩
    · have h1 := congrFun hf c.castSucc
      rw [← combineUpright_eta f, combineUpright_signature_castSucc, hlo] at h1
      rw [tileQuota_toLabels]
      have := hD_le c; omega
    · have h1 := congrFun hf (Fin.last m)
      rw [← combineUpright_eta f, combineUpright_signature_last] at h1
      rw [vacCount_toLabels]; omega
  obtain ⟨hq₁, hv₁⟩ := hq f₁ hsig₁ hlo₁
  obtain ⟨hq₂, hv₂⟩ := hq f₂ hsig₂ hlo₂
  have htile : TileReach ∅ (toLabels (upperPart f₁)) (toLabels (upperPart f₂)) :=
    tiles_connected_of_gap_ge_three _ _
      (toLabels_supported _) (toLabels_supported _)
      (fun c => (hq₁ c).trans (hq₂ c).symm)
      (hv₁.trans hv₂.symm)
      (fun c => by rw [hq₁ c, hv₁]; exact hgap3 c)
  exact slideReachable_of_same_split_and_tileReachable hD_irr hD_conn hlo₁ hlo₂
    (tileReach_to_tileReachable htile)

/-- Basin Class Connectivity for `m = 3` (`Q_4`): covers ALL 9 ordered irreducible signatures
of `Q_4` with `D = ![2, 2, 3]` (6 via `gap >= 3` and the remaining 3 via constructive
`tiles_connected_dim3_R012` and `tiles_connected_dim3_R121`!). -/
theorem basin_class_connected_dim4
    {I : Fin 4 → ℕ} (hI_mono : Monotone I) (hI_irr : IsIrreducible I)
    {D : Fin 3 → ℕ} (hD_mono : Monotone D) (hD_irr : IsIrreducible D)
    (hD_conn : EdgeSlideGraphConnected D)
    (hD_le : ∀ i : Fin 3, D i ≤ I i.castSucc)
    {f₁ f₂ : UprightSection 4}
    (hsig₁ : signature (uprightTree f₁) = I) (hsig₂ : signature (uprightTree f₂) = I)
    (hlo₁ : signature (uprightTree (lowerPart f₁)) = D)
    (hlo₂ : signature (uprightTree (lowerPart f₂)) = D) :
    SlideReachable (uprightTree f₁) (uprightTree f₂) := by
  -- First, D is forced to be ![2, 2, 3]!
  have hD_sum : D 0 + D 1 + D 2 = 7 := by
    have h := (isIrreducible_iff D).mp hD_irr |>.1
    rw [Fin.sum_univ_three] at h; exact h
  have hD0_ge : 2 ≤ D 0 := by
    have h := (isIrreducible_iff D).mp hD_irr |>.2 {0} (Finset.singleton_nonempty _) (by decide)
    simpa using h
  have hD01 : D 0 ≤ D 1 := hD_mono (by decide)
  have hD12 : D 1 ≤ D 2 := hD_mono (by decide)
  have hD_vals : D 0 = 2 ∧ D 1 = 2 ∧ D 2 = 3 := by omega
  -- Extract upper quotas R i = I i.castSucc - D i and h = I 3 - 1
  have hI_sum : I 0 + I 1 + I 2 + I 3 = 15 := by
    have h := (isIrreducible_iff I).mp hI_irr |>.1
    rw [Fin.sum_univ_four] at h; exact h
  have hI0_ge : 2 ≤ I 0 := by
    have h := (isIrreducible_iff I).mp hI_irr |>.2 {0} (Finset.singleton_nonempty _) (by decide)
    simpa using h
  have hI01_ge : 4 ≤ I 0 + I 1 := by
    have h := (isIrreducible_iff I).mp hI_irr |>.2 {0, 1} ⟨0, by decide⟩ (by decide)
    have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hc, Finset.sum_pair (by decide)] at h; exact h
  have hI012_ge : 8 ≤ I 0 + I 1 + I 2 := by
    have h := (isIrreducible_iff I).mp hI_irr |>.2 {0, 1, 2} ⟨0, by decide⟩ (by decide)
    have hc : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    rw [hc] at h
    have hs : ∑ x ∈ ({0, 1, 2} : Finset (Fin 4)), I x = I 0 + I 1 + I 2 := by
      simp [Finset.sum_insert, add_assoc]
    linarith
  have h01 : I 0 ≤ I 1 := hI_mono (by decide)
  have h12 : I 1 ≤ I 2 := hI_mono (by decide)
  have h23 : I 2 ≤ I 3 := hI_mono (by decide)
  have hq : ∀ (f : UprightSection 4),
      signature (uprightTree f) = I → signature (uprightTree (lowerPart f)) = D →
      (∀ c : Fin 3, tileQuota (toLabels (upperPart f)) c = I c.castSucc - D c) ∧
      vacCount (toLabels (upperPart f)) = I 3 - 1 := by
    intro f hf hlo
    refine ⟨fun c => ?_, ?_⟩
    · have h1 := congrFun hf c.castSucc
      rw [← combineUpright_eta f, combineUpright_signature_castSucc, hlo] at h1
      rw [tileQuota_toLabels]
      have := hD_le c; omega
    · have h1 := congrFun hf (Fin.last 3)
      rw [← combineUpright_eta f, combineUpright_signature_last] at h1
      change 1 + (Finset.univ.filter fun v : { v : Vertex 3 // v.Nonempty } => (upperPart f).1 v = none).card = I 3 at h1
      rw [vacCount_toLabels]; omega
  obtain ⟨hq₁, hv₁⟩ := hq f₁ hsig₁ hlo₁
  obtain ⟨hq₂, hv₂⟩ := hq f₂ hsig₂ hlo₂
  -- Case split: either gap >= 3 (6 of the 9 signatures), OR one of the 3 explicit tuples!
  by_cases hgap3 : ∀ i : Fin 3, I i.castSucc - D i + 3 ≤ I (Fin.last 3) - 1
  · exact basin_class_connected hD_irr hD_conn hD_le hgap3 hsig₁ hsig₂ hlo₁ hlo₂
  · push Not at hgap3
    obtain ⟨i_bad, hi_bad⟩ := hgap3
    have hcase : (I 0 = 2 ∧ I 1 = 3 ∧ I 2 = 5 ∧ I 3 = 5) ∨
        (I 0 = 2 ∧ I 1 = 4 ∧ I 2 = 4 ∧ I 3 = 5) ∨
        (I 0 = 3 ∧ I 1 = 4 ∧ I 2 = 4 ∧ I 3 = 4) := by
      fin_cases i_bad
      · change I 3 - 1 < I 0 - D 0 + 3 at hi_bad; omega
      · change I 3 - 1 < I 1 - D 1 + 3 at hi_bad; omega
      · change I 3 - 1 < I 2 - D 2 + 3 at hi_bad; omega
    have htile : TileReach ∅ (toLabels (upperPart f₁)) (toLabels (upperPart f₂)) := by
      rcases hcase with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · -- (2, 3, 5, 5): R = (0, 1, 2)
        exact tiles_connected_dim3_R012 0 1 2 (by decide) (by decide) (by decide) _ _
          (toLabels_supported _) (toLabels_supported _)
          (by rw [hq₁ 0]; simp [h0, hD_vals.1])
          (by rw [hq₁ 1]; simp [h1, hD_vals.2.1])
          (by rw [hq₁ 2]; simp [h2, hD_vals.2.2])
          (by rw [hq₂ 0]; simp [h0, hD_vals.1])
          (by rw [hq₂ 1]; simp [h1, hD_vals.2.1])
          (by rw [hq₂ 2]; simp [h2, hD_vals.2.2])
      · -- (2, 4, 4, 5): R = (0, 2, 1) -> swap roles of 1 and 2!
        exact tiles_connected_dim3_R012 0 2 1 (by decide) (by decide) (by decide) _ _
          (toLabels_supported _) (toLabels_supported _)
          (by rw [hq₁ 0]; simp [h0, hD_vals.1])
          (by rw [hq₁ 2]; simp [h2, hD_vals.2.2])
          (by rw [hq₁ 1]; simp [h1, hD_vals.2.1])
          (by rw [hq₂ 0]; simp [h0, hD_vals.1])
          (by rw [hq₂ 2]; simp [h2, hD_vals.2.2])
          (by rw [hq₂ 1]; simp [h1, hD_vals.2.1])
      · -- (3, 4, 4, 4): R = (1, 2, 1) -> a = 0, b = 2, c = 1!
        exact tiles_connected_dim3_R121 0 2 1 (by decide) (by decide) (by decide) _ _
          (toLabels_supported _) (toLabels_supported _)
          (by rw [hq₁ 0]; simp [h0, hD_vals.1])
          (by rw [hq₁ 2]; simp [h2, hD_vals.2.2])
          (by rw [hq₁ 1]; simp [h1, hD_vals.2.1])
          (by rw [hq₂ 0]; simp [h0, hD_vals.1])
          (by rw [hq₂ 2]; simp [h2, hD_vals.2.2])
          (by rw [hq₂ 1]; simp [h1, hD_vals.2.1])
    exact slideReachable_of_same_split_and_tileReachable hD_irr hD_conn hlo₁ hlo₂
      (tileReach_to_tileReachable htile)

end AlFranSimpsonTuffley
