import OMAStatements.S_mo_488172

open OMA.S_mo_488172 CelticTransfer CelticColors Polynomial
open scoped Classical

theorem celticPairingsAuxLength {α : Type} [DecidableEq α] (k : ℕ) (l : List α)
    (hl : l.length < k) : (pairingsAux k l).length = matchingCount l.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    match l with
    | [] => rfl
    | [a] => rfl
    | a :: x :: xs =>
      simp only [pairingsAux, List.length_flatMap, List.length_map, List.length_cons,
        matchingCount]
      have hlen : ∀ b ∈ x :: xs, (pairingsAux k ((x :: xs).erase b)).length =
          matchingCount xs.length := by
        intro b hb
        have h := List.length_erase_of_mem hb
        rw [List.length_cons, Nat.add_sub_cancel] at h
        rw [ih _ (by simp only [List.length_cons] at hl; omega), h]
      rw [List.map_congr_left hlen]
      change (List.map (Function.const α (matchingCount xs.length)) (x :: xs)).sum = _
      rw [List.map_const, List.sum_replicate, List.length_cons]
      rfl

theorem celticConfigurationsLength {α : Type} [DecidableEq α] (ts : List (List α)) :
    (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [configurations, List.length_flatMap, List.length_map,
      List.map_cons, List.prod_cons]
    change ((pairings t).map (Function.const _ (configurations ts).length)).sum = _
    rw [List.map_const, List.sum_replicate, nsmul_eq_mul, ih, pairings,
      celticPairingsAuxLength _ _ (by omega)]
    rfl

theorem celticSumFlatMap {A M : Type} [AddMonoid M] (l : List A) (f : A → List M) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem celticTransferSum {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α)
    (ts : List (List α)) (w : α → α) :
    transfer b γ ts w = ((configurations ts).map (fun ps => X ^ score b γ w ps)).sum := by
  induction ts generalizing w with
  | nil => simp [transfer, configurations, score]
  | cons t ts ih =>
    simp only [transfer, configurations, List.map_flatMap, celticSumFlatMap]
    apply congrArg List.sum
    refine List.map_congr_left fun p _ => ?_
    rw [ih, List.map_map, ← List.sum_map_mul_left]
    apply congrArg List.sum
    refine List.map_congr_left fun ps _ => ?_
    exact (pow_add (X : ℕ[X]) (install w p).1 (score b γ (install w p).2 ps)).symm

theorem celticMonomialCoeff {A : Type} (l : List A) (f : A → ℕ) (g : ℕ) :
    (((l.map (fun a => (X : ℕ[X]) ^ f a)).sum).coeff g) =
      (l.filter (fun a => f a = g)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, Polynomial.coeff_X_pow]
    by_cases h : f a = g
    · simp [h, Nat.add_comm]
    · simp [h, Ne.symm h]

theorem celticMonomialEval {A : Type} (l : List A) (f : A → ℕ) :
    ((l.map (fun a => (X : ℕ[X]) ^ f a)).sum).eval 1 = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [ih, Nat.add_comm]

theorem celticSquareConfigurationsLength (n : ℕ) :
    (configurations (CelticSquare.tiles n)).length = 3 ^ (n*n) := by
  have hn : (CelticSquare.tiles n).length = n*n := by
    simp [CelticSquare.tiles, List.length_flatten, List.map_ofFn, List.sum_ofFn,
      Finset.sum_const]
  have ht : ∀ t ∈ CelticSquare.tiles n, matchingCount t.length = 3 := by
    intro t h
    simp only [CelticSquare.tiles, List.mem_flatten, List.mem_ofFn] at h
    obtain ⟨row, ⟨r, rfl⟩, ht⟩ := h
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp ht
    rfl
  rw [celticConfigurationsLength, List.map_congr_left ht]
  change ((CelticSquare.tiles n).map (Function.const _ 3)).prod = _
  rw [List.map_const, List.prod_replicate, hn]

noncomputable def celticExtensionComplement {B C Q : Type} (f : B → C) (c : B → Q)
    (hc : agrees f c) : Extension f c ≃ ({x : C // x ∉ Set.range f} → Q) := by
  classical
  refine ⟨fun h x => h.val x.val, fun g => ⟨fun x => if hx : x ∈ Set.range f then
    c (Classical.choose hx) else g ⟨x, hx⟩, ?_⟩, ?_, ?_⟩
  · intro b
    have hb : f b ∈ Set.range f := ⟨b, rfl⟩
    simp only [dif_pos hb]
    exact hc _ _ (Classical.choose_spec hb)
  · intro h
    apply Subtype.ext
    funext x
    dsimp
    split
    · rename_i hx
      exact (h.property _).symm.trans (congrArg h.val (Classical.choose_spec hx))
    · rfl
  · intro g
    funext x
    exact dif_neg x.property

theorem celticExtensionCard {B C Q : Type} [Finite C] (f : B → C) (c : B → Q) :
    Nat.card (Extension f c) =
      if agrees f c then (Nat.card Q) ^ Nat.card {x : C // x ∉ Set.range f} else 0 := by
  by_cases hc : agrees f c
  · rw [if_pos hc, Nat.card_congr (celticExtensionComplement f c hc), Nat.card_fun]
  · rw [if_neg hc, Nat.card_eq_zero]
    left
    refine ⟨fun h => hc ?_⟩
    intro i j hij
    exact (h.property i).symm.trans ((congrArg h.val hij).trans (h.property j))

section
variable {V E B Q : Type} {P : V → Type}
variable (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q)

abbrev CelticCompatible (s : Routing P) :=
  {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)}

def celticSwap :
    (Σ χ : FixedColor bd c, (v : V) → LocalMatch edge χ.val v) ≃
      (Σ s : Routing P, CelticCompatible edge bd c s) where
  toFun x := ⟨fun v => (x.2 v).val, ⟨x.1, fun v => (x.2 v).property⟩⟩
  invFun x := ⟨x.2.val, fun v => ⟨x.1 v, x.2.property v⟩⟩
  left_inv := by rintro ⟨χ, m⟩; rfl
  right_inv := by rintro ⟨s, χ, h⟩; rfl

def celticComponentColors (s : Routing P) :
    CelticCompatible edge bd c s ≃ Extension (component edge s ∘ bd) c := by
  let lift (χ : CelticCompatible edge bd c s) : Component edge s → Q :=
    Quotient.lift χ.val.val (by
      intro a b hab
      change Relation.EqvGen (adjacent edge s) a b at hab
      induction hab with
      | rel _ _ hab =>
        obtain ⟨v, i, rfl, rfl⟩ := hab
        exact χ.property v i
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  refine ⟨fun χ => ⟨lift χ, χ.val.property⟩,
    fun h => ⟨⟨h.val ∘ component edge s, h.property⟩, ?_⟩, ?_, ?_⟩
  · intro v i
    exact congrArg h.val (Quotient.sound (Relation.EqvGen.rel _ _ ⟨v, i, rfl, rfl⟩))
  · intro χ
    rfl
  · intro h
    apply Subtype.ext
    funext x
    exact Quotient.inductionOn x (fun _ => rfl)

theorem celticColorsCount [Fintype V] [∀ v, Fintype (P v)] [Fintype E] [Fintype Q] :
    (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
      ∑ s : Routing P, if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0 := by
  calc
    _ = Nat.card (Σ χ : FixedColor bd c, (v : V) → LocalMatch edge χ.val v) := by
      rw [Nat.card_sigma]
      exact Finset.sum_congr rfl fun χ _ => Nat.card_pi.symm
    _ = Nat.card (Σ s : Routing P, CelticCompatible edge bd c s) :=
      Nat.card_congr (celticSwap edge bd c)
    _ = _ := by
      rw [Nat.card_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.card_congr (celticComponentColors edge bd c s)]
      exact celticExtensionCard _ _

end

theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    simp [CelticSquare.distribution, celticTransferSum, celticMonomialCoeff,
      celticSquareConfigurationsLength]
  · intro n
    rw [CelticSquare.distribution, celticTransferSum, celticMonomialEval,
      celticSquareConfigurationsLength]
  · intro α _ b γ w ts g
    exact ⟨by rw [celticTransferSum, celticMonomialCoeff], celticConfigurationsLength ts⟩
  · intro V E B Q P _ _ _ _ edge bd c
    exact celticColorsCount edge bd c
