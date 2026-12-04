module

public import OriginalClaim

@[expose] public section

namespace OMA.Mo363264

open OMA.S_mo_363264

private structure DiscreteNat where
  val : ℕ

private instance : PartialOrder DiscreteNat where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ hab hbc := Eq.trans hab hbc
  le_antisymm _ _ hab _ := hab

private theorem discrete_distributive (κ : Cardinal) : distributive DiscreteNat κ := by
  intro J _ D hD p
  refine ⟨p, le_rfl, Set.mem_iInter.mpr ?_⟩
  intro j
  obtain ⟨q, hqp, hq⟩ := (hD j).1 p
  change q = p at hqp
  exact hqp ▸ hq

private abbrev Conditions (A : Type) :=
  OrderDual {s : Set (A × Bool) // s.Countable ∧
    ∀ a b c, (a, b) ∈ s → (a, c) ∈ s → b = c}

private theorem lower_bound {A : Type} (f : ℕ → Conditions A) (hf : Antitone f) :
    ∃ q : Conditions A, ∀ n, q ≤ f n := by
  let s : Set (A × Bool) := ⋃ n, (f n).val
  have hc : s.Countable := Set.countable_iUnion fun n => (f n).property.1
  have hfun : ∀ a b c, (a, b) ∈ s → (a, c) ∈ s → b = c := by
    intro a b c hb hc
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hc
    have hn' : (f n).val ⊆ (f (max n m)).val := hf (le_max_left n m)
    have hm' : (f m).val ⊆ (f (max n m)).val := hf (le_max_right n m)
    exact (f (max n m)).property.2 a b c (hn' hn) (hm' hm)
  refine ⟨⟨s, hc, hfun⟩, ?_⟩
  intro n
  exact Set.subset_iUnion (fun k => (f k).val) n

private theorem conditions_distributive (A : Type) (κ : Cardinal)
    (hκ : κ ≤ Order.succ Cardinal.aleph0) : distributive (Conditions A) κ := by
  classical
  intro J hJ D hD p
  have hcount : Cardinal.mk J ≤ Cardinal.mk ℕ := by
    rw [Cardinal.mk_nat]
    exact Order.lt_succ_iff.mp (hJ.trans_le hκ)
  obtain ⟨e⟩ := (Cardinal.le_def J ℕ).mp hcount
  let step (n : ℕ) (q : Conditions A) : Conditions A :=
    if h : ∃ j, e j = n then Classical.choose ((hD h.choose).1 q) else q
  have hstep (n : ℕ) (q : Conditions A) : step n q ≤ q := by
    unfold step
    split
    next h => exact (Classical.choose_spec ((hD h.choose).1 q)).1
    next => exact le_rfl
  have hmem (j : J) (q : Conditions A) : step (e j) q ∈ D j := by
    unfold step
    rw [dif_pos (show ∃ k, e k = e j from ⟨j, rfl⟩)]
    let h : ∃ k, e k = e j := ⟨j, rfl⟩
    change Classical.choose ((hD h.choose).1 q) ∈ D j
    have he : h.choose = j := e.injective h.choose_spec
    have hsub : D h.choose ⊆ D j := by rw [he]
    exact hsub (Classical.choose_spec ((hD h.choose).1 q)).2
  let f : ℕ → Conditions A := Nat.rec p step
  have hf : Antitone f := antitone_nat_of_succ_le fun n => hstep n (f n)
  obtain ⟨q, hq⟩ := lower_bound f hf
  refine ⟨q, hq 0, Set.mem_iInter.mpr ?_⟩
  intro j
  exact (hD j).2 (hq (e j + 1)) (hmem j (f (e j)))

private theorem extend (A : Type) (p : Conditions A) (a : A) :
    ∃ q : Conditions A, q ≤ p ∧ ∃ b : Bool, (a, b) ∈ q.val := by
  classical
  by_cases h : ∃ b : Bool, (a, b) ∈ p.val
  · exact ⟨p, le_rfl, h⟩
  let s := insert (a, false) p.val
  have hfun : ∀ x b c, (x, b) ∈ s → (x, c) ∈ s → b = c := by
    intro x b c hb hc
    rcases Set.mem_insert_iff.mp hb with hb | hb <;>
      rcases Set.mem_insert_iff.mp hc with hc | hc
    · exact congrArg Prod.snd (hb.trans hc.symm)
    · have hxa : x = a := congrArg Prod.fst hb
      subst x
      exact False.elim (h ⟨c, hc⟩)
    · have hxa : x = a := congrArg Prod.fst hc
      subst x
      exact False.elim (h ⟨b, hb⟩)
    · exact p.property.2 x b c hb hc
  refine ⟨⟨s, p.property.1.insert _, hfun⟩, Set.subset_insert _ _, false, ?_⟩
  exact Set.mem_insert _ _

private abbrev Index : Type := Quotient.out (Order.succ (α := Cardinal) Cardinal.aleph0)

private instance : Uncountable Index := by
  rw [uncountable_iff_not_countable, ← Cardinal.mk_le_aleph0_iff]
  change ¬ Cardinal.mk (Quotient.out (Order.succ (α := Cardinal) Cardinal.aleph0)) ≤
    Cardinal.aleph0
  rw [Cardinal.mk_out]
  exact not_le.mpr (Order.lt_succ (Cardinal.aleph0 : Cardinal))

private abbrev factors : ℕ → PartOrd
  | 0 => PartOrd.of (Set Index)
  | 1 => PartOrd.of DiscreteNat
  | 2 => PartOrd.of (Conditions Index)
  | _ + 3 => PartOrd.of DiscreteNat

private theorem factors_distributive (n : ℕ) :
    distributive (factors (n + 1)) (Order.succ (Cardinal.mk (factors n))) := by
  rcases n with _ | _ | n
  · exact discrete_distributive _
  · apply conditions_distributive
    apply Order.succ_mono
    rw [← Cardinal.mk_nat]
    exact Cardinal.mk_le_of_injective (f := DiscreteNat.val) (by
      intro a b hab
      cases a
      cases b
      cases hab
      rfl)
  · exact discrete_distributive _

private theorem product_not_distributive :
    ¬ distributive ((n : ℕ) → factors (n + 1)) (Cardinal.mk (factors 0)) := by
  classical
  intro h
  let D (a : Index) : Set ((n : ℕ) → factors (n + 1)) :=
    {p | ∃ b : Bool, (a, b) ∈ (p 1).val}
  have hD (a : Index) : forcingDense (D a) ∧ IsLowerSet (D a) := by
    constructor
    · intro p
      obtain ⟨q, hqp, hq⟩ := extend Index (p 1) a
      refine ⟨Function.update p 1 q, ?_, ?_⟩
      · intro n
        by_cases hn : n = 1
        · subst n
          simpa only [Function.update_self] using hqp
        · simpa only [Function.update_of_ne hn] using (le_rfl : p n ≤ p n)
      · change ∃ b : Bool, (a, b) ∈ (Function.update p 1 q 1).val
        simpa only [Function.update_self] using hq
    · intro p q hqp hp
      obtain ⟨b, hb⟩ := hp
      have hs : (p 1).val ⊆ (q 1).val := hqp 1
      exact ⟨b, hs hb⟩
  have hcard : Cardinal.mk Index < Cardinal.mk (factors 0) := by
    change Cardinal.mk Index < Cardinal.mk (Set Index)
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  let p : (n : ℕ) → factors (n + 1)
    | 0 => ⟨0⟩
    | 1 => ⟨∅, Set.countable_empty, by simp⟩
    | _ + 2 => ⟨0⟩
  obtain ⟨q, _, hq⟩ := h Index hcard D hD p
  have hs : Prod.fst '' (q 1).val = (Set.univ : Set Index) := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨b, hb⟩ := Set.mem_iInter.mp hq a
    exact ⟨(a, b), hb, rfl⟩
  exact Set.not_countable_univ (hs ▸ (q 1).property.1.image Prod.fst)

end OMA.Mo363264

theorem OMA.solution : @OMA.S_mo_363264.claim := by
  intro h
  exact OMA.Mo363264.product_not_distributive
    (h OMA.Mo363264.factors OMA.Mo363264.factors_distributive)
