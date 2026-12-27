module

public import CzabarkaDaryTree.TopoTree
public import Mathlib.Data.Fintype.Pi

/-!
# Exact Root-Splitting Recursion for `E_6^3`

This module proves Lemma 1 (`copyCount_E63_node`): for every internal node
`T = .node m hm ch` of arbitrary outdegree `m >= 2`,
`c(E_6^3, T) = ∑ i, c(E_6^3, ch i) + ∑_{s ∈ univ.powersetCard 3} ∏ i ∈ s, choose |ch i| 2`.
It also derives immediate vanishing on binary trees and stars.
-/

@[expose] public section

namespace CzabarkaDaryTree

namespace TopoTree

open scoped Classical

theorem copyCount_E63_leaf : copyCount .E63 .leaf = 0 :=
  copyCount_eq_zero_of_lt (by simp [leafCount, E63_leafCount])

/-- Lift a leaf subset of child `i` into the parent node. -/
def liftChild {m : ℕ} {ch : Fin m → TopoTree} (i : Fin m)
    (U : Finset (ch i).Leaf) : Finset (Σ j : Fin m, (ch j).Leaf) :=
  U.map (sigmaMkEmb i)

theorem proj_liftChild_self {m : ℕ} {ch : Fin m → TopoTree} (i : Fin m)
    (U : Finset (ch i).Leaf) :
    proj (liftChild (ch := ch) i U) i = U := by
  ext x
  simp only [mem_proj, liftChild, Finset.mem_map, sigmaMkEmb]
  constructor
  · rintro ⟨y, hy, hEq⟩
    have hyx : y = x := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    rwa [← hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem proj_liftChild_ne {m : ℕ} {ch : Fin m → TopoTree} {i j : Fin m} (hij : j ≠ i)
    (U : Finset (ch i).Leaf) :
    proj (liftChild (ch := ch) i U) j = ∅ := by
  ext x
  simp only [mem_proj, liftChild, Finset.mem_map, sigmaMkEmb, Finset.notMem_empty, iff_false]
  rintro ⟨y, _, hEq⟩
  exact hij (congrArg Sigma.fst hEq).symm

theorem active_liftChild {m : ℕ} {ch : Fin m → TopoTree} (i : Fin m)
    {U : Finset (ch i).Leaf} (hU : U.Nonempty) :
    active (liftChild (ch := ch) i U) = {i} := by
  ext j
  simp only [mem_active, Finset.mem_singleton]
  by_cases hji : j = i
  · subst hji
    simp [proj_liftChild_self, hU]
  · simp [proj_liftChild_ne hji, hji]

theorem eq_liftChild_of_active_singleton {m : ℕ} {ch : Fin m → TopoTree}
    {S : Finset (Σ j : Fin m, (ch j).Leaf)} {i : Fin m}
    (hA : active S = {i}) :
    S = liftChild (ch := ch) i (proj S i) := by
  ext ⟨j, x⟩
  simp only [liftChild, Finset.mem_map, sigmaMkEmb, mem_proj]
  constructor
  · intro hS
    have hjA : j ∈ active S := mem_active.mpr ⟨x, mem_proj.mpr hS⟩
    rw [hA, Finset.mem_singleton] at hjA
    subst hjA
    exact ⟨x, hS, rfl⟩
  · rintro ⟨y, hyS, hEq⟩
    cases hEq
    exact hyS

/-- **Lemma 1 (Exact root-splitting recursion).**
For every internal node `T = .node m hm ch` with `m >= 2`,
`c(E_6^3, T) = ∑ i, c(E_6^3, ch i) + ∑_{s ∈ univ.powersetCard 3} ∏ i ∈ s, choose |ch i| 2`. -/
theorem copyCount_E63_node (m : ℕ) (hm : 2 ≤ m) (ch : Fin m → TopoTree) :
    copyCount .E63 (.node m hm ch) =
      ∑ i : Fin m, copyCount .E63 (ch i) +
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        ∏ i ∈ s, Nat.choose (ch i).leafCount 2 := by
  let T : TopoTree := .node m hm ch
  let Good : Finset (Finset T.Leaf) :=
    ((Finset.univ : Finset T.Leaf).powersetCard 6).filter
      (fun S => ∃ t, T.restrictOpt S = some t ∧ t.Iso .E63)
  have hcopy : copyCount .E63 T = Good.card := by
    simp only [copyCount, E63_leafCount, Good, T]
  let G1 : Finset (Finset T.Leaf) := Good.filter (fun S => (active S).card = 1)
  let G2 : Finset (Finset T.Leaf) := Good.filter (fun S => 2 ≤ (active S).card)
  have hGood_eq : Good = G1 ∪ G2 := by
    ext S
    simp only [G1, G2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hS
      have hcard6 : S.card = 6 := by
        simp only [Good, Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact hS.1.2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hApos : 0 < (active S).card := (active_nonempty_iff.mpr hne).card_pos
      by_cases h1 : (active S).card = 1
      · exact Or.inl ⟨hS, h1⟩
      · exact Or.inr ⟨hS, by omega⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hDisj12 : Disjoint G1 G2 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [G1, G2, Finset.mem_filter] at h1 h2
    omega
  -- Part 1: G1.card = ∑ i, copyCount .E63 (ch i)
  let F1 : (i : Fin m) → Finset (Finset (ch i).Leaf) := fun i =>
    ((Finset.univ : Finset (ch i).Leaf).powersetCard 6).filter
      (fun U => ∃ t, (ch i).restrictOpt U = some t ∧ t.Iso .E63)
  have hG1_eq : G1 = Finset.univ.biUnion (fun i : Fin m => (F1 i).image (liftChild (ch := ch) i)) := by
    ext S
    simp only [G1, Good, F1, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image]
    constructor
    · rintro ⟨⟨hcard6, t, ht, hiso⟩, hA1⟩
      set i := (active S).orderEmbOfFin hA1 ⟨0, by omega⟩
      have hA : active S = {i} := active_eq_singleton_of_card_one hA1
      refine ⟨i, proj S i, ⟨?_, t, ?_, hiso⟩, (eq_liftChild_of_active_singleton hA).symm⟩
      · rw [card_eq_sum_active_proj, hA, Finset.sum_singleton] at hcard6
        exact hcard6
      · rw [← restrictOpt_node_of_active_card_one (hm := hm) hA]
        exact ht
    · rintro ⟨i, U, ⟨hU6, t, ht, hiso⟩, rfl⟩
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      have hA : active (liftChild (ch := ch) i U) = {i} := active_liftChild i hUne
      refine ⟨⟨?_, t, ?_, hiso⟩, by simp [hA]⟩
      · exact (Finset.card_map _).trans hU6
      · rw [restrictOpt_node_of_active_card_one (hm := hm) hA, proj_liftChild_self]
        exact ht
  have hG1_card : G1.card = ∑ i : Fin m, copyCount .E63 (ch i) := by
    rw [hG1_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.card_image_of_injective]
      · simp only [copyCount, E63_leafCount, F1]
      · intro U₁ U₂ hEq
        have := congrArg (fun S => proj S i) hEq
        simpa [proj_liftChild_self] using this
    · intro i _ j _ hij
      change Disjoint ((F1 i).image (liftChild (ch := ch) i))
        ((F1 j).image (liftChild (ch := ch) j))
      rw [Finset.disjoint_left]
      intro S hSi hSj
      simp only [Finset.mem_image, F1, Finset.mem_filter, Finset.mem_powersetCard] at hSi hSj
      rcases hSi with ⟨U₁, ⟨⟨_, hU₁6⟩, _⟩, rfl⟩
      rcases hSj with ⟨U₂, ⟨⟨_, hU₂6⟩, _⟩, hEq⟩
      have h1 : active (liftChild (ch := ch) i U₁) = {i} :=
        active_liftChild i (Finset.card_pos.mp (by omega))
      have h2 : active (liftChild (ch := ch) j U₂) = {j} :=
        active_liftChild j (Finset.card_pos.mp (by omega))
      rw [hEq, h1] at h2
      exact hij (Finset.singleton_injective h2)
  have hnode_eq_E63 : ∀ {k : ℕ} {hk : 2 ≤ k} {ch' : Fin k → TopoTree},
      TopoTree.node k hk ch' = TopoTree.E63 → k = 3 ∧ ∀ j : Fin k, ch' j = .C2 := by
    intro k hk ch' h
    have hk3 : k = 3 := by cases h; rfl
    subst hk3
    refine ⟨rfl, fun j => ?_⟩
    cases h
    rfl
  -- Part 2: characterize G2 and partition by active S ∈ univ.powersetCard 3
  have hmem_G2 : ∀ S : Finset T.Leaf,
      S ∈ G2 ↔ (active S).card = 3 ∧ ∀ i ∈ active S, (proj S i).card = 2 := by
    intro S
    simp only [G2, Good, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨⟨_, t, ht, hiso⟩, hA2⟩
      rw [restrictOpt_node_of_active_two_le (hm := hm) hA2] at ht
      injection ht with ht'
      subst ht'
      rw [iso_E63_iff_eq] at hiso
      obtain ⟨hcard3, hch_C2⟩ := hnode_eq_E63 hiso
      refine ⟨hcard3, fun i hi => ?_⟩
      set e := (active S).orderEmbOfFin rfl
      have hrange : Set.range e = (active S : Set (Fin m)) := Finset.range_orderEmbOfFin _ rfl
      have hi_range : i ∈ Set.range e := by rw [hrange]; exact hi
      rcases hi_range with ⟨j, rfl⟩
      have hjne : (proj S (e j)).Nonempty := mem_active.mp hi
      have hjis : ((ch (e j)).restrictOpt (proj S (e j))).isSome :=
        (restrictOpt_isSome_iff _ _).mpr hjne
      cases hopt : (ch (e j)).restrictOpt (proj S (e j)) with
      | none => simp [hopt] at hjis
      | some u =>
        have hu_eq : u = .C2 := by
          have hval := hch_C2 j
          simpa [e, hopt] using hval
        rw [← restrictOpt_leafCount (ch (e j)) hopt, hu_eq, C2_leafCount]
    · rintro ⟨hA3, hproj2⟩
      have hA2 : 2 ≤ (active S).card := by omega
      have hcard6 : S.card = 6 := by
        rw [card_eq_sum_active_proj]
        calc
          ∑ i ∈ active S, (proj S i).card = ∑ _i ∈ active S, 2 :=
            Finset.sum_congr rfl (fun i hi => hproj2 i hi)
          _ = (active S).card * 2 := by simp
          _ = 6 := by omega
      refine ⟨⟨hcard6, _, restrictOpt_node_of_active_two_le (hm := hm) hA2, ?_⟩, hA2⟩
      refine Iso.node (finCongr hA3) (fun j => ?_)
      set e := (active S).orderEmbOfFin rfl
      have hjmem : e j ∈ active S := Finset.orderEmbOfFin_mem (active S) rfl j
      have hj2 : (proj S (e j)).card = 2 := hproj2 (e j) hjmem
      have hjne : (proj S (e j)).Nonempty := Finset.card_pos.mp (by omega)
      have hjis : ((ch (e j)).restrictOpt (proj S (e j))).isSome :=
        (restrictOpt_isSome_iff _ _).mpr hjne
      cases hopt : (ch (e j)).restrictOpt (proj S (e j)) with
      | none => simp [hopt] at hjis
      | some u =>
        simp only [Option.getD_some]
        exact iso_C2_iff.mpr ((restrictOpt_leafCount (ch (e j)) hopt).trans hj2)
  let Fiber : Finset (Fin m) → Finset (Finset T.Leaf) :=
    fun s => G2.filter (fun S => active S = s)
  have hG2_eq : G2 = ((Finset.univ : Finset (Fin m)).powersetCard 3).biUnion Fiber := by
    ext S
    simp only [Fiber, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter]
    constructor
    · intro hS
      exact ⟨active S, (hmem_G2 S).mp hS |>.1, hS, rfl⟩
    · rintro ⟨_, _, hS, _⟩
      exact hS
  have hFiber_card : ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      (Fiber s).card = ∏ i ∈ s, Nat.choose (ch i).leafCount 2 := by
    intro s hs
    have hs3 : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    let P := Fintype.piFinset (fun i : s => (Finset.univ : Finset (ch i.val).Leaf).powersetCard 2)
    have hP_card : P.card = ∏ i ∈ s, Nat.choose (ch i).leafCount 2 := by
      rw [Fintype.card_piFinset]
      calc
        ∏ i : s, ((Finset.univ : Finset (ch i.val).Leaf).powersetCard 2).card
            = ∏ i : s, Nat.choose (ch i.val).leafCount 2 := by
              refine Finset.prod_congr rfl (fun i _ => ?_)
              rw [Finset.card_powersetCard, Finset.card_univ, card_leaf]
        _ = ∏ i ∈ s, Nat.choose (ch i).leafCount 2 :=
            Finset.prod_coe_sort s (fun i => Nat.choose (ch i).leafCount 2)
    rw [← hP_card]
    symm
    refine Finset.card_bij
      (fun f _ => s.attach.biUnion (fun i => liftChild (ch := ch) i.val (f i)))
      (fun f hf => ?_)
      (fun f₁ _ f₂ _ hEq => ?_)
      (fun S hS => ?_)
    · have hproj_f : ∀ i : Fin m,
          proj (s.attach.biUnion (fun k => liftChild (ch := ch) k.val (f k))) i =
            if hi : i ∈ s then f ⟨i, hi⟩ else ∅ := by
        intro i
        ext x
        simp only [mem_proj, Finset.mem_biUnion, Finset.mem_attach, true_and, liftChild,
          Finset.mem_map, sigmaMkEmb]
        split_ifs with hi
        · constructor
          · rintro ⟨⟨k, hk⟩, y, hy, hEq⟩
            have hki : k = i := congrArg Sigma.fst hEq
            subst hki
            have hyx : y = x := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
            rwa [← hyx]
          · intro hx
            exact ⟨⟨i, hi⟩, x, hx, rfl⟩
        · simp only [Finset.notMem_empty, iff_false, not_exists]
          rintro ⟨k, hk⟩ y ⟨_, hEq⟩
          have hki : k = i := congrArg Sigma.fst hEq
          exact hi (hki ▸ hk)
      have hact_f : active (s.attach.biUnion (fun k => liftChild (ch := ch) k.val (f k))) = s := by
        ext i
        rw [mem_active, hproj_f i]
        split_ifs with hi
        · simp only [hi, iff_true]
          have hfi := Fintype.mem_piFinset.mp hf ⟨i, hi⟩
          have hcard2 := (Finset.mem_powersetCard.mp hfi).2
          exact Finset.card_pos.mp (by omega)
        · simp [hi]
      simp only [Fiber, Finset.mem_filter, hmem_G2, hact_f]
      refine ⟨⟨hs3, fun i hi => ?_⟩, trivial⟩
      rw [hproj_f i, dite_eq_left hi]
      exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf ⟨i, hi⟩)).2
    · funext ⟨i, hi⟩
      have hproj_eq := congrArg (fun S => proj S i) hEq
      have hproj_f : ∀ g : (k : s) → Finset (ch k.val).Leaf,
          proj (s.attach.biUnion (fun k => liftChild (ch := ch) k.val (g k))) i = g ⟨i, hi⟩ := by
        intro g
        ext x
        simp only [mem_proj, Finset.mem_biUnion, Finset.mem_attach, true_and, liftChild,
          Finset.mem_map, sigmaMkEmb]
        constructor
        · rintro ⟨⟨k, hk⟩, y, hy, hEq'⟩
          have hki : k = i := congrArg Sigma.fst hEq'
          subst hki
          have hyx : y = x := eq_of_heq (Sigma.mk.inj_iff.mp hEq').2
          rwa [← hyx]
        · intro hx
          exact ⟨⟨i, hi⟩, x, hx, rfl⟩
      rw [hproj_f f₁, hproj_f f₂] at hproj_eq
      exact hproj_eq
    · simp only [Fiber, Finset.mem_filter, hmem_G2] at hS
      rcases hS with ⟨⟨_, hproj2⟩, hactS⟩
      refine ⟨fun i : s => proj S i.val, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro ⟨i, hi⟩
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hproj2 i (hactS.symm ▸ hi)⟩
      · ext ⟨i, x⟩
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, liftChild, Finset.mem_map,
          sigmaMkEmb, mem_proj]
        constructor
        · rintro ⟨⟨k, _⟩, y, hy, hEq⟩
          cases hEq
          exact hy
        · intro hix
          have hiA : i ∈ s := hactS ▸ mem_active.mpr ⟨x, mem_proj.mpr hix⟩
          exact ⟨⟨i, hiA⟩, x, hix, rfl⟩
  have hG2_card : G2.card =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        ∏ i ∈ s, Nat.choose (ch i).leafCount 2 := by
    rw [hG2_eq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl hFiber_card
    · intro s₁ _ s₂ _ hne
      change Disjoint (Fiber s₁) (Fiber s₂)
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Fiber, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hcopy, hGood_eq, Finset.card_union_of_disjoint hDisj12, hG1_card, hG2_card]

/-- Every binary tree contains zero copies of `E_6^3`. -/
theorem copyCount_E63_of_isBinary : {T : TopoTree} → T.IsBinary → copyCount .E63 T = 0
  | .leaf, _ => copyCount_E63_leaf
  | .node m hm ch, ⟨hle, hch⟩ => by
    rw [copyCount_E63_node]
    have hsum1 : ∑ i : Fin m, copyCount .E63 (ch i) = 0 :=
      Finset.sum_eq_zero (fun i _ => copyCount_E63_of_isBinary (hch i))
    have hemp : (Finset.univ : Finset (Fin m)).powersetCard 3 = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp; omega)
    simp [hsum1, hemp]

/-- Every star tree contains zero copies of `E_6^3`. -/
theorem copyCount_E63_of_isStar : {T : TopoTree} → T.IsStar → copyCount .E63 T = 0
  | .leaf, _ => copyCount_E63_leaf
  | .node m hm ch, hstar => by
    rw [copyCount_E63_node]
    have hsum1 : ∑ i : Fin m, copyCount .E63 (ch i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hstar i]; exact copyCount_E63_leaf)
    have hsum2 : ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        ∏ i ∈ s, Nat.choose (ch i).leafCount 2 = 0 := by
      refine Finset.sum_eq_zero (fun s hs => ?_)
      have hs3 : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      refine Finset.prod_eq_zero hi ?_
      rw [hstar i]
      rfl
    rw [hsum1, hsum2]

end TopoTree

end CzabarkaDaryTree
