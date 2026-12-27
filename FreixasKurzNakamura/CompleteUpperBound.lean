module

public import Mathlib.Data.Finset.Sort
public import FreixasKurzNakamura.BinaryWeightFamily

/-!
# Universal Upper Bound for All Complete Simple Games (Theorem 1.1(a), (c) & Prop. 4.3)

This module formalizes Section 4 of the paper:
- Sorting players of any complete simple game by the total desirability preorder `⊒`.
- Lemma 4.1 (`threshold_cut`): Order-theoretic threshold decomposition `N = H⁺ ⊔ L'`.
- Lemma 4.2 (`exp_heavy_matching`): Exponential heavy-matching lemma.
- `theorem1_1a_complete_upper_bound`: `t ≤ 2^r + r` for every vetoer-free complete simple game
  with `ν = n - r`.
- `prop4_3_no_small_complete`: Non-existence of vetoer-free complete simple games with `n ≤ t ≤ 4`.
- `theorem1_1c_exact_weighted_and_complete`: Exact unified determination
  `NakT(n, t) = NakC(n, t) = n - nakThreshold t` for all `t ≥ 5, n ≥ t`.
-/

@[expose] public section

namespace FreixasKurzNakamura

open Finset

/-- Tie-broken total linear order refining `G.Desirable` for a complete simple game. -/
private def sortedRel {n : ℕ} (G : SimpleGame n) (x y : Fin n) : Prop :=
  G.Desirable x y ∧ (G.Desirable y x → x ≤ y)

private lemma sortedRel_trans {n : ℕ} (G : SimpleGame n) :
    IsTrans (Fin n) (sortedRel G) := by
  refine ⟨fun a b c hab hbc => ⟨G.desirable_trans hab.1 hbc.1, fun hca => ?_⟩⟩
  have hba : G.Desirable b a := G.desirable_trans hbc.1 hca
  have hcb : G.Desirable c b := G.desirable_trans hca hab.1
  exact (hab.2 hba).trans (hbc.2 hcb)

private lemma sortedRel_antisymm {n : ℕ} (G : SimpleGame n) :
    Std.Antisymm (sortedRel G) := by
  refine ⟨fun a b hab hba => le_antisymm (hab.2 hba.1) (hba.2 hab.1)⟩

private lemma sortedRel_total {n : ℕ} (G : SimpleGame n) (hc : G.IsComplete) :
    Std.Total (sortedRel G) := by
  refine ⟨fun a b => ?_⟩
  rcases hc a b with hab | hba
  · by_cases hba : G.Desirable b a
    · rcases le_total a b with hle | hle
      · exact Or.inl ⟨hab, fun _ => hle⟩
      · exact Or.inr ⟨hba, fun _ => hle⟩
    · exact Or.inl ⟨hab, fun h => absurd h hba⟩
  · by_cases hab : G.Desirable a b
    · rcases le_total a b with hle | hle
      · exact Or.inl ⟨hab, fun _ => hle⟩
      · exact Or.inr ⟨hba, fun _ => hle⟩
    · exact Or.inr ⟨hba, fun h => absurd h hab⟩

/-- Every complete simple game can be relabeled by a permutation `e : Fin n ≃ Fin n` so that
players are ordered in nonincreasing desirability (`i ≤ j → Desirable i j`). -/
lemma exists_sorted_relabel {n : ℕ} (G : SimpleGame n) (hc : G.IsComplete) :
    ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, i ≤ j → (G.relabel e).Desirable i j := by
  classical
  have : IsTrans (Fin n) (sortedRel G) := sortedRel_trans G
  have : Std.Antisymm (sortedRel G) := sortedRel_antisymm G
  have : Std.Total (sortedRel G) := sortedRel_total G hc
  let L : List (Fin n) := Finset.univ.sort (sortedRel G)
  have hlen : L.length = n := by
    simp [L]
  have hnodup : L.Nodup := Finset.sort_nodup Finset.univ (sortedRel G)
  have hpw : L.Pairwise (sortedRel G) := Finset.pairwise_sort Finset.univ (sortedRel G)
  let f : Fin n → Fin n := fun i => L[i.val]'(by omega)
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := by
      intro i j hij
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
      exact Fin.ext (Fin.mk.inj hidx)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨Equiv.ofBijective f hbij, fun i j hij => ?_⟩
  rw [G.relabel_desirable]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact G.desirable_refl _
  · exact (List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt).1

/-- Shift-monotonicity for an ordered game (`∀ i j, i ≤ j → G.Desirable i j`). -/
private lemma shift_omissible {n : ℕ} (G : SimpleGame n)
    (hord : ∀ i j : Fin n, i ≤ j → G.Desirable i j)
    {x y : Fin n} (hxy : x ≤ y) {C : Finset (Fin n)} (hx : x ∉ C) (hy : y ∉ C)
    (ho : G.omissible (insert x C)) : G.omissible (insert y C) :=
  (lemma2_2_desirable_iff_omissible G x y).mp (hord x y hxy) C hx hy ho

/-- Shifting both players of an omissible pair `{x, y}` (`x < y`) upward to `{x', y'}` (`x' < y'`). -/
private lemma shift_pair {n : ℕ} (G : SimpleGame n)
    (hord : ∀ i j : Fin n, i ≤ j → G.Desirable i j)
    {x y x' y' : Fin n} (hx : x ≤ x') (hy : y ≤ y') (hxy : x < y) (hxy' : x' < y')
    (ho : G.omissible {x, y}) : G.omissible {x', y'} := by
  have h1 : G.omissible {x, y'} := by
    by_cases hyEq : y = y'
    · rwa [← hyEq]
    · have ho' : G.omissible (insert y ({x} : Finset (Fin n))) := by
        rwa [Finset.pair_comm]
      have hres := shift_omissible G hord hy (C := {x})
        (by simp [Ne.symm (ne_of_lt hxy)])
        (by simp [Ne.symm (ne_of_lt (lt_of_lt_of_le hxy hy))]) ho'
      rwa [Finset.pair_comm] at hres
  by_cases hxEq : x = x'
  · rwa [← hxEq]
  · exact shift_omissible G hord hx (C := {y'})
      (by simp [ne_of_lt (lt_of_lt_of_le hxy hy)])
      (by simp [ne_of_lt hxy']) h1

/-- Elementary monotonicity: `a ≤ b → 2^a + b ≤ 2^b + a` (equivalent to `s ↦ 2^s - s` increasing). -/
private lemma two_pow_sub_mono {a b : ℕ} (hab : a ≤ b) : 2 ^ a + b ≤ 2 ^ b + a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Ordered version of Theorem 1.1(a): `t ≤ 2^r + r` for a vetoer-free ordered game with `ν = n - r`
and `r ≥ 2`. Implements Lemmas 4.1 and 4.2 and the two-case completion. -/
private lemma complete_upper_bound_ordered {n r : ℕ} (hn : 2 ≤ n) (hr2 : 2 ≤ r) (hrn : r ≤ n)
    (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hord : ∀ i j : Fin n, i ≤ j → G.Desirable i j)
    (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ 2 ^ r + r := by
  classical
  have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
  -- Step 1: Since `r ≥ 2`, `ν < n`, so some omissible pair exists, hence `{n - 2, n - 1} ∈ O`.
  have hex_pair : ∃ x y : Fin n, x < y ∧ G.omissible {x, y} := by
    by_contra hno
    push Not at hno
    have hcard1 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 1 := by
      intro C hC
      by_contra hgt
      have hge2 : 2 ≤ C.card := by omega
      obtain ⟨x, hxC, y, hyC, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
      rcases lt_or_gt_of_ne hxy with hlt | hgt'
      · exact hno x y hlt (G.omissible_mono (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption) hC)
      · exact hno y x hgt' (G.omissible_mono (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption) hC)
    have hle : G.nakamuraNum ≤ ((n - r : ℕ) : ℕ∞) := by rw [hnak]
    rcases (lemma2_1_omissible_partition G hvf (n - r)).mp hle with ⟨f, hfo, hfd, hfcov⟩
    have hsum : ∑ j : Fin (n - r), (f j).card = n := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => hfd i j hij), hfcov, Finset.card_fin]
    have hle_sum : ∑ j : Fin (n - r), (f j).card ≤ ∑ _j : Fin (n - r), 1 :=
      Finset.sum_le_sum fun j _ => hcard1 (f j) (hfo j)
    simp at hle_sum
    omega
  -- Lemma 4.1: Define the threshold cut `a`.
  let cutSet : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, G.omissible {i, ⟨i.val + 1, h⟩}
  have hcut_ne : cutSet.Nonempty := by
    rcases hex_pair with ⟨x, y, hxy, ho⟩
    refine ⟨⟨n - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega, ?_⟩⟩
    have hEq : (⟨(⟨n - 2, by omega⟩ : Fin n).val + 1, by simp; omega⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hEq]
    exact shift_pair G hord (by show x.val ≤ n - 2; omega) (by show y.val ≤ n - 1; omega)
      hxy (by show n - 2 < n - 1; omega) ho
  let a : Fin n := cutSet.min' hcut_ne
  have ha_mem := Finset.mem_filter.mp (Finset.min'_mem cutSet hcut_ne)
  have ha_lt : a.val + 1 < n := ha_mem.2.choose
  have ha_om : G.omissible {a, ⟨a.val + 1, ha_lt⟩} := ha_mem.2.choose_spec
  let Hplus : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i ≤ a
  let L' : Finset (Fin n) := Finset.univ.filter fun i : Fin n => a < i
  have hHplus_card : Hplus.card = a.val + 1 := by
    have hbij : Hplus = (Finset.univ : Finset (Fin (a.val + 1))).map
        ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ := by
      ext x
      simp only [Hplus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.le_def]
      constructor
      · intro hx; exact ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨y, rfl⟩; simp; omega
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hL'_compl : L'ᶜ = Hplus := by
    ext x; simp [L', Hplus]
  have hL'_card : L'.card = n - (a.val + 1) := by
    have hsum := Finset.card_add_card_compl L'
    rw [Fintype.card_fin, hL'_compl, hHplus_card] at hsum
    omega
  -- Lemma 4.1(i): No pair inside `Hplus` is omissible.
  have hH_no_pair : ∀ x y : Fin n, x < y → y ≤ a → ¬ G.omissible {x, y} := by
    intro x y hxy hya ho
    have ha_pos : 1 ≤ a.val := by
      have : x.val < y.val := hxy
      have : y.val ≤ a.val := hya
      omega
    let apred : Fin n := ⟨a.val - 1, by omega⟩
    have hap_lt : apred.val + 1 < n := by simp [apred]; omega
    have hap_eq : (⟨apred.val + 1, hap_lt⟩ : Fin n) = a := Fin.ext (by simp [apred]; omega)
    have ho_ap : G.omissible {apred, ⟨apred.val + 1, hap_lt⟩} := by
      rw [hap_eq]
      exact shift_pair G hord (by show x.val ≤ apred.val; simp [apred]; omega) hya hxy
        (by show apred.val < a.val; simp [apred]; omega) ho
    have hap_in : apred ∈ cutSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap_lt, ho_ap⟩
    have hle := Finset.min'_le cutSet apred hap_in
    have hlt_a : apred < a := by show apred.val < a.val; simp [apred]; omega
    exact hlt_a.not_ge hle
  -- Lemma 4.1(ii): Every pair `{x, y}` with `a ≤ x < y` is omissible.
  have hL_all_pairs : ∀ x y : Fin n, a ≤ x → x < y → G.omissible {x, y} := by
    intro x y hax hxy
    exact shift_pair G hord hax
      (by show a.val + 1 ≤ y.val; have : a.val ≤ x.val := hax; have : x.val < y.val := hxy; omega)
      (by show a.val < a.val + 1; omega) hxy ha_om
  -- Lemma 4.1(iii): `L'.card ≤ 2 * r`.
  have hL'_le_2r : L'.card ≤ 2 * r := by
    let k := (L'.card + 1) / 2
    let pairOf : ℕ → Finset (Fin n) := fun j =>
      if hj : a.val + 2 * j + 1 < n then {⟨a.val + 2 * j, by omega⟩, ⟨a.val + 2 * j + 1, hj⟩}
      else ∅
    let P : Finset (Finset (Fin n)) := (Finset.range k).image pairOf
    have hjk_lt : ∀ j ∈ Finset.range k, a.val + 2 * j + 1 < n := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      omega
    have hpair_disj : ∀ j₁ ∈ Finset.range k, ∀ j₂ ∈ Finset.range k, j₁ ≠ j₂ →
        Disjoint (pairOf j₁) (pairOf j₂) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have h1 := hjk_lt j₁ hj₁
      have h2 := hjk_lt j₂ hj₂
      simp only [pairOf, h1, h2, ↓reduceDIte]
      apply disjoint_pair_pair <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega
    have hinj : Set.InjOn pairOf (Finset.range k : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hd := hpair_disj j₁ hj₁ j₂ hj₂ hne
      have h1 := hjk_lt j₁ hj₁
      have hmem : (⟨a.val + 2 * j₁, by omega⟩ : Fin n) ∈ pairOf j₁ := by
        simp [pairOf, h1]
      exact Finset.disjoint_left.mp hd hmem (heq ▸ hmem)
    have hPcard : P.card = k := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hPo : ∀ C ∈ P, G.omissible C := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
      have h1 := hjk_lt j hj
      simp only [pairOf, h1, ↓reduceDIte]
      exact hL_all_pairs _ _ (by show a.val ≤ a.val + 2 * j; omega)
        (by show a.val + 2 * j < a.val + 2 * j + 1; omega)
    have hPdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨j₂, hj₂, rfl⟩
      have hjne : j₁ ≠ j₂ := fun h => hne (congrArg pairOf h)
      exact hpair_disj j₁ hj₁ j₂ hj₂ hjne
    have hUcard : (P.biUnion id).card = 2 * k := by
      rw [Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hPdisj hC₁ hC₂ hne)]
      have h2 : ∀ C ∈ P, (id C).card = 2 := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
        have h1 := hjk_lt j hj
        simp only [id, pairOf, h1, ↓reduceDIte]
        exact Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hPcard]
      omega
    have hle := nakamuraNum_le_of_disjoint_omissible_family G hvf P hPo hPdisj
    rw [hnak, hPcard, Finset.card_compl, Fintype.card_fin, hUcard] at hle
    have hnat : n - r ≤ k + (n - 2 * k) := Nat.cast_le.mp hle
    have h2kle : 2 * k ≤ n := by omega
    omega
  -- Lemma 4.1(iv): Link family `F(h) = {A ⊆ L' | insert h A ∈ O}` for `h ∈ Hplus`.
  let F : Fin n → Finset (Finset (Fin n)) := fun h =>
    L'.powerset.filter fun A => G.omissible (insert h A)
  have hF_empty : ∀ h : Fin n, ∅ ∈ F h := fun h =>
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simpa using hsing h⟩
  have hF_mono : ∀ h₁ h₂ : Fin n, h₁ ∈ Hplus → h₂ ∈ Hplus → h₁ ≤ h₂ → F h₁ ⊆ F h₂ := by
    intro h₁ h₂ hh₁ hh₂ hle A hA
    rcases Finset.mem_filter.mp hA with ⟨hAL, ho⟩
    have hAL' : A ⊆ L' := Finset.mem_powerset.mp hAL
    have hh₁A : h₁ ∉ A := fun hm =>
      (Finset.mem_filter.mp hh₁).2.not_gt (Finset.mem_filter.mp (hAL' hm)).2
    have hh₂A : h₂ ∉ A := fun hm =>
      (Finset.mem_filter.mp hh₂).2.not_gt (Finset.mem_filter.mp (hAL' hm)).2
    exact Finset.mem_filter.mpr ⟨hAL, shift_omissible G hord hle hh₁A hh₂A ho⟩
  have hF_iff : ∀ h₁ h₂ : Fin n, h₁ ∈ Hplus → h₂ ∈ Hplus →
      (G.DesirEquiv h₁ h₂ ↔ F h₁ = F h₂) := by
    intro h₁ h₂ hh₁ hh₂
    rw [lemma2_2_desirEquiv_iff_omissible]
    constructor
    · intro heq
      ext A
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      refine and_congr_right fun hAL => ?_
      have hh₁A : h₁ ∉ A := fun hm =>
        (Finset.mem_filter.mp hh₁).2.not_gt (Finset.mem_filter.mp (hAL hm)).2
      have hh₂A : h₂ ∉ A := fun hm =>
        (Finset.mem_filter.mp hh₂).2.not_gt (Finset.mem_filter.mp (hAL hm)).2
      exact heq A hh₁A hh₂A
    · intro hFeq C hh₁C hh₂C
      by_cases hCH : ∃ x ∈ C, x ∈ Hplus
      · rcases hCH with ⟨x, hxC, hxH⟩
        have hnot1 : ¬ G.omissible (insert h₁ C) := by
          intro ho
          have hx_ne : x ≠ h₁ := fun h => hh₁C (h ▸ hxC)
          have hpair : G.omissible {x, h₁} := G.omissible_mono (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_insert_of_mem hxC
            · exact Finset.mem_insert_self _ _) ho
          rcases lt_or_gt_of_ne hx_ne with hlt | hgt
          · exact hH_no_pair x h₁ hlt (Finset.mem_filter.mp hh₁).2 hpair
          · exact hH_no_pair h₁ x hgt (Finset.mem_filter.mp hxH).2 (Finset.pair_comm x h₁ ▸ hpair)
        have hnot2 : ¬ G.omissible (insert h₂ C) := by
          intro ho
          have hx_ne : x ≠ h₂ := fun h => hh₂C (h ▸ hxC)
          have hpair : G.omissible {x, h₂} := G.omissible_mono (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_insert_of_mem hxC
            · exact Finset.mem_insert_self _ _) ho
          rcases lt_or_gt_of_ne hx_ne with hlt | hgt
          · exact hH_no_pair x h₂ hlt (Finset.mem_filter.mp hh₂).2 hpair
          · exact hH_no_pair h₂ x hgt (Finset.mem_filter.mp hxH).2 (Finset.pair_comm x h₂ ▸ hpair)
        exact ⟨fun h => absurd h hnot1, fun h => absurd h hnot2⟩
      · push Not at hCH
        have hCL : C ⊆ L' := by
          intro x hxC
          have hxnotH := hCH x hxC
          simp only [Hplus, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxnotH
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnotH⟩
        have hmem := Finset.ext_iff.mp hFeq C
        simp only [F, Finset.mem_filter, Finset.mem_powerset, hCL, true_and] at hmem
        exact hmem
  -- Choose canonical maximal representatives of each equivalence class intersecting `Hplus`.
  let maxRep : Fin n → Fin n := fun x =>
    if hx : x ∈ Hplus then
      (Hplus.filter fun y => G.DesirEquiv x y).max'
        ⟨x, Finset.mem_filter.mpr ⟨hx, G.desirSetoid.refl x⟩⟩
    else x
  have hmaxRep_mem : ∀ x ∈ Hplus, maxRep x ∈ Hplus ∧ G.DesirEquiv x (maxRep x) := by
    intro x hx
    simp only [maxRep, hx, ↓reduceDIte]
    have hne : (Hplus.filter fun y => G.DesirEquiv x y).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hx, G.desirSetoid.refl x⟩⟩
    exact Finset.mem_filter.mp (Finset.max'_mem _ hne)
  have hmaxRep_eq_of_equiv : ∀ x ∈ Hplus, ∀ y ∈ Hplus, G.DesirEquiv x y →
      maxRep x = maxRep y := by
    intro x hx y hy hxy
    simp only [maxRep, hx, hy, ↓reduceDIte]
    have hset : (Hplus.filter fun z => G.DesirEquiv x z) =
        (Hplus.filter fun z => G.DesirEquiv y z) := by
      ext z
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun hxz => G.desirSetoid.trans (G.desirSetoid.symm hxy) hxz,
         fun hyz => G.desirSetoid.trans hxy hyz⟩
    congr 1
  have hmaxRep_a : maxRep a = a := by
    have haH : a ∈ Hplus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have h1 := (hmaxRep_mem a haH).1
    have hle1 : maxRep a ≤ a := (Finset.mem_filter.mp h1).2
    have hle2 : a ≤ maxRep a := by
      simp only [maxRep, haH, ↓reduceDIte]
      exact Finset.le_max' _ a (Finset.mem_filter.mpr ⟨haH, G.desirSetoid.refl a⟩)
    exact le_antisymm hle1 hle2
  let Reps : Finset (Fin n) := Hplus.image maxRep
  let pPlus : ℕ := Reps.card
  have ht_le : G.numTypes ≤ pPlus + L'.card := by
    have hbound := G.numTypes_le_card_add_image_compl L' maxRep fun i j hi hj hij => by
      have hiH : i ∈ Hplus := hL'_compl ▸ Finset.mem_compl.mpr hi
      have hjH : j ∈ Hplus := hL'_compl ▸ Finset.mem_compl.mpr hj
      have h1 := (hmaxRep_mem i hiH).2
      have h2 := (hmaxRep_mem j hjH).2
      rw [hij] at h1
      exact G.desirSetoid.trans h1 (G.desirSetoid.symm h2)
    simpa [hL'_compl, Reps, pPlus] using hbound
  have ha_in_Reps : a ∈ Reps :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hmaxRep_a⟩
  have hReps_sub_H : Reps ⊆ Hplus := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxH, rfl⟩
    exact (hmaxRep_mem x hxH).1
  have hReps_nonequiv : ∀ x ∈ Reps, ∀ y ∈ Reps, x ≠ y → ¬ G.DesirEquiv x y := by
    intro x hx y hy hne heq
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀H, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀H, rfl⟩
    have hx₀y₀ : G.DesirEquiv x₀ y₀ :=
      G.desirSetoid.trans (hmaxRep_mem x₀ hx₀H).2
        (G.desirSetoid.trans heq (G.desirSetoid.symm (hmaxRep_mem y₀ hy₀H).2))
    exact hne (hmaxRep_eq_of_equiv x₀ hx₀H y₀ hy₀H hx₀y₀)
  have hpPlus_pos : 0 < pPlus := Finset.card_pos.mpr ⟨a, ha_in_Reps⟩
  -- Strictly increasing enumeration `h : Fin pPlus ↪o Fin n` of `Reps`.
  let hEmb : Fin pPlus ↪o Fin n := Reps.orderEmbOfFin rfl
  have hh_mem : ∀ i : Fin pPlus, hEmb i ∈ Reps := fun i => Reps.orderEmbOfFin_mem rfl i
  have hh_last : hEmb ⟨pPlus - 1, by omega⟩ = a := by
    have hle1 : hEmb ⟨pPlus - 1, by omega⟩ ≤ a :=
      (Finset.mem_filter.mp (hReps_sub_H (hh_mem _))).2
    have hidx : ∃ i : Fin pPlus, hEmb i = a := by
      have ha_range : a ∈ Set.range hEmb := by
        rw [Finset.range_orderEmbOfFin]
        exact ha_in_Reps
      exact ha_range
    rcases hidx with ⟨i, hiEq⟩
    have hle2 : a ≤ hEmb ⟨pPlus - 1, by omega⟩ := by
      rw [← hiEq]
      exact hEmb.monotone (by show i.val ≤ pPlus - 1; omega)
    exact le_antisymm hle1 hle2
  -- Strict chain of link families: `(F (hEmb i)).card ≥ i.val + 1`.
  have hF_card_ge : ∀ i : ℕ, (hi : i < pPlus) → i + 1 ≤ (F (hEmb ⟨i, hi⟩)).card := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact Finset.card_pos.mpr ⟨∅, hF_empty _⟩
    | succ k ih =>
      intro hi
      have hk : k < pPlus := by omega
      have hih := ih hk
      have hlt_h : hEmb ⟨k, hk⟩ < hEmb ⟨k + 1, hi⟩ :=
        hEmb.strictMono (by show k < k + 1; omega)
      have hsub : F (hEmb ⟨k, hk⟩) ⊆ F (hEmb ⟨k + 1, hi⟩) :=
        hF_mono _ _ (hReps_sub_H (hh_mem _)) (hReps_sub_H (hh_mem _)) (le_of_lt hlt_h)
      have hne_F : F (hEmb ⟨k, hk⟩) ≠ F (hEmb ⟨k + 1, hi⟩) := by
        intro heq
        have heqG := (hF_iff _ _ (hReps_sub_H (hh_mem _)) (hReps_sub_H (hh_mem _))).mpr heq
        exact hReps_nonequiv _ (hh_mem _) _ (hh_mem _) (ne_of_lt hlt_h) heqG
      have hlt_card : (F (hEmb ⟨k, hk⟩)).card < (F (hEmb ⟨k + 1, hi⟩)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_F⟩)
      omega
  -- Two-case finish of Theorem 1.1(a):
  by_cases hcase : L'.card ≤ r
  · -- Case 1: `L'.card ≤ r`.
    have hp_le : pPlus ≤ 2 ^ L'.card := by
      have h1 := hF_card_ge (pPlus - 1) (by omega)
      have h2 : (F (hEmb ⟨pPlus - 1, by omega⟩)).card ≤ L'.powerset.card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powerset] at h2
      omega
    have hpow : 2 ^ L'.card ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hcase
    omega
  · -- Case 2: `r + 1 ≤ L'.card ≤ 2 * r`.
    -- Lemma 4.2 (0-indexed): for `k < L'.card` with `2 ^ k < pPlus`,
    -- `{hEmb ⟨2 ^ k, _⟩, ⟨n - 1 - k, _⟩} ∈ O`.
    have hExpMatch : ∀ k : ℕ, (hk : k < L'.card) → (hp : 2 ^ k < pPlus) →
        G.omissible {hEmb ⟨2 ^ k, hp⟩, ⟨n - 1 - k, by omega⟩} := by
      intro k hk hp
      let B : Finset (Fin n) := Finset.univ.filter fun x : Fin n => n - k ≤ x.val
      have hBcard : B.card = k := by
        let embB : Fin k ↪ Fin n :=
          ⟨fun j : Fin k => ⟨n - k + j.val, by omega⟩, fun i j hij => by
            have hv : n - k + i.val = n - k + j.val := congrArg Fin.val hij
            exact Fin.ext (by omega)⟩
        have hbij : B = (Finset.univ : Finset (Fin k)).map embB := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hx
            refine ⟨⟨x.val - (n - k), by omega⟩, Fin.ext ?_⟩
            change n - k + (x.val - (n - k)) = x.val
            omega
          · rintro ⟨j, rfl⟩
            change n - k ≤ n - k + j.val
            omega
        rw [hbij, Finset.card_map, Finset.card_fin]
      have hcard_gt : B.powerset.card < (F (hEmb ⟨2 ^ k, hp⟩)).card := by
        rw [Finset.card_powerset, hBcard]
        have := hF_card_ge (2 ^ k) hp
        omega
      have hnot_sub : ¬ (F (hEmb ⟨2 ^ k, hp⟩) ⊆ B.powerset) :=
        fun hsub => hcard_gt.not_ge (Finset.card_le_card hsub)
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨A, hAF, hAnB⟩
      rcases Finset.mem_filter.mp hAF with ⟨hAL, hoA⟩
      have hAL' : A ⊆ L' := Finset.mem_powerset.mp hAL
      rw [Finset.mem_powerset, Finset.not_subset] at hAnB
      rcases hAnB with ⟨z, hzA, hznB⟩
      have hzL : a < z := (Finset.mem_filter.mp (hAL' hzA)).2
      have hzn : z.val < n - k := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hznB
        exact hznB
      have hz_le_y : z ≤ ⟨n - 1 - k, by omega⟩ := by
        show z.val ≤ n - 1 - k; omega
      have hh_lt_z : hEmb ⟨2 ^ k, hp⟩ < z :=
        lt_of_le_of_lt (Finset.mem_filter.mp (hReps_sub_H (hh_mem _))).2 hzL
      have ho_hz : G.omissible {hEmb ⟨2 ^ k, hp⟩, z} := G.omissible_mono (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hzA) hoA
      exact shift_pair G hord le_rfl hz_le_y hh_lt_z (lt_of_lt_of_le hh_lt_z hz_le_y) ho_hz
    let m := 2 * r + 1 - L'.card
    have hm_bounds : 1 ≤ m ∧ m < L'.card := by omega
    have hp_ub : pPlus ≤ 2 ^ (m - 1) + 1 := by
      by_contra hgt
      have hp_ge : 2 ^ (m - 1) + 2 ≤ pPlus := by omega
      -- Build `r + 1` pairwise disjoint omissible pairs:
      -- `0 .. m - 1`: `{hEmb ⟨2^k, _⟩, y_k}`
      -- `m`: `{a, y_m}`
      -- `m + 1 .. r`: `{y_(m + 1 + 2*j), y_(m + 1 + 2*j + 1)}` for `j = 0 .. L'.card - r - 2`.
      let yAt : ∀ idx : ℕ, idx < L'.card → Fin n := fun idx hidx => ⟨n - 1 - idx, by omega⟩
      let pairAt : Fin (r + 1) → Finset (Fin n) := fun idx =>
        if h1 : idx.val < m then
          {hEmb ⟨2 ^ idx.val, by
            have : 2 ^ idx.val ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega⟩,
           yAt idx.val (by omega)}
        else if h2 : idx.val = m then
          {a, yAt m (by omega)}
        else
          let j := idx.val - (m + 1)
          {yAt (m + 1 + 2 * j) (by omega), yAt (m + 1 + 2 * j + 1) (by omega)}
      -- Helper: every element of `pairAt idx` has size 2 and is omissible.
      have hpair_om : ∀ idx : Fin (r + 1), G.omissible (pairAt idx) := by
        intro idx
        dsimp only [pairAt]
        split_ifs with h1 h2
        · exact hExpMatch idx.val (by omega) _
        · exact hL_all_pairs a (yAt m (by omega)) le_rfl (by show a.val < n - 1 - m; omega)
        · exact hL_all_pairs (yAt (m + 1 + 2 * (idx.val - (m + 1)) + 1) (by omega))
            (yAt (m + 1 + 2 * (idx.val - (m + 1))) (by omega))
            (by show a.val ≤ n - 1 - (m + 1 + 2 * (idx.val - (m + 1)) + 1); omega)
            (by show n - 1 - (m + 1 + 2 * (idx.val - (m + 1)) + 1) <
                  n - 1 - (m + 1 + 2 * (idx.val - (m + 1))); omega)
            |> fun ho => by rwa [Finset.pair_comm] at ho
      have hpair_card : ∀ idx : Fin (r + 1), (pairAt idx).card = 2 := by
        intro idx
        dsimp only [pairAt]
        split_ifs with h1 h2
        · apply Finset.card_pair
          have hpow_lt : 2 ^ idx.val < pPlus := by
            have : 2 ^ idx.val ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h1' : (hEmb ⟨2 ^ idx.val, hpow_lt⟩).val ≤ a.val :=
            (Finset.mem_filter.mp (hReps_sub_H (hh_mem ⟨2 ^ idx.val, hpow_lt⟩))).2
          intro heq
          have hv := congrArg Fin.val heq
          simp [yAt] at hv
          omega
        · apply Finset.card_pair
          intro heq
          have hv := congrArg Fin.val heq
          simp [yAt] at hv
          omega
        · apply Finset.card_pair
          intro heq
          have hv := congrArg Fin.val heq
          simp [yAt] at hv
          omega
      have hpair_disj : ∀ i j : Fin (r + 1), i ≠ j → Disjoint (pairAt i) (pairAt j) := by
        intro i j hij
        have hlt_a : ∀ k : ℕ, (hk : k < m) →
            (hEmb ⟨2 ^ k, by
              have : 2 ^ k ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega⟩) < a := by
          intro k hk
          rw [← hh_last]
          apply hEmb.strictMono
          show 2 ^ k < pPlus - 1
          have : 2 ^ k ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hh_le_a : ∀ q : Fin pPlus, hEmb q ≤ a :=
          fun q => (Finset.mem_filter.mp (hReps_sub_H (hh_mem q))).2
        have hneq_HL : ∀ {x y : Fin n}, x ≤ a → a < y → x ≠ y :=
          fun hx hy heq => (heq ▸ hy).not_ge hx
        dsimp only [pairAt]
        split_ifs with hi1 hj1 hj2 hi2 hj1' hj2' hi2' hj1''
        · apply disjoint_pair_pair
          · intro heq
            have hidx := Fin.mk.inj (hEmb.injective heq)
            have := Nat.pow_right_injective (by omega : 2 ≤ 2) hidx
            exact hij (Fin.ext this)
          · exact hneq_HL (hh_le_a _) (by show a.val < n - 1 - j.val; omega)
          · exact (hneq_HL (hh_le_a _) (by show a.val < n - 1 - i.val; omega)).symm
          · intro heq
            have hv := congrArg Fin.val heq
            simp [yAt] at hv
            exact hij (Fin.ext (by omega))
        · apply disjoint_pair_pair
          · exact ne_of_lt (hlt_a i.val hi1)
          · exact hneq_HL (hh_le_a _) (by show a.val < n - 1 - m; omega)
          · exact (hneq_HL le_rfl (by show a.val < n - 1 - i.val; omega)).symm
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
        · apply disjoint_pair_pair
          · exact hneq_HL (hh_le_a _) (by show a.val < n - 1 - (m + 1 + 2 * (j.val - (m + 1))); omega)
          · exact hneq_HL (hh_le_a _) (by show a.val < n - 1 - (m + 1 + 2 * (j.val - (m + 1)) + 1); omega)
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
        · apply disjoint_pair_pair
          · exact (ne_of_lt (hlt_a j.val hj1')).symm
          · exact hneq_HL le_rfl (by show a.val < n - 1 - j.val; omega)
          · exact (hneq_HL (hh_le_a _) (by show a.val < n - 1 - m; omega)).symm
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
        · exact absurd (Fin.ext (by omega)) hij
        · apply disjoint_pair_pair
          · exact hneq_HL le_rfl (by show a.val < n - 1 - (m + 1 + 2 * (j.val - (m + 1))); omega)
          · exact hneq_HL le_rfl (by show a.val < n - 1 - (m + 1 + 2 * (j.val - (m + 1)) + 1); omega)
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
        · apply disjoint_pair_pair
          · exact (hneq_HL (hh_le_a _) (by show a.val < n - 1 - (m + 1 + 2 * (i.val - (m + 1))); omega)).symm
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
          · exact (hneq_HL (hh_le_a _) (by show a.val < n - 1 - (m + 1 + 2 * (i.val - (m + 1)) + 1); omega)).symm
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
        · apply disjoint_pair_pair
          · exact (hneq_HL le_rfl (by show a.val < n - 1 - (m + 1 + 2 * (i.val - (m + 1))); omega)).symm
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
          · exact (hneq_HL le_rfl (by show a.val < n - 1 - (m + 1 + 2 * (i.val - (m + 1)) + 1); omega)).symm
          · intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv; omega
        · apply disjoint_pair_pair <;>
            (intro heq; have hv := congrArg Fin.val heq; simp [yAt] at hv;
             exact hij (Fin.ext (by omega)))
      let P : Finset (Finset (Fin n)) := Finset.univ.image pairAt
      have hinj : Function.Injective pairAt := by
        intro i j heq
        by_contra hne
        have hd := hpair_disj i j hne
        have hne_set : (pairAt i).Nonempty := Finset.card_pos.mp (by rw [hpair_card]; omega)
        rcases hne_set with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hd hx (heq ▸ hx)
      have hPcard : P.card = r + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hPo : ∀ C ∈ P, G.omissible C := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨idx, -, rfl⟩
        exact hpair_om idx
      have hPdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint id := by
        intro C₁ hC₁ C₂ hC₂ hne
        rcases Finset.mem_image.mp hC₁ with ⟨i, -, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨j, -, rfl⟩
        exact hpair_disj i j (fun h => hne (congrArg pairAt h))
      have hUcard : (P.biUnion id).card = 2 * (r + 1) := by
        rw [Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hPdisj hC₁ hC₂ hne)]
        have h2 : ∀ C ∈ P, (id C).card = 2 := by
          intro C hC
          rcases Finset.mem_image.mp hC with ⟨idx, -, rfl⟩
          exact hpair_card idx
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hPcard]
        omega
      have hle := nakamuraNum_le_of_disjoint_omissible_family G hvf P hPo hPdisj
      rw [hnak, hPcard, Finset.card_compl, Fintype.card_fin, hUcard] at hle
      have hnat : n - r ≤ r + 1 + (n - 2 * (r + 1)) := Nat.cast_le.mp hle
      have h2rle : 2 * (r + 1) ≤ n := by
        have hsub : (P.biUnion id).card ≤ n := by simpa using Finset.card_le_univ (P.biUnion id)
        omega
      omega
    -- Arithmetic conclusion: `s = m - 1 = 2 * r - L'.card ≤ r - 1`.
    have hs_le : m - 1 ≤ r - 1 := by omega
    have hmono := two_pow_sub_mono hs_le
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred (by omega)
    have h2pred : 2 ≤ 2 ^ (r - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Theorem 1.1(a):** Universal upper bound `t ≤ 2^r + r` for every vetoer-free complete
simple game on `n ≥ 2` players with Nakamura number `n - r`. -/
theorem theorem1_1a_complete_upper_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (G : SimpleGame n) (hc : G.IsComplete) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ 2 ^ r + r := by
  by_cases hr0 : r = 0
  · subst hr0
    have h1 := (lemma2_3_r_le_one hn G hvf).1 (by simpa using hnak)
    omega
  · by_cases hr1 : r = 1
    · subst hr1
      have h1 := (lemma2_3_r_le_one hn G hvf).2 hnak
      omega
    · rcases exists_sorted_relabel G hc with ⟨e, hord⟩
      have hle := complete_upper_bound_ordered hn (by omega) hr (G.relabel e)
        ((G.relabel_isVetoerFree e).mpr hvf) hord (by rw [G.relabel_nakamuraNum]; exact hnak)
      rwa [G.relabel_numTypes] at hle

/-- **Proposition 4.3:** No vetoer-free complete simple game exists with `1 ≤ t ≤ 4` and `n ≤ t`. -/
theorem prop4_3_no_small_complete (n t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hnt : n ≤ t) :
    ¬ ∃ G : SimpleGame n, G.IsComplete ∧ G.IsVetoerFree ∧ G.numTypes = t := by
  rintro ⟨G, hc, hvf, htypes⟩
  have hle_n : t ≤ n := htypes ▸ G.numTypes_le_n
  have hneq : n = t := le_antisymm hnt hle_n
  subst hneq
  have hn2 : 2 ≤ n := G.two_le_n_of_isVetoerFree hvf
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · obtain ⟨k, hk2, hkn, hnak⟩ := G.exists_nakamuraNum_eq hvf
    have hk_eq : k = 2 := by omega
    subst hk_eq
    have h1 := (lemma2_3_r_le_one (by omega) G hvf).1 hnak
    omega
  · have hle2 := lemma2_3_n_eq_three G hvf
    omega
  · -- `n = 4`: relabel into `0 ⊒ 1 ⊒ 2 ⊒ 3` and derive a contradiction in 4 steps.
    rcases exists_sorted_relabel G hc with ⟨e, hord⟩
    let H := G.relabel e
    have hvfH : H.IsVetoerFree := (G.relabel_isVetoerFree e).mpr hvf
    have hsing : ∀ i : Fin 4, H.omissible {i} := H.isVetoerFree_iff_omissible_singleton.mp hvfH
    have htypesH : H.numTypes = 4 := by rw [G.relabel_numTypes]; exact htypes
    have hne_equiv : ∀ i j : Fin 4, i ≠ j → ¬ H.DesirEquiv i j := by
      intro i j hij heq
      let tag : Fin 4 → Fin 4 := fun x => if x = j then i else x
      have htag : ∀ x y : Fin 4, tag x = tag y → H.DesirEquiv x y := by
        intro x y hxy
        by_cases hx : x = j <;> by_cases hy : y = j
        · subst hx; subst hy; exact H.desirSetoid.refl _
        · simp only [tag, hx, hy, ↓reduceIte] at hxy
          subst hx; subst hxy; exact H.desirSetoid.symm heq
        · simp only [tag, hx, hy, ↓reduceIte] at hxy
          subst hy; subst hxy; exact heq
        · simp only [tag, hx, hy, ↓reduceIte] at hxy
          subst hxy; exact H.desirSetoid.refl _
      have hsub : Finset.univ.image tag ⊆ Finset.univ.erase j := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, tag]
        split_ifs with h
        · exact hij
        · exact h
      have hle3 : H.numTypes ≤ 3 := calc
        H.numTypes ≤ (Finset.univ.image tag).card := H.numTypes_le_card_image tag htag
        _ ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
        _ = 3 := by simp
      omega
    -- Step 1: `{1, 2}` must be omissible.
    have ho12 : H.omissible {1, 2} := by
      by_contra hnot12
      have hnot01 : ¬ H.omissible {0, 1} := fun ho =>
        hnot12 (shift_pair H hord (by decide) (by decide) (by decide) (by decide) ho)
      have hnot02 : ¬ H.omissible {0, 2} := fun ho =>
        hnot12 (shift_pair H hord (by decide) (by decide) (by decide) (by decide) ho)
      have hno_triple : ∀ C : Finset (Fin 4), H.omissible C → C.card ≤ 2 := by
        intro C hC
        by_contra hgt
        have hge3 : 3 ≤ C.card := by omega
        have hinter : 2 ≤ (C ∩ {0, 1, 2}).card := by
          have hsub : C ⊆ (C ∩ {0, 1, 2}) ∪ {3} := by
            intro x hx
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            match x with
            | ⟨0, _⟩ => exact Or.inl ⟨hx, Or.inl rfl⟩
            | ⟨1, _⟩ => exact Or.inl ⟨hx, Or.inr (Or.inl rfl)⟩
            | ⟨2, _⟩ => exact Or.inl ⟨hx, Or.inr (Or.inr rfl)⟩
            | ⟨3, _⟩ => exact Or.inr rfl
          have hle := Finset.card_le_card hsub
          have hle2 := Finset.card_union_le (C ∩ {0, 1, 2}) {3}
          simp only [Finset.card_singleton] at hle2
          omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (C ∩ {0, 1, 2}).card)
        rcases Finset.mem_inter.mp hx with ⟨hxC, hx3⟩
        rcases Finset.mem_inter.mp hy with ⟨hyC, hy3⟩
        have hop : H.omissible {x, y} := H.omissible_mono (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption) hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 hy3
        rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
        · exact hxy rfl
        · exact hnot01 hop
        · exact hnot02 hop
        · exact hnot01 (Finset.pair_comm (1 : Fin 4) 0 ▸ hop)
        · exact hxy rfl
        · exact hnot12 hop
        · exact hnot02 (Finset.pair_comm (2 : Fin 4) 0 ▸ hop)
        · exact hnot12 (Finset.pair_comm (2 : Fin 4) 1 ▸ hop)
        · exact hxy rfl
      by_cases ho13 : H.omissible {1, 3}
      · have ho23 : H.omissible {2, 3} :=
          shift_pair H hord (by decide) (by decide) (by decide) (by decide) ho13
        apply hne_equiv 1 2 (by decide)
        rw [lemma2_2_desirEquiv_iff_omissible]
        intro C h1C h2C
        by_cases hC0 : C = ∅
        · subst hC0; simp [hsing]
        · by_cases hC1 : C.card = 1
          · rcases Finset.card_eq_one.mp hC1 with ⟨z, rfl⟩
            have hz1 : z ≠ 1 := fun h => h1C (by simp [h])
            have hz2 : z ≠ 2 := fun h => h2C (by simp [h])
            have hz_cases : z = 0 ∨ z = 3 := by omega
            rcases hz_cases with rfl | rfl
            · change H.omissible {1, 0} ↔ H.omissible {2, 0}
              rw [Finset.pair_comm 1 0, Finset.pair_comm 2 0]
              exact ⟨fun h => absurd h hnot01, fun h => absurd h hnot02⟩
            · exact ⟨fun _ => ho23, fun _ => ho13⟩
          · have hCge2 : 2 ≤ C.card := by
              have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC0); omega
            constructor <;> intro ho <;> exfalso
            · have := hno_triple _ ho; rw [Finset.card_insert_of_notMem h1C] at this; omega
            · have := hno_triple _ ho; rw [Finset.card_insert_of_notMem h2C] at this; omega
      · have hnot03 : ¬ H.omissible {0, 3} := fun ho =>
          ho13 (shift_pair H hord (by decide) (by decide) (by decide) (by decide) ho)
        apply hne_equiv 0 1 (by decide)
        rw [lemma2_2_desirEquiv_iff_omissible]
        intro C h0C h1C
        by_cases hC0 : C = ∅
        · subst hC0; simp [hsing]
        · by_cases hC1 : C.card = 1
          · rcases Finset.card_eq_one.mp hC1 with ⟨z, rfl⟩
            have hz0 : z ≠ 0 := fun h => h0C (by simp [h])
            have hz1 : z ≠ 1 := fun h => h1C (by simp [h])
            have hz_cases : z = 2 ∨ z = 3 := by omega
            rcases hz_cases with rfl | rfl
            · exact ⟨fun h => absurd h hnot02, fun h => absurd h hnot12⟩
            · exact ⟨fun h => absurd h hnot03, fun h => absurd h ho13⟩
          · have hCge2 : 2 ≤ C.card := by
              have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC0); omega
            constructor <;> intro ho <;> exfalso
            · have := hno_triple _ ho; rw [Finset.card_insert_of_notMem h0C] at this; omega
            · have := hno_triple _ ho; rw [Finset.card_insert_of_notMem h1C] at this; omega
    -- Shift gives `{1, 3}, {2, 3} ∈ O`.
    have ho13 : H.omissible {1, 3} :=
      shift_pair H hord (by decide) (by decide) (by decide) (by decide) ho12
    have ho23 : H.omissible {2, 3} :=
      shift_pair H hord (by decide) (by decide) (by decide) (by decide) ho12
    -- Step 2: `¬ 1 □ 2` forces `{0, 2} ∈ O` and `{0, 3} ∈ O`.
    have ho02 : H.omissible {0, 2} := by
      have hnot21 : ¬ H.Desirable 2 1 := fun h => hne_equiv 1 2 (by decide) ⟨hord 1 2 (by decide), h⟩
      rw [lemma2_2_desirable_iff_omissible] at hnot21
      push Not at hnot21
      rcases hnot21 with ⟨C, h2C, h1C, ho2C, hnot1C⟩
      have h0C : (0 : Fin 4) ∈ C := by
        by_contra h0nC
        have hsub : C ⊆ {3} := by
          intro x hx
          simp only [Finset.mem_singleton]
          have h0 : x ≠ 0 := fun h => h0nC (h ▸ hx)
          have h1 : x ≠ 1 := fun h => h1C (h ▸ hx)
          have h2 : x ≠ 2 := fun h => h2C (h ▸ hx)
          omega
        exact hnot1C (H.omissible_mono (Finset.insert_subset_insert 1 hsub) ho13)
      exact H.omissible_mono (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_insert_of_mem h0C
        · exact Finset.mem_insert_self _ _) ho2C
    have ho03 : H.omissible {0, 3} :=
      shift_pair H hord (by decide) (by decide) (by decide) (by decide) ho02
    -- Step 3: `¬ 2 □ 3` forces `{0, 1, 3} ∈ O`, and shift gives `{0, 2, 3} ∈ O`.
    have ho013 : H.omissible {0, 1, 3} := by
      have hnot32 : ¬ H.Desirable 3 2 := fun h => hne_equiv 2 3 (by decide) ⟨hord 2 3 (by decide), h⟩
      rw [lemma2_2_desirable_iff_omissible] at hnot32
      push Not at hnot32
      rcases hnot32 with ⟨C, h3C, h2C, ho3C, hnot2C⟩
      have h0C : (0 : Fin 4) ∈ C := by
        by_contra h0nC
        have hsub : C ⊆ {1} := by
          intro x hx
          simp only [Finset.mem_singleton]
          have h0 : x ≠ 0 := fun h => h0nC (h ▸ hx)
          have h2 : x ≠ 2 := fun h => h2C (h ▸ hx)
          have h3 : x ≠ 3 := fun h => h3C (h ▸ hx)
          omega
        exact hnot2C (H.omissible_mono (Finset.insert_subset_insert 2 hsub)
          (Finset.pair_comm (1 : Fin 4) 2 ▸ ho12))
      have h1C : (1 : Fin 4) ∈ C := by
        by_contra h1nC
        have hsub : C ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_singleton]
          have h1 : x ≠ 1 := fun h => h1nC (h ▸ hx)
          have h2 : x ≠ 2 := fun h => h2C (h ▸ hx)
          have h3 : x ≠ 3 := fun h => h3C (h ▸ hx)
          omega
        exact hnot2C (H.omissible_mono (Finset.insert_subset_insert 2 hsub)
          (Finset.pair_comm (0 : Fin 4) 2 ▸ ho02))
      exact H.omissible_mono (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem h0C
        · exact Finset.mem_insert_of_mem h1C
        · exact Finset.mem_insert_self _ _) ho3C
    have ho023 : H.omissible {0, 2, 3} := by
      have h1 : H.omissible (insert (1 : Fin 4) ({0, 3} : Finset (Fin 4))) := by
        have hEq : insert (1 : Fin 4) ({0, 3} : Finset (Fin 4)) = {0, 1, 3} := by
          ext x; simp [or_left_comm]
        rwa [hEq]
      have h2 := shift_omissible H hord (by decide : (1 : Fin 4) ≤ 2) (C := {0, 3})
        (by decide) (by decide) h1
      have hEq2 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = {0, 2, 3} := by
        ext x; simp [or_left_comm]
      rwa [hEq2] at h2
    -- Step 4: Every `C ⊆ {2, 3}` satisfies `insert 0 C ⊆ {0, 2, 3} ∈ O`, forcing `0 □ 1`.
    apply hne_equiv 0 1 (by decide)
    refine ⟨hord 0 1 (by decide), ?_⟩
    rw [lemma2_2_desirable_iff_omissible]
    intro C h1C h0C _
    have hsub : insert (0 : Fin 4) C ⊆ {0, 2, 3} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | hxC
      · exact Or.inl rfl
      · have hx1 : x ≠ 1 := fun h => h1C (h ▸ hxC)
        omega
    exact H.omissible_mono hsub ho023

/-- **Theorem 1.1(c):** Complete exact determination of `NakT(n, t)` and `NakC(n, t)` for all
`t ≥ 5` and `n ≥ t`: every vetoer-free complete simple game on `n` players with `t` types
has `ν ≤ n - r(t)`, and the explicit binary-weight voting game `W(n, t)` achieves equality. -/
theorem theorem1_1c_exact_weighted_and_complete (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - nakThreshold t : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞)) := by
  constructor
  · intro G hc hvf htypes
    obtain ⟨k, _, hkn, hnak⟩ := G.exists_nakamuraNum_eq hvf
    let r := n - k
    have hkr : k = n - r := by omega
    have hnak' : G.nakamuraNum = ((n - r : ℕ) : ℕ∞) := by rw [hnak, hkr]
    have hub := theorem1_1a_complete_upper_bound (by omega) (by omega) G hc hvf hnak'
    rw [htypes] at hub
    have hr_ge : nakThreshold t ≤ r := nakThreshold_le_of_le hub
    rw [hnak']
    exact Nat.cast_le.mpr (by omega)
  · have h := theorem1_1b_binary_weight_family n t ht hnt
    exact ⟨binaryWeightGame n t ht hnt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end FreixasKurzNakamura
