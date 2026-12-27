module

public import FreixasKurzNakamura.Basic

/-!
# Omissible-Coalition Partitions, Bin Packing Equivalence, and the `r ≤ 1` Boundary

This module proves Lemmas 2.1, 2.2, and 2.3:
- `lemma2_1_omissible_partition`: Nakamura number equals the minimum partition of `Fin n`
  into pairwise disjoint omissible coalitions.
- `lemma2_1_bin_packing`: For any vetoer-free weighted game `[q; w]` with slack `Δ = ∑ w - q`,
  `nakamuraNum = binPackingNum w Δ`.
- `lemma2_2_desirable_iff_omissible` (and equivalences for `DesirEquiv`, `IsNullFree`, and
  weighted separation).
- `lemma2_3_r_le_one`: `ν = n → t = 1` and `ν = n - 1 → t ≤ 3` (plus `n = 3 → t ≤ 2`).
-/

@[expose] public section

namespace FreixasKurzNakamura

open Finset

/-- Minimum number of bins of capacity `Δ` required to pack weights `w : Fin n → ℕ`
(equals `⊤` if some item exceeds `Δ`). -/
noncomputable def binPackingNum {n : ℕ} (w : Fin n → ℕ) (Δ : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ f : Fin k → Finset (Fin n),
    (∀ j, ∑ i ∈ f j, w i ≤ Δ) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
    Finset.univ.biUnion f = Finset.univ), (k : ℕ∞)

lemma binPackingNum_le_iff {n : ℕ} (w : Fin n → ℕ) (Δ k : ℕ) :
    binPackingNum w Δ ≤ (k : ℕ∞) ↔
      ∃ f : Fin k → Finset (Fin n),
        (∀ j, ∑ i ∈ f j, w i ≤ Δ) ∧
        (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
        Finset.univ.biUnion f = Finset.univ := by
  constructor
  · intro hle
    by_contra hno
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ binPackingNum w Δ := by
      unfold binPackingNum
      refine le_iInf fun m => le_iInf fun hm => ?_
      by_cases hmk : m ≤ k
      · exfalso
        rcases hm with ⟨f, hcap, hdisj, hcov⟩
        let g : Fin k → Finset (Fin n) := fun j =>
          if hj : j.val < m then f ⟨j.val, hj⟩ else ∅
        refine hno ⟨g, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j.val < m
          · simp [g, hj, hcap]
          · simp [g, hj]
        · intro i j hij
          by_cases hi : i.val < m <;> by_cases hj : j.val < m
          · simp only [g, hi, hj, ↓reduceDIte]
            apply hdisj
            intro heq
            exact hij (Fin.ext (Fin.mk.inj heq))
          · simp [g, hi, hj]
          · simp [g, hi, hj]
          · simp [g, hi, hj]
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          have hx : x ∈ Finset.univ.biUnion f := by rw [hcov]; exact Finset.mem_univ x
          rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
          refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hmk⟩, ?_⟩
          simp [g, j.isLt, hxj]
      · exact Nat.cast_le.mpr (by omega)
    have hlt : k + 1 ≤ k := Nat.cast_le.mp (hge.trans hle)
    omega
  · intro h
    unfold binPackingNum
    exact iInf_le_of_le k (iInf_le_of_le h le_rfl)

/-- Helper: equality of two `ℕ∞` values via their `≤ (k : ℕ∞)` upper bounds. -/
lemma enat_eq_of_le_natCast_iff {a b : ℕ∞} (h : ∀ k : ℕ, a ≤ (k : ℕ∞) ↔ b ≤ (k : ℕ∞)) :
    a = b := by
  apply le_antisymm
  · cases b with
    | top => exact le_top
    | coe k => exact (h k).mpr le_rfl
  · cases a with
    | top => exact le_top
    | coe k => exact (h k).mp le_rfl

/-- **Lemma 2.1(a):** The Nakamura number is at most `k` iff `Fin n` can be partitioned into
`k` pairwise disjoint omissible coalitions. -/
theorem lemma2_1_omissible_partition {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree) (k : ℕ) :
    G.nakamuraNum ≤ (k : ℕ∞) ↔
      ∃ f : Fin k → Finset (Fin n),
        (∀ j, G.omissible (f j)) ∧
        (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
        Finset.univ.biUnion f = Finset.univ := by
  have _ := hvf
  rw [G.nakamuraNum_le_iff]
  constructor
  · rintro ⟨S, hSw, hScov⟩
    let D : Fin k → Finset (Fin n) := fun j => (S j)ᶜ
    let C : Fin k → Finset (Fin n) := fun j =>
      D j \ (Finset.univ.filter fun u : Fin k => u < j).biUnion D
    refine ⟨C, ?_, ?_, ?_⟩
    · intro j
      have hDj : G.omissible (D j) := by
        simpa [SimpleGame.omissible, D] using hSw j
      exact G.omissible_mono Finset.sdiff_subset hDj
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hxiD : x ∈ D i := (Finset.mem_sdiff.mp hxi).1
        have hnot : x ∉ (Finset.univ.filter fun u : Fin k => u < j).biUnion D :=
          (Finset.mem_sdiff.mp hxj).2
        exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxiD⟩)
      · have hxjD : x ∈ D j := (Finset.mem_sdiff.mp hxj).1
        have hnot : x ∉ (Finset.univ.filter fun u : Fin k => u < i).biUnion D :=
          (Finset.mem_sdiff.mp hxi).2
        exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxjD⟩)
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hne : (Finset.univ.filter fun j : Fin k => x ∈ D j).Nonempty := by
        rcases hScov x with ⟨j, hjx⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hjx⟩⟩
      let j₀ := (Finset.univ.filter fun j : Fin k => x ∈ D j).min' hne
      have hj₀_mem : j₀ ∈ Finset.univ.filter fun j : Fin k => x ∈ D j :=
        Finset.min'_mem _ hne
      refine ⟨j₀, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj₀_mem).2, ?_⟩⟩
      intro hprev
      rcases Finset.mem_biUnion.mp hprev with ⟨u, hu, hxu⟩
      have hlt : u < j₀ := (Finset.mem_filter.mp hu).2
      have hle : j₀ ≤ u :=
        Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩)
      exact hlt.not_ge hle
  · rintro ⟨C, hCo, _, hCcov⟩
    refine ⟨fun j => (C j)ᶜ, fun j => hCo j, ?_⟩
    intro x
    have hx : x ∈ Finset.univ.biUnion C := by rw [hCcov]; exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
    exact ⟨j, by simp [hxj]⟩

/-- **Lemma 2.1(b):** Exact bin-packing equivalence `ν(N, W) = BP(w; Δ)` for every vetoer-free
natural-number weighted voting game. -/
theorem lemma2_1_bin_packing {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i, w i) (hvf : (weightedGameNat q w hq hle).IsVetoerFree) :
    let Δ := (∑ i, w i) - q
    (weightedGameNat q w hq hle).nakamuraNum = binPackingNum w Δ := by
  intro Δ
  apply enat_eq_of_le_natCast_iff
  intro k
  rw [lemma2_1_omissible_partition _ hvf k, binPackingNum_le_iff]
  constructor <;> rintro ⟨f, hf1, hf2, hf3⟩ <;> refine ⟨f, fun j => ?_, hf2, hf3⟩
  · exact (weightedGameNat_omissible_iff q w hq hle (f j)).mp (hf1 j)
  · exact (weightedGameNat_omissible_iff q w hq hle (f j)).mpr (hf1 j)

/-- Any collection `P` of pairwise disjoint omissible coalitions in a vetoer-free game can be
completed with singletons outside `P.biUnion id`, bounding `nakamuraNum` above by
`P.card + (P.biUnion id)ᶜ.card`. -/
lemma nakamuraNum_le_of_disjoint_omissible_family {n : ℕ} (G : SimpleGame n)
    (hvf : G.IsVetoerFree) (P : Finset (Finset (Fin n)))
    (hPo : ∀ C ∈ P, G.omissible C)
    (hPdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint id) :
    G.nakamuraNum ≤ ((P.card + (P.biUnion id)ᶜ.card : ℕ) : ℕ∞) := by
  classical
  let eP : Fin P.card ≃ {C : Finset (Fin n) // C ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let eR : Fin (P.biUnion id)ᶜ.card ≃ {x : Fin n // x ∈ (P.biUnion id)ᶜ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (P.biUnion id)ᶜ)).symm
  let f : Fin (P.card + (P.biUnion id)ᶜ.card) → Finset (Fin n) := fun j =>
    if hj : j.val < P.card then (eP ⟨j.val, hj⟩).1
    else {(eR ⟨j.val - P.card, by omega⟩).1}
  rw [lemma2_1_omissible_partition G hvf]
  have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < P.card
    · simp only [f, hj, ↓reduceDIte]
      exact hPo _ (eP ⟨j.val, hj⟩).2
    · simp only [f, hj, ↓reduceDIte]
      exact hsing _
  · intro i j hij
    by_cases hi : i.val < P.card <;> by_cases hj : j.val < P.card
    · simp only [f, hi, hj, ↓reduceDIte]
      have hne : (eP ⟨i.val, hi⟩).1 ≠ (eP ⟨j.val, hj⟩).1 := by
        intro heq
        have hsub : eP ⟨i.val, hi⟩ = eP ⟨j.val, hj⟩ := Subtype.ext heq
        have hfin : (⟨i.val, hi⟩ : Fin P.card) = ⟨j.val, hj⟩ := eP.injective hsub
        exact hij (Fin.ext (Fin.mk.inj hfin))
      exact hPdisj (eP ⟨i.val, hi⟩).2 (eP ⟨j.val, hj⟩).2 hne
    · simp only [f, hi, hj, ↓reduceDIte]
      rw [Finset.disjoint_singleton_right]
      intro hmem
      have hxU : (eR ⟨j.val - P.card, by omega⟩).1 ∈ P.biUnion id :=
        Finset.mem_biUnion.mpr ⟨(eP ⟨i.val, hi⟩).1, (eP ⟨i.val, hi⟩).2, hmem⟩
      exact Finset.mem_compl.mp (eR ⟨j.val - P.card, by omega⟩).2 hxU
    · simp only [f, hi, hj, ↓reduceDIte]
      rw [Finset.disjoint_singleton_left]
      intro hmem
      have hxU : (eR ⟨i.val - P.card, by omega⟩).1 ∈ P.biUnion id :=
        Finset.mem_biUnion.mpr ⟨(eP ⟨j.val, hj⟩).1, (eP ⟨j.val, hj⟩).2, hmem⟩
      exact Finset.mem_compl.mp (eR ⟨i.val - P.card, by omega⟩).2 hxU
    · simp only [f, hi, hj, ↓reduceDIte]
      rw [Finset.disjoint_singleton]
      intro heq
      have hsub : eR ⟨i.val - P.card, by omega⟩ = eR ⟨j.val - P.card, by omega⟩ :=
        Subtype.ext heq
      have hfin := Fin.mk.inj (eR.injective hsub)
      exact hij (Fin.ext (by omega))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hxU : x ∈ P.biUnion id
    · rcases Finset.mem_biUnion.mp hxU with ⟨C, hCP, hxC⟩
      let idx := eP.symm ⟨C, hCP⟩
      refine ⟨⟨idx.val, by omega⟩, ?_⟩
      have hlt : idx.val < P.card := idx.isLt
      simp only [f, hlt, ↓reduceDIte]
      have hEq : eP ⟨idx.val, hlt⟩ = ⟨C, hCP⟩ := by
        simp [idx]
      rw [hEq]
      exact hxC
    · have hxR : x ∈ (P.biUnion id)ᶜ := Finset.mem_compl.mpr hxU
      let idx := eR.symm ⟨x, hxR⟩
      refine ⟨⟨P.card + idx.val, by omega⟩, ?_⟩
      have hnlt : ¬ (P.card + idx.val < P.card) := by omega
      simp only [f, hnlt, ↓reduceDIte, Finset.mem_singleton]
      have hsub : P.card + idx.val - P.card = idx.val := by omega
      have hEq : eR ⟨P.card + idx.val - P.card, by omega⟩ = ⟨x, hxR⟩ := by
        have hfin : (⟨P.card + idx.val - P.card, by omega⟩ : Fin (P.biUnion id)ᶜ.card) = idx :=
          Fin.ext hsub
        rw [hfin]
        exact eR.apply_symm_apply ⟨x, hxR⟩
      rw [hEq]

/-- Specialized cardinality bound for a single omissible coalition `C`. -/
lemma nakamuraNum_le_of_omissible {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (C : Finset (Fin n)) (hC : G.omissible C) :
    G.nakamuraNum ≤ ((1 + (n - C.card) : ℕ) : ℕ∞) := by
  have h1 := nakamuraNum_le_of_disjoint_omissible_family G hvf {C}
    (by simp [hC]) (by simp)
  have hcard : ({C} : Finset (Finset (Fin n))).biUnion id = C := by simp
  rw [hcard, Finset.card_singleton, Finset.card_compl, Fintype.card_fin] at h1
  exact h1

/-- Specialized cardinality bound for two disjoint omissible coalitions `C₁, C₂`. -/
lemma nakamuraNum_le_of_two_disjoint_omissible {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (C₁ C₂ : Finset (Fin n)) (h1 : G.omissible C₁) (h2 : G.omissible C₂)
    (hdisj : Disjoint C₁ C₂) (hne : C₁ ≠ C₂) :
    G.nakamuraNum ≤ ((2 + (n - (C₁.card + C₂.card)) : ℕ) : ℕ∞) := by
  have hfam := nakamuraNum_le_of_disjoint_omissible_family G hvf {C₁, C₂}
    (by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption)
    (by
      intro A hA B hB hAB
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hAB
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hAB)
  have hPcard : ({C₁, C₂} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hne
  have hbi : ({C₁, C₂} : Finset (Finset (Fin n))).biUnion id = C₁ ∪ C₂ := by
    ext x; simp
  rw [hPcard, hbi, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at hfam
  exact hfam

/-- Specialized cardinality bound for three pairwise disjoint omissible coalitions. -/
lemma nakamuraNum_le_of_three_disjoint_omissible {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (C₁ C₂ C₃ : Finset (Fin n))
    (h1 : G.omissible C₁) (h2 : G.omissible C₂) (h3 : G.omissible C₃)
    (hd12 : Disjoint C₁ C₂) (hd13 : Disjoint C₁ C₃) (hd23 : Disjoint C₂ C₃)
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃) :
    G.nakamuraNum ≤ ((3 + (n - (C₁.card + C₂.card + C₃.card)) : ℕ) : ℕ∞) := by
  have hfam := nakamuraNum_le_of_disjoint_omissible_family G hvf {C₁, C₂, C₃}
    (by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> assumption)
    (by
      intro A hA B hB hAB
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
      · exact absurd rfl hAB
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact absurd rfl hAB
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm
      · exact absurd rfl hAB)
  have hPcard : ({C₁, C₂, C₃} : Finset (Finset (Fin n))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hbi : ({C₁, C₂, C₃} : Finset (Finset (Fin n))).biUnion id = C₁ ∪ C₂ ∪ C₃ := by
    ext x; simp
  have hcardU : (C₁ ∪ C₂ ∪ C₃).card = C₁.card + C₂.card + C₃.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12]
  rw [hPcard, hbi, Finset.card_compl, Fintype.card_fin, hcardU] at hfam
  exact hfam

/-- **Lemma 2.2(a):** Complement characterization of desirability `i ⊒ j`. -/
theorem lemma2_2_desirable_iff_omissible {n : ℕ} (G : SimpleGame n) (i j : Fin n) :
    G.Desirable i j ↔
      ∀ C : Finset (Fin n), i ∉ C → j ∉ C → G.omissible (insert i C) → G.omissible (insert j C) := by
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ _ _ _ h => h, fun _ => G.desirable_refl _⟩
  have hinv : ∀ (a b : Fin n) (X : Finset (Fin n)), a ≠ b → a ∉ X → b ∉ X →
      (insert a (insert a (insert b X))ᶜ)ᶜ = insert b X := by
    intro a b X hab haX hbX
    ext x
    simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    by_cases hxa : x = a
    · subst hxa; simp [hab, haX]
    · by_cases hxb : x = b
      · subst hxb; simp [Ne.symm hab]
      · simp [hxa, hxb]
  have hswap : ∀ (a b : Fin n) (X : Finset (Fin n)), a ≠ b → a ∉ X → b ∉ X →
      insert b (insert a (insert b X))ᶜ = (insert a X)ᶜ := by
    intro a b X hab haX hbX
    ext x
    simp only [Finset.mem_insert, Finset.mem_compl, not_or]
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [Ne.symm hab, hbX]
      · simp [hxa, hxb]
  constructor
  · intro hdes C hiC hjC hio
    let S := (insert i (insert j C))ᶜ
    have hiS : i ∉ S := by simp [S]
    have hjS : j ∉ S := by simp [S]
    have hSj : insert j S = (insert i C)ᶜ := hswap i j C hij hiC hjC
    have hSi : insert i S = (insert j C)ᶜ := by
      have hcomm : S = (insert j (insert i C))ᶜ := by simp [S, Finset.insert_comm]
      rw [hcomm]
      exact hswap j i C (Ne.symm hij) hjC hiC
    have hwin : G.wins (insert j S) := by rw [hSj]; exact hio
    have hres := hdes S hiS hjS hwin
    rw [hSi] at hres
    exact hres
  · intro hom S hiS hjS hwin
    let C := (insert i (insert j S))ᶜ
    have hiC : i ∉ C := by simp [C]
    have hjC : j ∉ C := by simp [C]
    have hCi : (insert i C)ᶜ = insert j S := hinv i j S hij hiS hjS
    have hCj : (insert j C)ᶜ = insert i S := by
      have hcomm : C = (insert j (insert i S))ᶜ := by simp [C, Finset.insert_comm]
      rw [hcomm]
      exact hinv j i S (Ne.symm hij) hjS hiS
    have hio : G.omissible (insert i C) := by
      change G.wins (insert i C)ᶜ
      rw [hCi]
      exact hwin
    have hjo := hom C hiC hjC hio
    change G.wins (insert j C)ᶜ at hjo
    rwa [hCj] at hjo

/-- Complement characterization of desirability equivalence `i □ j`. -/
lemma lemma2_2_desirEquiv_iff_omissible {n : ℕ} (G : SimpleGame n) (i j : Fin n) :
    G.DesirEquiv i j ↔
      ∀ C : Finset (Fin n), i ∉ C → j ∉ C → (G.omissible (insert i C) ↔ G.omissible (insert j C)) := by
  unfold SimpleGame.DesirEquiv
  rw [lemma2_2_desirable_iff_omissible, lemma2_2_desirable_iff_omissible]
  constructor
  · rintro ⟨h1, h2⟩ C hi hj
    exact ⟨h1 C hi hj, h2 C hj hi⟩
  · intro h
    exact ⟨fun C hi hj => (h C hi hj).mp, fun C hj hi => (h C hi hj).mpr⟩

/-- **Lemma 2.2(b):** Complement characterization of null-player-freeness. -/
lemma lemma2_2_isNullFree_iff_omissible {n : ℕ} (G : SimpleGame n) :
    G.IsNullFree ↔
      ∀ i : Fin n, ∃ C : Finset (Fin n), i ∉ C ∧ G.omissible C ∧ ¬ G.omissible (insert i C) := by
  constructor
  · intro hnf i
    rcases hnf i with ⟨S, hiS, hnotW, hW⟩
    refine ⟨(insert i S)ᶜ, by simp, ?_, ?_⟩
    · simpa [SimpleGame.omissible] using hW
    · have hEq : (insert i (insert i S)ᶜ)ᶜ = S := by
        ext x
        simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        by_cases hxi : x = i
        · subst hxi; simp [hiS]
        · simp [hxi]
      rw [SimpleGame.omissible, hEq]
      exact hnotW
  · intro h i
    rcases h i with ⟨C, hiC, hCo, hnotCo⟩
    refine ⟨(insert i C)ᶜ, by simp, ?_, ?_⟩
    · exact hnotCo
    · have hEq : insert i (insert i C)ᶜ = Cᶜ := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_compl, not_or]
        by_cases hxi : x = i
        · subst hxi; simp [hiC]
        · simp [hxi]
      rw [hEq]
      exact hCo

/-- **Lemma 2.2(c):** Weighted-game criteria for non-nullity and separation in terms of slack `Δ`. -/
lemma lemma2_2_weightedNat_isNullFree_iff {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i, w i) :
    let Δ := (∑ i, w i) - q
    (weightedGameNat q w hq hle).IsNullFree ↔
      ∀ i : Fin n, ∃ C : Finset (Fin n),
        i ∉ C ∧ ∑ x ∈ C, w x ≤ Δ ∧ Δ < ∑ x ∈ C, w x + w i := by
  intro Δ
  rw [lemma2_2_isNullFree_iff_omissible]
  refine forall_congr' fun i => exists_congr fun C => ?_
  constructor <;> rintro ⟨hiC, h1, h2⟩
  · rw [weightedGameNat_omissible_iff] at h1 h2
    rw [Finset.sum_insert hiC] at h2
    exact ⟨hiC, h1, by omega⟩
  · refine ⟨hiC, (weightedGameNat_omissible_iff q w hq hle C).mpr h1, ?_⟩
    rw [weightedGameNat_omissible_iff, Finset.sum_insert hiC]
    omega

lemma lemma2_2_weightedNat_desirEquiv_of_eq {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i, w i) {i j : Fin n} (heq : w i = w j) :
    (weightedGameNat q w hq hle).DesirEquiv i j := by
  rw [lemma2_2_desirEquiv_iff_omissible]
  intro C hiC hjC
  rw [weightedGameNat_omissible_iff, weightedGameNat_omissible_iff,
    Finset.sum_insert hiC, Finset.sum_insert hjC, heq]

lemma lemma2_2_weightedNat_not_desirEquiv {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i, w i) {i j : Fin n} (C : Finset (Fin n))
    (hiC : i ∉ C) (hjC : j ∉ C)
    (hle_j : ∑ x ∈ C, w x + w j ≤ (∑ x, w x) - q)
    (hgt_i : (∑ x, w x) - q < ∑ x ∈ C, w x + w i) :
    ¬ (weightedGameNat q w hq hle).DesirEquiv i j := by
  intro heq
  have hiff := (lemma2_2_desirEquiv_iff_omissible _ i j).mp heq C hiC hjC
  rw [weightedGameNat_omissible_iff, weightedGameNat_omissible_iff,
    Finset.sum_insert hiC, Finset.sum_insert hjC] at hiff
  have := hiff.mpr (by omega)
  omega

/-- Helper: disjointness of two pairs from four pairwise inequalities. -/
lemma disjoint_pair_pair {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset α) {c, d} := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

/-- Helper for Lemma 2.3: if every omissible set has size `≤ 2` and every omissible pair contains
a fixed center `u`, then the game has at most `3` types (center, leaves, isolates). -/
private lemma star_numTypes_le_three {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hcard2 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 2)
    (u : Fin n) (hstar : ∀ x y : Fin n, x ≠ y → G.omissible {x, y} → x = u ∨ y = u) :
    G.numTypes ≤ 3 := by
  classical
  have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
  let tag : Fin n → Fin 3 := fun x =>
    if x = u then 0
    else if G.omissible {u, x} then 1
    else 2
  have htag : ∀ x y : Fin n, tag x = tag y → G.DesirEquiv x y := by
    intro x y hxy
    by_cases hxu : x = u
    · by_cases hyu : y = u
      · subst hxu; subst hyu; exact G.desirSetoid.refl _
      · exfalso
        simp only [tag, hxu, hyu, ↓reduceIte] at hxy
        split_ifs at hxy <;> simp at hxy
    · by_cases hyu : y = u
      · exfalso
        simp only [tag, hxu, hyu, ↓reduceIte] at hxy
        split_ifs at hxy <;> simp at hxy
      · have hiff_ux : G.omissible {u, x} ↔ G.omissible {u, y} := by
          simp only [tag, hxu, hyu, ↓reduceIte] at hxy
          by_cases hx : G.omissible {u, x} <;> by_cases hy : G.omissible {u, y}
          · simp [hx, hy]
          · simp [hx, hy] at hxy
          · simp [hx, hy] at hxy
          · simp [hx, hy]
        rw [lemma2_2_desirEquiv_iff_omissible]
        intro C hxC hyC
        by_cases hC0 : C = ∅
        · subst hC0; simp [hsing]
        · by_cases hC1 : C.card = 1
          · rcases Finset.card_eq_one.mp hC1 with ⟨z, rfl⟩
            have hzx : z ≠ x := fun h => hxC (by simp [h])
            have hzy : z ≠ y := fun h => hyC (by simp [h])
            by_cases hzu : z = u
            · rw [hzu, Finset.pair_comm x u, Finset.pair_comm y u]
              exact hiff_ux
            · constructor <;> intro ho
              · exfalso
                rcases hstar x z (Ne.symm hzx) ho with rfl | rfl
                · exact hxu rfl
                · exact hzu rfl
              · exfalso
                rcases hstar y z (Ne.symm hzy) ho with rfl | rfl
                · exact hyu rfl
                · exact hzu rfl
          · have hCge2 : 2 ≤ C.card := by
              have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC0)
              omega
            constructor <;> intro ho
            · exfalso
              have hle := hcard2 _ ho
              rw [Finset.card_insert_of_notMem hxC] at hle
              omega
            · exfalso
              have hle := hcard2 _ ho
              rw [Finset.card_insert_of_notMem hyC] at hle
              omega
  calc
    G.numTypes ≤ (Finset.univ.image tag).card := G.numTypes_le_card_image tag htag
    _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 3 := Finset.card_fin 3

/-- **Lemma 2.3:** Exact `r ≤ 1` boundary for arbitrary vetoer-free simple games:
`ν = n → t = 1`, and `ν = n - 1 → t ≤ 3`. -/
theorem lemma2_3_r_le_one {n : ℕ} (hn : 2 ≤ n) (G : SimpleGame n) (hvf : G.IsVetoerFree) :
    (G.nakamuraNum = (n : ℕ∞) → G.numTypes = 1) ∧
    (G.nakamuraNum = ((n - 1 : ℕ) : ℕ∞) → G.numTypes ≤ 3) := by
  have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
  constructor
  · intro hnak
    have hcard1 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 1 := by
      intro C hC
      by_contra hgt
      have hge2 : 2 ≤ C.card := by omega
      have hle := nakamuraNum_le_of_omissible G hvf C hC
      rw [hnak] at hle
      have hnat : n ≤ 1 + (n - C.card) := Nat.cast_le.mp hle
      have hCle : C.card ≤ n := by simpa using Finset.card_le_univ C
      omega
    have hall : ∀ i j : Fin n, G.DesirEquiv i j := by
      intro i j
      rw [lemma2_2_desirEquiv_iff_omissible]
      intro C hiC hjC
      by_cases hC0 : C = ∅
      · subst hC0; simp [hsing]
      · have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC0)
        constructor <;> intro ho <;> exfalso
        · have hle := hcard1 _ ho
          rw [Finset.card_insert_of_notMem hiC] at hle
          omega
        · have hle := hcard1 _ ho
          rw [Finset.card_insert_of_notMem hjC] at hle
          omega
    have heq := G.numTypes_eq_card_image (fun _ : Fin n => (0 : Fin 1))
      (fun i j => ⟨fun _ => rfl, fun _ => hall i j⟩)
    rw [heq]
    have himg : Finset.univ.image (fun _ : Fin n => (0 : Fin 1)) = {0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
    rw [himg, Finset.card_singleton]
  · intro hnak
    have hcard2 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 2 := by
      intro C hC
      by_contra hgt
      have hge3 : 3 ≤ C.card := by omega
      have hle := nakamuraNum_le_of_omissible G hvf C hC
      rw [hnak] at hle
      have hnat : n - 1 ≤ 1 + (n - C.card) := Nat.cast_le.mp hle
      have hCle : C.card ≤ n := by simpa using Finset.card_le_univ C
      omega
    have hno_disj : ∀ a b c d : Fin n, a ≠ b → c ≠ d →
        Disjoint ({a, b} : Finset (Fin n)) {c, d} →
        G.omissible {a, b} → ¬ G.omissible {c, d} := by
      intro a b c d hab hcd hdisj h1 h2
      have hne : ({a, b} : Finset (Fin n)) ≠ {c, d} := by
        intro heq
        have ha : a ∈ ({a, b} : Finset (Fin n)) := by simp
        have ha' : a ∈ ({c, d} : Finset (Fin n)) := heq ▸ ha
        exact Finset.disjoint_left.mp hdisj ha ha'
      have hle := nakamuraNum_le_of_two_disjoint_omissible G hvf {a, b} {c, d} h1 h2 hdisj hne
      rw [hnak, Finset.card_pair hab, Finset.card_pair hcd] at hle
      have hnat : n - 1 ≤ 2 + (n - (2 + 2)) := Nat.cast_le.mp hle
      have h4 : 4 ≤ n := by
        have hsub : (({a, b} : Finset (Fin n)) ∪ {c, d}).card ≤ n := by
          simpa using Finset.card_le_univ ({a, b} ∪ {c, d})
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab, Finset.card_pair hcd] at hsub
        exact hsub
      omega
    have hex_pair : ∃ a b : Fin n, a ≠ b ∧ G.omissible {a, b} := by
      by_contra hno
      push Not at hno
      have h1 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 1 := by
        intro C hC
        have hle2 := hcard2 C hC
        by_contra hgt
        have hEq2 : C.card = 2 := by omega
        rcases Finset.card_eq_two.mp hEq2 with ⟨a, b, hab, rfl⟩
        exact hno a b hab hC
      have hge : (n : ℕ∞) ≤ G.nakamuraNum := by
        by_contra hlt
        push Not at hlt
        have hle : G.nakamuraNum ≤ ((n - 1 : ℕ) : ℕ∞) := by
          rw [hnak]
        rcases (lemma2_1_omissible_partition G hvf (n - 1)).mp hle with ⟨f, hfo, hfd, hfcov⟩
        have hsum : ∑ j : Fin (n - 1), (f j).card = n := by
          rw [← Finset.card_biUnion (fun i _ j _ hij => hfd i j hij), hfcov, Finset.card_fin]
        have hle_sum : ∑ j : Fin (n - 1), (f j).card ≤ ∑ _j : Fin (n - 1), 1 :=
          Finset.sum_le_sum fun j _ => h1 (f j) (hfo j)
        simp at hle_sum
        omega
      rw [hnak] at hge
      have hnat : n ≤ n - 1 := Nat.cast_le.mp hge
      omega
    rcases hex_pair with ⟨a, b, hab, hoab⟩
    by_cases htri : ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ G.omissible {a, c} ∧ G.omissible {b, c}
    · rcases htri with ⟨c, hca, hcb, hoac, hobc⟩
      have hsub_tri : ∀ x y : Fin n, x ≠ y → G.omissible {x, y} →
          x ∈ ({a, b, c} : Finset (Fin n)) ∧ y ∈ ({a, b, c} : Finset (Fin n)) := by
        intro x y hxy hoxy
        have hdisj_contra : ∀ u v : Fin n, u ≠ v → u ∉ ({a, b, c} : Finset (Fin n)) →
            ¬ G.omissible {u, v} := by
          intro u v huv hu ho
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          by_cases hva : v = a
          · rw [hva] at huv ho
            exact hno_disj b c u a (Ne.symm hcb) huv
              (disjoint_pair_pair (Ne.symm hu.2.1) (Ne.symm hab) (Ne.symm hu.2.2) hca) hobc ho
          · by_cases hvb : v = b
            · rw [hvb] at huv ho
              exact hno_disj a c u b (Ne.symm hca) huv
                (disjoint_pair_pair (Ne.symm hu.1) hab (Ne.symm hu.2.2) hcb) hoac ho
            · exact hno_disj a b u v hab huv
                (disjoint_pair_pair (Ne.symm hu.1) (Ne.symm hva) (Ne.symm hu.2.1) (Ne.symm hvb))
                hoab ho
        constructor
        · by_contra hx
          exact hdisj_contra x y hxy hx hoxy
        · by_contra hy
          have hpair : ({y, x} : Finset (Fin n)) = {x, y} := Finset.pair_comm y x
          exact hdisj_contra y x hxy.symm hy (hpair.symm ▸ hoxy)
      have hall_tri : ∀ x y : Fin n, x ≠ y →
          x ∈ ({a, b, c} : Finset (Fin n)) → y ∈ ({a, b, c} : Finset (Fin n)) →
          G.omissible {x, y} := by
        intro x y hxy hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hoab
        · exact hoac
        · rwa [Finset.pair_comm]
        · exact absurd rfl hxy
        · exact hobc
        · rwa [Finset.pair_comm]
        · rwa [Finset.pair_comm]
        · exact absurd rfl hxy
      let tag : Fin n → Bool := fun x => decide (x ∈ ({a, b, c} : Finset (Fin n)))
      have htag : ∀ x y : Fin n, tag x = tag y → G.DesirEquiv x y := by
        intro x y hxy
        have hiff : x ∈ ({a, b, c} : Finset (Fin n)) ↔ y ∈ ({a, b, c} : Finset (Fin n)) := by
          have := congrArg (· = true) hxy
          simpa [tag] using this
        rw [lemma2_2_desirEquiv_iff_omissible]
        intro C hxC hyC
        by_cases hC0 : C = ∅
        · subst hC0; simp [hsing]
        · by_cases hC1 : C.card = 1
          · rcases Finset.card_eq_one.mp hC1 with ⟨z, rfl⟩
            have hzx : x ≠ z := fun h => hxC (by simp [h])
            have hzy : y ≠ z := fun h => hyC (by simp [h])
            change G.omissible {x, z} ↔ G.omissible {y, z}
            constructor <;> intro ho
            · have ⟨hxT, hzT⟩ := hsub_tri x z hzx ho
              exact hall_tri y z hzy (hiff.mp hxT) hzT
            · have ⟨hyT, hzT⟩ := hsub_tri y z hzy ho
              exact hall_tri x z hzx (hiff.mpr hyT) hzT
          · have hCge2 : 2 ≤ C.card := by
              have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC0)
              omega
            constructor <;> intro ho <;> exfalso
            · have hle := hcard2 _ ho
              rw [Finset.card_insert_of_notMem hxC] at hle
              omega
            · have hle := hcard2 _ ho
              rw [Finset.card_insert_of_notMem hyC] at hle
              omega
      calc
        G.numTypes ≤ (Finset.univ.image tag).card := G.numTypes_le_card_image tag htag
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by decide
        _ ≤ 3 := by omega
    · push Not at htri
      by_cases ha_other : ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ G.omissible {a, c}
      · rcases ha_other with ⟨c, hca, hcb, hoac⟩
        apply star_numTypes_le_three G hvf hcard2 a
        intro x y hxy hoxy
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hxa, hya⟩
        have hbxy : x = b ∨ y = b := by
          by_contra hnb
          push Not at hnb
          exact hno_disj a b x y hab hxy
            (disjoint_pair_pair (Ne.symm hxa) (Ne.symm hya) (Ne.symm hnb.1) (Ne.symm hnb.2))
            hoab hoxy
        rcases hbxy with hxb | hyb
        · rw [hxb] at hxy hoxy
          by_cases hyc : y = c
          · rw [hyc] at hoxy
            exact htri c hca hcb hoac hoxy
          · exact hno_disj a c b y (Ne.symm hca) hxy
              (disjoint_pair_pair hab (Ne.symm hya) hcb (Ne.symm hyc)) hoac hoxy
        · rw [hyb] at hxy hoxy
          by_cases hxc : x = c
          · rw [hxc, Finset.pair_comm] at hoxy
            exact htri c hca hcb hoac hoxy
          · exact hno_disj a c x b (Ne.symm hca) hxy
              (disjoint_pair_pair (Ne.symm hxa) hab (Ne.symm hxc) hcb) hoac hoxy
      · push Not at ha_other
        apply star_numTypes_le_three G hvf hcard2 b
        intro x y hxy hoxy
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hxb, hyb⟩
        have haxy : x = a ∨ y = a := by
          by_contra hna
          push Not at hna
          exact hno_disj a b x y hab hxy
            (disjoint_pair_pair (Ne.symm hna.1) (Ne.symm hna.2) (Ne.symm hxb) (Ne.symm hyb))
            hoab hoxy
        rcases haxy with hxa | hya
        · rw [hxa] at hxy hoxy
          exact ha_other y hxy.symm hyb hoxy
        · rw [hya, Finset.pair_comm] at hoxy
          rw [hya] at hxy
          exact ha_other x hxy hxb hoxy

/-- For `n = 3`, every vetoer-free simple game has at most `2` equivalence classes. -/
lemma lemma2_3_n_eq_three (G : SimpleGame 3) (hvf : G.IsVetoerFree) :
    G.numTypes ≤ 2 := by
  obtain ⟨k, hk2, hk3, hnak⟩ := G.exists_nakamuraNum_eq hvf
  have hcases : k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl
  · have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
    have hpair_symm : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (G.omissible {a, c} ↔ G.omissible {b, c}) → G.DesirEquiv a b := by
      intro a b c hab hac hbc hiff
      rw [lemma2_2_desirEquiv_iff_omissible]
      intro C haC hbC
      by_cases hC0 : C = ∅
      · subst hC0; simp [hsing]
      · have hCeq : C = {c} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hxC
            have hxa : x ≠ a := fun h => haC (h ▸ hxC)
            have hxb : x ≠ b := fun h => hbC (h ▸ hxC)
            omega
          · intro hxc
            rw [hxc]
            rcases Finset.ne_empty_iff_nonempty.mp hC0 with ⟨z, hzC⟩
            have hza : z ≠ a := fun h => haC (h ▸ hzC)
            have hzb : z ≠ b := fun h => hbC (h ▸ hzC)
            have hzc : z = c := by omega
            exact hzc ▸ hzC
        subst hCeq
        exact hiff
    have hex_equiv : ∃ a b : Fin 3, a ≠ b ∧ G.DesirEquiv a b := by
      by_cases h01 : G.omissible {0, 1} <;>
        by_cases h02 : G.omissible {0, 2} <;>
        by_cases h12 : G.omissible {1, 2}
      · exact ⟨0, 1, by decide, hpair_symm 0 1 2 (by decide) (by decide) (by decide) (by tauto)⟩
      · exact ⟨1, 2, by decide, hpair_symm 1 2 0 (by decide) (by decide) (by decide)
          (by rw [Finset.pair_comm 1 0, Finset.pair_comm 2 0]; tauto)⟩
      · exact ⟨0, 2, by decide, hpair_symm 0 2 1 (by decide) (by decide) (by decide)
          (by rw [Finset.pair_comm 2 1]; tauto)⟩
      · exact ⟨0, 1, by decide, hpair_symm 0 1 2 (by decide) (by decide) (by decide) (by tauto)⟩
      · exact ⟨0, 1, by decide, hpair_symm 0 1 2 (by decide) (by decide) (by decide) (by tauto)⟩
      · exact ⟨0, 2, by decide, hpair_symm 0 2 1 (by decide) (by decide) (by decide)
          (by rw [Finset.pair_comm 2 1]; tauto)⟩
      · exact ⟨1, 2, by decide, hpair_symm 1 2 0 (by decide) (by decide) (by decide)
          (by rw [Finset.pair_comm 1 0, Finset.pair_comm 2 0]; tauto)⟩
      · exact ⟨0, 1, by decide, hpair_symm 0 1 2 (by decide) (by decide) (by decide) (by tauto)⟩
    rcases hex_equiv with ⟨a, b, hab, heq⟩
    let tag : Fin 3 → Fin 3 := fun x => if x = b then a else x
    have htag : ∀ x y : Fin 3, tag x = tag y → G.DesirEquiv x y := by
      intro x y hxy
      by_cases hx : x = b <;> by_cases hy : y = b
      · subst hx; subst hy; exact G.desirSetoid.refl _
      · simp only [tag, hx, hy, ↓reduceIte] at hxy
        subst hx; subst hxy; exact G.desirSetoid.symm heq
      · simp only [tag, hx, hy, ↓reduceIte] at hxy
        subst hy; subst hxy; exact heq
      · simp only [tag, hx, hy, ↓reduceIte] at hxy
        subst hxy; exact G.desirSetoid.refl _
    have hsub : Finset.univ.image tag ⊆ Finset.univ.erase b := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, tag]
      split_ifs with h
      · exact hab
      · exact h
    calc
      G.numTypes ≤ (Finset.univ.image tag).card := G.numTypes_le_card_image tag htag
      _ ≤ (Finset.univ.erase b).card := Finset.card_le_card hsub
      _ = 2 := by simp
  · have h1 := (lemma2_3_r_le_one (by omega) G hvf).1 hnak
    omega

end FreixasKurzNakamura
