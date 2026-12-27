module

public import FreixasKurzNakamura.GeneralSimpleGames

/-!
# Concrete Non-Vacuity Controls and Explicit Witnesses

This module instantiates every regime of our resolution of Conjecture 1 of
Josep Freixas and Sascha Kurz (*Social Choice and Welfare* 52(4), 2019, 607-634;
`arXiv:1711.06611v3`) on explicit concrete games, proving non-vacuity and sharpness
of every hypothesis:

1. **Proposition 6 controls (`t = 1, 2, 3, 4`):**
   - `t = 1, n ≥ 2`: `[n - 1; 1^n]` (`IsWeighted`, `IsVetoerFree`, `IsNullFree`, `numTypes = 1`, `ν = n`).
   - `t = 2, n ≥ 3`: `[n - 2; 1^{n-1}, 0]` (`IsWeighted`, `IsVetoerFree`, `numTypes = 2`, `ν = n - 1`).
   - `t = 3, n ≥ 4`: `[3n - 7; 3^{n-3}, 2, 2, 1]` (`IsWeighted`, `IsVetoerFree`, `IsNullFree`, `numTypes = 3`, `ν = n - 1`).
   - `t = 4, n = 5`: `[5; 3, 2, 2, 1, 0]` (`IsWeighted`, `IsVetoerFree`, `numTypes = 4`, `ν = 3`).
2. **Explicit Conjecture 1 disproof witnesses (`t = 5, 6, 7`):**
   - `W(5, 5) = [21; 1, 2, 11, 10, 9]`: `ν = 3 > 2 = n - t + 2`.
   - `W(6, 6) = [33; 1, 2, 11, 10, 12, 9]`: `ν = 4 > 2 = n - t + 2`.
   - `W(7, 7) = [65; 1, 2, 4, 23, 22, 20, 17]`: `ν = 4 > 2 = n - t + 2`.
3. **First strict separation at `t = 7`:**
   - `G_S(7, 7, 2)` is vetoer-free, null-free, non-complete, has `numTypes = 7`, and achieves
     `ν = 5 > 4 = NakC(7, 7) = NakT(7, 7)`.
4. **Sharpness of `IsComplete` in Proposition 4.3 (`n = t = 4`):**
   - The path-graph pair-complex `P_4` on `Fin 4` (maximal omissible sets `{0, 1}, {1, 2}, {2, 3}`)
     is vetoer-free, null-free, non-complete, has `numTypes = 4`, and achieves `ν = 2`.
-/

@[expose] public section

namespace FreixasKurzNakamura

open scoped BigOperators

-- ============================================================================
-- 1. Proposition 6 Controls (`t = 1, 2, 3, 4`)
-- ============================================================================

/-- Control for `t = 1, n ≥ 2`: `[n - 1; 1^n]` is weighted, vetoer-free, null-free,
has `1` player type, and achieves `ν = n`. -/
theorem control_prop6_t1 (n : ℕ) (hn : 2 ≤ n) :
    let w : Fin n → ℕ := fun _ => 1
    let hq : 0 < n - 1 := by omega
    let hle : n - 1 ≤ ∑ i : Fin n, w i := by simp [w]
    let G := weightedGameNat (n - 1) w hq hle
    G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧
    G.numTypes = 1 ∧ G.nakamuraNum = (n : ℕ∞) := by
  intro w hq hle G
  have hsum : ∑ i : Fin n, w i = n := by simp [w]
  have hslack : (∑ i : Fin n, w i) - (n - 1) = 1 := by rw [hsum]; omega
  have hw : G.IsWeighted := weightedGameNat_isWeighted (n - 1) w hq hle
  have hvf : G.IsVetoerFree := by
    rw [weightedGameNat_isVetoerFree_iff, hslack]
    intro i; simp [w]
  have hnf : G.IsNullFree := by
    apply (lemma2_2_weightedNat_isNullFree_iff (n - 1) w hq hle).mpr
    intro i
    let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : i ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      by_cases h0 : i.val = 0
      · simp [j, h0] at hv
      · simp [j, h0] at hv
    refine ⟨{j}, by simp [hji], ?_, ?_⟩
    · rw [Finset.sum_singleton, hslack]
    · rw [Finset.sum_singleton, hslack]; simp [w]
  have htypes : G.numTypes = 1 := by
    have heq := G.numTypes_eq_card_image (fun _ : Fin n => (0 : Fin 1)) (by
      intro i j
      exact ⟨fun _ => rfl, fun _ => lemma2_2_weightedNat_desirEquiv_of_eq (n - 1) w hq hle rfl⟩)
    rw [heq]
    have himg : (Finset.univ : Finset (Fin n)).image (fun _ => (0 : Fin 1)) = {0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
    rw [himg, Finset.card_singleton]
  have hnak : G.nakamuraNum = (n : ℕ∞) := by
    apply le_antisymm (G.nakamuraNum_le_n hvf)
    obtain ⟨k, _, _, hkeq⟩ := G.exists_nakamuraNum_eq hvf
    rw [hkeq]
    have hpart := (lemma2_1_omissible_partition G hvf k).mp (by rw [hkeq])
    rcases hpart with ⟨f, hfo, _, hcov⟩
    have hle1 : ∀ j : Fin k, (f j).card ≤ 1 := by
      intro j
      have ho := (weightedGameNat_omissible_iff (n - 1) w hq hle (f j)).mp (hfo j)
      rw [hslack] at ho
      simpa [w] using ho
    have hcard_univ : n ≤ ∑ j : Fin k, (f j).card := calc
      n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = (Finset.univ.biUnion f).card := by rw [hcov]
      _ ≤ ∑ j : Fin k, (f j).card := Finset.card_biUnion_le
    have hsum_le : ∑ j : Fin k, (f j).card ≤ k := by
      calc ∑ j : Fin k, (f j).card ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ => hle1 j
        _ = k := by simp
    exact Nat.cast_le.mpr (by omega)
  exact ⟨hw, hvf, hnf, htypes, hnak⟩

/-- Control for `t = 2, n ≥ 3`: `[n - 2; 1^{n-1}, 0]` is weighted, vetoer-free,
has `2` player types (one null player), and achieves `ν = n - 1`. -/
theorem control_prop6_t2 (n : ℕ) (hn : 3 ≤ n) :
    let w : Fin n → ℕ := fun i => if i.val < n - 1 then 1 else 0
    let hq : 0 < n - 2 := by omega
    let hle : n - 2 ≤ ∑ i : Fin n, w i := by
      have hsum : ∑ i : Fin n, w i = n - 1 := by
        have hsplit : ∑ i : Fin n, w i =
            (Finset.univ.filter (fun i : Fin n => i.val < n - 1)).card := by
          simp [w]
        rw [hsplit]
        have hcompl : Finset.univ.filter (fun i : Fin n => i.val < n - 1) =
            Finset.univ.erase ⟨n - 1, by omega⟩ := by
          ext i
          have := i.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            ne_eq, Fin.ext_iff]
          omega
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    let G := weightedGameNat (n - 2) w hq hle
    G.IsWeighted ∧ G.IsVetoerFree ∧ G.numTypes = 2 ∧
    G.nakamuraNum = ((n - 1 : ℕ) : ℕ∞) := by
  intro w hq hle G
  have hfilter : Finset.univ.filter (fun i : Fin n => i.val < n - 1) =
      Finset.univ.erase ⟨n - 1, by omega⟩ := by
    ext i
    have := i.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
      ne_eq, Fin.ext_iff]
    omega
  have hsum : ∑ i : Fin n, w i = n - 1 := by
    have h1 : ∑ i : Fin n, w i =
        (Finset.univ.filter (fun i : Fin n => i.val < n - 1)).card := by
      simp [w]
    rw [h1, hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hslack : (∑ i : Fin n, w i) - (n - 2) = 1 := by rw [hsum]; omega
  have hw : G.IsWeighted := weightedGameNat_isWeighted (n - 2) w hq hle
  have hvf : G.IsVetoerFree := by
    rw [weightedGameNat_isVetoerFree_iff, hslack]
    intro i; simp only [w]; split_ifs <;> omega
  have htypes : G.numTypes = 2 := by
    let tag : Fin n → Bool := fun i => decide (i.val < n - 1)
    have htag : ∀ i j : Fin n, G.DesirEquiv i j ↔ tag i = tag j := by
      intro i j
      constructor
      · intro heq
        by_contra hne
        have hcases : (i.val < n - 1 ∧ ¬ j.val < n - 1) ∨ (¬ i.val < n - 1 ∧ j.val < n - 1) := by
          simp only [tag] at hne
          by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1 <;> simp [hi, hj] at hne ⊢
        rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · let k : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hki : i ≠ k := by
            intro h; have hv := congrArg Fin.val h
            by_cases h0 : i.val = 0 <;> simp [k, h0] at hv
          have hkj : j ≠ k := by
            intro h; have hv := congrArg Fin.val h
            by_cases h0 : i.val = 0 <;> simp [k, h0] at hv <;> omega
          have hwk : w k = 1 := by
            by_cases h0 : i.val = 0 <;> (simp only [w, k, h0, ↓reduceIte]; split_ifs <;> omega)
          exact lemma2_2_weightedNat_not_desirEquiv (n - 2) w hq hle (i := i) (j := j) {k}
            (by simp [hki]) (by simp [hkj])
            (by rw [Finset.sum_singleton, hwk, hslack]; simp [w, hj])
            (by rw [Finset.sum_singleton, hwk, hslack]; simp [w, hi]) heq
        · let k : Fin n := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hkj : j ≠ k := by
            intro h; have hv := congrArg Fin.val h
            by_cases h0 : j.val = 0 <;> simp [k, h0] at hv
          have hki : i ≠ k := by
            intro h; have hv := congrArg Fin.val h
            by_cases h0 : j.val = 0 <;> simp [k, h0] at hv <;> omega
          have hwk : w k = 1 := by
            by_cases h0 : j.val = 0 <;> (simp only [w, k, h0, ↓reduceIte]; split_ifs <;> omega)
          exact lemma2_2_weightedNat_not_desirEquiv (n - 2) w hq hle (i := j) (j := i) {k}
            (by simp [hkj]) (by simp [hki])
            (by rw [Finset.sum_singleton, hwk, hslack]; simp [w, hi])
            (by rw [Finset.sum_singleton, hwk, hslack]; simp [w, hj]) (G.desirSetoid.symm heq)
      · intro hEq
        apply lemma2_2_weightedNat_desirEquiv_of_eq (n - 2) w hq hle
        simp only [tag] at hEq
        by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1 <;> simp [w, hi, hj] at hEq ⊢
    rw [G.numTypes_eq_card_image tag htag]
    have himg : (Finset.univ : Finset (Fin n)).image tag = Finset.univ := by
      ext b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      cases b
      · exact ⟨⟨n - 1, by omega⟩, by simp [tag]⟩
      · exact ⟨⟨0, by omega⟩, by simp [tag]; omega⟩
    rw [himg]
    decide
  have hnak : G.nakamuraNum = ((n - 1 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · let p0 : Fin n := ⟨0, by omega⟩
      let pn : Fin n := ⟨n - 1, by omega⟩
      have hne : p0 ≠ pn := by intro h; have := congrArg Fin.val h; simp [p0, pn] at this; omega
      have ho : G.omissible {p0, pn} := by
        rw [weightedGameNat_omissible_iff, hslack, Finset.sum_pair hne]
        simp only [w, p0, pn]
        split_ifs <;> omega
      have hle' := nakamuraNum_le_of_omissible G hvf {p0, pn} ho
      rw [Finset.card_pair hne] at hle'
      have hEq : 1 + (n - 2) = n - 1 := by omega
      rwa [hEq] at hle'
    · obtain ⟨k, _, _, hkeq⟩ := G.exists_nakamuraNum_eq hvf
      rw [hkeq]
      rcases (lemma2_1_omissible_partition G hvf k).mp (by rw [hkeq]) with ⟨f, hfo, _, hcov⟩
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < n - 1
      have hScard : S.card = n - 1 := by
        rw [show S = Finset.univ.erase ⟨n - 1, by omega⟩ from hfilter,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hmem_f : ∀ x : S, ∃ j : Fin k, x.1 ∈ f j := by
        intro x
        have hx : x.1 ∈ Finset.univ.biUnion f := by rw [hcov]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
        exact ⟨j, hxj⟩
      choose binOf hbinOf using hmem_f
      have hinj : Function.Injective binOf := by
        intro x y hxy
        by_contra hne
        have hne_val : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        have hsub : ({x.1, y.1} : Finset (Fin n)) ⊆ f (binOf x) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hbinOf x
          · rw [hxy]; exact hbinOf y
        have hsum_pair : w x.1 + w y.1 ≤ ∑ z ∈ f (binOf x), w z := by
          rw [← Finset.sum_pair hne_val]
          exact Finset.sum_le_sum_of_subset hsub
        have hcap := (weightedGameNat_omissible_iff (n - 2) w hq hle (f (binOf x))).mp (hfo (binOf x))
        rw [hslack] at hcap
        have hx1 : w x.1 = 1 := by
          have := (Finset.mem_filter.mp x.2).2; simp [w, this]
        have hy1 : w y.1 = 1 := by
          have := (Finset.mem_filter.mp y.2).2; simp [w, this]
        omega
      have hcard_le := Fintype.card_le_of_injective binOf hinj
      rw [Fintype.card_coe, hScard, Fintype.card_fin] at hcard_le
      exact Nat.cast_le.mpr hcard_le
  exact ⟨hw, hvf, htypes, hnak⟩

/-- Control for `t = 3, n ≥ 4`: `[3n - 7; 3^{n-3}, 2, 2, 1]` is weighted, vetoer-free,
null-free, has `3` player types, and achieves `ν = n - 1`. -/
theorem control_prop6_t3 (n : ℕ) (hn : 4 ≤ n) :
    let w : Fin n → ℕ := fun i =>
      if i.val < n - 3 then 3 else if i.val < n - 1 then 2 else 1
    let hq : 0 < 3 * n - 7 := by omega
    let hle : 3 * n - 7 ≤ ∑ i : Fin n, w i := by
      have hsum : ∑ i : Fin n, w i = 3 * n - 4 := by
        have h3 : (Finset.univ.filter (fun i : Fin n => i.val < n - 3)).card = n - 3 := by
          let e : Fin (n - 3) ↪ Fin n := ⟨fun j => ⟨j.val, by omega⟩,
            fun a b h => Fin.ext (Fin.mk.inj h)⟩
          have hEq : Finset.univ.filter (fun i : Fin n => i.val < n - 3) = Finset.univ.map e := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
            exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
          rw [hEq, Finset.card_map, Finset.card_fin]
        let pA : Fin n := ⟨n - 3, by omega⟩
        let pB : Fin n := ⟨n - 2, by omega⟩
        let pC : Fin n := ⟨n - 1, by omega⟩
        have hEq_compl : (Finset.univ.filter (fun i : Fin n => ¬ i.val < n - 3)) = {pA, pB, pC} := by
          ext i
          have := i.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, pA, pB, pC]
          omega
        have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun i : Fin n => i.val < n - 3) (f := w)).symm
        rw [hsplit, hEq_compl]
        have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 3), w i = 3 * (n - 3) := by
          have : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 3), w i =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 3), 3 :=
            Finset.sum_congr rfl fun i hi => by
              have hlt := (Finset.mem_filter.mp hi).2; simp [w, hlt]
          rw [this, Finset.sum_const, h3, smul_eq_mul, mul_comm]
        have hAB : pA ≠ pB := by intro h; have := congrArg Fin.val h; simp [pA, pB] at this; omega
        have hAC : pA ≠ pC := by intro h; have := congrArg Fin.val h; simp [pA, pC] at this; omega
        have hBC : pB ≠ pC := by intro h; have := congrArg Fin.val h; simp [pB, pC] at this; omega
        have hs2 : ∑ i ∈ ({pA, pB, pC} : Finset (Fin n)), w i = 5 := by
          rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_pair hBC]
          have hwA : w pA = 2 := by simp only [w, pA]; split_ifs <;> omega
          have hwB : w pB = 2 := by simp only [w, pB]; split_ifs <;> omega
          have hwC : w pC = 1 := by simp only [w, pC]; split_ifs <;> omega
          omega
        omega
      omega
    let G := weightedGameNat (3 * n - 7) w hq hle
    G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧
    G.numTypes = 3 ∧ G.nakamuraNum = ((n - 1 : ℕ) : ℕ∞) := by
  intro w hq hle G
  let p0 : Fin n := ⟨0, by omega⟩
  let pA : Fin n := ⟨n - 3, by omega⟩
  let pB : Fin n := ⟨n - 2, by omega⟩
  let pC : Fin n := ⟨n - 1, by omega⟩
  have hsum : ∑ i : Fin n, w i = 3 * n - 4 := by
    have h3 : (Finset.univ.filter (fun i : Fin n => i.val < n - 3)).card = n - 3 := by
      let e : Fin (n - 3) ↪ Fin n := ⟨fun j => ⟨j.val, by omega⟩,
        fun a b h => Fin.ext (Fin.mk.inj h)⟩
      have hEq : Finset.univ.filter (fun i : Fin n => i.val < n - 3) = Finset.univ.map e := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      rw [hEq, Finset.card_map, Finset.card_fin]
    have hEq_compl : (Finset.univ.filter (fun i : Fin n => ¬ i.val < n - 3)) = {pA, pB, pC} := by
      ext i
      have := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, pA, pB, pC]
      omega
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin n => i.val < n - 3) (f := w)).symm
    rw [hsplit, hEq_compl]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 3), w i = 3 * (n - 3) := by
      have : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 3), w i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 3), 3 :=
        Finset.sum_congr rfl fun i hi => by
          have hlt := (Finset.mem_filter.mp hi).2; simp [w, hlt]
      rw [this, Finset.sum_const, h3, smul_eq_mul, mul_comm]
    have hAB : pA ≠ pB := by intro h; have := congrArg Fin.val h; simp [pA, pB] at this; omega
    have hAC : pA ≠ pC := by intro h; have := congrArg Fin.val h; simp [pA, pC] at this; omega
    have hBC : pB ≠ pC := by intro h; have := congrArg Fin.val h; simp [pB, pC] at this; omega
    have hs2 : ∑ i ∈ ({pA, pB, pC} : Finset (Fin n)), w i = 5 := by
      rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_pair hBC]
      have hwA : w pA = 2 := by simp only [w, pA]; split_ifs <;> omega
      have hwB : w pB = 2 := by simp only [w, pB]; split_ifs <;> omega
      have hwC : w pC = 1 := by simp only [w, pC]; split_ifs <;> omega
      omega
    omega
  have hslack : (∑ i : Fin n, w i) - (3 * n - 7) = 3 := by rw [hsum]; omega
  have hw0 : w p0 = 3 := by simp only [w, p0]; split_ifs <;> omega
  have hwA : w pA = 2 := by simp only [w, pA]; split_ifs <;> omega
  have hwB : w pB = 2 := by simp only [w, pB]; split_ifs <;> omega
  have hwC : w pC = 1 := by simp only [w, pC]; split_ifs <;> omega
  have hw : G.IsWeighted := weightedGameNat_isWeighted (3 * n - 7) w hq hle
  have hvf : G.IsVetoerFree := by
    rw [weightedGameNat_isVetoerFree_iff, hslack]
    intro i; simp only [w]; split_ifs <;> omega
  have hnf : G.IsNullFree := by
    apply (lemma2_2_weightedNat_isNullFree_iff (3 * n - 7) w hq hle).mpr
    intro i
    by_cases h1 : i.val < n - 3
    · refine ⟨{pC}, by simp [pC, Fin.ext_iff]; omega, ?_, ?_⟩
      · rw [Finset.sum_singleton, hwC, hslack]; omega
      · rw [Finset.sum_singleton, hwC, hslack]; simp only [w, h1, ↓reduceIte]; omega
    · by_cases h2 : i.val < n - 1
      · by_cases hiA : i = pA
        · refine ⟨{pB}, by simp [hiA, pA, pB, Fin.ext_iff]; omega, ?_, ?_⟩
          · rw [Finset.sum_singleton, hwB, hslack]; omega
          · rw [Finset.sum_singleton, hwB, hiA, hwA, hslack]; omega
        · refine ⟨{pA}, by simp [hiA], ?_, ?_⟩
          · rw [Finset.sum_singleton, hwA, hslack]; omega
          · rw [Finset.sum_singleton, hwA, hslack]; simp only [w, h1, h2, ↓reduceIte]; omega
      · refine ⟨{p0}, by simp [p0, Fin.ext_iff]; omega, ?_, ?_⟩
        · rw [Finset.sum_singleton, hw0, hslack]
        · rw [Finset.sum_singleton, hw0, hslack]; simp only [w, h1, h2, ↓reduceIte]; omega
  have htypes : G.numTypes = 3 := by
    have htag : ∀ i j : Fin n, G.DesirEquiv i j ↔ w i = w j := by
      intro i j
      constructor
      · intro heq
        by_contra hne
        have hsep : ∀ u v : Fin n, w v < w u → ¬ G.DesirEquiv u v := by
          intro u v hlt
          by_cases hu3 : w u = 3
          · by_cases hv2 : w v = 2
            · have huC : u ≠ pC := by intro h; rw [h, hwC] at hu3; omega
              have hvC : v ≠ pC := by intro h; rw [h, hwC] at hv2; omega
              exact lemma2_2_weightedNat_not_desirEquiv (3 * n - 7) w hq hle (i := u) (j := v) {pC}
                (by simp [huC]) (by simp [hvC])
                (by rw [Finset.sum_singleton, hwC, hv2, hslack])
                (by rw [Finset.sum_singleton, hwC, hu3, hslack]; omega)
            · have hv1 : w v = 1 := by simp only [w] at hv2 hlt ⊢; split_ifs at hv2 hlt ⊢ <;> omega
              have huB : u ≠ pB := by intro h; rw [h, hwB] at hu3; omega
              have hvB : v ≠ pB := by intro h; rw [h, hwB] at hv1; omega
              exact lemma2_2_weightedNat_not_desirEquiv (3 * n - 7) w hq hle (i := u) (j := v) {pB}
                (by simp [huB]) (by simp [hvB])
                (by rw [Finset.sum_singleton, hwB, hv1, hslack])
                (by rw [Finset.sum_singleton, hwB, hu3, hslack]; omega)
          · have hu2 : w u = 2 := by simp only [w] at hu3 hlt ⊢; split_ifs at hu3 hlt ⊢ <;> omega
            have hv1 : w v = 1 := by simp only [w] at hu2 hlt ⊢; split_ifs at hu2 hlt ⊢ <;> omega
            let other : Fin n := if u = pA then pB else pA
            have hu_oth : u ≠ other := by
              by_cases huA : u = pA
              · simp only [other, huA, ↓reduceIte, pA, pB, ne_eq, Fin.ext_iff]; omega
              · simp [other, huA]
            have hw_oth : w other = 2 := by
              by_cases huA : u = pA <;> simp [other, huA, hwA, hwB]
            have hv_oth : v ≠ other := by intro h; rw [h, hw_oth] at hv1; omega
            exact lemma2_2_weightedNat_not_desirEquiv (3 * n - 7) w hq hle (i := u) (j := v) {other}
              (by simp [hu_oth]) (by simp [hv_oth])
              (by rw [Finset.sum_singleton, hw_oth, hv1, hslack])
              (by rw [Finset.sum_singleton, hw_oth, hu2, hslack]; omega)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hsep j i hlt (G.desirSetoid.symm heq)
        · exact hsep i j hgt heq
      · exact lemma2_2_weightedNat_desirEquiv_of_eq (3 * n - 7) w hq hle
    rw [G.numTypes_eq_card_image w htag]
    have himg : (Finset.univ : Finset (Fin n)).image w = {1, 2, 3} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        simp only [w]; split_ifs <;> omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨pC, hwC⟩
        · exact ⟨pA, hwA⟩
        · exact ⟨p0, hw0⟩
    rw [himg]
    decide
  have hnak : G.nakamuraNum = ((n - 1 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · have hBC : pB ≠ pC := by intro h; have := congrArg Fin.val h; simp [pB, pC] at this; omega
      have ho : G.omissible {pB, pC} := by
        rw [weightedGameNat_omissible_iff, hslack, Finset.sum_pair hBC, hwB, hwC]
      have hle' := nakamuraNum_le_of_omissible G hvf {pB, pC} ho
      rw [Finset.card_pair hBC] at hle'
      have hEq : 1 + (n - 2) = n - 1 := by omega
      rwa [hEq] at hle'
    · obtain ⟨k, _, _, hkeq⟩ := G.exists_nakamuraNum_eq hvf
      rw [hkeq]
      rcases (lemma2_1_omissible_partition G hvf k).mp (by rw [hkeq]) with ⟨f, hfo, _, hcov⟩
      let S : Finset (Fin n) := Finset.univ.erase pC
      have hScard : S.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hmem_f : ∀ x : S, ∃ j : Fin k, x.1 ∈ f j := by
        intro x
        have hx : x.1 ∈ Finset.univ.biUnion f := by rw [hcov]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
        exact ⟨j, hxj⟩
      choose binOf hbinOf using hmem_f
      have hinj : Function.Injective binOf := by
        intro x y hxy
        by_contra hne
        have hne_val : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        have hsub : ({x.1, y.1} : Finset (Fin n)) ⊆ f (binOf x) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hbinOf x
          · rw [hxy]; exact hbinOf y
        have hsum_pair : w x.1 + w y.1 ≤ ∑ z ∈ f (binOf x), w z := by
          rw [← Finset.sum_pair hne_val]
          exact Finset.sum_le_sum_of_subset hsub
        have hcap := (weightedGameNat_omissible_iff (3 * n - 7) w hq hle (f (binOf x))).mp (hfo (binOf x))
        rw [hslack] at hcap
        have hxge2 : 2 ≤ w x.1 := by
          have hxne : x.1 ≠ pC := (Finset.mem_erase.mp x.2).1
          have hxlt : x.1.val < n - 1 := by
            have := x.1.isLt; have : x.1.val ≠ n - 1 := fun h => hxne (Fin.ext h); omega
          simp only [w]; split_ifs <;> omega
        have hyge2 : 2 ≤ w y.1 := by
          have hyne : y.1 ≠ pC := (Finset.mem_erase.mp y.2).1
          have hylt : y.1.val < n - 1 := by
            have := y.1.isLt; have : y.1.val ≠ n - 1 := fun h => hyne (Fin.ext h); omega
          simp only [w]; split_ifs <;> omega
        omega
      have hcard_le := Fintype.card_le_of_injective binOf hinj
      rw [Fintype.card_coe, hScard, Fintype.card_fin] at hcard_le
      exact Nat.cast_le.mpr hcard_le
  exact ⟨hw, hvf, hnf, htypes, hnak⟩

/-- Control for `t = 4, n = 5`: `[5; 3, 2, 2, 1, 0]` is weighted, vetoer-free,
has `4` player types, and achieves `ν = 3 = n - 2`. -/
theorem control_prop6_t4_n5 :
    let w : Fin 5 → ℕ := ![3, 2, 2, 1, 0]
    let hq : 0 < 5 := by decide
    let hle : 5 ≤ ∑ i : Fin 5, w i := by decide
    let G := weightedGameNat 5 w hq hle
    G.IsWeighted ∧ G.IsVetoerFree ∧ G.numTypes = 4 ∧ G.nakamuraNum = (3 : ℕ∞) := by
  intro w hq hle G
  have hsum : ∑ i : Fin 5, w i = 8 := by decide
  have hslack : (∑ i : Fin 5, w i) - 5 = 3 := by rw [hsum]
  have hw : G.IsWeighted := weightedGameNat_isWeighted 5 w hq hle
  have hvf : G.IsVetoerFree := by
    rw [weightedGameNat_isVetoerFree_iff, hslack]
    intro i; fin_cases i <;> decide
  have htypes : G.numTypes = 4 := by
    have htag : ∀ i j : Fin 5, G.DesirEquiv i j ↔ w i = w j := by
      intro i j
      constructor
      · intro heq
        by_contra hne
        have hsep : ∀ u v : Fin 5, w v < w u → ¬ G.DesirEquiv u v := by
          intro u v hlt
          fin_cases u <;> fin_cases v
          all_goals try (exfalso; revert hlt; decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 0) (j := 1) {3}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 0) (j := 2) {3}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 0) (j := 3) {1}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 0) (j := 4) {3}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 1) (j := 3) {2}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 1) (j := 4) {2}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 2) (j := 3) {1}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 2) (j := 4) {1}
              (by decide) (by decide) (by decide) (by decide)
          · exact lemma2_2_weightedNat_not_desirEquiv 5 w hq hle (i := 3) (j := 4) {0}
              (by decide) (by decide) (by decide) (by decide)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hsep j i hlt (G.desirSetoid.symm heq)
        · exact hsep i j hgt heq
      · exact lemma2_2_weightedNat_desirEquiv_of_eq 5 w hq hle
    rw [G.numTypes_eq_card_image w htag]
    decide
  have hnak : G.nakamuraNum = (3 : ℕ∞) := by
    apply le_antisymm
    · have ho1 : G.omissible {0, 4} := by rw [weightedGameNat_omissible_iff]; decide
      have ho2 : G.omissible {1, 3} := by rw [weightedGameNat_omissible_iff]; decide
      have hle' := nakamuraNum_le_of_two_disjoint_omissible G hvf {0, 4} {1, 3}
        ho1 ho2 (by decide) (by decide)
      simpa using hle'
    · obtain ⟨k, _, _, hkeq⟩ := G.exists_nakamuraNum_eq hvf
      rw [hkeq]
      rcases (lemma2_1_omissible_partition G hvf k).mp (by rw [hkeq]) with ⟨f, hfo, _, hcov⟩
      let S : Finset (Fin 5) := {0, 1, 2}
      have hScard : S.card = 3 := by decide
      have hmem_f : ∀ x : S, ∃ j : Fin k, x.1 ∈ f j := by
        intro x
        have hx : x.1 ∈ Finset.univ.biUnion f := by rw [hcov]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
        exact ⟨j, hxj⟩
      choose binOf hbinOf using hmem_f
      have hinj : Function.Injective binOf := by
        intro x y hxy
        by_contra hne
        have hne_val : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        have hsub : ({x.1, y.1} : Finset (Fin 5)) ⊆ f (binOf x) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hbinOf x
          · rw [hxy]; exact hbinOf y
        have hsum_pair : w x.1 + w y.1 ≤ ∑ z ∈ f (binOf x), w z := by
          rw [← Finset.sum_pair hne_val]
          exact Finset.sum_le_sum_of_subset hsub
        have hcap := (weightedGameNat_omissible_iff 5 w hq hle (f (binOf x))).mp (hfo (binOf x))
        rw [hslack] at hcap
        have hxge2 : 2 ≤ w x.1 := by
          have hx := x.2
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h <;> rw [h] <;> decide
        have hyge2 : 2 ≤ w y.1 := by
          have hy := y.2
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with h | h | h <;> rw [h] <;> decide
        omega
      have hcard_le := Fintype.card_le_of_injective binOf hinj
      rw [Fintype.card_coe, hScard, Fintype.card_fin] at hcard_le
      exact Nat.cast_le.mpr hcard_le
  exact ⟨hw, hvf, htypes, hnak⟩

-- ============================================================================
-- 2. Explicit Conjecture 1 Disproof Witnesses (`W(5,5), W(6,6), W(7,7)`)
-- ============================================================================

private lemma extraShifts_two_eq : extraShifts 2 = {0} := by
  unfold extraShifts
  decide

/-- Concrete instantiation of the binary-weight counterexample family `W(n, t)` at the minimal
counterexample dimensions `(5, 5)`, `(6, 6)`, and `(7, 7)`, verifying exact weights, exact quotas,
and strict refutation `ν(W(t, t)) > 2 = t - t + 2` of Freixas-Kurz Conjecture 1. -/
theorem control_conjecture1_disproof_witnesses :
    (let G5 := binaryWeightGame 5 5 (by omega) (by omega)
     binaryWeights 5 5 (by omega) = ![1, 2, 11, 10, 9] ∧
     (∑ i : Fin 5, binaryWeights 5 5 (by omega) i) - 3 * 2 ^ nakThreshold 5 = 21 ∧
     G5.IsWeighted ∧ G5.IsVetoerFree ∧ G5.IsNullFree ∧
     G5.numTypes = 5 ∧ G5.nakamuraNum = (3 : ℕ∞) ∧ ((2 : ℕ) : ℕ∞) < G5.nakamuraNum) ∧
    (let G6 := binaryWeightGame 6 6 (by omega) (by omega)
     binaryWeights 6 6 (by omega) = ![1, 2, 11, 10, 12, 9] ∧
     (∑ i : Fin 6, binaryWeights 6 6 (by omega) i) - 3 * 2 ^ nakThreshold 6 = 33 ∧
     G6.IsWeighted ∧ G6.IsVetoerFree ∧ G6.IsNullFree ∧
     G6.numTypes = 6 ∧ G6.nakamuraNum = (4 : ℕ∞) ∧ ((2 : ℕ) : ℕ∞) < G6.nakamuraNum) ∧
    (let G7 := binaryWeightGame 7 7 (by omega) (by omega)
     binaryWeights 7 7 (by omega) = ![1, 2, 4, 23, 22, 20, 17] ∧
     (∑ i : Fin 7, binaryWeights 7 7 (by omega) i) - 3 * 2 ^ nakThreshold 7 = 65 ∧
     G7.IsWeighted ∧ G7.IsVetoerFree ∧ G7.IsNullFree ∧
     G7.numTypes = 7 ∧ G7.nakamuraNum = (4 : ℕ∞) ∧ ((2 : ℕ) : ℕ∞) < G7.nakamuraNum) := by
  have hr5 : nakThreshold 5 = 2 := nakThreshold_eq_two_of_five_six (by omega) (by omega)
  have hr6 : nakThreshold 6 = 2 := nakThreshold_eq_two_of_five_six (by omega) (by omega)
  have hr7 : nakThreshold 7 = 3 := nakThreshold_eq_three_of_seven_to_eleven (by omega) (by omega)
  have eval_light : ∀ {n t : ℕ} (ht : 5 ≤ t) (i : Fin n),
      i.val < nakThreshold t → binaryWeights n t ht i = 2 ^ i.val := by
    intro n t ht i hi; unfold binaryWeights; simp [hi]
  have eval_core : ∀ {n t : ℕ} (ht : 5 ≤ t) (i : Fin n),
      nakThreshold t ≤ i.val → i.val < 2 * nakThreshold t →
      binaryWeights n t ht i = 3 * 2 ^ nakThreshold t - 2 ^ (i.val - nakThreshold t) := by
    intro n t ht i h1 h2; unfold binaryWeights binaryShift
    have h1' : ¬ i.val < nakThreshold t := by omega
    simp [h1', h2]
  have eval_last : ∀ {n t : ℕ} (ht : 5 ≤ t) (i : Fin n),
      2 * nakThreshold t ≤ i.val → t - 1 ≤ i.val →
      binaryWeights n t ht i = 3 * 2 ^ nakThreshold t - (2 ^ nakThreshold t - 1) := by
    intro n t ht i h1 h2; unfold binaryWeights binaryShift
    have h0 : ¬ i.val < nakThreshold t := by omega
    have h1' : ¬ i.val < 2 * nakThreshold t := by omega
    have h2' : ¬ i.val < t - 1 := by omega
    simp [h0, h1', h2']
  have hw5 : binaryWeights 5 5 (by omega) = ![1, 2, 11, 10, 9] := by
    ext i
    fin_cases i
    · rw [eval_light _ _ (by rw [hr5]; decide)]; decide
    · rw [eval_light _ _ (by rw [hr5]; decide)]; decide
    · rw [eval_core _ _ (by rw [hr5]) (by rw [hr5]; decide), hr5]; decide
    · rw [eval_core _ _ (by rw [hr5]; decide) (by rw [hr5]; decide), hr5]; decide
    · rw [eval_last _ _ (by rw [hr5]) (by decide), hr5]; decide
  have hw6 : binaryWeights 6 6 (by omega) = ![1, 2, 11, 10, 12, 9] := by
    ext i
    fin_cases i
    · rw [eval_light _ _ (by rw [hr6]; decide)]; decide
    · rw [eval_light _ _ (by rw [hr6]; decide)]; decide
    · rw [eval_core _ _ (by rw [hr6]) (by rw [hr6]; decide), hr6]; decide
    · rw [eval_core _ _ (by rw [hr6]; decide) (by rw [hr6]; decide), hr6]; decide
    · change binaryWeights 6 6 (by omega) 4 = 12
      have hmem : binaryShift 6 6 (by omega) 4 ∈ extraShifts (nakThreshold 6) := by
        unfold binaryShift
        have h1 : ¬ (4 : Fin 6).val < 2 * nakThreshold 6 := by rw [hr6]; decide
        have h2 : (4 : Fin 6).val < 6 - 1 := by decide
        simp only [h1, h2, ↓reduceDIte]
        exact extraShiftAt_mem _ _
      rw [hr6, extraShifts_two_eq, Finset.mem_singleton] at hmem
      unfold binaryWeights
      rw [hmem, hr6]
      decide
    · rw [eval_last _ _ (by rw [hr6]; decide) (by decide), hr6]; decide
  have hw7 : binaryWeights 7 7 (by omega) = ![1, 2, 4, 23, 22, 20, 17] := by
    ext i
    fin_cases i
    · rw [eval_light _ _ (by rw [hr7]; decide)]; decide
    · rw [eval_light _ _ (by rw [hr7]; decide)]; decide
    · rw [eval_light _ _ (by rw [hr7]; decide)]; decide
    · rw [eval_core _ _ (by rw [hr7]) (by rw [hr7]; decide), hr7]; decide
    · rw [eval_core _ _ (by rw [hr7]; decide) (by rw [hr7]; decide), hr7]; decide
    · rw [eval_core _ _ (by rw [hr7]; decide) (by rw [hr7]; decide), hr7]; decide
    · rw [eval_last _ _ (by rw [hr7]) (by decide), hr7]; decide
  have h5 := theorem1_1b_binary_weight_family 5 5 (by omega) (by omega)
  have h6 := theorem1_1b_binary_weight_family 6 6 (by omega) (by omega)
  have h7 := theorem1_1b_binary_weight_family 7 7 (by omega) (by omega)
  rw [hr5] at h5
  rw [hr6] at h6
  rw [hr7] at h7
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hw5, ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2, ?_⟩
    · rw [hw5, hr5]; decide
    · rw [h5.2.2.2.2]; exact Nat.cast_lt.mpr (by omega)
  · refine ⟨hw6, ?_, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2, ?_⟩
    · rw [hw6, hr6]; decide
    · rw [h6.2.2.2.2]; exact Nat.cast_lt.mpr (by omega)
  · refine ⟨hw7, ?_, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2, ?_⟩
    · rw [hw7, hr7]; decide
    · rw [h7.2.2.2.2]; exact Nat.cast_lt.mpr (by omega)

-- ============================================================================
-- 3. First Strict Separation Witness at `t = 7` (`G_S(7, 7, 2)`)
-- ============================================================================

/-- Concrete instantiation of the first strict separation between complete and general simple games
at `n = t = 7`: `G_S(7, 7, 2)` is vetoer-free, null-free, non-complete, has `7` player types,
and achieves `ν = 5 > 4 = NakC(7, 7) = NakT(7, 7)`. -/
theorem control_first_separation_t7 :
    let G := dedekindGame 7 7 2 (by omega) (by omega) (by rw [dedekindNum_two]) (by omega)
    G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧
    G.nakamuraNum = (5 : ℕ∞) ∧ ¬ G.IsComplete ∧
    (∀ H : SimpleGame 7, H.IsComplete → H.IsVetoerFree → H.numTypes = 7 →
      H.nakamuraNum ≤ (4 : ℕ∞)) := by
  have hG := dedekindGame_properties 7 7 2 (by omega) (by omega) (by rw [dedekindNum_two]) (by omega)
  have hC := (theorem1_2c_first_separation_t7 7 (by omega)).1
  exact ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2, hC⟩

-- ============================================================================
-- 4. Necessity of `IsComplete` in Proposition 4.3 (`P_4` on `Fin 4`)
-- ============================================================================

/-- The path-graph pair-complex `P_4` on `Fin 4`: maximal omissible coalitions are
`{0, 1}`, `{1, 2}`, and `{2, 3}`. -/
def pathFourGame : SimpleGame 4 :=
  SimpleGame.ofOmissible
    (fun C : Finset (Fin 4) => C.card ≤ 1 ∨ C = {0, 1} ∨ C = {1, 2} ∨ C = {2, 3})
    (by left; simp)
    (by decide)
    (by
      intro B C hBC hC
      rcases hC with hle | rfl | rfl | rfl
      · exact Or.inl ((Finset.card_le_card hBC).trans hle)
      · by_cases h1 : B.card ≤ 1
        · exact Or.inl h1
        · right; left
          have h2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
          exact Finset.eq_of_subset_of_card_le hBC (by omega)
      · by_cases h1 : B.card ≤ 1
        · exact Or.inl h1
        · right; right; left
          have h2 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
          exact Finset.eq_of_subset_of_card_le hBC (by omega)
      · by_cases h1 : B.card ≤ 1
        · exact Or.inl h1
        · right; right; right
          have h2 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
          exact Finset.eq_of_subset_of_card_le hBC (by omega))

/-- Concrete non-complete `n = t = 4` boundary witness (`P_4`), proving that the completeness
assumption in Proposition 4.3 (`prop4_3_no_small_complete`) cannot be dropped. -/
theorem control_noncomplete_n4_t4 :
    pathFourGame.IsVetoerFree ∧ pathFourGame.IsNullFree ∧
    pathFourGame.numTypes = 4 ∧ pathFourGame.nakamuraNum = (2 : ℕ∞) ∧
    ¬ pathFourGame.IsComplete := by
  have hom : ∀ C : Finset (Fin 4), pathFourGame.omissible C ↔
      C.card ≤ 1 ∨ C = {0, 1} ∨ C = {1, 2} ∨ C = {2, 3} :=
    SimpleGame.ofOmissible_omissible _ _ _ _
  have hvf : pathFourGame.IsVetoerFree := by
    rw [SimpleGame.isVetoerFree_iff_omissible_singleton]
    intro i; rw [hom]; left; simp
  have hnf : pathFourGame.IsNullFree := by
    rw [lemma2_2_isNullFree_iff_omissible]
    intro i
    fin_cases i
    · exact ⟨{2}, by decide, by rw [hom]; left; decide, by rw [hom]; decide⟩
    · exact ⟨{3}, by decide, by rw [hom]; left; decide, by rw [hom]; decide⟩
    · exact ⟨{0}, by decide, by rw [hom]; left; decide, by rw [hom]; decide⟩
    · exact ⟨{1}, by decide, by rw [hom]; left; decide, by rw [hom]; decide⟩
  have htypes : pathFourGame.numTypes = 4 := by
    have htag : ∀ i j : Fin 4, pathFourGame.DesirEquiv i j ↔ i = j := by
      intro i j
      constructor
      · intro heq
        by_contra hne
        rw [lemma2_2_desirEquiv_iff_omissible] at heq
        fin_cases i <;> fin_cases j
        all_goals try exact hne rfl
        · have h := (heq {2} (by decide) (by decide)).mpr (by rw [hom]; right; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {3} (by decide) (by decide)).mpr (by rw [hom]; right; right; right; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {1} (by decide) (by decide)).mp (by rw [hom]; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {2} (by decide) (by decide)).mp (by rw [hom]; right; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {0} (by decide) (by decide)).mp (by rw [hom]; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {0} (by decide) (by decide)).mp (by rw [hom]; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {3} (by decide) (by decide)).mp (by rw [hom]; right; right; right; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {0} (by decide) (by decide)).mpr (by rw [hom]; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {1} (by decide) (by decide)).mp (by rw [hom]; right; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {1} (by decide) (by decide)).mpr (by rw [hom]; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {0} (by decide) (by decide)).mpr (by rw [hom]; right; left; decide)
          rw [hom] at h; revert h; decide
        · have h := (heq {1} (by decide) (by decide)).mpr (by rw [hom]; right; right; left; decide)
          rw [hom] at h; revert h; decide
      · rintro rfl; exact pathFourGame.desirSetoid.refl _
    rw [pathFourGame.numTypes_eq_card_image id htag]
    simp
  have hnak : pathFourGame.nakamuraNum = (2 : ℕ∞) := by
    apply le_antisymm
    · have hle := nakamuraNum_le_of_two_disjoint_omissible pathFourGame hvf {0, 1} {2, 3}
        (by rw [hom]; right; left; rfl) (by rw [hom]; right; right; right; rfl)
        (by decide) (by decide)
      simpa using hle
    · exact pathFourGame.two_le_nakamuraNum
  have hnc : ¬ pathFourGame.IsComplete := fun hc =>
    prop4_3_no_small_complete 4 4 (by omega) (by omega) (by omega) ⟨pathFourGame, hc, hvf, htypes⟩
  exact ⟨hvf, hnf, htypes, hnak, hnc⟩

-- ============================================================================
-- 5. Unified Non-Vacuity Control Suite
-- ============================================================================

/-- Master non-vacuity control suite certifying concrete instantiations of Proposition 6
(`t = 1..4`), the minimal Conjecture 1 disproof witnesses (`W(5,5), W(6,6), W(7,7)`),
the first strict separation (`G_S(7,7,2)`), and the non-complete `P_4` boundary game. -/
theorem control_nonvacuity_suite :
    (∃ G : SimpleGame 2, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 1 ∧ G.nakamuraNum = (2 : ℕ∞)) ∧
    (∃ G : SimpleGame 3, G.IsWeighted ∧ G.IsVetoerFree ∧ G.numTypes = 2 ∧ G.nakamuraNum = (2 : ℕ∞)) ∧
    (∃ G : SimpleGame 4, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 3 ∧ G.nakamuraNum = (3 : ℕ∞)) ∧
    (∃ G : SimpleGame 5, G.IsWeighted ∧ G.IsVetoerFree ∧ G.numTypes = 4 ∧ G.nakamuraNum = (3 : ℕ∞)) ∧
    (∃ G : SimpleGame 5, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 5 ∧ G.nakamuraNum = (3 : ℕ∞)) ∧
    (∃ G : SimpleGame 6, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 6 ∧ G.nakamuraNum = (4 : ℕ∞)) ∧
    (∃ G : SimpleGame 7, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧ G.nakamuraNum = (4 : ℕ∞)) ∧
    (∃ G : SimpleGame 7, G.IsVetoerFree ∧ G.IsNullFree ∧ ¬ G.IsComplete ∧ G.numTypes = 7 ∧ G.nakamuraNum = (5 : ℕ∞)) ∧
    (∃ G : SimpleGame 4, G.IsVetoerFree ∧ G.IsNullFree ∧ ¬ G.IsComplete ∧ G.numTypes = 4 ∧ G.nakamuraNum = (2 : ℕ∞)) := by
  have h1 := control_prop6_t1 2 (by omega)
  have h2 := control_prop6_t2 3 (by omega)
  have h3 := control_prop6_t3 4 (by omega)
  have h4 := control_prop6_t4_n5
  have h567 := control_conjecture1_disproof_witnesses
  have hsep := control_first_separation_t7
  have hp4 := control_noncomplete_n4_t4
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩,
    ⟨_, h567.1.2.2.1, h567.1.2.2.2.1, h567.1.2.2.2.2.1, h567.1.2.2.2.2.2.1, h567.1.2.2.2.2.2.2.1⟩,
    ⟨_, h567.2.1.2.2.1, h567.2.1.2.2.2.1, h567.2.1.2.2.2.2.1, h567.2.1.2.2.2.2.2.1, h567.2.1.2.2.2.2.2.2.1⟩,
    ⟨_, h567.2.2.2.2.1, h567.2.2.2.2.2.1, h567.2.2.2.2.2.2.1, h567.2.2.2.2.2.2.2.1, h567.2.2.2.2.2.2.2.2.1⟩,
    ⟨_, hsep.1, hsep.2.1, hsep.2.2.2.2.1, hsep.2.2.1, hsep.2.2.2.1⟩,
    ⟨pathFourGame, hp4.1, hp4.2.1, hp4.2.2.2.2, hp4.2.2.1, hp4.2.2.2.1⟩⟩

end FreixasKurzNakamura
