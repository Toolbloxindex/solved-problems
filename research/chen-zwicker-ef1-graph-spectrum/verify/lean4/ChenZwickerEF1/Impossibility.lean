import ChenZwickerEF1.GraphG8
import Mathlib.Tactic.Linarith

/-!
# Regimes `n = 1` (`yes`, `AM`), `n = 2` (`no`, `CA`), and `n = 4` (`no`, `CA`) on `G_8^+`

This module establishes:

* `G8_n1_yes_AM`: For `n = 1`, connected `EF1_outer` allocations exist trivially for all
  arbitrary monotone valuations.
* `G8_n2_no_CA` (paper Proposition 3.1): Under the integer `CA` witness
  `w2 = (1, 1, 1, 0, 0, 1, 1, 1)` on `(a, b, c, u, v, la, lb, lc)`, no connected allocation
  for `n = 2` agents satisfies plain `EF1` (and hence none satisfies `EF1_outer`).
* `G8_n4_no_CA` (paper Proposition 3.3): Under the uniform `CA` witness `w4 ≡ 1`, no
  connected allocation for `n = 4` agents satisfies plain `EF1` (and hence none satisfies
  `EF1_outer`).
-/

namespace ChenZwickerEF1

/-! ## Regime `n = 1` (`yes`, `AM`) -/

/-- Regime `n = 1`: giving the entire graph to the unique agent is connected and `EF1_outer`
for every arbitrary monotone valuation. -/
theorem G8_n1_yes_AM : YesEF1Outer G8 (AMClass G8) 1 := by
  intro prof _
  let A : ConnectedAllocation G8 1 :=
    { bundle := fun _ => Finset.univ
      connected := fun _ => isConnected_univ_of_connected G8_connected
      disjoint := fun i j hne => absurd (Subsingleton.elim i j) hne
      cover := by ext x; simp }
  refine ⟨A, ?_⟩
  intro i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  exact Or.inl le_rfl

/-! ## Regime `n = 2` (`no`, `CA` witness `w2`) -/

/-- The `n = 2` common additive counterexample weight vector `(1, 1, 1, 0, 0, 1, 1, 1)`. -/
def w2 : V8 → ℝ
  | .u => 0
  | .v => 0
  | _  => 1

lemma w2_nonneg (x : V8) : 0 ≤ w2 x := by
  cases x <;> norm_num [w2]

lemma w2_le_one (x : V8) : w2 x ≤ 1 := by
  cases x <;> norm_num [w2]

lemma sum_w2_univ : ∑ x : V8, w2 x = 6 := by
  have huniv : (Finset.univ : Finset V8) = {.a, .b, .c, .u, .v, .la, .lb, .lc} := by
    ext x; cases x <;> simp
  rw [huniv]
  simp [w2]
  norm_num

lemma sum_w2_eq_cards (S : Finset V8) :
    ∑ x ∈ S, w2 x = ((S ∩ hubSet).card : ℝ) + ((S ∩ leafSet).card : ℝ) := by
  have hpt : ∀ x : V8, w2 x = (if x ∈ hubSet then (1 : ℝ) else 0) +
      (if x ∈ leafSet then (1 : ℝ) else 0) := by
    intro x
    cases x <;> simp [w2, hubSet, leafSet]
  calc
    ∑ x ∈ S, w2 x
        = ∑ x ∈ S, ((if x ∈ hubSet then (1 : ℝ) else 0) +
            (if x ∈ leafSet then (1 : ℝ) else 0)) := Finset.sum_congr rfl fun x _ => hpt x
    _ = (∑ x ∈ S, if x ∈ hubSet then (1 : ℝ) else 0) +
        (∑ x ∈ S, if x ∈ leafSet then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ = ((S ∩ hubSet).card : ℝ) + ((S ∩ leafSet).card : ℝ) := by simp

lemma sum_w2_le_two_of_hub_le_one {S : Finset V8}
    (hconn : IsConnected G8 S) (hhub : (S ∩ hubSet).card ≤ 1) :
    ∑ x ∈ S, w2 x ≤ 2 := by
  rcases (isConnected_G8_iff S).mp hconn with hle | ⟨_, hla, hlb, hlc⟩
  · calc
      ∑ x ∈ S, w2 x ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ => w2_le_one x
      _ = (S.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hle
      _ ≤ 2 := by norm_num
  · let toHub : V8 → V8 := fun x =>
      match x with
      | .la => .a
      | .lb => .b
      | .lc => .c
      | y   => y
    have hcard_leaf : (S ∩ leafSet).card ≤ (S ∩ hubSet).card := by
      apply Finset.card_le_card_of_injOn toHub
      · intro x hx
        have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
        have hxL : x ∈ leafSet := (Finset.mem_inter.mp hx).2
        have hxL' : x = .la ∨ x = .lb ∨ x = .lc := by simpa [leafSet] using hxL
        rcases hxL' with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hla hxS, by decide⟩
        · exact Finset.mem_inter.mpr ⟨hlb hxS, by decide⟩
        · exact Finset.mem_inter.mpr ⟨hlc hxS, by decide⟩
      · intro x hx y hy hxy
        have hxL : x = .la ∨ x = .lb ∨ x = .lc := by
          simpa [leafSet] using (Finset.mem_inter.mp hx).2
        have hyL : y = .la ∨ y = .lb ∨ y = .lc := by
          simpa [leafSet] using (Finset.mem_inter.mp hy).2
        rcases hxL with rfl | rfl | rfl <;> rcases hyL with rfl | rfl | rfl <;>
          simp [toHub] at hxy ⊢
    rw [sum_w2_eq_cards]
    have hle2 : ((S ∩ hubSet).card : ℝ) + ((S ∩ leafSet).card : ℝ) ≤ 1 + 1 := by
      have h1 : ((S ∩ hubSet).card : ℝ) ≤ 1 := by exact_mod_cast hhub
      have h2 : ((S ∩ leafSet).card : ℝ) ≤ ((S ∩ hubSet).card : ℝ) := by exact_mod_cast hcard_leaf
      linarith
    linarith

lemma sum_inter_card_eq {n : ℕ} (A : ConnectedAllocation G8 n) (T : Finset V8) :
    ∑ i : Fin n, (A.bundle i ∩ T).card = T.card := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun i => A.bundle i ∩ T) := fun i _ j _ hne =>
    (A.disjoint hne).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · rintro ⟨_, _, hxT⟩; exact hxT
  · intro hxT
    obtain ⟨i, hi⟩ := A.exists_mem x
    exact ⟨i, hi, hxT⟩

/-- Explicit `n = 2` refutation for the concrete `w2` valuation profile. -/
theorem G8_n2_w2_not_EF1 (A : ConnectedAllocation G8 2) :
    ¬ IsEF1 (fun _ => MonotoneVal.ofWeights G8 w2 w2_nonneg) A := by
  intro hef1
  have hhub_sum : (A.bundle 0 ∩ hubSet).card + (A.bundle 1 ∩ hubSet).card = 3 := by
    have h := sum_inter_card_eq A hubSet
    rw [Fin.sum_univ_two, hubSet_card] at h
    exact h
  have htot : (∑ x ∈ A.bundle 0, w2 x) + (∑ x ∈ A.bundle 1, w2 x) = 6 := by
    have hdisj : Disjoint (A.bundle 0) (A.bundle 1) := A.disjoint (by decide)
    have hunion : A.bundle 0 ∪ A.bundle 1 = Finset.univ := by
      have hc := A.cover
      simpa [Fin.univ_succ] using hc
    rw [← Finset.sum_union hdisj, hunion, sum_w2_univ]
  have hcontra : ∀ (i j : Fin 2), i ≠ j → (A.bundle i ∩ hubSet).card ≤ 1 → False := by
    intro i j hij hle1
    have hwi : ∑ x ∈ A.bundle i, w2 x ≤ 2 :=
      sum_w2_le_two_of_hub_le_one (A.connected i) hle1
    have hwsum : (∑ x ∈ A.bundle i, w2 x) + (∑ x ∈ A.bundle j, w2 x) = 6 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact htot
      · rw [add_comm]; exact htot
      · exact absurd rfl hij
    have hwj : 4 ≤ ∑ x ∈ A.bundle j, w2 x := by linarith
    rcases hef1 i j with hnoenvy | ⟨x, hx, hrem⟩
    · simp only [MonotoneVal.ofWeights] at hnoenvy
      linarith
    · simp only [MonotoneVal.ofWeights] at hrem
      have herase : ∑ y ∈ (A.bundle j).erase x, w2 y = (∑ y ∈ A.bundle j, w2 y) - w2 x := by
        have hadd := Finset.add_sum_erase (A.bundle j) w2 hx
        linarith
      have hwx : w2 x ≤ 1 := w2_le_one x
      linarith
  by_cases h0 : (A.bundle 0 ∩ hubSet).card ≤ 1
  · exact hcontra 0 1 (by decide) h0
  · exact hcontra 1 0 (by decide) (by omega)

/-- Regime `n = 2` (`no` under `CA` valuations and plain `EF1`, paper Proposition 3.1). -/
theorem G8_n2_no_CA : NoPlainEF1 G8 (CAClass G8) 2 :=
  ⟨fun _ => MonotoneVal.ofWeights G8 w2 w2_nonneg, ⟨w2, w2_nonneg, rfl⟩, G8_n2_w2_not_EF1⟩

/-! ## Regime `n = 4` (`no`, `CA` uniform witness `w4 ≡ 1`) -/

/-- The `n = 4` uniform common additive counterexample weight vector `w4 ≡ 1`. -/
def w4 : V8 → ℝ := fun _ => 1

lemma w4_nonneg (x : V8) : 0 ≤ w4 x := by norm_num [w4]

/-- Explicit `n = 4` refutation for the uniform valuation `w4 ≡ 1`. -/
theorem G8_n4_w4_not_EF1 (A : ConnectedAllocation G8 4) :
    ¬ IsEF1 (fun _ => MonotoneVal.ofWeights G8 w4 w4_nonneg) A := by
  intro hef1
  -- Step 1: Some agent `i₀` receives no hub vertex, hence `|A_{i₀}| ≤ 1`.
  have hex_i0 : ∃ i₀ : Fin 4, Disjoint (A.bundle i₀) hubSet := by
    by_contra hall
    push Not at hall
    have hpos : ∀ i : Fin 4, 1 ≤ (A.bundle i ∩ hubSet).card := by
      intro i
      have hnd := hall i
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hx1, hx2⟩
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hge4 : 4 ≤ ∑ i : Fin 4, (A.bundle i ∩ hubSet).card := by
      calc
        4 = ∑ _i : Fin 4, 1 := by simp
        _ ≤ ∑ i : Fin 4, (A.bundle i ∩ hubSet).card := Finset.sum_le_sum fun i _ => hpos i
    have heq3 : ∑ i : Fin 4, (A.bundle i ∩ hubSet).card = 3 := by
      rw [sum_inter_card_eq A hubSet, hubSet_card]
    omega
  obtain ⟨i₀, hi₀_disj⟩ := hex_i0
  have hi₀_card : (A.bundle i₀).card ≤ 1 :=
    card_le_one_of_disjoint_hubSet (A.connected i₀) hi₀_disj
  -- Step 2: The other 3 agents share at least 7 vertices, so some `j₀ ≠ i₀` has `|A_{j₀}| ≥ 3`.
  have hsum_all : ∑ i : Fin 4, (A.bundle i).card = 8 := by
    rw [A.sum_card, card_V8]
  have hsum_other : ∑ i ∈ Finset.univ.erase i₀, (A.bundle i).card ≥ 7 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => (A.bundle i).card) (Finset.mem_univ i₀)
    omega
  have hex_j0 : ∃ j₀ ∈ Finset.univ.erase i₀, 3 ≤ (A.bundle j₀).card := by
    by_contra hall
    push Not at hall
    have hle6 : ∑ i ∈ Finset.univ.erase i₀, (A.bundle i).card ≤ 6 := by
      calc
        ∑ i ∈ Finset.univ.erase i₀, (A.bundle i).card
            ≤ ∑ _i ∈ Finset.univ.erase i₀, 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have := hall i hi
              omega
        _ = (Finset.univ.erase i₀).card * 2 := by simp
        _ = 6 := by simp [Finset.card_erase_of_mem]
    omega
  obtain ⟨j₀, _, hj₀_card⟩ := hex_j0
  -- Step 3: Agent `i₀` envies agent `j₀` even after removing any vertex from `A_{j₀}`.
  rcases hef1 i₀ j₀ with hnoenvy | ⟨x, hx, hrem⟩
  · simp only [MonotoneVal.ofWeights, w4, Finset.sum_const, nsmul_eq_mul, mul_one] at hnoenvy
    have hle : (A.bundle j₀).card ≤ (A.bundle i₀).card := by exact_mod_cast hnoenvy
    omega
  · simp only [MonotoneVal.ofWeights, w4, Finset.sum_const, nsmul_eq_mul, mul_one] at hrem
    have hle : ((A.bundle j₀).erase x).card ≤ (A.bundle i₀).card := by exact_mod_cast hrem
    rw [Finset.card_erase_of_mem hx] at hle
    omega

/-- Regime `n = 4` (`no` under uniform `CA` valuations and plain `EF1`, paper Proposition 3.3). -/
theorem G8_n4_no_CA : NoPlainEF1 G8 (CAClass G8) 4 :=
  ⟨fun _ => MonotoneVal.ofWeights G8 w4 w4_nonneg, ⟨w4, w4_nonneg, rfl⟩, G8_n4_w4_not_EF1⟩

end ChenZwickerEF1
