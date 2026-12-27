module

public import PosetNeighbors0311.TheoremExactBase
public import PosetNeighbors0311.SmallPosetsSoundness
import PosetNeighbors0311.SmallPosetsCerts567
import PosetNeighbors0311.SmallPosetsCerts8
import PosetNeighbors0311.SmallPosetsCerts9

@[expose] public section

namespace PosetNeighbors0311

/-!
# Proof of Theorem 2 (`thm_exact_one_third_classes`)

Every finite nonchain poset `P` that has width at most `2`, height at most `2`, or cardinality
`Fintype.card P ≤ 9` satisfies `1 / 3 ≤ neighborBalance P σ` for every expected-rank ordering `σ`,
and `neighborBalance = 1 / 3` is attained at every size `n ≥ 3` (including width `2` and height `2`
at `n = 3`).
-/

section TwinsAndSizeReduction

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Two incomparable twin elements (identical strict predecessors and identical strict successors)
    have equal expected rank via the transposition order-automorphism `Equiv.swap x y`. -/
private lemma expRank_eq_of_twins [DecidableEq P] {x y : P}
    (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x)
    (hpred : ∀ u : P, u < x ↔ u < y)
    (hsucc : ∀ u : P, x < u ↔ y < u) :
    expRank P x = expRank P y := by
  let e : P ≃o P :=
    { toEquiv := Equiv.swap x y
      map_rel_iff' := by
        intro a b
        have hxy : x ≠ y := fun h => hnxy (le_of_eq h)
        by_cases hax : a = x
        · by_cases hbx : b = x
          · rw [hax, hbx]; simp
          · by_cases hby : b = y
            · rw [hax, hby]; simp [hnxy, hnyx]
            · rw [hax]; simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hby]
              exact ⟨fun h => le_of_lt ((hsucc b).mpr (lt_of_le_of_ne h (Ne.symm hby))),
                     fun h => le_of_lt ((hsucc b).mp (lt_of_le_of_ne h (Ne.symm hbx)))⟩
        · by_cases hay : a = y
          · by_cases hbx : b = x
            · rw [hay, hbx]; simp [hnxy, hnyx]
            · by_cases hby : b = y
              · rw [hay, hby]; simp
              · rw [hay]; simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby]
                exact ⟨fun h => le_of_lt ((hsucc b).mp (lt_of_le_of_ne h (Ne.symm hbx))),
                       fun h => le_of_lt ((hsucc b).mpr (lt_of_le_of_ne h (Ne.symm hby)))⟩
          · by_cases hbx : b = x
            · rw [hbx]
              simp only [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_left]
              exact ⟨fun h => le_of_lt ((hpred a).mpr (lt_of_le_of_ne h hay)),
                     fun h => le_of_lt ((hpred a).mp (lt_of_le_of_ne h hax))⟩
            · by_cases hby : b = y
              · rw [hby]
                simp only [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_right]
                exact ⟨fun h => le_of_lt ((hpred a).mp (lt_of_le_of_ne h hax)),
                       fun h => le_of_lt ((hpred a).mpr (lt_of_le_of_ne h hay))⟩
              · simp only [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_of_ne_of_ne hbx hby] }
  have h := expRank_of_orderIso e x
  simpa [e] using h.symm

/-- A reduced poset with no unique minimum, no unique maximum, width `≥ 3`, and `N(P, σ) < 1 / 3`
    must have cardinality at least `5` (by pigeonhole + twin symmetry on `≤ 4` elements). -/
private lemma five_le_card_of_reduced_width3 {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hlt : neighborBalance P σ < 1 / 3)
    (_hnoMin : ∀ m : P, ¬ ∀ x : P, m ≤ x) (_hnoMax : ∀ m : P, ¬ ∀ x : P, x ≤ m)
    (hw3 : ¬ HasWidthLeTwo P) :
    5 ≤ Fintype.card P := by
  classical
  have hstrict := expRank_strictMono_of_le_third hord (le_of_lt hlt)
  have hno_twins : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
      (∀ u : P, u < x ↔ u < y) → (∀ u : P, x < u ↔ y < u) → False := by
    intro x y h1 h2 hp hs
    have heq := expRank_eq_of_twins h1 h2 hp hs
    have hne : σ.symm x ≠ σ.symm y := fun h => h1 (le_of_eq (σ.symm.injective h))
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have := hstrict hlt'; simp only [Equiv.apply_symm_apply] at this; linarith
    · have := hstrict hgt'; simp only [Equiv.apply_symm_apply] at this; linarith
  unfold HasWidthLeTwo at hw3; push Not at hw3
  obtain ⟨a, b, c, hab, hba, hac, hca, hbc, hcb⟩ := hw3
  have hne_ab : a ≠ b := fun h => hab (le_of_eq h)
  have hne_ac : a ≠ c := fun h => hac (le_of_eq h)
  have hne_bc : b ≠ c := fun h => hbc (le_of_eq h)
  have hcard_ge3 : 3 ≤ Fintype.card P := by
    have h3 : ({a, b, c} : Finset P).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_pair hne_bc]
    have hle := Finset.card_le_univ ({a, b, c} : Finset P)
    omega
  by_contra hlt5; push Not at hlt5
  have hcases : Fintype.card P = 3 ∨ Fintype.card P = 4 := by omega
  rcases hcases with h3 | h4
  · -- `|P| = 3`: `P = {a, b, c}`, so `a` and `b` are both isolated twins!
    have hall : ∀ u : P, u = a ∨ u = b ∨ u = c := by
      have hset : ({a, b, c} : Finset P) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_pair hne_bc, h3]
      intro u
      have : u ∈ ({a, b, c} : Finset P) := by rw [hset]; exact Finset.mem_univ u
      simpa using this
    apply hno_twins a b hab hba
    · intro u; rcases hall u with rfl | rfl | rfl
      · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (hab (le_of_lt h)).elim⟩
      · exact ⟨fun h => (hba (le_of_lt h)).elim, fun h => (lt_irrefl _ h).elim⟩
      · exact ⟨fun h => (hca (le_of_lt h)).elim, fun h => (hcb (le_of_lt h)).elim⟩
    · intro u; rcases hall u with rfl | rfl | rfl
      · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (hba (le_of_lt h)).elim⟩
      · exact ⟨fun h => (hab (le_of_lt h)).elim, fun h => (lt_irrefl _ h).elim⟩
      · exact ⟨fun h => (hac (le_of_lt h)).elim, fun h => (hbc (le_of_lt h)).elim⟩
  · -- `|P| = 4`: there is a unique 4th element `d ∉ {a, b, c}`.
    have hex_d : ∃ d : P, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
      have hne_univ : ({a, b, c} : Finset P) ≠ Finset.univ := fun heq => by
        have hc := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_pair hne_bc,
          Finset.card_univ, h4] at hc
        omega
      have hlt_card : ({a, b, c} : Finset P).card < (Finset.univ : Finset P).card := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_pair hne_bc,
          Finset.card_univ, h4]
        omega
      obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
    obtain ⟨d, hda, hdb, hdc⟩ := hex_d
    have hall : ∀ u : P, u = a ∨ u = b ∨ u = c ∨ u = d := by
      have hset : ({d, a, b, c} : Finset P) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hda, hdb, hdc]),
          Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_pair hne_bc, h4]
      intro u
      have : u ∈ ({d, a, b, c} : Finset P) := by rw [hset]; exact Finset.mem_univ u
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    -- Helper: two elements of `{a, b, c}` that have identical relations to `d` are twins!
    have htwin_of_same : ∀ x y z : P,
        (∀ u : P, u = x ∨ u = y ∨ u = z ∨ u = d) →
        ¬ x ≤ y → ¬ y ≤ x → ¬ x ≤ z → ¬ z ≤ x → ¬ y ≤ z → ¬ z ≤ y →
        (d < x ↔ d < y) → (x < d ↔ y < d) → False := by
      intro x y z hu hxy hyx hxz hzx hyz hzy hdx hxd
      apply hno_twins x y hxy hyx
      · intro u; rcases hu u with rfl | rfl | rfl | rfl
        · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (hxy (le_of_lt h)).elim⟩
        · exact ⟨fun h => (hyx (le_of_lt h)).elim, fun h => (lt_irrefl _ h).elim⟩
        · exact ⟨fun h => (hzx (le_of_lt h)).elim, fun h => (hzy (le_of_lt h)).elim⟩
        · exact hdx
      · intro u; rcases hu u with rfl | rfl | rfl | rfl
        · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (hyx (le_of_lt h)).elim⟩
        · exact ⟨fun h => (hxy (le_of_lt h)).elim, fun h => (lt_irrefl _ h).elim⟩
        · exact ⟨fun h => (hxz (le_of_lt h)).elim, fun h => (hyz (le_of_lt h)).elim⟩
        · exact hxd
    -- Note we cannot have both `u < d` and `d < v` for `u, v ∈ {a, b, c}` (else `u < v`!).
    by_cases had : a < d <;> by_cases hda' : d < a
    · exact lt_asymm had hda'
    · -- `a < d`, so `¬ d < b` and `¬ d < c`!
      have hndb : ¬ d < b := fun h => hab (le_of_lt (lt_trans had h))
      have hndc : ¬ d < c := fun h => hac (le_of_lt (lt_trans had h))
      by_cases hbd : b < d
      · exact htwin_of_same a b c hall hab hba hac hca hbc hcb
          ⟨fun h => (hda' h).elim, fun h => (hndb h).elim⟩ ⟨fun _ => hbd, fun _ => had⟩
      · by_cases hcd : c < d
        · exact htwin_of_same a c b (fun u => by rcases hall u with h | h | h | h <;> tauto)
            hac hca hab hba hcb hbc
            ⟨fun h => (hda' h).elim, fun h => (hndc h).elim⟩ ⟨fun _ => hcd, fun _ => had⟩
        · exact htwin_of_same b c a (fun u => by rcases hall u with h | h | h | h <;> tauto)
            hbc hcb hba hab hca hac
            ⟨fun h => (hndb h).elim, fun h => (hndc h).elim⟩
            ⟨fun h => (hbd h).elim, fun h => (hcd h).elim⟩
    · -- `d < a`, so `¬ b < d` and `¬ c < d`!
      have hnbd : ¬ b < d := fun h => hba (le_of_lt (lt_trans h hda'))
      have hncd : ¬ c < d := fun h => hca (le_of_lt (lt_trans h hda'))
      by_cases hdb' : d < b
      · exact htwin_of_same a b c hall hab hba hac hca hbc hcb
          ⟨fun _ => hdb', fun _ => hda'⟩ ⟨fun h => (had h).elim, fun h => (hnbd h).elim⟩
      · by_cases hdc' : d < c
        · exact htwin_of_same a c b (fun u => by rcases hall u with h | h | h | h <;> tauto)
            hac hca hab hba hcb hbc
            ⟨fun _ => hdc', fun _ => hda'⟩ ⟨fun h => (had h).elim, fun h => (hncd h).elim⟩
        · exact htwin_of_same b c a (fun u => by rcases hall u with h | h | h | h <;> tauto)
            hbc hcb hba hab hca hac
            ⟨fun h => (hdb' h).elim, fun h => (hdc' h).elim⟩
            ⟨fun h => (hnbd h).elim, fun h => (hncd h).elim⟩
    · -- `a` incomparable with `d`: check `b` and `c` vs `d`!
      by_cases hbd : b < d
      · have hndc : ¬ d < c := fun h => hbc (le_of_lt (lt_trans hbd h))
        by_cases hcd : c < d
        · exact htwin_of_same b c a (fun u => by rcases hall u with h | h | h | h <;> tauto)
            hbc hcb hba hab hca hac
            ⟨fun h => (lt_asymm hbd h).elim, fun h => (hndc h).elim⟩ ⟨fun _ => hcd, fun _ => hbd⟩
        · exact htwin_of_same a c b (fun u => by rcases hall u with h | h | h | h <;> tauto)
            hac hca hab hba hcb hbc
            ⟨fun h => (hda' h).elim, fun h => (hndc h).elim⟩
            ⟨fun h => (had h).elim, fun h => (hcd h).elim⟩
      · by_cases hdb' : d < b
        · have hncd : ¬ c < d := fun h => hcb (le_of_lt (lt_trans h hdb'))
          by_cases hdc' : d < c
          · exact htwin_of_same b c a (fun u => by rcases hall u with h | h | h | h <;> tauto)
              hbc hcb hba hab hca hac
              ⟨fun _ => hdc', fun _ => hdb'⟩
              ⟨fun h => (hbd h).elim, fun h => (hncd h).elim⟩
          · exact htwin_of_same a c b (fun u => by rcases hall u with h | h | h | h <;> tauto)
              hac hca hab hba hcb hbc
              ⟨fun h => (hda' h).elim, fun h => (hdc' h).elim⟩
              ⟨fun h => (had h).elim, fun h => (hncd h).elim⟩
        · -- Both `a` and `b` are incomparable with `d` -> twins!
          exact htwin_of_same a b c hall hab hba hac hca hbc hcb
            ⟨fun h => (hda' h).elim, fun h => (hdb' h).elim⟩
            ⟨fun h => (had h).elim, fun h => (hbd h).elim⟩

/-- Helper: kill any reduced width `≥ 3` poset of cardinality `5 ≤ n ≤ 9` satisfying duality
    `h_0 + h_{n-1} ≤ n + 1` using the five certified pure-kernel decision trees `smallTree5..9`. -/
private lemma size_le_nine_dual_kill {Q : Type*} [Fintype Q] [PartialOrder Q]
    {τ : Fin (Fintype.card Q) ≃ Q}
    (hord : IsExpectedRankOrder Q τ) (hlt : neighborBalance Q τ < 1 / 3)
    (hnoMin : ∀ m : Q, ¬ ∀ x : Q, m ≤ x) (hnoMax : ∀ m : Q, ¬ ∀ x : Q, x ≤ m)
    (hw3 : ¬ HasWidthLeTwo Q)
    (hge5 : 5 ≤ Fintype.card Q) (hle9 : Fintype.card Q ≤ 9)
    (hdual : ∀ h0 : 0 < Fintype.card Q,
      expRank Q (τ ⟨0, h0⟩) + expRank Q (τ ⟨Fintype.card Q - 1, by omega⟩) ≤
        (Fintype.card Q : ℝ) + 1) :
    False := by
  have hcases : Fintype.card Q = 5 ∨ Fintype.card Q = 6 ∨ Fintype.card Q = 7 ∨
      Fintype.card Q = 8 ∨ Fintype.card Q = 9 := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · exact checkSmallTree_root_sound hord hlt hnoMin hnoMax hw3 (by omega) hdual
      (by rw [hc]; exact small_n5_ok)
  · exact checkSmallTree_root_sound hord hlt hnoMin hnoMax hw3 (by omega) hdual
      (by rw [hc]; exact small_n6_ok)
  · exact checkSmallTree_root_sound hord hlt hnoMin hnoMax hw3 (by omega) hdual
      (by rw [hc]; exact small_n7_ok)
  · exact checkSmallTree_root_sound hord hlt hnoMin hnoMax hw3 (by omega) hdual
      (by rw [hc]; exact small_n8_ok)
  · exact checkSmallTree_root_sound hord hlt hnoMin hnoMax hw3 (by omega) hdual
      (by rw [hc]; exact small_n9_ok)

end TwinsAndSizeReduction

/-- **Theorem 2 (Size `|P| ≤ 9`)**: Every finite nonchain poset of cardinality at most `9`
    satisfies `neighborBalance P σ ≥ 1 / 3`. -/
theorem thm_size_le_nine_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hle9 : Fintype.card P ≤ 9)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ := by
  by_contra hlt; push Not at hlt
  obtain ⟨Q, hFQ, hPQ, _, τ, hcardQ, hncQ, hnoMin, hnoMax, hordQ, hnbQ⟩ :=
    reduce_no_unique_min_max_embed (Fintype.card P) P rfl hnc σ hord
  have hltQ : neighborBalance Q τ < 1 / 3 := by rwa [hnbQ]
  by_cases hw2 : HasWidthLeTwo Q
  · exact absurd (thm_width_two_ge_third hncQ hw2 hordQ) (not_le_of_gt hltQ)
  · have hge5 := five_le_card_of_reduced_width3 hordQ hltQ hnoMin hnoMax hw2
    have hle9Q : Fintype.card Q ≤ 9 := le_trans hcardQ hle9
    by_cases hdual : expRank Q (τ ⟨0, by omega⟩) + expRank Q (τ ⟨Fintype.card Q - 1, by omega⟩) ≤
        (Fintype.card Q : ℝ) + 1
    · exact size_le_nine_dual_kill hordQ hltQ hnoMin hnoMax hw2 hge5 hle9Q (fun _ => hdual)
    · push Not at hdual
      -- Dualize `Q` to `Qᵒᵈ`, flipping `h_0 + h_{n-1} > n + 1` to `h'_0 + h'_{n-1} < n + 1`!
      have hordD := isExpectedRankOrder_dual hordQ
      have hltD : neighborBalance Qᵒᵈ (dualOrder τ) < 1 / 3 := by rwa [neighborBalance_dual]
      have hnoMinD : ∀ m : Qᵒᵈ, ¬ ∀ x : Qᵒᵈ, m ≤ x := fun m hm =>
        hnoMax (OrderDual.ofDual m) fun x => hm (OrderDual.toDual x)
      have hnoMaxD : ∀ m : Qᵒᵈ, ¬ ∀ x : Qᵒᵈ, x ≤ m := fun m hm =>
        hnoMin (OrderDual.ofDual m) fun x => hm (OrderDual.toDual x)
      have hw3D : ¬ HasWidthLeTwo Qᵒᵈ := fun hwD => hw2 fun x y z => by
        rcases hwD (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z) with
          h | h | h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hcd : Fintype.card Qᵒᵈ = Fintype.card Q := Fintype.card_orderDual Q
      have hdualD : ∀ h0 : 0 < Fintype.card Qᵒᵈ,
          expRank Qᵒᵈ (dualOrder τ ⟨0, h0⟩) +
          expRank Qᵒᵈ (dualOrder τ ⟨Fintype.card Qᵒᵈ - 1, by omega⟩) ≤
            (Fintype.card Qᵒᵈ : ℝ) + 1 := by
        intro h0_pos
        have h0 : dualOrder τ ⟨0, h0_pos⟩ = OrderDual.toDual (τ ⟨Fintype.card Q - 1, by omega⟩) := by
          unfold dualOrder finRev; dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, OrderDual.toDual]
          exact congrArg (fun x => OrderDual.toDual (τ x)) (Fin.ext (by change Fintype.card Q - 1 - 0 = _; simp))
        have h1 : dualOrder τ ⟨Fintype.card Qᵒᵈ - 1, by omega⟩ = OrderDual.toDual (τ ⟨0, by omega⟩) := by
          unfold dualOrder finRev; dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, OrderDual.toDual]
          exact congrArg (fun x => OrderDual.toDual (τ x)) (Fin.ext (by change Fintype.card Q - 1 - (Fintype.card Qᵒᵈ - 1) = 0; omega))
        rw [h0, h1, expRank_dual, expRank_dual, hcd]
        linarith
      exact size_le_nine_dual_kill hordD hltD hnoMinD hnoMaxD hw3D (by omega) (by omega) hdualD

/-- **Theorem 2 (Height `≤ 2`)**: Every finite nonchain poset of height at most `2` satisfies
    `neighborBalance P σ ≥ 1 / 3`. -/
theorem thm_height_le_two_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hh : HasHeightLeTwo P)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ := by
  by_contra hlt; push Not at hlt
  have hle8 := thm_height_le_two_reduces_to_le_eight hnc hh hord hlt
  exact absurd (thm_size_le_nine_ge_third hnc (by omega) hord) (not_le_of_gt hlt)

/-- **Theorem 2 (`thm_exact_one_third_classes`)**:
    1. Every finite nonchain poset of width `≤ 2`, height `≤ 2`, or size `|P| ≤ 9` satisfies
       `neighborBalance P σ ≥ 1 / 3` for every expected-rank nondecreasing ordering `σ`.
    2. Equality `neighborBalance P σ = 1 / 3` is attained at every size `n ≥ 3` (including
       width `2` and height `2` at `n = 3`). -/
theorem thm_exact_one_third_classes :
    (∀ {P : Type*} [Fintype P] [PartialOrder P] (_ : IsNonchain P)
        {σ : Fin (Fintype.card P) ≃ P} (_ : IsExpectedRankOrder P σ),
        (HasWidthLeTwo P ∨ HasHeightLeTwo P ∨ Fintype.card P ≤ 9) →
        (1 / 3 : ℝ) ≤ neighborBalance P σ) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (σ : Fin (Fintype.card P) ≃ P),
        Fintype.card P = n ∧
        IsNonchain P ∧
        HasWidthLeTwo P ∧
        (n = 3 → HasHeightLeTwo P) ∧
        IsExpectedRankOrder P σ ∧
        neighborBalance P σ = 1 / 3) := by
  refine ⟨?_, thm_sharpness_one_third⟩
  intro P _ _ hnc σ hord hclass
  rcases hclass with hw | hh | h9
  · exact thm_width_two_ge_third hnc hw hord
  · exact thm_height_le_two_ge_third hnc hh hord
  · exact thm_size_le_nine_ge_third hnc h9 hord

end PosetNeighbors0311
