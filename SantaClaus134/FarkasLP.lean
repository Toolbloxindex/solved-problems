module

public import SantaClaus134.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace SantaClaus134

section SixRowFarkasLP

/-- The six-row factor-revealing LP (7.1) from the paper with `M = 5/2` and `q = 5/4`. -/
def SixRowLPFeasible (a b c u d x : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ u ∧ 0 ≤ d ∧ 0 ≤ x ∧
  4 * a + u ≤ 2 * M_const ∧
  M_const ≤ 2 * c + u ∧
  5 * c ≤ 2 * M_const ∧
  2 * b + d ≤ M_const ∧
  M_const ≤ a + c + d ∧
  M_const ≤ a + b + q_const * x

/-- Explicit Farkas dual linear combination showing `x ≥ 1/4` with multipliers
`(3/8, 3/8, 1/4, 1/2, 1/2, 1)`. -/
lemma six_row_lp_farkas_identity (a b c u d x : ℝ) :
    (3 / 8 : ℝ) * (4 * a + u - 2 * M_const) +
    (3 / 8 : ℝ) * (M_const - (2 * c + u)) +
    (1 / 4 : ℝ) * (5 * c - 2 * M_const) +
    (1 / 2 : ℝ) * (2 * b + d - M_const) +
    (1 / 2 : ℝ) * (M_const - (a + c + d)) +
    (1 : ℝ) * (M_const - (a + b + q_const * x)) =
    q_const * (t_const - x) := by
  unfold M_const q_const t_const
  ring

/-- Proposition 7.1 (lower bound): every feasible solution of the six-row LP satisfies `x ≥ 1/4`. -/
theorem six_row_lp_lower_bound {a b c u d x : ℝ} (h : SixRowLPFeasible a b c u d x) :
    t_const ≤ x := by
  rcases h with ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6⟩
  have hid := six_row_lp_farkas_identity a b c u d x
  have hle : q_const * (t_const - x) ≤ 0 := by
    rw [← hid]
    have e1 : (3 / 8 : ℝ) * (4 * a + u - 2 * M_const) ≤ 0 := by nlinarith
    have e2 : (3 / 8 : ℝ) * (M_const - (2 * c + u)) ≤ 0 := by nlinarith
    have e3 : (1 / 4 : ℝ) * (5 * c - 2 * M_const) ≤ 0 := by nlinarith
    have e4 : (1 / 2 : ℝ) * (2 * b + d - M_const) ≤ 0 := by nlinarith
    have e5 : (1 / 2 : ℝ) * (M_const - (a + c + d)) ≤ 0 := by nlinarith
    have e6 : (1 : ℝ) * (M_const - (a + b + q_const * x)) ≤ 0 := by nlinarith
    linarith
  unfold q_const at hle
  linarith

/-- Proposition 7.1 (tight attainment): `(A, B, C_0, U_0, D, t)` is feasible and satisfies all six
rows with equality. -/
theorem six_row_lp_tight_attainment :
    SixRowLPFeasible A_const B_const C_const U_const D_const t_const ∧
    4 * A_const + U_const = 2 * M_const ∧
    M_const = 2 * C_const + U_const ∧
    5 * C_const = 2 * M_const ∧
    2 * B_const + D_const = M_const ∧
    M_const = A_const + C_const + D_const ∧
    M_const = A_const + B_const + q_const * t_const := by
  unfold SixRowLPFeasible A_const B_const C_const U_const D_const t_const M_const q_const
  norm_num

/-- Combined Proposition 7.1 statement: exact optimum `1/4` (gap `3 + 1/4 = 13/4`, improving
`17/5` by `3/20`). -/
theorem six_row_lp_optimal :
    (∀ a b c u d x, SixRowLPFeasible a b c u d x → (1 / 4 : ℝ) ≤ x) ∧
    SixRowLPFeasible A_const B_const C_const U_const D_const (1 / 4) ∧
    (3 : ℝ) + t_const = 13 / 4 ∧
    (17 / 5 : ℝ) - (3 + t_const) = 3 / 20 := by
  refine ⟨fun _ _ _ _ _ _ h => six_row_lp_lower_bound h,
    six_row_lp_tight_attainment.1, ?_, ?_⟩
  · unfold t_const; norm_num
  · unfold t_const; norm_num

end SixRowFarkasLP

section GapTwoWitness

/-- Item values for the standard 4-player, 6-item gap-2 instance:
4 unit cells `(0,1,2,3)` and 2 value-2 extra items `(4,5)`. -/
def gap2Val : Fin 6 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2

/-- Desired item sets for the 4 players: two rows plus extra item 4, two columns plus extra item 5. -/
def gap2Wants : Fin 4 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1, 4}
  | ⟨1, _⟩ => {2, 3, 4}
  | ⟨2, _⟩ => {0, 2, 5}
  | ⟨3, _⟩ => {1, 3, 5}

lemma gap2Val_nonneg (i : Fin 6) : 0 ≤ gap2Val i := by
  fin_cases i <;> simp [gap2Val]

/-- The pair configuration and singleton configuration used in the half-integral CLP solution. -/
private def gap2Pair : Fin 4 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {2, 3}
  | ⟨2, _⟩ => {0, 2}
  | ⟨3, _⟩ => {1, 3}

private def gap2Extra : Fin 4 → Finset (Fin 6)
  | ⟨0, _⟩ => {4}
  | ⟨1, _⟩ => {4}
  | ⟨2, _⟩ => {5}
  | ⟨3, _⟩ => {5}

private def gap2X (p : Fin 4) (C : Finset (Fin 6)) : ℝ :=
  if C = gap2Pair p ∨ C = gap2Extra p then 1 / 2 else 0

private lemma gap2Pair_mem_valid (p : Fin 4) :
    gap2Pair p ∈ validConfigs gap2Wants gap2Val 2 p := by
  rw [mem_validConfigs]
  fin_cases p <;>
    refine ⟨by decide, ?_⟩ <;>
    simp [setVal, gap2Pair, gap2Val] <;>
    norm_num

private lemma gap2Extra_mem_valid (p : Fin 4) :
    gap2Extra p ∈ validConfigs gap2Wants gap2Val 2 p := by
  rw [mem_validConfigs]
  fin_cases p <;>
    refine ⟨by decide, ?_⟩ <;>
    simp [setVal, gap2Extra, gap2Val]

private lemma gap2Pair_ne_extra (p : Fin 4) : gap2Pair p ≠ gap2Extra p := by
  fin_cases p <;> decide

/-- Threshold `T = 2` is CLP-feasible for the 4-player gap-2 witness. -/
theorem gap2_clp_feasible : CLPFeasible gap2Wants gap2Val 2 := by
  refine ⟨gap2X, ?_, ?_, ?_⟩
  · intro p C
    unfold gap2X
    split_ifs <;> norm_num
  · intro p
    have hsub : ({gap2Pair p, gap2Extra p} : Finset (Finset (Fin 6))) ⊆
        validConfigs gap2Wants gap2Val 2 p := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact gap2Pair_mem_valid p
      · exact gap2Extra_mem_valid p
    have hle : ∑ C ∈ ({gap2Pair p, gap2Extra p} : Finset (Finset (Fin 6))), gap2X p C ≤
        ∑ C ∈ validConfigs gap2Wants gap2Val 2 p, gap2X p C := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro C _ _
      unfold gap2X
      split_ifs <;> norm_num
    have hsum : ∑ C ∈ ({gap2Pair p, gap2Extra p} : Finset (Finset (Fin 6))), gap2X p C = 1 := by
      rw [Finset.sum_pair (gap2Pair_ne_extra p)]
      simp [gap2X]
      norm_num
    linarith
  · intro i
    have hplayer : ∀ p : Fin 4,
        ∑ C ∈ (validConfigs gap2Wants gap2Val 2 p).filter (i ∈ ·), gap2X p C ≤
          (if i ∈ gap2Pair p then (1 / 2 : ℝ) else 0) +
          (if i ∈ gap2Extra p then (1 / 2 : ℝ) else 0) := by
      intro p
      have hsub : ((validConfigs gap2Wants gap2Val 2 p).filter (i ∈ ·)).filter
          (fun C => C = gap2Pair p ∨ C = gap2Extra p) ⊆ {gap2Pair p, gap2Extra p} := by
        intro C hC
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hC ⊢
        exact hC.2
      have hrew : ∑ C ∈ (validConfigs gap2Wants gap2Val 2 p).filter (i ∈ ·), gap2X p C =
          ∑ C ∈ ((validConfigs gap2Wants gap2Val 2 p).filter (i ∈ ·)).filter
            (fun C => C = gap2Pair p ∨ C = gap2Extra p),
            (if i ∈ C then (1 / 2 : ℝ) else 0) := by
        rw [Finset.sum_filter (s := (validConfigs gap2Wants gap2Val 2 p).filter (i ∈ ·))]
        refine Finset.sum_congr rfl (fun C hC => ?_)
        have hiC : i ∈ C := (Finset.mem_filter.mp hC).2
        simp [gap2X, hiC]
      rw [hrew]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun C : Finset (Fin 6) => if i ∈ C then (1 / 2 : ℝ) else 0) hsub
        (fun C _ _ => by split_ifs <;> norm_num)
      rw [Finset.sum_pair (gap2Pair_ne_extra p)] at hle
      exact hle
    calc
      ∑ p : Fin 4, ∑ C ∈ (validConfigs gap2Wants gap2Val 2 p).filter (i ∈ ·), gap2X p C
          ≤ ∑ p : Fin 4, ((if i ∈ gap2Pair p then (1 / 2 : ℝ) else 0) +
              (if i ∈ gap2Extra p then (1 / 2 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun p _ => hplayer p)
      _ ≤ 1 := by
        fin_cases i <;>
          simp [Fin.sum_univ_four, gap2Pair, gap2Extra] <;>
          norm_num

/-- Every integral allocation for the 4-player witness gives some player value at most `1`. -/
theorem gap2_integral_le_one {τ : ℝ} (h : HasIntegralAllocation gap2Wants gap2Val τ) :
    τ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  rcases h with ⟨A, hsub, hdisj, hval⟩
  have hval_gt : ∀ p, 1 < setVal gap2Val (A p) := fun p => lt_of_lt_of_le hgt (hval p)
  have hrow : A 0 = {0, 1} ∨ A 1 = {2, 3} := by
    by_cases h40 : (4 : Fin 6) ∈ A 0
    · right
      have h41 : (4 : Fin 6) ∉ A 1 :=
        Finset.disjoint_left.mp (hdisj 0 1 (by decide)) h40
      have hsub1 : A 1 ⊆ {2, 3} := by
        intro x hx
        have hxW : x ∈ gap2Wants 1 := hsub 1 hx
        simp only [gap2Wants, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h41 hx).elim
      have hne_sub : ∀ s ⊂ ({2, 3} : Finset (Fin 6)), setVal gap2Val s ≤ 1 := by
        intro s hs
        have hcard : s.card ≤ 1 := by
          have := Finset.card_lt_card hs
          have h2 : ({2, 3} : Finset (Fin 6)).card = 2 := by decide
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0, setVal_empty]; norm_num
        · rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
          have hx : x ∈ ({2, 3} : Finset (Fin 6)) := hs.subset (Finset.mem_singleton_self x)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [setVal, gap2Val]
      by_contra hne
      have hss : A 1 ⊂ {2, 3} := Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne⟩
      linarith [hne_sub (A 1) hss, hval_gt 1]
    · left
      have hsub0 : A 0 ⊆ {0, 1} := by
        intro x hx
        have hxW : x ∈ gap2Wants 0 := hsub 0 hx
        simp only [gap2Wants, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h40 hx).elim
      have hne_sub : ∀ s ⊂ ({0, 1} : Finset (Fin 6)), setVal gap2Val s ≤ 1 := by
        intro s hs
        have hcard : s.card ≤ 1 := by
          have := Finset.card_lt_card hs
          have h2 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0, setVal_empty]; norm_num
        · rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
          have hx : x ∈ ({0, 1} : Finset (Fin 6)) := hs.subset (Finset.mem_singleton_self x)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [setVal, gap2Val]
      by_contra hne
      have hss : A 0 ⊂ {0, 1} := Finset.ssubset_iff_subset_ne.mpr ⟨hsub0, hne⟩
      linarith [hne_sub (A 0) hss, hval_gt 0]
  have hcol : A 2 = {0, 2} ∨ A 3 = {1, 3} := by
    by_cases h52 : (5 : Fin 6) ∈ A 2
    · right
      have h53 : (5 : Fin 6) ∉ A 3 :=
        Finset.disjoint_left.mp (hdisj 2 3 (by decide)) h52
      have hsub3 : A 3 ⊆ {1, 3} := by
        intro x hx
        have hxW : x ∈ gap2Wants 3 := hsub 3 hx
        simp only [gap2Wants, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h53 hx).elim
      have hne_sub : ∀ s ⊂ ({1, 3} : Finset (Fin 6)), setVal gap2Val s ≤ 1 := by
        intro s hs
        have hcard : s.card ≤ 1 := by
          have := Finset.card_lt_card hs
          have h2 : ({1, 3} : Finset (Fin 6)).card = 2 := by decide
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0, setVal_empty]; norm_num
        · rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
          have hx : x ∈ ({1, 3} : Finset (Fin 6)) := hs.subset (Finset.mem_singleton_self x)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [setVal, gap2Val]
      by_contra hne
      have hss : A 3 ⊂ {1, 3} := Finset.ssubset_iff_subset_ne.mpr ⟨hsub3, hne⟩
      linarith [hne_sub (A 3) hss, hval_gt 3]
    · left
      have hsub2 : A 2 ⊆ {0, 2} := by
        intro x hx
        have hxW : x ∈ gap2Wants 2 := hsub 2 hx
        simp only [gap2Wants, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h52 hx).elim
      have hne_sub : ∀ s ⊂ ({0, 2} : Finset (Fin 6)), setVal gap2Val s ≤ 1 := by
        intro s hs
        have hcard : s.card ≤ 1 := by
          have := Finset.card_lt_card hs
          have h2 : ({0, 2} : Finset (Fin 6)).card = 2 := by decide
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0, setVal_empty]; norm_num
        · rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
          have hx : x ∈ ({0, 2} : Finset (Fin 6)) := hs.subset (Finset.mem_singleton_self x)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [setVal, gap2Val]
      by_contra hne
      have hss : A 2 ⊂ {0, 2} := Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, hne⟩
      linarith [hne_sub (A 2) hss, hval_gt 2]
  rcases hrow with h0 | h1 <;> rcases hcol with h2 | h3
  · have hd := hdisj 0 2 (by decide)
    rw [h0, h2] at hd
    exact (Finset.disjoint_left.mp hd) (a := (0 : Fin 6)) (by decide) (by decide)
  · have hd := hdisj 0 3 (by decide)
    rw [h0, h3] at hd
    exact (Finset.disjoint_left.mp hd) (a := (1 : Fin 6)) (by decide) (by decide)
  · have hd := hdisj 1 2 (by decide)
    rw [h1, h2] at hd
    exact (Finset.disjoint_left.mp hd) (a := (2 : Fin 6)) (by decide) (by decide)
  · have hd := hdisj 1 3 (by decide)
    rw [h1, h3] at hd
    exact (Finset.disjoint_left.mp hd) (a := (3 : Fin 6)) (by decide) (by decide)

/-- Integral value `1` is achieved on the 4-player witness. -/
theorem gap2_integral_one : HasIntegralAllocation gap2Wants gap2Val 1 := by
  let A : Fin 4 → Finset (Fin 6)
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {4}
    | ⟨2, _⟩ => {5}
    | ⟨3, _⟩ => {1}
  refine ⟨A, ?_, ?_, ?_⟩
  · intro p; fin_cases p <;> decide
  · intro p q hpq; fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | decide
  · intro p; fin_cases p <;> simp [A, setVal, gap2Val]

end GapTwoWitness

end SantaClaus134

end
end
