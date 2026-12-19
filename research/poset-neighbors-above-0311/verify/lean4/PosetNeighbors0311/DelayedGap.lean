module

public import PosetNeighbors0311.GapBounds
public import PosetNeighbors0311.MarkedDeletion

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators ENNReal Classical
open MeasureTheory Filter Topology

/-!
# Section 5: Delayed Gaps Before a Point with Few Predecessors

This module formalizes Section 5 of the paper:
- Eq. (5.1): `H_0 + B ≤ p (1 - B + p) / b`.
- Packing lower bound on `{T_y < f(x) < f(y)}`:
  `E[(f(y) - f(x)) 1_{T_y < f(x) < f(y)}] ≥ v/2 + v^2/(2b)`.
- Continuum pinned-spacing FKG + slab Cauchy-Schwarz lower bound on `{f(x) < T_y}`:
  `E[(f(y) - f(x)) 1_{f(x) < T_y}] ≥ (B/2) (1 + v/b)`.
- Lemma 5.1(i): delayed gap inequalities for `B ≤ t ∈ {0, 0.097, 0.150}` with
  `c ∈ {0.344, 0.283, 0.246}`.
- Lemma 5.1(ii): minimal `y` after nonminimal `x`:
  `h_y - h_x > 544/1000 + (344/1000) h_x` (via Kahn-Saks log-concavity of negative-tail ratios).
- Lemma 5.1(iii): next-element waiting-time step `h_{y+1} ≥ 1.15 h_y + 0.430 - 0.15 M_y`.
- Exact `q = 1/3` minimal-jump lemma `h_y - h_x ≥ 1/3 + h_x / 4` (for Theorem 2 height `≤ 2`).
-/

section DelayedGap

variable {P : Type*} [Fintype P] [PartialOrder P]

/-!
## 1. Eq. (5.1) and Packing Lower Bound on `{T_y < f(x) < f(y)}`
-/

/-- Expected predecessor ceiling `M_y = E[T_y]` of `y` in `P`. -/
noncomputable def expPredRank (P : Type*) [Fintype P] [PartialOrder P] (y : P) : ℝ :=
  expect P (fun f : LinExt P => (predRank f y : ℝ))

lemma expPredRank_eq_zero_of_isMin {y : P} (hy : ∀ u : P, ¬ u < y) :
    expPredRank P y = 0 := by
  unfold expPredRank
  have h0 : (fun f : LinExt P => (predRank f y : ℝ)) = fun _ => (0 : ℝ) := by
    ext f; rw [predRank_eq_zero_of_isMin f hy]; simp
  rw [h0, expect_const]

lemma waitTime_eq_expRank_sub_expPredRank (y : P) :
    waitTime P y = expRank P y - expPredRank P y := by
  unfold waitTime expRank expPredRank
  rw [← expect_sub]

/-- **Eq. (5.1)**: For incomparable `x, y : P`, setting `H_0 = h_x - M_y`,
    `B = Pr(rank x < predRank y)`, `p = Pr(y ◁ x)`, `b = Pr(rank y = rank x + 1)`,
    we have `H_0 + B ≤ p (1 - B + p) / b`. -/
theorem lem_H0_add_B_le {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    (expRank P x - expPredRank P y) + prob P (fun f : LinExt P => rank f x < predRank f y) ≤
      probLt P y x * (1 - prob P (fun f : LinExt P => rank f x < predRank f y) + probLt P y x) /
        prob P (fun f : LinExt P => rank f y = rank f x + 1) := by
  classical
  have hpt : ∀ f : LinExt P,
      ((rank f x : ℝ) - (predRank f y : ℝ)) + (if rank f x < predRank f y then (1 : ℝ) else 0) ≤
        ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ) +
          ((rank f x - rank f y : ℕ) : ℝ) := by
    intro f
    have hpr : predRank f y < rank f y := predRank_lt_rank f y
    by_cases hlt : rank f x < predRank f y
    · simp only [hlt, ↓reduceIte]
      have h1' : (rank f x : ℝ) + 1 ≤ (predRank f y : ℝ) := by exact_mod_cast hlt
      have hnn1 : (0 : ℝ) ≤ ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((rank f x - rank f y : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [hlt, ↓reduceIte, add_zero]
      by_cases hxy : rank f x ≤ rank f y
      · have hmin : min (rank f x) (rank f y) = rank f x := min_eq_left hxy
        have hsub0 : rank f x - rank f y = 0 := Nat.sub_eq_zero_of_le hxy
        rw [hmin, hsub0, Nat.cast_zero, add_zero, Nat.cast_sub (not_lt.mp hlt)]
      · push Not at hxy
        have hmin : min (rank f x) (rank f y) = rank f y := min_eq_right hxy.le
        rw [hmin, Nat.cast_sub hpr.le, Nat.cast_sub hxy.le]
        linarith
  have hexp :
      expect P (fun f : LinExt P =>
        ((rank f x : ℝ) - (predRank f y : ℝ)) +
          (if rank f x < predRank f y then (1 : ℝ) else 0)) ≤
      expect P (fun f : LinExt P =>
        ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ) +
          ((rank f x - rank f y : ℕ) : ℝ)) := expect_mono hpt
  rw [expect_add, expect_sub, expect_add] at hexp
  have hB : expect P (fun f : LinExt P => if rank f x < predRank f y then (1 : ℝ) else 0) =
      prob P (fun f : LinExt P => rank f x < predRank f y) := by
    rw [prob_eq_expect]
  rw [hB] at hexp
  have hmark := lem_marked_insertion h1 h2
  have hneg := expect_neg_diff_pos_le h1 h2
  have hcombine :
      (1 - prob P (fun f : LinExt P => rank f x < predRank f y)) * probLt P y x /
          prob P (fun f : LinExt P => rank f y = rank f x + 1) +
        probLt P y x * (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) =
      probLt P y x * (1 - prob P (fun f : LinExt P => rank f x < predRank f y) + probLt P y x) /
        prob P (fun f : LinExt P => rank f y = rank f x + 1) := by
    ring
  change (expRank P x - expPredRank P y) + prob P (fun f : LinExt P => rank f x < predRank f y) ≤ _
  unfold expRank expPredRank
  linarith

private lemma eraseExt_insertExt' (y : P) (g : LinExt { u : P // u ≠ y })
    (k : Fin (legalSlots y g)) :
    eraseExt y (insertExt y g k) = g :=
  congrArg Sigma.fst ((eraseInsertEquiv y).apply_symm_apply ⟨g, k⟩)

/-- For incomparable `x, y : P` and any `j ≥ 1`, every positive-distance atom inside
    `{predRank y < rank x < rank y}` is at most `b = Pr(rank y = rank x + 1)`. -/
lemma prob_window_diff_eq_le {x y : P} (h1 : ¬ x ≤ y) (_h2 : ¬ y ≤ x) {j : ℕ} (hj : 1 ≤ j) :
    prob P (fun f : LinExt P => predRank f y < rank f x ∧ rank f y = rank f x + j) ≤
      prob P (fun f : LinExt P => rank f y = rank f x + 1) := by
  classical
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  let xQ : { u : P // u ≠ y } := ⟨x, hxy⟩
  have hneP : Nonempty (LinExt P) := Fintype.card_pos_iff.mp (linExtCard_pos (P := P))
  let φ : LinExt P → LinExt P := fun f =>
    if hf : predRank f y < rank f x ∧ rank f y = rank f x + j then
      let g := eraseExt y f
      have hslot_lt : rank g xQ - erasedPredRank y g < legalSlots y g := by
        have hrx_lt : rank f x < rank f y := by omega
        have hrx_eq : rank g xQ = rank f x := by
          dsimp only [g, xQ, rank]
          have hv := eraseExt_val y f ⟨x, hxy⟩
          have hlt_fin : (f.1 x).val < (f.1 y).val := by
            simp only [rank] at hrx_lt; omega
          simp only [hlt_fin, ↓reduceIte] at hv
          omega
        have hpr_eq : erasedPredRank y g = predRank f y := erasedPredRank_eraseExt y f
        have hsr_eq : erasedSuccRank y g + 1 = succRank f y := erasedSuccRank_eraseExt y f
        have hysr : rank f y < succRank f y := by
          unfold succRank succSet
          split_ifs with hne
          · obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u => rank f u)
            rw [hv_eq]
            have hlt_v : y < v := (Finset.mem_filter.mp hv_mem).2
            have := Fin.lt_def.mp (f.2 hlt_v)
            simp only [rank]; omega
          · have := rank_le_card f y; omega
        unfold legalSlots
        omega
      insertExt y g ⟨rank g xQ - erasedPredRank y g, hslot_lt⟩
    else Classical.choice hneP
  have hmem : ∀ f : LinExt P, predRank f y < rank f x ∧ rank f y = rank f x + j →
      rank (φ f) y = rank (φ f) x + 1 := by
    intro f hf
    dsimp only [φ]
    rw [dite_eq_left_of_eq_true (eq_true hf)]
    let g := eraseExt y f
    have hrx_lt : rank f x < rank f y := by omega
    have hrx_eq : rank g xQ = rank f x := by
      dsimp only [g, xQ, rank]
      have hv := eraseExt_val y f ⟨x, hxy⟩
      have hlt_fin : (f.1 x).val < (f.1 y).val := by
        simp only [rank] at hrx_lt; omega
      simp only [hlt_fin, ↓reduceIte] at hv
      omega
    have hpr_eq : erasedPredRank y g = predRank f y := erasedPredRank_eraseExt y f
    have hslot_lt : rank g xQ - erasedPredRank y g < legalSlots y g := by
      have hsr_eq : erasedSuccRank y g + 1 = succRank f y := erasedSuccRank_eraseExt y f
      have hysr : rank f y < succRank f y := by
        unfold succRank succSet
        split_ifs with hne
        · obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u => rank f u)
          rw [hv_eq]
          have hlt_v : y < v := (Finset.mem_filter.mp hv_mem).2
          have := Fin.lt_def.mp (f.2 hlt_v)
          simp only [rank]; omega
        · have := rank_le_card f y; omega
      unfold legalSlots; omega
    set s : Fin (legalSlots y g) := ⟨rank g xQ - erasedPredRank y g, hslot_lt⟩
    have hy_val := insertExt_val_self y g s
    have hx_val := insertExt_val_ne y g s hxy
    have hx_lt_slot : (g.1 ⟨x, hxy⟩).val < erasedPredRank y g + s.val := by
      dsimp only [s, xQ, rank] at hrx_eq ⊢; omega
    simp only [hx_lt_slot, ↓reduceIte] at hx_val
    change ((insertExt y g s).1 y).val + 1 = ((insertExt y g s).1 x).val + 1 + 1
    rw [hy_val, hx_val]
    have hs_val : s.val = rank g xQ - erasedPredRank y g := rfl
    rw [hs_val]
    have hpr_lt : erasedPredRank y g < rank g xQ := by rw [hpr_eq, hrx_eq]; exact hf.1
    dsimp only [xQ, rank] at hpr_lt ⊢
    omega
  refine prob_le_of_inj (fun f => ⟨φ f.1, hmem f.1 f.2⟩) ?_
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
  apply Subtype.ext
  have heq' : φ f₁ = φ f₂ := congrArg Subtype.val heq
  have hφ1 : φ f₁ = insertExt y (eraseExt y f₁)
      ⟨rank (eraseExt y f₁) xQ - erasedPredRank y (eraseExt y f₁), by
        have hrx_lt : rank f₁ x < rank f₁ y := by omega
        have hrx_eq : rank (eraseExt y f₁) xQ = rank f₁ x := by
          dsimp only [xQ, rank]; have hv := eraseExt_val y f₁ ⟨x, hxy⟩
          have hlt_fin : (f₁.1 x).val < (f₁.1 y).val := by simp only [rank] at hrx_lt; omega
          simp only [hlt_fin, ↓reduceIte] at hv; omega
        have hpr_eq := erasedPredRank_eraseExt y f₁
        have hsr_eq := erasedSuccRank_eraseExt y f₁
        have hysr : rank f₁ y < succRank f₁ y := by
          unfold succRank succSet; split_ifs with hne
          · obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u => rank f₁ u)
            rw [hv_eq]; have := Fin.lt_def.mp (f₁.2 (Finset.mem_filter.mp hv_mem).2)
            simp only [rank]; omega
          · have := rank_le_card f₁ y; omega
        unfold legalSlots; omega⟩ := by
    unfold φ; rw [dite_eq_left_of_eq_true (eq_true hf₁)]
  have hφ2 : φ f₂ = insertExt y (eraseExt y f₂)
      ⟨rank (eraseExt y f₂) xQ - erasedPredRank y (eraseExt y f₂), by
        have hrx_lt : rank f₂ x < rank f₂ y := by omega
        have hrx_eq : rank (eraseExt y f₂) xQ = rank f₂ x := by
          dsimp only [xQ, rank]; have hv := eraseExt_val y f₂ ⟨x, hxy⟩
          have hlt_fin : (f₂.1 x).val < (f₂.1 y).val := by simp only [rank] at hrx_lt; omega
          simp only [hlt_fin, ↓reduceIte] at hv; omega
        have hpr_eq := erasedPredRank_eraseExt y f₂
        have hsr_eq := erasedSuccRank_eraseExt y f₂
        have hysr : rank f₂ y < succRank f₂ y := by
          unfold succRank succSet; split_ifs with hne
          · obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u => rank f₂ u)
            rw [hv_eq]; have := Fin.lt_def.mp (f₂.2 (Finset.mem_filter.mp hv_mem).2)
            simp only [rank]; omega
          · have := rank_le_card f₂ y; omega
        unfold legalSlots; omega⟩ := by
    unfold φ; rw [dite_eq_left_of_eq_true (eq_true hf₂)]
  rw [hφ1, hφ2] at heq'
  have her : eraseExt y f₁ = eraseExt y f₂ := by
    have h := congrArg (eraseExt y) heq'
    simpa only [eraseExt_insertExt'] using h
  have hrx_eq : ∀ f : LinExt P, predRank f y < rank f x ∧ rank f y = rank f x + j →
      rank (eraseExt y f) xQ = rank f x := fun f hf => by
    dsimp only [xQ, rank]
    have hv := eraseExt_val y f ⟨x, hxy⟩
    have hlt_fin : (f.1 x).val < (f.1 y).val := by simp only [rank] at hf; omega
    simp only [hlt_fin, ↓reduceIte] at hv
    omega
  have hx12 : rank f₁ x = rank f₂ x := by
    rw [← hrx_eq f₁ hf₁, ← hrx_eq f₂ hf₂, her]
  have hy12 : rank f₁ y = rank f₂ y := by omega
  apply (eraseInsertEquiv y).injective
  have her' : (eraseInsertEquiv y f₁).1 = (eraseInsertEquiv y f₂).1 := her
  apply Sigma.ext her'
  refine (Fin.heq_ext_iff (by rw [her'])).mpr ?_
  dsimp only [eraseInsertEquiv, Equiv.coe_fn_mk]
  have hpr12 : predRank f₁ y = predRank f₂ y := by
    rw [← erasedPredRank_eraseExt y f₁, ← erasedPredRank_eraseExt y f₂, her]
  simp only [rank] at hy12 ⊢
  omega

/-- Pure algebraic packing lower bound: if `0 ≤ a_j ≤ b` for `1 ≤ j ≤ N` and `v = ∑_{j=1}^N a_j`,
    then `∑_{j=1}^N j * a_j ≥ v / 2 + v^2 / (2 * b)`. -/
lemma packing_sum_ge {N : ℕ} {a : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (ha_nn : ∀ j, 0 ≤ a j) (ha_le : ∀ j, 1 ≤ j → a j ≤ b) :
    (∑ j ∈ Finset.Icc 1 N, a j) / 2 + (∑ j ∈ Finset.Icc 1 N, a j) ^ 2 / (2 * b) ≤
      ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * a j := by
  set v : ℝ := ∑ j ∈ Finset.Icc 1 N, a j
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun j _ => ha_nn j
  let m : ℕ := Nat.floor (v / b)
  have hm_le : (m : ℝ) * b ≤ v := by
    have h := Nat.floor_le (div_nonneg hv_nn hb.le)
    exact (le_div_iff₀ hb).mp h
  have hm_gt : v < ((m : ℝ) + 1) * b := by
    have h := Nat.lt_floor_add_one (v / b)
    exact (div_lt_iff₀ hb).mp h
  have hpt : ∀ j ∈ Finset.Icc 1 N,
      ((m : ℝ) + 1) * a j + ((j : ℝ) - ((m : ℝ) + 1)) * (if j ≤ m then b else 0) ≤
        (j : ℝ) * a j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hjm : j ≤ m
    · simp only [hjm, ↓reduceIte]
      have h1 : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      have h2 := ha_le j hj.1
      nlinarith
    · simp only [hjm, ↓reduceIte, mul_zero, add_zero]
      have h1 : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show m + 1 ≤ j by omega)
      have h2 := ha_nn j
      nlinarith
  have hsum1 :
      ((m : ℝ) + 1) * v +
        ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - ((m : ℝ) + 1)) * (if j ≤ m then b else 0) ≤
      ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * a j := by
    calc ((m : ℝ) + 1) * v +
          ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - ((m : ℝ) + 1)) * (if j ≤ m then b else 0)
        = ∑ j ∈ Finset.Icc 1 N,
            (((m : ℝ) + 1) * a j + ((j : ℝ) - ((m : ℝ) + 1)) * (if j ≤ m then b else 0)) := by
          rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * a j := Finset.sum_le_sum hpt
  have hneg_ge :
      -b * (m : ℝ) * ((m : ℝ) + 1) / 2 ≤
        ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - ((m : ℝ) + 1)) * (if j ≤ m then b else 0) := by
    have hsplit :
        ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - ((m : ℝ) + 1)) * (if j ≤ m then b else 0) =
          ∑ j ∈ Finset.Icc 1 (min N m), ((j : ℝ) - ((m : ℝ) + 1)) * b := by
      have hsub : Finset.Icc 1 (min N m) ⊆ Finset.Icc 1 N := by
        intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hjm : j ≤ m := by omega
        simp [hjm]
      · intro j hj hnot
        rw [Finset.mem_Icc] at hj hnot
        have hjm : ¬ j ≤ m := by omega
        simp [hjm]
    rw [hsplit]
    have hsub2 : Finset.Icc 1 (min N m) ⊆ Finset.Icc 1 m := by
      intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    have hle2 : ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) - ((m : ℝ) + 1)) * b ≤
        ∑ j ∈ Finset.Icc 1 (min N m), ((j : ℝ) - ((m : ℝ) + 1)) * b := by
      rw [← Finset.sum_sdiff hsub2]
      have hnonpos : ∑ j ∈ Finset.Icc 1 m \ Finset.Icc 1 (min N m), ((j : ℝ) - ((m : ℝ) + 1)) * b ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hj' := (Finset.mem_sdiff.mp hj).1
        rw [Finset.mem_Icc] at hj'
        have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj'.2
        nlinarith
      linarith
    have hgauss : ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) - ((m : ℝ) + 1)) * b =
        -b * (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      clear hsum1 hpt hle2 hsplit hsub2 hv_nn hm_le hm_gt
      induction m with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hrew : ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) - (((k + 1 : ℕ) : ℝ) + 1)) * b =
            (∑ j ∈ Finset.Icc 1 k, ((j : ℝ) - ((k : ℝ) + 1)) * b) - (k : ℝ) * b := by
          have : ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) - (((k + 1 : ℕ) : ℝ) + 1)) * b =
              ∑ j ∈ Finset.Icc 1 k, (((j : ℝ) - ((k : ℝ) + 1)) * b - b) := by
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
          rw [this, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
          simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        rw [hrew, ih]
        push_cast; ring
    linarith
  have hquad :
      v / 2 + v ^ 2 / (2 * b) ≤ ((m : ℝ) + 1) * v - b * (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    have hdiff :
        (((m : ℝ) + 1) * v - b * (m : ℝ) * ((m : ℝ) + 1) / 2) - (v / 2 + v ^ 2 / (2 * b)) =
          (v - (m : ℝ) * b) * (((m : ℝ) + 1) * b - v) / (2 * b) := by
      field_simp [hb.ne']; ring
    have hpos : 0 ≤ (v - (m : ℝ) * b) * (((m : ℝ) + 1) * b - v) / (2 * b) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  linarith

/-- Partition of `LinExt P` into `{y ◁ x}`, `{x ◁ T_y}`, and `{T_y < x < y}`. -/
lemma prob_window_eq {x y : P} (h1 : ¬ x ≤ y) (_h2 : ¬ y ≤ x) :
    prob P (fun f : LinExt P => predRank f y < rank f x ∧ rank f x < rank f y) =
      1 - probLt P y x - prob P (fun f : LinExt P => rank f x < predRank f y) := by
  classical
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  have hne_pr : ∀ f : LinExt P, rank f x ≠ predRank f y := by
    intro f heq
    have hpos : 0 < predRank f y := by have := rank_pos f x; omega
    unfold predRank at heq hpos
    by_cases hne : (predSet y).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)] at heq
      obtain ⟨u, hu_mem, hu_eq⟩ := Finset.exists_mem_eq_sup' hne (fun u => rank f u)
      rw [hu_eq] at heq
      have hux : f.1 u = f.1 x := by
        apply Fin.ext; simp only [rank] at heq; omega
      have hux_eq : u = x := f.1.injective hux
      have hlt : u < y := (Finset.mem_filter.mp hu_mem).2
      rw [hux_eq] at hlt
      exact h1 hlt.le
    · rw [dite_eq_right_of_eq_false (eq_false hne)] at hpos
      omega
  have hne_rk : ∀ f : LinExt P, rank f x ≠ rank f y := fun f h =>
    hxy (f.1.injective (Fin.ext (by simp only [rank] at h; omega)))
  have hdisj1 : ∀ f : LinExt P,
      ¬ (rank f x < predRank f y ∧ (predRank f y < rank f x ∧ rank f x < rank f y)) :=
    fun _ h => by omega
  have hdisj2 : ∀ f : LinExt P,
      ¬ ((rank f x < predRank f y ∨ (predRank f y < rank f x ∧ rank f x < rank f y)) ∧
          f.1 y < f.1 x) := by
    intro f ⟨hL, hR⟩
    have hpr := predRank_lt_rank f y
    have hlt : rank f y < rank f x := by
      have := Fin.lt_def.mp hR; simp only [rank]; omega
    rcases hL with hL | hL <;> omega
  have hunion : (fun f : LinExt P =>
      (rank f x < predRank f y ∨ (predRank f y < rank f x ∧ rank f x < rank f y)) ∨
        f.1 y < f.1 x) = fun _ => True := by
    ext f
    simp only [iff_true]
    have h1' := hne_pr f
    have h2' := hne_rk f
    have h3' : f.1 y < f.1 x ↔ rank f y < rank f x := by
      constructor
      · intro h; have := Fin.lt_def.mp h; simp only [rank]; omega
      · intro h; apply Fin.lt_def.mpr; simp only [rank] at h; omega
    rw [h3']
    omega
  have hsum := prob_disjoint_union hdisj2
  have hprob_true : prob P (fun _ : LinExt P => True) = 1 := by
    rw [prob_eq_expect]; simp [expect_const]
  rw [prob_disjoint_union hdisj1, hunion, hprob_true] at hsum
  change prob P (fun f : LinExt P => predRank f y < rank f x ∧ rank f x < rank f y) =
    1 - prob P (fun f : LinExt P => f.1 y < f.1 x) -
      prob P (fun f : LinExt P => rank f x < predRank f y)
  linarith

/-- Packing lower bound for the positive moment on `{T_y < rank x < rank y}`. -/
theorem lem_packing_bound {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    let v := 1 - probLt P y x - prob P (fun f : LinExt P => rank f x < predRank f y)
    let b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
    v / 2 + v ^ 2 / (2 * b) ≤
      expect P (fun f : LinExt P =>
        if predRank f y < rank f x ∧ rank f x < rank f y then
          (rank f y : ℝ) - (rank f x : ℝ)
        else 0) := by
  classical
  intro v b
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  let n := Fintype.card P
  let a : ℕ → ℝ := fun j =>
    prob P (fun f : LinExt P => predRank f y < rank f x ∧ rank f y = rank f x + j)
  have hsum_a : ∑ j ∈ Finset.Icc 1 n, a j = v := by
    have hv_eq : v = prob P (fun f : LinExt P => predRank f y < rank f x ∧ rank f x < rank f y) :=
      (prob_window_eq h1 h2).symm
    rw [hv_eq]
    simp_rw [a, prob_eq_expect]
    unfold expect
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only
    by_cases hcond : predRank f y < rank f x ∧ rank f x < rank f y
    · rw [Finset.sum_eq_single (rank f y - rank f x)]
      · have h1' : predRank f y < rank f x ∧ rank f y = rank f x + (rank f y - rank f x) :=
          ⟨hcond.1, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim),
          ite_eq_left_iff.mpr (fun h => (h h1').elim)]
      · intro j _ hne
        have hnot : ¬ (predRank f y < rank f x ∧ rank f y = rank f x + j) := by omega
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_Icc]
        have := rank_le_card f y; omega
    · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hnot : ¬ (predRank f y < rank f x ∧ rank f y = rank f x + j) := by omega
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
  have hsum_ja : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * a j =
      expect P (fun f : LinExt P =>
        if predRank f y < rank f x ∧ rank f x < rank f y then
          (rank f y : ℝ) - (rank f x : ℝ)
        else 0) := by
    simp_rw [a, prob_eq_expect]
    unfold expect
    simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hcond : predRank f y < rank f x ∧ rank f x < rank f y
    · rw [Finset.sum_eq_single (rank f y - rank f x)]
      · have h1' : predRank f y < rank f x ∧ rank f y = rank f x + (rank f y - rank f x) :=
          ⟨hcond.1, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim),
          ite_eq_left_iff.mpr (fun h => (h h1').elim), mul_one, Nat.cast_sub hcond.2.le]
      · intro j _ hne
        have hnot : ¬ (predRank f y < rank f x ∧ rank f y = rank f x + j) := by omega
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), mul_zero]
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_Icc]
        have := rank_le_card f y; omega
    · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hnot : ¬ (predRank f y < rank f x ∧ rank f y = rank f x + j) := by omega
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), mul_zero]
  rw [← hsum_a, ← hsum_ja]
  exact packing_sum_ge hb_pos (fun j => prob_nonneg _)
    (fun j hj => prob_window_diff_eq_le h1 h2 hj)

/-!
## 2. Exponential Moments and Continuum Pinned-Spacing FKG Bound on `{f(x) < T_y}`
-/

private lemma lintegral_Ioi_t_exp :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-t)) ∂volume = 1 := by
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi 0) volume := by
    have h := integrableOn_exp_neg_mul_pow_div_factorial 1
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [mul_comm]
  have hval : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t) ∂volume = 1 := by
    have h := integral_exp_neg_mul_pow_div_factorial 1
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [mul_comm]
  have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-t)) ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← ENNReal.ofReal_mul (le_of_lt ht)]
  rw [hcongr]
  have hne : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t)) ∂volume ≠ ⊤ :=
    hint.lintegral_lt_top.ne
  have htoR : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t)) ∂volume).toReal = 1 := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (le_of_lt ht) (le_of_lt (Real.exp_pos _)))
      hint.aestronglyMeasurable, hval]
  rw [← ENNReal.ofReal_toReal hne, htoR, ENNReal.ofReal_one]

private lemma lintegral_Ioi_t_sq_exp :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (Real.exp (-t)) ∂volume = 2 := by
  have hint : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ioi 0) volume := by
    have h : IntegrableOn (fun t : ℝ => (2 : ℝ) * (Real.exp (-t) * (t ^ 2 / ((2 : ℕ).factorial : ℝ))))
        (Set.Ioi 0) volume :=
      (integrableOn_exp_neg_mul_pow_div_factorial 2).const_mul (2 : ℝ)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Nat.factorial]; ring
  have hval : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) ∂volume = 2 := by
    have h := integral_exp_neg_mul_pow_div_factorial 2
    have h2 : ∫ t in Set.Ioi (0 : ℝ), (2 : ℝ) * (Real.exp (-t) * (t ^ 2 / ((2 : ℕ).factorial : ℝ))) ∂volume = 2 := by
      rw [integral_const_mul, h, mul_one]
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Nat.factorial]; ring
  have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (Real.exp (-t)) ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * Real.exp (-t)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg t)]
  rw [hcongr]
  have hne : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * Real.exp (-t)) ∂volume ≠ ⊤ :=
    hint.lintegral_lt_top.ne
  have htoR : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * Real.exp (-t)) ∂volume).toReal = 2 := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ =>
        mul_nonneg (sq_nonneg t) (le_of_lt (Real.exp_pos _)))
      hint.aestronglyMeasurable, hval]
  rw [← ENNReal.ofReal_toReal hne, htoR]
  norm_num

private lemma lintegral_expWeight_one (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ u : Fin 1 → ℝ, φ (u 0) * expWeight 1 u ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), φ t * ENNReal.ofReal (Real.exp (-t)) ∂volume := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hm : Measurable (fun u : Fin 1 → ℝ => φ (u 0) * expWeight 1 u) :=
    (hφ.comp (measurable_pi_apply 0)).mul (measurable_expWeight 1)
  rw [← hmp.symm.lintegral_comp hm]
  have hrew : (fun t : ℝ => φ (e.symm t 0) * expWeight 1 (e.symm t)) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => φ t * ENNReal.ofReal (Real.exp (-t))) := by
    ext t
    by_cases ht : 0 < t
    · have ht' : t ∈ Set.Ioi (0 : ℝ) := ht
      have hmem : e.symm t ∈ Set.pi Set.univ fun _ : Fin 1 => Set.Ioi (0 : ℝ) := by
        intro i _; simpa [e] using ht
      rw [expWeight, Set.indicator_of_mem hmem, Set.indicator_of_mem ht']
      simp [e]
    · have ht' : t ∉ Set.Ioi (0 : ℝ) := ht
      have hmem : e.symm t ∉ Set.pi Set.univ fun _ : Fin 1 => Set.Ioi (0 : ℝ) := by
        intro h; exact ht (by simpa [e] using h 0 (Set.mem_univ _))
      simp [expWeight, Set.indicator_of_notMem hmem, Set.indicator_of_notMem ht']
  rw [hrew, lintegral_indicator measurableSet_Ioi]

private lemma lintegral_expWeight_coord {m : ℕ} (i : Fin m) :
    ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i) * expWeight m g ∂volume = 1 := by
  let S : Finset (Fin m) := {i}
  have hcard : S.card = 1 := Finset.card_singleton i
  let eS : {j : Fin m // j ∈ S} ≃ Fin S.card :=
    { toFun := fun _ => ⟨0, by rw [hcard]; omega⟩
      invFun := fun _ => ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun ⟨j, hj⟩ => Subtype.ext (Finset.mem_singleton.mp hj).symm
      right_inv := fun ⟨k, hk⟩ => Fin.ext (by omega) }
  have hcardC : Fintype.card {j : Fin m // j ∉ S} = m - S.card := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin m => j ∈ S)
    have h2 : Fintype.card {j : Fin m // j ∈ S} = S.card := Fintype.card_coe S
    have h3 : Fintype.card (Fin m) = m := Fintype.card_fin m
    omega
  let eC : {j : Fin m // j ∉ S} ≃ Fin (m - S.card) := Fintype.equivFinOfCardEq hcardC
  have hfac := lintegral_expWeight_subset_factor S
    (fun u : Fin S.card → ℝ => ENNReal.ofReal (u ⟨0, by rw [hcard]; omega⟩))
    (fun _ => 1)
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply _))
    measurable_const eS eC
  have hlhs : (fun g : Fin m → ℝ =>
      ENNReal.ofReal (g (eS.symm ⟨0, by rw [hcard]; omega⟩).1) * 1 * expWeight m g) =
      (fun g : Fin m → ℝ => ENNReal.ofReal (g i) * expWeight m g) := by
    ext g; simp [eS]
  rw [hlhs] at hfac
  rw [hfac]
  simp only [one_mul, lintegral_expWeight (m - S.card), mul_one]
  -- Transport `Fin S.card` to `Fin 1`.
  let e1 : (Fin S.card → ℝ) ≃ᵐ (Fin 1 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hcard)
  have hmp1 : MeasurePreserving e1 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finCongr hcard)
  have hrew : ∫⁻ u : Fin S.card → ℝ,
      ENNReal.ofReal (u ⟨0, by rw [hcard]; omega⟩) * expWeight S.card u ∂volume =
      ∫⁻ u : Fin 1 → ℝ, ENNReal.ofReal (u 0) * expWeight 1 u ∂volume := by
    have hm1 : Measurable (fun u : Fin 1 → ℝ => ENNReal.ofReal (u 0) * expWeight 1 u) :=
      (ENNReal.measurable_ofReal.comp (measurable_pi_apply 0)).mul (measurable_expWeight 1)
    rw [← hmp1.lintegral_comp hm1]
    refine lintegral_congr fun u => ?_
    have hu_eq : ∀ j : Fin S.card, e1 u (finCongr hcard j) = u j := fun j => by
      dsimp only [e1, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
      exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (finCongr hcard) u j
    have hu0 : e1 u 0 = u ⟨0, by rw [hcard]; omega⟩ := by
      have h0 : (0 : Fin 1) = finCongr hcard ⟨0, by rw [hcard]; omega⟩ := rfl
      rw [h0]; exact hu_eq _
    have hwt : expWeight 1 (e1 u) = expWeight S.card u := by
      unfold expWeight
      have hmem : e1 u ∈ Set.pi Set.univ (fun _ : Fin 1 => Set.Ioi (0 : ℝ)) ↔
          u ∈ Set.pi Set.univ (fun _ : Fin S.card => Set.Ioi (0 : ℝ)) := by
        constructor
        · intro h j _
          have := h ((finCongr hcard) j) (Set.mem_univ _)
          rwa [hu_eq j] at this
        · intro h j _
          have hj : j = finCongr hcard ((finCongr hcard).symm j) := ((finCongr hcard).apply_symm_apply j).symm
          rw [hj, hu_eq]
          exact h ((finCongr hcard).symm j) (Set.mem_univ _)
      have hsum : ∑ j : Fin 1, e1 u j = ∑ j : Fin S.card, u j :=
        (Fintype.sum_equiv (finCongr hcard) _ _ fun j => (hu_eq j).symm).symm
      by_cases hu : u ∈ Set.pi Set.univ (fun _ : Fin S.card => Set.Ioi (0 : ℝ))
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, hsum]
      · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
    rw [hu0, hwt]
  rw [hrew, lintegral_expWeight_one _ ENNReal.measurable_ofReal, lintegral_Ioi_t_exp]

private lemma lintegral_expWeight_coord_sq {m : ℕ} (i : Fin m) :
    ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i ^ 2) * expWeight m g ∂volume = 2 := by
  let S : Finset (Fin m) := {i}
  have hcard : S.card = 1 := Finset.card_singleton i
  let eS : {j : Fin m // j ∈ S} ≃ Fin S.card :=
    { toFun := fun _ => ⟨0, by rw [hcard]; omega⟩
      invFun := fun _ => ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun ⟨j, hj⟩ => Subtype.ext (Finset.mem_singleton.mp hj).symm
      right_inv := fun ⟨k, hk⟩ => Fin.ext (by omega) }
  have hcardC : Fintype.card {j : Fin m // j ∉ S} = m - S.card := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin m => j ∈ S)
    have h2 : Fintype.card {j : Fin m // j ∈ S} = S.card := Fintype.card_coe S
    have h3 : Fintype.card (Fin m) = m := Fintype.card_fin m
    omega
  let eC : {j : Fin m // j ∉ S} ≃ Fin (m - S.card) := Fintype.equivFinOfCardEq hcardC
  have hfac := lintegral_expWeight_subset_factor S
    (fun u : Fin S.card → ℝ => ENNReal.ofReal (u ⟨0, by rw [hcard]; omega⟩ ^ 2))
    (fun _ => 1)
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).pow_const 2))
    measurable_const eS eC
  have hlhs : (fun g : Fin m → ℝ =>
      ENNReal.ofReal (g (eS.symm ⟨0, by rw [hcard]; omega⟩).1 ^ 2) * 1 * expWeight m g) =
      (fun g : Fin m → ℝ => ENNReal.ofReal (g i ^ 2) * expWeight m g) := by
    ext g; simp [eS]
  rw [hlhs] at hfac
  rw [hfac]
  simp only [one_mul, lintegral_expWeight (m - S.card), mul_one]
  let e1 : (Fin S.card → ℝ) ≃ᵐ (Fin 1 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hcard)
  have hmp1 : MeasurePreserving e1 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finCongr hcard)
  have hrew : ∫⁻ u : Fin S.card → ℝ,
      ENNReal.ofReal (u ⟨0, by rw [hcard]; omega⟩ ^ 2) * expWeight S.card u ∂volume =
      ∫⁻ u : Fin 1 → ℝ, ENNReal.ofReal (u 0 ^ 2) * expWeight 1 u ∂volume := by
    have hm1 : Measurable (fun u : Fin 1 → ℝ => ENNReal.ofReal (u 0 ^ 2) * expWeight 1 u) :=
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply 0).pow_const 2)).mul (measurable_expWeight 1)
    rw [← hmp1.lintegral_comp hm1]
    refine lintegral_congr fun u => ?_
    have hu_eq : ∀ j : Fin S.card, e1 u (finCongr hcard j) = u j := fun j => by
      dsimp only [e1, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
      exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (finCongr hcard) u j
    have hu0 : e1 u 0 = u ⟨0, by rw [hcard]; omega⟩ := by
      have h0 : (0 : Fin 1) = finCongr hcard ⟨0, by rw [hcard]; omega⟩ := rfl
      rw [h0]; exact hu_eq _
    have hwt : expWeight 1 (e1 u) = expWeight S.card u := by
      unfold expWeight
      have hmem : e1 u ∈ Set.pi Set.univ (fun _ : Fin 1 => Set.Ioi (0 : ℝ)) ↔
          u ∈ Set.pi Set.univ (fun _ : Fin S.card => Set.Ioi (0 : ℝ)) := by
        constructor
        · intro h j _
          have := h ((finCongr hcard) j) (Set.mem_univ _)
          rwa [hu_eq j] at this
        · intro h j _
          have hj : j = finCongr hcard ((finCongr hcard).symm j) := ((finCongr hcard).apply_symm_apply j).symm
          rw [hj, hu_eq]
          exact h ((finCongr hcard).symm j) (Set.mem_univ _)
      have hsum : ∑ j : Fin 1, e1 u j = ∑ j : Fin S.card, u j :=
        (Fintype.sum_equiv (finCongr hcard) _ _ fun j => (hu_eq j).symm).symm
      by_cases hu : u ∈ Set.pi Set.univ (fun _ : Fin S.card => Set.Ioi (0 : ℝ))
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, hsum]
      · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
    rw [hu0, hwt]
  rw [hrew, lintegral_expWeight_one (fun t => ENNReal.ofReal (t ^ 2))
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)), lintegral_Ioi_t_sq_exp]

private lemma lintegral_expWeight_coord_mul {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume = 1 := by
  let S : Finset (Fin m) := {i}
  have hcard : S.card = 1 := Finset.card_singleton i
  let eS : {k : Fin m // k ∈ S} ≃ Fin S.card :=
    { toFun := fun _ => ⟨0, by rw [hcard]; omega⟩
      invFun := fun _ => ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun ⟨k, hk⟩ => Subtype.ext (Finset.mem_singleton.mp hk).symm
      right_inv := fun ⟨k, hk⟩ => Fin.ext (by omega) }
  have hcardC : Fintype.card {k : Fin m // k ∉ S} = m - S.card := by
    have h1 := Fintype.card_subtype_compl (fun k : Fin m => k ∈ S)
    have h2 : Fintype.card {k : Fin m // k ∈ S} = S.card := Fintype.card_coe S
    have h3 : Fintype.card (Fin m) = m := Fintype.card_fin m
    omega
  let eC : {k : Fin m // k ∉ S} ≃ Fin (m - S.card) := Fintype.equivFinOfCardEq hcardC
  have hjnot : j ∉ S := by simp [S, hij.symm]
  let jC : Fin (m - S.card) := eC ⟨j, hjnot⟩
  have hfac := lintegral_expWeight_subset_factor S
    (fun u : Fin S.card → ℝ => ENNReal.ofReal (u ⟨0, by rw [hcard]; omega⟩))
    (fun v : Fin (m - S.card) → ℝ => ENNReal.ofReal (v jC))
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply _))
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply _))
    eS eC
  have hlhs : ∫⁻ g : Fin m → ℝ,
      ENNReal.ofReal (g (eS.symm ⟨0, by rw [hcard]; omega⟩).1) *
        ENNReal.ofReal (g (eC.symm jC).1) * expWeight m g ∂volume =
      ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume := by
    refine lintegral_congr fun g => ?_
    have hj_eq : (eC.symm jC).1 = j := by simp [jC]
    have hi_eq : (eS.symm ⟨0, by rw [hcard]; omega⟩).1 = i := rfl
    rw [hi_eq, hj_eq]
    by_cases hpos : g ∈ Set.pi Set.univ (fun _ : Fin m => Set.Ioi (0 : ℝ))
    · have hgi : 0 ≤ g i := le_of_lt (hpos i (Set.mem_univ _))
      rw [← ENNReal.ofReal_mul hgi]
    · simp [expWeight, Set.indicator_of_notMem hpos]
  rw [hlhs] at hfac
  rw [hfac, lintegral_expWeight_coord jC, mul_one]
  -- Left factor equals `1`.
  have h1 := lintegral_expWeight_coord (⟨0, by rw [hcard]; omega⟩ : Fin S.card)
  exact h1

private lemma lintegral_expWeight_sum {m : ℕ} (S : Finset (Fin m)) :
    ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (∑ i ∈ S, g i) * expWeight m g ∂volume = (S.card : ℝ≥0∞) := by
  have hrew : ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (∑ i ∈ S, g i) * expWeight m g ∂volume =
      ∫⁻ g : Fin m → ℝ, ∑ i ∈ S, (ENNReal.ofReal (g i) * expWeight m g) ∂volume := by
    refine lintegral_congr fun g => ?_
    by_cases hpos : g ∈ Set.pi Set.univ (fun _ : Fin m => Set.Ioi (0 : ℝ))
    · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_of_lt (hpos i (Set.mem_univ _))), Finset.sum_mul]
    · simp [expWeight, Set.indicator_of_notMem hpos]
  have hm_term : ∀ i ∈ S, Measurable (fun g : Fin m → ℝ => ENNReal.ofReal (g i) * expWeight m g) :=
    fun i _ => (ENNReal.measurable_ofReal.comp (measurable_pi_apply i)).mul (measurable_expWeight m)
  rw [hrew, lintegral_finset_sum_aux S hm_term]
  simp [lintegral_expWeight_coord]

private lemma lintegral_expWeight_sum_mul_sum {m : ℕ} {A B : Finset (Fin m)} (hAB : Disjoint A B) :
    ∫⁻ g : Fin m → ℝ,
      ENNReal.ofReal ((∑ i ∈ A, g i) * (∑ j ∈ B, g j)) * expWeight m g ∂volume =
        (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞) := by
  have hrew : ∫⁻ g : Fin m → ℝ,
      ENNReal.ofReal ((∑ i ∈ A, g i) * (∑ j ∈ B, g j)) * expWeight m g ∂volume =
      ∫⁻ g : Fin m → ℝ,
        ∑ i ∈ A, ∑ j ∈ B, (ENNReal.ofReal (g i * g j) * expWeight m g) ∂volume := by
    refine lintegral_congr fun g => ?_
    by_cases hpos : g ∈ Set.pi Set.univ (fun _ : Fin m => Set.Ioi (0 : ℝ))
    · rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (le_of_lt (hpos i (Set.mem_univ _))) (le_of_lt (hpos j (Set.mem_univ _)))),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (le_of_lt (hpos i (Set.mem_univ _))) (le_of_lt (hpos j (Set.mem_univ _)))),
        Finset.sum_mul]
    · simp [expWeight, Set.indicator_of_notMem hpos]
  have hm_outer : ∀ i ∈ A,
      Measurable (fun g : Fin m → ℝ => ∑ j ∈ B, ENNReal.ofReal (g i * g j) * expWeight m g) :=
    fun i _ => Finset.measurable_sum B fun j _ =>
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))).mul
        (measurable_expWeight m)
  rw [hrew, lintegral_finset_sum_aux A hm_outer]
  have hinner : ∀ i ∈ A,
      ∫⁻ g : Fin m → ℝ, ∑ j ∈ B, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume =
        (B.card : ℝ≥0∞) := by
    intro i hi
    have hm_in : ∀ j ∈ B, Measurable (fun g : Fin m → ℝ => ENNReal.ofReal (g i * g j) * expWeight m g) :=
      fun j _ => (ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))).mul
        (measurable_expWeight m)
    rw [lintegral_finset_sum_aux B hm_in]
    have hterm : ∀ j ∈ B,
        ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume = 1 := fun j hj =>
      lintegral_expWeight_coord_mul (fun h => Finset.disjoint_left.mp hAB hi (h ▸ hj))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

private lemma lintegral_expWeight_sum_sq {m : ℕ} (S : Finset (Fin m)) :
    ∫⁻ g : Fin m → ℝ, ENNReal.ofReal ((∑ i ∈ S, g i) ^ 2) * expWeight m g ∂volume =
      (S.card : ℝ≥0∞) * ((S.card : ℝ≥0∞) + 1) := by
  have hrew : ∫⁻ g : Fin m → ℝ, ENNReal.ofReal ((∑ i ∈ S, g i) ^ 2) * expWeight m g ∂volume =
      ∫⁻ g : Fin m → ℝ,
        ∑ i ∈ S, ∑ j ∈ S, (ENNReal.ofReal (g i * g j) * expWeight m g) ∂volume := by
    refine lintegral_congr fun g => ?_
    by_cases hpos : g ∈ Set.pi Set.univ (fun _ : Fin m => Set.Ioi (0 : ℝ))
    · rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (le_of_lt (hpos i (Set.mem_univ _))) (le_of_lt (hpos j (Set.mem_univ _)))),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (le_of_lt (hpos i (Set.mem_univ _))) (le_of_lt (hpos j (Set.mem_univ _)))),
        Finset.sum_mul]
    · simp [expWeight, Set.indicator_of_notMem hpos]
  have hm_outer : ∀ i ∈ S,
      Measurable (fun g : Fin m → ℝ => ∑ j ∈ S, ENNReal.ofReal (g i * g j) * expWeight m g) :=
    fun i _ => Finset.measurable_sum S fun j _ =>
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))).mul
        (measurable_expWeight m)
  rw [hrew, lintegral_finset_sum_aux S hm_outer]
  have hinner : ∀ i ∈ S,
      ∫⁻ g : Fin m → ℝ, ∑ j ∈ S, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume =
        (S.card : ℝ≥0∞) + 1 := by
    intro i hi
    have hm_in : ∀ j ∈ S, Measurable (fun g : Fin m → ℝ => ENNReal.ofReal (g i * g j) * expWeight m g) :=
      fun j _ => (ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))).mul
        (measurable_expWeight m)
    rw [lintegral_finset_sum_aux S hm_in]
    have hsplit : ∑ j ∈ S, ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume =
        (∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g i) * expWeight m g ∂volume) +
        ∑ j ∈ S.erase i, ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume :=
      (Finset.add_sum_erase S _ hi).symm
    rw [hsplit]
    have hdiag : ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g i) * expWeight m g ∂volume = 2 := by
      simpa only [sq] using lintegral_expWeight_coord_sq i
    have hoff : ∑ j ∈ S.erase i,
        ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume =
        ((S.card - 1 : ℕ) : ℝ≥0∞) := by
      have hterm : ∀ j ∈ S.erase i,
          ∫⁻ g : Fin m → ℝ, ENNReal.ofReal (g i * g j) * expWeight m g ∂volume = 1 :=
        fun j hj => lintegral_expWeight_coord_mul (Finset.ne_of_mem_erase hj).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hi,
        nsmul_eq_mul, mul_one]
    rw [hdiag, hoff]
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hnat : 2 + (S.card - 1) = S.card + 1 := by omega
    calc (2 : ℝ≥0∞) + ((S.card - 1 : ℕ) : ℝ≥0∞)
        = ((2 + (S.card - 1) : ℕ) : ℝ≥0∞) := by norm_cast
      _ = ((S.card + 1 : ℕ) : ℝ≥0∞) := by rw [hnat]
      _ = (S.card : ℝ≥0∞) + 1 := by norm_cast
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-- Lower endpoint `U_y(z) = max({l} ∪ {Z_u : u < y})` in `Q = P \ {y}` pinned at `xQ`. -/
private noncomputable def pinLowerY (y : P) (xQ : { u : P // u ≠ y })
    (z : PinCoord { u : P // u ≠ y } xQ → ℝ) : ℝ :=
  Finset.fold max (z (some none))
    (fun u : { u : P // u ≠ y } => if u.1 < y then pinVal xQ z u else z (some none)) Finset.univ

/-- Upper endpoint `L_y(z) = min({R} ∪ {Z_v : y < v})` in `Q = P \ {y}` pinned at `xQ`. -/
private noncomputable def pinUpperY (y : P) (xQ : { u : P // u ≠ y })
    (z : PinCoord { u : P // u ≠ y } xQ → ℝ) : ℝ :=
  Finset.fold min (z none)
    (fun v : { u : P // u ≠ y } => if y < v.1 then pinVal xQ z v else z none) Finset.univ

private lemma measurable_pinLowerY (y : P) (xQ : { u : P // u ≠ y }) :
    Measurable (pinLowerY y xQ) := by
  unfold pinLowerY
  have h : ∀ s : Finset { u : P // u ≠ y },
      Measurable fun z : PinCoord { u : P // u ≠ y } xQ → ℝ =>
        Finset.fold max (z (some none))
          (fun u => if u.1 < y then pinVal xQ z u else z (some none)) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using measurable_pi_apply (some none : PinCoord { u : P // u ≠ y } xQ)
    | insert a s ha ih =>
      have heq : (fun z : PinCoord { u : P // u ≠ y } xQ → ℝ =>
          Finset.fold max (z (some none))
            (fun u => if u.1 < y then pinVal xQ z u else z (some none)) (insert a s)) =
          fun z => max (if a.1 < y then pinVal xQ z a else z (some none))
            (Finset.fold max (z (some none))
              (fun u => if u.1 < y then pinVal xQ z u else z (some none)) s) := by
        ext z; rw [Finset.fold_insert ha]
      rw [heq]
      refine Measurable.max ?_ ih
      by_cases hlt : a.1 < y
      · simp only [hlt, ↓reduceIte]; exact measurable_pinVal xQ a
      · simp only [hlt, ↓reduceIte]; exact measurable_pi_apply _
  exact h Finset.univ

private lemma measurable_pinUpperY (y : P) (xQ : { u : P // u ≠ y }) :
    Measurable (pinUpperY y xQ) := by
  unfold pinUpperY
  have h : ∀ s : Finset { u : P // u ≠ y },
      Measurable fun z : PinCoord { u : P // u ≠ y } xQ → ℝ =>
        Finset.fold min (z none)
          (fun v => if y < v.1 then pinVal xQ z v else z none) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using measurable_pi_apply (none : PinCoord { u : P // u ≠ y } xQ)
    | insert a s ha ih =>
      have heq : (fun z : PinCoord { u : P // u ≠ y } xQ → ℝ =>
          Finset.fold min (z none)
            (fun v => if y < v.1 then pinVal xQ z v else z none) (insert a s)) =
          fun z => min (if y < a.1 then pinVal xQ z a else z none)
            (Finset.fold min (z none)
              (fun v => if y < v.1 then pinVal xQ z v else z none) s) := by
        ext z; rw [Finset.fold_insert ha]
      rw [heq]
      refine Measurable.min ?_ ih
      by_cases hlt : y < a.1
      · simp only [hlt, ↓reduceIte]; exact measurable_pinVal xQ a
      · simp only [hlt, ↓reduceIte]; exact measurable_pi_apply _
  exact h Finset.univ

private lemma monotone_pinVal {Q : Type*} [DecidableEq Q] (xQ : Q) (u : Q) :
    Monotone (fun z : PinCoord Q xQ → ℝ => pinVal xQ z u) := by
  intro z₁ z₂ hz
  unfold pinVal
  split_ifs with h
  · exact le_rfl
  · exact hz (some (some ⟨u, h⟩))

private lemma monotone_pinLowerY (y : P) (xQ : { u : P // u ≠ y }) :
    Monotone (pinLowerY y xQ) := by
  intro z₁ z₂ hz
  unfold pinLowerY
  have h : ∀ s : Finset { u : P // u ≠ y },
      Finset.fold max (z₁ (some none))
        (fun u => if u.1 < y then pinVal xQ z₁ u else z₁ (some none)) s ≤
      Finset.fold max (z₂ (some none))
        (fun u => if u.1 < y then pinVal xQ z₂ u else z₂ (some none)) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz (some none)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha]
      refine max_le_max ?_ ih
      split_ifs
      · exact monotone_pinVal xQ a hz
      · exact hz (some none)
  exact h Finset.univ

private lemma monotone_pinUpperY (y : P) (xQ : { u : P // u ≠ y }) :
    Monotone (pinUpperY y xQ) := by
  intro z₁ z₂ hz
  unfold pinUpperY
  have h : ∀ s : Finset { u : P // u ≠ y },
      Finset.fold min (z₁ none)
        (fun v => if y < v.1 then pinVal xQ z₁ v else z₁ none) s ≤
      Finset.fold min (z₂ none)
        (fun v => if y < v.1 then pinVal xQ z₂ v else z₂ none) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz none
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha]
      refine min_le_min ?_ ih
      split_ifs
      · exact monotone_pinVal xQ a hz
      · exact hz none
  exact h Finset.univ

private lemma pinLowerY_le_iff (y : P) (xQ : { u : P // u ≠ y })
    (z : PinCoord { u : P // u ≠ y } xQ → ℝ) (c : ℝ) :
    pinLowerY y xQ z ≤ c ↔
      z (some none) ≤ c ∧ ∀ u : { u : P // u ≠ y }, u.1 < y → pinVal xQ z u ≤ c := by
  unfold pinLowerY
  constructor
  · intro h
    have hnone : ∀ s : Finset { u : P // u ≠ y },
        z (some none) ≤ Finset.fold max (z (some none))
          (fun u => if u.1 < y then pinVal xQ z u else z (some none)) s := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    have hmem : ∀ (s : Finset { u : P // u ≠ y }) (u : { u : P // u ≠ y }),
        u ∈ s → u.1 < y → pinVal xQ z u ≤ Finset.fold max (z (some none))
          (fun u' => if u'.1 < y then pinVal xQ z u' else z (some none)) s := by
      intro s u hu hlt
      induction s using Finset.induction_on with
      | empty => cases hu
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp only [hlt, ↓reduceIte]; exact le_max_left _ _
        · exact (ih hu').trans (le_max_right _ _)
    exact ⟨(hnone Finset.univ).trans h, fun u hu => (hmem Finset.univ u (Finset.mem_univ u) hu).trans h⟩
  · rintro ⟨hnone, hlt⟩
    have h : ∀ s : Finset { u : P // u ≠ y },
        Finset.fold max (z (some none))
          (fun u => if u.1 < y then pinVal xQ z u else z (some none)) s ≤ c := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hnone
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine max_le ?_ ih
        split_ifs with h'
        · exact hlt a h'
        · exact hnone
    exact h Finset.univ

private lemma lt_pinUpperY_iff (y : P) (xQ : { u : P // u ≠ y })
    (z : PinCoord { u : P // u ≠ y } xQ → ℝ) (c : ℝ) :
    c < pinUpperY y xQ z ↔
      c < z none ∧ ∀ v : { u : P // u ≠ y }, y < v.1 → c < pinVal xQ z v := by
  unfold pinUpperY
  constructor
  · intro h
    have hnone : ∀ s : Finset { u : P // u ≠ y },
        Finset.fold min (z none)
          (fun v => if y < v.1 then pinVal xQ z v else z none) s ≤ z none := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih
    have hmem : ∀ (s : Finset { u : P // u ≠ y }) (v : { u : P // u ≠ y }),
        v ∈ s → y < v.1 → Finset.fold min (z none)
          (fun v' => if y < v'.1 then pinVal xQ z v' else z none) s ≤ pinVal xQ z v := by
      intro s v hv hlt
      induction s using Finset.induction_on with
      | empty => cases hv
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp only [hlt, ↓reduceIte]; exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hv')
    exact ⟨lt_of_lt_of_le h (hnone Finset.univ),
      fun v hv => lt_of_lt_of_le h (hmem Finset.univ v (Finset.mem_univ v) hv)⟩
  · rintro ⟨hnone, hlt⟩
    have h : ∀ s : Finset { u : P // u ≠ y },
        c < Finset.fold min (z none)
          (fun v => if y < v.1 then pinVal xQ z v else z none) s := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hnone
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine lt_min ?_ ih
        split_ifs with h'
        · exact hlt a h'
        · exact hnone
    exact h Finset.univ

private lemma le_pinUpperY_iff (y : P) (xQ : { u : P // u ≠ y })
    (z : PinCoord { u : P // u ≠ y } xQ → ℝ) (c : ℝ) :
    c ≤ pinUpperY y xQ z ↔
      c ≤ z none ∧ ∀ v : { u : P // u ≠ y }, y < v.1 → c ≤ pinVal xQ z v := by
  unfold pinUpperY
  constructor
  · intro h
    have hnone : ∀ s : Finset { u : P // u ≠ y },
        Finset.fold min (z none)
          (fun v => if y < v.1 then pinVal xQ z v else z none) s ≤ z none := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih
    have hmem : ∀ (s : Finset { u : P // u ≠ y }) (v : { u : P // u ≠ y }),
        v ∈ s → y < v.1 → Finset.fold min (z none)
          (fun v' => if y < v'.1 then pinVal xQ z v' else z none) s ≤ pinVal xQ z v := by
      intro s v hv hlt
      induction s using Finset.induction_on with
      | empty => cases hv
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp only [hlt, ↓reduceIte]; exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hv')
    exact ⟨le_trans h (hnone Finset.univ),
      fun v hv => le_trans h (hmem Finset.univ v (Finset.mem_univ v) hv)⟩
  · rintro ⟨hnone, hlt⟩
    have h : ∀ s : Finset { u : P // u ≠ y },
        c ≤ Finset.fold min (z none)
          (fun v => if y < v.1 then pinVal xQ z v else z none) s := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hnone
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine le_min ?_ ih
        split_ifs with h'
        · exact hlt a h'
        · exact hnone
    exact h Finset.univ

private lemma pinLowerY_le_pinUpperY_of_mem_pinnedCone (y : P)
    (xQ : { u : P // u ≠ y }) {z : PinCoord { u : P // u ≠ y } xQ → ℝ}
    (hz : z ∈ PinnedCone { u : P // u ≠ y } xQ) :
    pinLowerY y xQ z ≤ pinUpperY y xQ z := by
  have hlo : ∀ u : { u : P // u ≠ y }, z (some none) ≤ pinVal xQ z u := fun u => by
    unfold pinVal
    split_ifs with h
    · exact hz.1
    · exact (hz.2.2.1 ⟨u, h⟩).1
  have hhi : ∀ u : { u : P // u ≠ y }, pinVal xQ z u ≤ z none := fun u => by
    unfold pinVal
    split_ifs with h
    · exact hz.2.1
    · exact (hz.2.2.1 ⟨u, h⟩).2
  rw [le_pinUpperY_iff]
  constructor
  · rw [pinLowerY_le_iff]
    exact ⟨hz.1.trans hz.2.1, fun u _ => hhi u⟩
  · intro v hv
    rw [pinLowerY_le_iff]
    exact ⟨hlo v, fun u hu => hz.2.2.2 u v (Subtype.mk_le_mk.mpr (le_of_lt (lt_trans hu hv)))⟩

private lemma pinLowerY_pinnedMap (y : P) (xQ : { u : P // u ≠ y })
    (g : LinExt { u : P // u ≠ y }) {w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ}
    (hw : ∀ i, 0 < w i) :
    pinLowerY y xQ (pinnedMap xQ g w) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val < erasedPredRank y g), w i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val ≤ (g.1 xQ).val), w i) := by
  have hnone_val : pinnedMap xQ g w (some none) =
      - ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val ≤ (g.1 xQ).val), w i := by
    simp [pinnedMap, unpinToPin, unpinnedMap_some]
  have hpin_u : ∀ u : { u : P // u ≠ y },
      pinVal xQ (pinnedMap xQ g w) u =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val < rank g u), w i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val ≤ (g.1 xQ).val), w i) := fun u => by
    rw [pinVal_pinnedMap]
    refine congrArg (fun S => (∑ i ∈ S, w i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
        i.val ≤ (g.1 xQ).val), w i) ?_
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank, Nat.lt_succ_iff]
  apply le_antisymm
  · rw [pinLowerY_le_iff]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hnone_val]
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val < erasedPredRank y g), w i :=
        Finset.sum_nonneg fun i _ => le_of_lt (hw i)
      linarith
    · rw [hpin_u u]
      have hle : rank g u ≤ erasedPredRank y g := by
        unfold erasedPredRank
        have hmem : u ∈ Finset.univ.filter (fun u' : { u : P // u ≠ y } => u'.1 < y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have hne : (Finset.univ.filter (fun u' : { u : P // u ≠ y } => u'.1 < y)).Nonempty := ⟨u, hmem⟩
        simp only [hne, ↓reduceDIte]
        exact Finset.le_sup' (fun u' => rank g u') hmem
      have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val < rank g u) ⊆
          Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val < erasedPredRank y g) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (hw i))]
  · by_cases hne : (Finset.univ.filter (fun u : { u : P // u ≠ y } => u.1 < y)).Nonempty
    · obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun u => rank g u)
      have hu₀_lt : u₀.1 < y := (Finset.mem_filter.mp hu₀_mem).2
      have hpr_eq : erasedPredRank y g = rank g u₀ := by
        unfold erasedPredRank; simp only [hne, ↓reduceDIte]; exact hu₀_eq
      have hle := ((pinLowerY_le_iff y xQ (pinnedMap xQ g w)
        (pinLowerY y xQ (pinnedMap xQ g w))).mp le_rfl).2 u₀ hu₀_lt
      rw [hpin_u u₀, ← hpr_eq] at hle
      exact hle
    · have hpr0 : erasedPredRank y g = 0 := by
        unfold erasedPredRank; simp only [hne, ↓reduceDIte]
      have hle := ((pinLowerY_le_iff y xQ (pinnedMap xQ g w)
        (pinLowerY y xQ (pinnedMap xQ g w))).mp le_rfl).1
      rw [hnone_val] at hle
      rw [hpr0]
      have hemp : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < 0) = ∅ := by
        ext i; simp
      rw [hemp, Finset.sum_empty, zero_sub]
      exact hle

private lemma pinUpperY_pinnedMap (y : P) (xQ : { u : P // u ≠ y })
    (g : LinExt { u : P // u ≠ y }) {w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ}
    (hw : ∀ i, 0 < w i) :
    pinUpperY y xQ (pinnedMap xQ g w) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val < erasedSuccRank y g), w i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val ≤ (g.1 xQ).val), w i) := by
  have hnone_val : pinnedMap xQ g w none =
      (∑ i : Fin (Fintype.card { u : P // u ≠ y } + 1), w i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val ≤ (g.1 xQ).val), w i) := by
    simp [pinnedMap, unpinToPin, unpinnedMap_none, unpinnedMap_some]
  have hpin_v : ∀ v : { u : P // u ≠ y },
      pinVal xQ (pinnedMap xQ g w) v =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val < rank g v), w i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val ≤ (g.1 xQ).val), w i) := fun v => by
    rw [pinVal_pinnedMap]
    refine congrArg (fun S => (∑ i ∈ S, w i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
        i.val ≤ (g.1 xQ).val), w i) ?_
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank, Nat.lt_succ_iff]
  apply le_antisymm
  · by_cases hne : (Finset.univ.filter (fun v : { u : P // u ≠ y } => y < v.1)).Nonempty
    · obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun v => rank g v)
      have hv₀_gt : y < v₀.1 := (Finset.mem_filter.mp hv₀_mem).2
      have hsr_eq : erasedSuccRank y g = rank g v₀ := by
        unfold erasedSuccRank; simp only [hne, ↓reduceDIte]; exact hv₀_eq
      have hle := ((le_pinUpperY_iff y xQ (pinnedMap xQ g w)
        (pinUpperY y xQ (pinnedMap xQ g w))).mp le_rfl).2 v₀ hv₀_gt
      rw [hpin_v v₀, ← hsr_eq] at hle
      exact hle
    · have hsr_top : erasedSuccRank y g = Fintype.card { u : P // u ≠ y } + 1 := by
        unfold erasedSuccRank; simp only [hne, ↓reduceDIte]
        exact (card_subtype_ne y).symm
      have hle := ((le_pinUpperY_iff y xQ (pinnedMap xQ g w)
        (pinUpperY y xQ (pinnedMap xQ g w))).mp le_rfl).1
      rw [hnone_val] at hle
      rw [hsr_top]
      have hall : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val < Fintype.card { u : P // u ≠ y } + 1) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
      rw [hall]
      exact hle
  · rw [le_pinUpperY_iff]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hnone_val]
      have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          i.val < erasedSuccRank y g) ⊆ Finset.univ := Finset.subset_univ _
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (hw i))]
    · rw [hpin_v v]
      have hle : erasedSuccRank y g ≤ rank g v := by
        unfold erasedSuccRank
        have hmem : v ∈ Finset.univ.filter (fun v' : { u : P // u ≠ y } => y < v'.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        have hne : (Finset.univ.filter (fun v' : { u : P // u ≠ y } => y < v'.1)).Nonempty := ⟨v, hmem⟩
        simp only [hne, ↓reduceDIte]
        exact Finset.inf'_le (fun v' => rank g v') hmem
      have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val < erasedSuccRank y g) ⊆
          Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
            i.val < rank g v) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (hw i))]

/-- Helper: cardinality of `{i : Fin m | a ≤ i.val ∧ i.val < b}` when `a ≤ b ≤ m`. -/
private lemma card_filter_fin_Ico {m a b : ℕ} (_hab : a ≤ b) (hbm : b ≤ m) :
    (Finset.univ.filter (fun i : Fin m => a ≤ i.val ∧ i.val < b)).card = b - a := by
  have hcard : (Finset.univ.filter (fun i : Fin m => a ≤ i.val ∧ i.val < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hbm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
  rw [hcard, Nat.card_Ico]

private lemma lem_pin_fkg_slab (y : P) (xQ : { u : P // u ≠ y })
    {c₀ M1 ML : ℝ} (hc0_nn : 0 ≤ c₀) (hM1_pos : 0 < M1) (hc0_eq : c₀ * M1 = ML)
    (hI_mid_1 : ∫⁻ z, {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z}.indicator (fun _ => 1) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume = ENNReal.ofReal M1)
    (hI_mid_L : ∫⁻ z, {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume = ENNReal.ofReal ML)
    {a d : ℝ} (ha : 0 ≤ a) (had : a < d) :
    ENNReal.ofReal c₀ *
      (∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator (fun _ => 1) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≤
    ∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator
      (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
  classical
  have hU_m : Measurable (pinLowerY y xQ) := measurable_pinLowerY y xQ
  have hL_m : Measurable (pinUpperY y xQ) := measurable_pinUpperY y xQ
  have hρ_m : Measurable (pinnedDensity { u : P // u ≠ y } xQ) := measurable_pinnedDensity { u : P // u ≠ y } xQ
  have hd_pos : 0 < d := lt_of_le_of_lt ha had
  let Λ : Set (PinCoord { u : P // u ≠ y } xQ → ℝ) := {z | 0 < pinUpperY y xQ z ∧ pinLowerY y xQ z ≤ d}
  have hΛ_m : MeasurableSet Λ :=
    (measurableSet_lt measurable_const hL_m).inter (measurableSet_le hU_m measurable_const)
  let ρΛ : (PinCoord { u : P // u ≠ y } xQ → ℝ) → ℝ≥0∞ := fun z => Λ.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z
  have hρΛ_m : Measurable ρΛ := (measurable_const.indicator hΛ_m).mul hρ_m
  have hΛ_sub : ∀ z₁ z₂ : PinCoord { u : P // u ≠ y } xQ → ℝ, z₁ ∈ Λ → z₂ ∈ Λ →
      (z₁ ⊓ z₂) ∈ Λ ∧ (z₁ ⊔ z₂) ∈ Λ := by
    intro z₁ z₂ h1' h2'
    have hL1 := (lt_pinUpperY_iff y xQ z₁ 0).mp h1'.1
    have hL2 := (lt_pinUpperY_iff y xQ z₂ 0).mp h2'.1
    have hU1 := (pinLowerY_le_iff y xQ z₁ d).mp h1'.2
    have hU2 := (pinLowerY_le_iff y xQ z₂ d).mp h2'.2
    have hpin_inf : ∀ u : { u : P // u ≠ y }, pinVal xQ (z₁ ⊓ z₂) u = min (pinVal xQ z₁ u) (pinVal xQ z₂ u) := by
      intro u; unfold pinVal; split_ifs <;> simp
    have hpin_sup : ∀ u : { u : P // u ≠ y }, pinVal xQ (z₁ ⊔ z₂) u = max (pinVal xQ z₁ u) (pinVal xQ z₂ u) := by
      intro u; unfold pinVal; split_ifs <;> simp
    refine ⟨⟨(lt_pinUpperY_iff y xQ (z₁ ⊓ z₂) 0).mpr ⟨lt_min hL1.1 hL2.1, fun v hv => by
          rw [hpin_inf]; exact lt_min (hL1.2 v hv) (hL2.2 v hv)⟩,
        (pinLowerY_le_iff y xQ (z₁ ⊓ z₂) d).mpr ⟨min_le_of_left_le hU1.1, fun u hu => by
          rw [hpin_inf]; exact min_le_of_left_le (hU1.2 u hu)⟩⟩,
      ⟨(lt_pinUpperY_iff y xQ (z₁ ⊔ z₂) 0).mpr ⟨lt_max_of_lt_left hL1.1, fun v hv => by
          rw [hpin_sup]; exact lt_max_of_lt_left (hL1.2 v hv)⟩,
        (pinLowerY_le_iff y xQ (z₁ ⊔ z₂) d).mpr ⟨max_le hU1.1 hU2.1, fun u hu => by
          rw [hpin_sup]; exact max_le (hU1.2 u hu) (hU2.2 u hu)⟩⟩⟩
  have hρΛ_lsm : ∀ z₁ z₂ : PinCoord { u : P // u ≠ y } xQ → ℝ,
      ρΛ z₁ * ρΛ z₂ ≤ ρΛ (z₁ ⊓ z₂) * ρΛ (z₁ ⊔ z₂) := by
    intro z₁ z₂
    by_cases h1' : z₁ ∈ Λ <;> by_cases h2' : z₂ ∈ Λ
    · have hboth := hΛ_sub z₁ z₂ h1' h2'
      simp only [ρΛ, Set.indicator_of_mem h1', Set.indicator_of_mem h2',
        Set.indicator_of_mem hboth.1, Set.indicator_of_mem hboth.2, one_mul]
      exact pinnedDensity_logSupermodular xQ z₁ z₂
    · simp [ρΛ, Set.indicator_of_notMem h2']
    · simp [ρΛ, Set.indicator_of_notMem h1']
    · simp [ρΛ, Set.indicator_of_notMem h1']
  let fL : (PinCoord { u : P // u ≠ y } xQ → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (pinUpperY y xQ z)
  let g1 : (PinCoord { u : P // u ≠ y } xQ → ℝ) → ℝ≥0∞ := {z | a < pinLowerY y xQ z}.indicator (fun _ => 1)
  let g2 : (PinCoord { u : P // u ≠ y } xQ → ℝ) → ℝ≥0∞ := {z | pinLowerY y xQ z < 0}.indicator (fun _ => 1)
  have hfL_m : Measurable fL := ENNReal.measurable_ofReal.comp hL_m
  have hg1_m : Measurable g1 := measurable_const.indicator (measurableSet_lt measurable_const hU_m)
  have hg2_m : Measurable g2 := measurable_const.indicator (measurableSet_lt hU_m measurable_const)
  have hfL_mono : Monotone fL := fun _ _ hz => ENNReal.ofReal_le_ofReal (monotone_pinUpperY y xQ hz)
  have hg1_mono : Monotone g1 := fun z₁ z₂ hz => by
    by_cases h : a < pinLowerY y xQ z₁
    · have h2' : a < pinLowerY y xQ z₂ := lt_of_lt_of_le h (monotone_pinLowerY y xQ hz)
      simp [g1, h, h2']
    · simp [g1, h]
  have hg2_anti : Antitone g2 := fun z₁ z₂ hz => by
    by_cases h : pinLowerY y xQ z₂ < 0
    · have h1' : pinLowerY y xQ z₁ < 0 := lt_of_le_of_lt (monotone_pinLowerY y xQ hz) h
      simp [g2, h, h1']
    · simp [g2, h]
  have hfkg1 := fkg_ennreal_fintype hρΛ_m hfL_m hg1_m hρΛ_lsm hfL_mono hg1_mono
  have hfkg2 := fkg_ennreal_anti_fintype hρΛ_m hfL_m hg2_m hρΛ_lsm hfL_mono hg2_anti
  have hS_rew_1 : ∫⁻ z, g1 z * ρΛ z ∂volume =
      ∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator (fun _ => 1) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    refine lintegral_congr fun z => ?_
    by_cases hcone : z ∈ PinnedCone { u : P // u ≠ y } xQ
    · have hUL := pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hcone
      by_cases hS : a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d
      · have hLpos : 0 < pinUpperY y xQ z := lt_of_le_of_lt ha (lt_of_lt_of_le hS.1 hUL)
        have hm1 : z ∈ {z | a < pinLowerY y xQ z} := hS.1
        have hmΛ : z ∈ Λ := ⟨hLpos, hS.2⟩
        have hmS : z ∈ {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d} := hS
        simp [g1, ρΛ, Set.indicator_of_mem hm1, Set.indicator_of_mem hmΛ, Set.indicator_of_mem hmS]
      · have hmS : z ∉ {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d} := hS
        by_cases ha' : a < pinLowerY y xQ z
        · have hnd : ¬ pinLowerY y xQ z ≤ d := fun h => hS ⟨ha', h⟩
          have hmΛ : z ∉ Λ := fun h => hnd h.2
          simp [g1, ρΛ, Set.indicator_of_notMem hmΛ, Set.indicator_of_notMem hmS]
        · have hm1 : z ∉ {z | a < pinLowerY y xQ z} := ha'
          simp [g1, ρΛ, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hmS]
    · simp [ρΛ, pinnedDensity, Set.indicator_of_notMem hcone]
  have hS_rew_L : ∫⁻ z, fL z * g1 z * ρΛ z ∂volume =
      ∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    refine lintegral_congr fun z => ?_
    by_cases hcone : z ∈ PinnedCone { u : P // u ≠ y } xQ
    · have hUL := pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hcone
      by_cases hS : a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d
      · have hLpos : 0 < pinUpperY y xQ z := lt_of_le_of_lt ha (lt_of_lt_of_le hS.1 hUL)
        have hm1 : z ∈ {z | a < pinLowerY y xQ z} := hS.1
        have hmΛ : z ∈ Λ := ⟨hLpos, hS.2⟩
        have hmS : z ∈ {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d} := hS
        simp [fL, g1, ρΛ, Set.indicator_of_mem hm1, Set.indicator_of_mem hmΛ, Set.indicator_of_mem hmS]
      · have hmS : z ∉ {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d} := hS
        by_cases ha' : a < pinLowerY y xQ z
        · have hnd : ¬ pinLowerY y xQ z ≤ d := fun h => hS ⟨ha', h⟩
          have hmΛ : z ∉ Λ := fun h => hnd h.2
          simp [fL, g1, ρΛ, Set.indicator_of_notMem hmΛ, Set.indicator_of_notMem hmS]
        · have hm1 : z ∉ {z | a < pinLowerY y xQ z} := ha'
          simp [fL, g1, ρΛ, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hmS]
    · simp [ρΛ, pinnedDensity, Set.indicator_of_notMem hcone]
  have hM_rew_1 : ∫⁻ z, g2 z * ρΛ z ∂volume =
      ∫⁻ z, {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z}.indicator (fun _ => 1) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    refine lintegral_congr fun z => ?_
    by_cases hm : pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z
    · have hm2 : z ∈ {z | pinLowerY y xQ z < 0} := hm.1
      have hmΛ : z ∈ Λ := ⟨hm.2, le_of_lt (lt_trans hm.1 hd_pos)⟩
      have hmA : z ∈ {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z} := hm
      simp [g2, ρΛ, Set.indicator_of_mem hm2, Set.indicator_of_mem hmΛ, Set.indicator_of_mem hmA]
    · have hmA : z ∉ {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z} := hm
      by_cases hu : pinLowerY y xQ z < 0
      · have hnl : ¬ 0 < pinUpperY y xQ z := fun h => hm ⟨hu, h⟩
        have hmΛ : z ∉ Λ := fun h => hnl h.1
        simp [g2, ρΛ, Set.indicator_of_notMem hmΛ, Set.indicator_of_notMem hmA]
      · have hm2 : z ∉ {z | pinLowerY y xQ z < 0} := hu
        simp [g2, ρΛ, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hmA]
  have hM_rew_L : ∫⁻ z, fL z * g2 z * ρΛ z ∂volume =
      ∫⁻ z, {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    refine lintegral_congr fun z => ?_
    by_cases hm : pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z
    · have hm2 : z ∈ {z | pinLowerY y xQ z < 0} := hm.1
      have hmΛ : z ∈ Λ := ⟨hm.2, le_of_lt (lt_trans hm.1 hd_pos)⟩
      have hmA : z ∈ {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z} := hm
      simp [fL, g2, ρΛ, Set.indicator_of_mem hm2, Set.indicator_of_mem hmΛ, Set.indicator_of_mem hmA]
    · have hmA : z ∉ {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z} := hm
      by_cases hu : pinLowerY y xQ z < 0
      · have hnl : ¬ 0 < pinUpperY y xQ z := fun h => hm ⟨hu, h⟩
        have hmΛ : z ∉ Λ := fun h => hnl h.1
        simp [fL, g2, ρΛ, Set.indicator_of_notMem hmΛ, Set.indicator_of_notMem hmA]
      · have hm2 : z ∉ {z | pinLowerY y xQ z < 0} := hu
        simp [fL, g2, ρΛ, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hmA]
  rw [hS_rew_1, hS_rew_L] at hfkg1
  rw [hM_rew_1, hM_rew_L, hI_mid_1, hI_mid_L] at hfkg2
  have hρΛ_le : ∫⁻ z, ρΛ z ∂volume ≤ (linExtCard { u : P // u ≠ y } : ℝ≥0∞) := by
    rw [← lintegral_pinnedDensity xQ]
    refine lintegral_mono fun z => ?_
    by_cases h : z ∈ Λ <;> simp [ρΛ, h]
  have hρΛ_lt_top : ∫⁻ z, ρΛ z ∂volume < ⊤ := lt_of_le_of_lt hρΛ_le (ENNReal.natCast_lt_top _)
  have hρΛ_pos : 0 < ∫⁻ z, ρΛ z ∂volume := by
    have hle : ENNReal.ofReal M1 ≤ ∫⁻ z, ρΛ z ∂volume := by
      rw [← hI_mid_1, ← hM_rew_1]
      refine lintegral_mono fun z => ?_
      by_cases h : pinLowerY y xQ z < 0 <;> simp [g2, h]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hM1_pos) hle
  set I_S1 := ∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator (fun _ => 1) z *
    pinnedDensity { u : P // u ≠ y } xQ z ∂volume
  set I_SL := ∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator
    (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume
  set I_Λ1 := ∫⁻ z, ρΛ z ∂volume
  set I_ΛL := ∫⁻ z, fL z * ρΛ z ∂volume
  have hM1_pos' : (0 : ℝ≥0∞) < ENNReal.ofReal M1 := ENNReal.ofReal_pos.mpr hM1_pos
  have hc0_mul : ENNReal.ofReal c₀ * ENNReal.ofReal M1 = ENNReal.ofReal ML := by
    rw [← ENNReal.ofReal_mul hc0_nn, hc0_eq]
  have hcross : (I_Λ1 * ENNReal.ofReal M1) * (ENNReal.ofReal c₀ * I_S1) ≤
      (I_Λ1 * ENNReal.ofReal M1) * I_SL := by
    calc (I_Λ1 * ENNReal.ofReal M1) * (ENNReal.ofReal c₀ * I_S1)
        = (ENNReal.ofReal c₀ * ENNReal.ofReal M1) * I_Λ1 * I_S1 := by ring
      _ = (ENNReal.ofReal ML * I_Λ1) * I_S1 := by rw [hc0_mul]
      _ ≤ (ENNReal.ofReal M1 * I_ΛL) * I_S1 := mul_le_mul_of_nonneg_right hfkg2 zero_le
      _ = ENNReal.ofReal M1 * (I_ΛL * I_S1) := by ring
      _ ≤ ENNReal.ofReal M1 * (I_Λ1 * I_SL) := mul_le_mul_of_nonneg_left hfkg1 zero_le
      _ = (I_Λ1 * ENNReal.ofReal M1) * I_SL := by ring
  have hIM_ne0 : I_Λ1 * ENNReal.ofReal M1 ≠ 0 := (ENNReal.mul_pos hρΛ_pos.ne' hM1_pos'.ne').ne'
  have hIM_ne_top : I_Λ1 * ENNReal.ofReal M1 ≠ ⊤ :=
    ENNReal.mul_ne_top hρΛ_lt_top.ne ENNReal.ofReal_ne_top
  calc ENNReal.ofReal c₀ * I_S1
      = (I_Λ1 * ENNReal.ofReal M1)⁻¹ * ((I_Λ1 * ENNReal.ofReal M1) * (ENNReal.ofReal c₀ * I_S1)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hIM_ne0 hIM_ne_top, one_mul]
    _ ≤ (I_Λ1 * ENNReal.ofReal M1)⁻¹ * ((I_Λ1 * ENNReal.ofReal M1) * I_SL) :=
        mul_le_mul_of_nonneg_left hcross zero_le
    _ = I_SL := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hIM_ne0 hIM_ne_top, one_mul]

private lemma lem_pin_slab_core (y : P) (xQ : { u : P // u ≠ y })
    {c₀ a δ : ℝ} (hc0_nn : 0 ≤ c₀) (ha_nn : 0 ≤ a) (hδ : 0 < δ)
    (hI_L_all_lt_top : ∫⁻ z, {z | 0 < pinUpperY y xQ z}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤)
    (hI_L2_all_lt_top : ∫⁻ z, {z | 0 < pinUpperY y xQ z}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤)
    (hslab_fkg :
      ENNReal.ofReal c₀ *
        (∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ a + δ}.indicator (fun _ => 1) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≤
      ∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ a + δ}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume) :
    let S : Set (PinCoord { u : P // u ≠ y } xQ → ℝ) :=
      {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ a + δ}
    ∫⁻ z, S.indicator (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) *
        (pinUpperY y xQ z - pinLowerY y xQ z))) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≤
      (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
      ENNReal.ofReal (2 * δ) *
        (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
      ENNReal.ofReal δ *
        (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
  classical
  intro S
  have hU_m : Measurable (pinLowerY y xQ) := measurable_pinLowerY y xQ
  have hL_m : Measurable (pinUpperY y xQ) := measurable_pinUpperY y xQ
  have hρ_m : Measurable (pinnedDensity { u : P // u ≠ y } xQ) := measurable_pinnedDensity { u : P // u ≠ y } xQ
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const hU_m).inter (measurableSet_le hU_m measurable_const)
  have hm_1 : Measurable (fun z => S.indicator (fun _ => (1 : ℝ≥0∞)) z * pinnedDensity { u : P // u ≠ y } xQ z) :=
    (measurable_const.indicator hS_m).mul hρ_m
  have hm_L : Measurable (fun z => S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z) :=
    ((ENNReal.measurable_ofReal.comp hL_m).indicator hS_m).mul hρ_m
  have hm_L2 : Measurable (fun z => S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
      pinnedDensity { u : P // u ≠ y } xQ z) :=
    ((ENNReal.measurable_ofReal.comp (hL_m.pow_const 2)).indicator hS_m).mul hρ_m
  have hm_La : Measurable (fun z => S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z *
      pinnedDensity { u : P // u ≠ y } xQ z) :=
    ((ENNReal.measurable_ofReal.comp (hL_m.sub measurable_const)).indicator hS_m).mul hρ_m
  have hm_L2a : Measurable (fun z => S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - a ^ 2)) z *
      pinnedDensity { u : P // u ≠ y } xQ z) :=
    ((ENNReal.measurable_ofReal.comp ((hL_m.pow_const 2).sub measurable_const)).indicator hS_m).mul hρ_m
  have hm_LU : Measurable (fun z => S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z) :=
    ((ENNReal.measurable_ofReal.comp (hL_m.sub hU_m)).indicator hS_m).mul hρ_m
  have hm_U : Measurable (fun z => S.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z) :=
    ((ENNReal.measurable_ofReal.comp hU_m).indicator hS_m).mul hρ_m
  have hm_L2U2 : Measurable (fun z => S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
      pinnedDensity { u : P // u ≠ y } xQ z) :=
    ((ENNReal.measurable_ofReal.comp ((hL_m.pow_const 2).sub (hU_m.pow_const 2))).indicator hS_m).mul hρ_m
  have hS_sub_Lpos : ∀ z ∈ PinnedCone { u : P // u ≠ y } xQ, z ∈ S → 0 < pinUpperY y xQ z := fun z hz hS =>
    lt_of_le_of_lt ha_nn (lt_of_lt_of_le hS.1 (pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hz))
  have hμ_lt_top : ∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤ := by
    refine lt_of_le_of_lt (b := (linExtCard { u : P // u ≠ y } : ℝ≥0∞)) ?_ (ENNReal.natCast_lt_top _)
    rw [← lintegral_pinnedDensity xQ]
    refine lintegral_mono fun z => ?_
    by_cases h : z ∈ S <;> simp [h]
  have hIL_lt_top : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ hI_L_all_lt_top
    refine lintegral_mono fun z => ?_
    by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
    · by_cases h : z ∈ S
      · have hLp : z ∈ {z | 0 < pinUpperY y xQ z} := hS_sub_Lpos z hc h
        simp [Set.indicator_of_mem h, Set.indicator_of_mem hLp]
      · simp [Set.indicator_of_notMem h]
    · simp [pinnedDensity, Set.indicator_of_notMem hc]
  have hIL2_lt_top : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ hI_L2_all_lt_top
    refine lintegral_mono fun z => ?_
    by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
    · by_cases h : z ∈ S
      · have hLp : z ∈ {z | 0 < pinUpperY y xQ z} := hS_sub_Lpos z hc h
        simp [Set.indicator_of_mem h, Set.indicator_of_mem hLp]
      · simp [Set.indicator_of_notMem h]
    · simp [pinnedDensity, Set.indicator_of_notMem hc]
  have hcore :
      ENNReal.ofReal (c₀ + a) *
        (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≤
      ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - a ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    set μS := (∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume).toReal
    set IL := (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume).toReal
    set IL2 := (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume).toReal
    have hIL_ge_a : ENNReal.ofReal a *
        (∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≤
        ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
      rw [← lintegral_const_mul _ hm_1]
      refine lintegral_mono fun z => ?_
      by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
      · by_cases h : z ∈ S
        · have haL : a ≤ pinUpperY y xQ z :=
            le_trans h.1.le (pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hc)
          simp only [Set.indicator_of_mem h, one_mul]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal haL) zero_le
        · simp [Set.indicator_of_notMem h]
      · simp [pinnedDensity, Set.indicator_of_notMem hc]
    have hIL_sub : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume = ENNReal.ofReal (IL - a * μS) := by
      have hadd :
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
            ENNReal.ofReal a *
              (∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) =
          ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
        rw [← lintegral_const_mul _ hm_1, ← lintegral_add_left hm_La]
        refine lintegral_congr fun z => ?_
        by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
        · by_cases h : z ∈ S
          · have haL : a ≤ pinUpperY y xQ z :=
              le_trans h.1.le (pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hc)
            simp only [Set.indicator_of_mem h, one_mul]
            rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr haL) ha_nn, sub_add_cancel]
          · simp [Set.indicator_of_notMem h]
        · simp [pinnedDensity, Set.indicator_of_notMem hc]
      have hfin1 : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≠ ⊤ := by
        intro htop; rw [htop, top_add] at hadd; exact hIL_lt_top.ne hadd.symm
      have hfin2 : ENNReal.ofReal a *
          (∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_lt_top.ne
      have htoR := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_nn] at htoR
      rw [← ENNReal.ofReal_toReal hfin1]
      congr 1; linarith
    have hIL2_sub : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - a ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume = ENNReal.ofReal (IL2 - a ^ 2 * μS) := by
      have hadd :
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - a ^ 2)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
            ENNReal.ofReal (a ^ 2) *
              (∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) =
          ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
        rw [← lintegral_const_mul _ hm_1, ← lintegral_add_left hm_L2a]
        refine lintegral_congr fun z => ?_
        by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
        · by_cases h : z ∈ S
          · have haL : a ≤ pinUpperY y xQ z :=
              le_trans h.1.le (pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hc)
            have haL2 : a ^ 2 ≤ pinUpperY y xQ z ^ 2 := by nlinarith
            simp only [Set.indicator_of_mem h, one_mul]
            rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr haL2) (sq_nonneg a), sub_add_cancel]
          · simp [Set.indicator_of_notMem h]
        · simp [pinnedDensity, Set.indicator_of_notMem hc]
      have hfin1 : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - a ^ 2)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≠ ⊤ := by
        intro htop; rw [htop, top_add] at hadd; exact hIL2_lt_top.ne hadd.symm
      have hfin2 : ENNReal.ofReal (a ^ 2) *
          (∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_lt_top.ne
      have htoR := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg a)] at htoR
      rw [← ENNReal.ofReal_toReal hfin1]
      congr 1; linarith
    rw [hIL_sub, hIL2_sub, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hμ0 : μS = 0
    · have hμE0 : ∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hμ0 |>.resolve_right hμ_lt_top.ne
      have hILE0 : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume = 0 := by
        have hle : ∀ M : ℕ,
            ∫⁻ z, S.indicator (fun z => min (ENNReal.ofReal (pinUpperY y xQ z)) M) z *
              pinnedDensity { u : P // u ≠ y } xQ z ∂volume = 0 := by
          intro M
          refine le_antisymm ?_ bot_le
          calc ∫⁻ z, S.indicator (fun z => min (ENNReal.ofReal (pinUpperY y xQ z)) M) z *
                pinnedDensity { u : P // u ≠ y } xQ z ∂volume
              ≤ ∫⁻ z, (M : ℝ≥0∞) * (S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z) ∂volume := by
                refine lintegral_mono fun z => ?_
                by_cases h : z ∈ S
                · simp only [Set.indicator_of_mem h, one_mul]
                  gcongr
                  exact min_le_right _ _
                · simp [Set.indicator_of_notMem h]
            _ = (M : ℝ≥0∞) * ∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume :=
                lintegral_const_mul _ hm_1
            _ = 0 := by rw [hμE0, mul_zero]
        have hsup : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
              pinnedDensity { u : P // u ≠ y } xQ z ∂volume =
            ⨆ M : ℕ, ∫⁻ z, S.indicator (fun z => min (ENNReal.ofReal (pinUpperY y xQ z)) M) z *
              pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
          rw [← lintegral_iSup]
          · refine lintegral_congr fun z => ?_
            by_cases h : z ∈ S
            · simp only [Set.indicator_of_mem h, ← ENNReal.iSup_mul]
              congr 1
              refine le_antisymm ?_ (iSup_le fun _ => min_le_left _ _)
              obtain ⟨M, hM⟩ := exists_nat_gt (pinUpperY y xQ z)
              refine le_trans ?_ (le_iSup (fun n : ℕ => min (ENNReal.ofReal (pinUpperY y xQ z)) n) M)
              rw [min_eq_left]
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal hM.le
            · simp [Set.indicator_of_notMem h]
          · intro M
            exact (((ENNReal.measurable_ofReal.comp hL_m).min measurable_const).indicator hS_m).mul hρ_m
          · intro M₁ M₂ hM z
            by_cases h : z ∈ S
            · simp only [Set.indicator_of_mem h]
              exact mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hM)) zero_le
            · simp [Set.indicator_of_notMem h]
        rw [hsup]; simp [hle]
      have hIL0 : IL = 0 := by dsimp only [IL]; rw [hILE0]; simp
      have hIL2_nn : 0 ≤ IL2 := ENNReal.toReal_nonneg
      rw [hμ0, hIL0]; nlinarith
    · have hμ_pos : 0 < μS := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
      set m_S : ℝ := IL / μS
      have hmS_nn : 0 ≤ m_S := div_nonneg ENNReal.toReal_nonneg hμ_pos.le
      have hcs_enn :
          ENNReal.ofReal (2 * m_S) *
            (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
              pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≤
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
            ENNReal.ofReal (m_S ^ 2) *
              (∫⁻ z, S.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
        rw [← lintegral_const_mul _ hm_L, ← lintegral_const_mul _ hm_1, ← lintegral_add_left hm_L2]
        refine lintegral_mono fun z => ?_
        by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
        · by_cases h : z ∈ S
          · have hL_nn : 0 ≤ pinUpperY y xQ z := le_of_lt (hS_sub_Lpos z hc h)
            simp only [Set.indicator_of_mem h, one_mul]
            rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by linarith),
              ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (pinUpperY y xQ z - m_S)])) zero_le
          · simp [Set.indicator_of_notMem h]
        · simp [pinnedDensity, Set.indicator_of_notMem hc]
      have hcs_r := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hIL2_lt_top.ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_lt_top.ne⟩) hcs_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_add hIL2_lt_top.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_lt_top.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg m_S)] at hcs_r
      have hIL_eq : IL = m_S * μS := (div_mul_cancel₀ IL hμ_pos.ne').symm
      have hIL2_ge : m_S ^ 2 * μS ≤ IL2 := by
        change 2 * m_S * IL ≤ IL2 + m_S ^ 2 * μS at hcs_r
        rw [hIL_eq] at hcs_r; nlinarith
      have hmS_ge_a : a ≤ m_S := by
        have hr := ENNReal.toReal_mono hIL_lt_top.ne hIL_ge_a
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_nn] at hr
        change a * μS ≤ IL at hr
        rw [hIL_eq] at hr; nlinarith
      have hmS_ge_c0 : c₀ ≤ m_S := by
        have hr := ENNReal.toReal_mono hIL_lt_top.ne hslab_fkg
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0_nn] at hr
        change c₀ * μS ≤ IL at hr
        rw [hIL_eq] at hr; nlinarith
      rw [hIL_eq]
      have h1' : (c₀ + a) * (m_S - a) ≤ m_S ^ 2 - a ^ 2 := by nlinarith
      have h2' : (c₀ + a) * (m_S - a) * μS ≤ (m_S ^ 2 - a ^ 2) * μS :=
        mul_le_mul_of_nonneg_right h1' hμ_pos.le
      nlinarith
  have hcmp1 :
      ∫⁻ z, S.indicator (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) *
          (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≤
      ENNReal.ofReal (c₀ + a) *
        (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
      ENNReal.ofReal δ *
        (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
    have hm_cLa : Measurable (fun z => ENNReal.ofReal (c₀ + a) *
        (S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z * pinnedDensity { u : P // u ≠ y } xQ z)) :=
      measurable_const.mul hm_La
    rw [← lintegral_const_mul _ hm_La, ← lintegral_const_mul _ hm_LU, ← lintegral_add_left hm_cLa]
    refine lintegral_mono fun z => ?_
    by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
    · by_cases h : z ∈ S
      · have hUL := pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hc
        have hU_lo : a < pinLowerY y xQ z := h.1
        have hU_hi : pinLowerY y xQ z ≤ a + δ := h.2
        simp only [Set.indicator_of_mem h]
        rw [← mul_assoc, ← mul_assoc, ← add_mul,
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hδ.le,
          ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hδ.le (by linarith))]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        nlinarith
      · simp [Set.indicator_of_notMem h]
    · simp [pinnedDensity, Set.indicator_of_notMem hc]
  have hcmp2 :
      ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - a ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≤
      (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
      ENNReal.ofReal (2 * δ) *
        (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
    rw [← lintegral_const_mul _ hm_U, ← lintegral_add_left hm_L2U2]
    refine lintegral_mono fun z => ?_
    by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
    · by_cases h : z ∈ S
      · have hUL := pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hc
        have hU_lo : a < pinLowerY y xQ z := h.1
        have hU_hi : pinLowerY y xQ z ≤ a + δ := h.2
        simp only [Set.indicator_of_mem h]
        rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        nlinarith
      · simp [Set.indicator_of_notMem h]
    · simp [pinnedDensity, Set.indicator_of_notMem hc]
  calc ∫⁻ z, S.indicator (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) *
          (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume
      ≤ ENNReal.ofReal (c₀ + a) *
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - a)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
        ENNReal.ofReal δ *
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := hcmp1
    _ ≤ (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - a ^ 2)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
        ENNReal.ofReal δ *
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := add_le_add hcore le_rfl
    _ ≤ ((∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
        ENNReal.ofReal (2 * δ) *
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume)) +
        ENNReal.ofReal δ *
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := add_le_add hcmp2 le_rfl

private lemma lem_pin_slab_bound (y : P) (xQ : { u : P // u ≠ y })
    {c₀ : ℝ} (hc0_nn : 0 ≤ c₀)
    (hI_L_all_lt_top : ∫⁻ z, {z | 0 < pinUpperY y xQ z}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤)
    (hI_L2_all_lt_top : ∫⁻ z, {z | 0 < pinUpperY y xQ z}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤)
    (hslab_fkg : ∀ {a d : ℝ}, 0 ≤ a → a < d →
      ENNReal.ofReal c₀ *
        (∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator (fun _ => 1) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≤
      ∫⁻ z, {z | a < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ d}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
        (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) * (pinUpperY y xQ z - pinLowerY y xQ z))) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≤
    (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
      ENNReal.ofReal (2 * δ) *
        (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
          (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
      ENNReal.ofReal δ *
        (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
          (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
  classical
  have hU_m : Measurable (pinLowerY y xQ) := measurable_pinLowerY y xQ
  have hL_m : Measurable (pinUpperY y xQ) := measurable_pinUpperY y xQ
  have hρ_m : Measurable (pinnedDensity { u : P // u ≠ y } xQ) := measurable_pinnedDensity { u : P // u ≠ y } xQ
  have hslab_k : ∀ k : ℕ,
      let S : Set (PinCoord { u : P // u ≠ y } xQ → ℝ) :=
        {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ}
      ∫⁻ z, S.indicator (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) *
          (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≤
        (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
        ENNReal.ofReal (2 * δ) *
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
        ENNReal.ofReal δ *
          (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
    intro k
    have ha_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
    have hrew : ((k : ℝ) + 1) * δ = (k : ℝ) * δ + δ := by ring
    have hcore := lem_pin_slab_core y xQ hc0_nn ha_nn hδ hI_L_all_lt_top hI_L2_all_lt_top
      (hslab_fkg ha_nn (by linarith))
    simpa only [hrew] using hcore
  have hsum_N : ∀ N : ℕ,
      ∫⁻ z, {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ}.indicator
          (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) *
            (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≤
        (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
          (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
        ENNReal.ofReal (2 * δ) *
          (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
            (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
        ENNReal.ofReal δ *
          (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
            (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
    intro N
    have hpart : ∀ (F : (PinCoord { u : P // u ≠ y } xQ → ℝ) → ℝ≥0∞), Measurable F →
        ∫⁻ z, {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ}.indicator F z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume =
          ∑ k ∈ Finset.range N,
            ∫⁻ z, {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ}.indicator
              F z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
      intro F hFm
      have hm_k : ∀ k ∈ Finset.range N, Measurable (fun z =>
          {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ}.indicator F z *
            pinnedDensity { u : P // u ≠ y } xQ z) := fun k _ =>
        (hFm.indicator ((measurableSet_lt measurable_const hU_m).inter
          (measurableSet_le hU_m measurable_const))).mul hρ_m
      rw [← lintegral_finset_sum_aux (Finset.range N) hm_k]
      refine lintegral_congr fun z => ?_
      by_cases hU : 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ
      · have hmem : z ∈ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := hU
        rw [Set.indicator_of_mem hmem]
        let k₀ : ℕ := Nat.ceil (pinLowerY y xQ z / δ) - 1
        have hpos_ceil : 1 ≤ Nat.ceil (pinLowerY y xQ z / δ) :=
          Nat.one_le_iff_ne_zero.mpr (by
            intro h0
            have := Nat.le_ceil (pinLowerY y xQ z / δ)
            rw [h0, Nat.cast_zero] at this
            have : 0 < pinLowerY y xQ z / δ := div_pos hU.1 hδ
            linarith)
        have hk0_lt : k₀ < N := by
          have hle : Nat.ceil (pinLowerY y xQ z / δ) ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr hU.2)
          omega
        have hk0_in : (k₀ : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k₀ : ℝ) + 1) * δ := by
          have hk0_cast : (k₀ : ℝ) + 1 = (Nat.ceil (pinLowerY y xQ z / δ) : ℝ) := by
            have : k₀ + 1 = Nat.ceil (pinLowerY y xQ z / δ) := by omega
            exact_mod_cast this
          constructor
          · have hlt : (k₀ : ℝ) < pinLowerY y xQ z / δ := by
              by_contra hge; push Not at hge
              have := Nat.ceil_le.mpr hge
              omega
            exact (lt_div_iff₀ hδ).mp hlt
          · rw [hk0_cast]
            exact (div_le_iff₀ hδ).mp (Nat.le_ceil (pinLowerY y xQ z / δ))
        rw [Finset.sum_eq_single k₀]
        · have hm0 : z ∈ {z | (k₀ : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k₀ : ℝ) + 1) * δ} := hk0_in
          simp [Set.indicator_of_mem hm0]
        · intro k _ hne
          have hnot : z ∉ {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ} := by
            rintro ⟨h1', h2'⟩
            have hlt1 : (k : ℝ) < (k₀ : ℝ) + 1 := by nlinarith
            have hlt2 : (k₀ : ℝ) < (k : ℝ) + 1 := by nlinarith
            have : k < k₀ + 1 := by exact_mod_cast hlt1
            have : k₀ < k + 1 := by exact_mod_cast hlt2
            omega
          simp [Set.indicator_of_notMem hnot]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hk0_lt)).elim
      · have hmem : z ∉ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := hU
        rw [Set.indicator_of_notMem hmem, zero_mul]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hnot : z ∉ {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ} := by
          rintro ⟨h1', h2'⟩
          have h1'' : (0 : ℝ) ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
          have h2'' : ((k : ℝ) + 1) * δ ≤ (N : ℝ) * δ := by
            have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show k + 1 ≤ N by omega)
            nlinarith
          exact hU ⟨lt_of_le_of_lt h1'' h1', le_trans h2' h2''⟩
        simp [Set.indicator_of_notMem hnot]
    rw [hpart (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) * (pinUpperY y xQ z - pinLowerY y xQ z)))
      (ENNReal.measurable_ofReal.comp ((measurable_const.add hU_m).mul (hL_m.sub hU_m)))]
    calc ∑ k ∈ Finset.range N,
          ∫⁻ z, {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ}.indicator
            (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) * (pinUpperY y xQ z - pinLowerY y xQ z))) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume
        ≤ ∑ k ∈ Finset.range N,
            ((∫⁻ z, {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ}.indicator
                (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
                pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
              ENNReal.ofReal (2 * δ) *
                (∫⁻ z, {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ}.indicator
                  (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
              ENNReal.ofReal δ *
                (∫⁻ z, {z | (k : ℝ) * δ < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ ((k : ℝ) + 1) * δ}.indicator
                  (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
                  pinnedDensity { u : P // u ≠ y } xQ z ∂volume)) :=
          Finset.sum_le_sum fun k _ => hslab_k k
      _ = (∫⁻ z, {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ}.indicator
            (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
          ENNReal.ofReal (2 * δ) *
            (∫⁻ z, {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ}.indicator
              (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
          ENNReal.ofReal δ *
            (∫⁻ z, {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ}.indicator
              (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
              pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← hpart (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2))
            (ENNReal.measurable_ofReal.comp ((hL_m.pow_const 2).sub (hU_m.pow_const 2))),
          ← hpart (fun z => ENNReal.ofReal (pinLowerY y xQ z)) (ENNReal.measurable_ofReal.comp hU_m),
          ← hpart (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z))
            (ENNReal.measurable_ofReal.comp (hL_m.sub hU_m))]
      _ ≤ (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
            (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 - pinLowerY y xQ z ^ 2)) z *
            pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
          ENNReal.ofReal (2 * δ) *
            (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
              (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
          ENNReal.ofReal δ *
            (∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
              (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
              pinnedDensity { u : P // u ≠ y } xQ z ∂volume) := by
        have hsub_le : ∀ F : (PinCoord { u : P // u ≠ y } xQ → ℝ) → ℝ≥0∞,
            ∫⁻ z, {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ}.indicator F z *
                pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≤
              ∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator F z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume := fun F =>
          lintegral_mono fun z => by
            by_cases h : 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ
            · have hm1 : z ∈ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := h
              have hm2 : z ∈ {z | 0 < pinLowerY y xQ z} := h.1
              simp [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
            · have hm1 : z ∉ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := h
              simp [Set.indicator_of_notMem hm1]
        exact add_le_add (add_le_add (hsub_le _) (mul_le_mul_of_nonneg_left (hsub_le _) zero_le))
          (mul_le_mul_of_nonneg_left (hsub_le _) zero_le)
  have hsup_eq :
      ∫⁻ z, {z | 0 < pinLowerY y xQ z}.indicator
          (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) * (pinUpperY y xQ z - pinLowerY y xQ z))) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume =
      ⨆ N : ℕ, ∫⁻ z, {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ}.indicator
        (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) * (pinUpperY y xQ z - pinLowerY y xQ z))) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    rw [← lintegral_iSup]
    · refine lintegral_congr fun z => ?_
      by_cases h : 0 < pinLowerY y xQ z
      · have hmA : z ∈ {z | 0 < pinLowerY y xQ z} := h
        rw [Set.indicator_of_mem hmA]
        refine le_antisymm ?_ (iSup_le fun N => ?_)
        · obtain ⟨N, hN⟩ := exists_nat_gt (pinLowerY y xQ z / δ)
          have hle : pinLowerY y xQ z ≤ (N : ℝ) * δ := ((div_lt_iff₀ hδ).mp hN).le
          have hmN : z ∈ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := ⟨h, hle⟩
          exact le_trans (by simp [Set.indicator_of_mem hmN]) (le_iSup _ N)
        · by_cases hN : pinLowerY y xQ z ≤ (N : ℝ) * δ
          · have hmN : z ∈ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := ⟨h, hN⟩
            simp [Set.indicator_of_mem hmN]
          · have hmN : z ∉ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := fun hc => hN hc.2
            simp [Set.indicator_of_notMem hmN]
      · have hmA : z ∉ {z | 0 < pinLowerY y xQ z} := h
        rw [Set.indicator_of_notMem hmA, zero_mul]
        symm; refine le_antisymm (iSup_le fun N => ?_) bot_le
        have hmN : z ∉ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N : ℝ) * δ} := fun hc => h hc.1
        simp [Set.indicator_of_notMem hmN]
    · intro N
      exact ((ENNReal.measurable_ofReal.comp ((measurable_const.add hU_m).mul (hL_m.sub hU_m))).indicator
        ((measurableSet_lt measurable_const hU_m).inter (measurableSet_le hU_m measurable_const))).mul hρ_m
    · intro N₁ N₂ hN z
      by_cases h1' : 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N₁ : ℝ) * δ
      · have h2' : 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N₂ : ℝ) * δ :=
          ⟨h1'.1, le_trans h1'.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hδ.le)⟩
        have hm1 : z ∈ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N₁ : ℝ) * δ} := h1'
        have hm2 : z ∈ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N₂ : ℝ) * δ} := h2'
        simp [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : z ∉ {z | 0 < pinLowerY y xQ z ∧ pinLowerY y xQ z ≤ (N₁ : ℝ) * δ} := h1'
        simp [Set.indicator_of_notMem hm1]
  rw [hsup_eq]
  exact iSup_le hsum_N

/-- **Moment bound on `{f(x) < T_y}`** via continuum pinned-at-`x` FKG + slab Cauchy-Schwarz:
    `E[(rank y - rank x) * 1_{rank x < predRank y}] ≥ (B / 2) * (1 + (1 - p - B) / b)`. -/
theorem lem_delayed_B_moment {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    let p := probLt P y x
    let B := prob P (fun f : LinExt P => rank f x < predRank f y)
    let b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
    B / 2 * (1 + (1 - p - B) / b) ≤
      expect P (fun f : LinExt P =>
        if rank f x < predRank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) := by
  classical
  intro p B b
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  have hEP_pos : (0 : ℝ) < (linExtCard P : ℝ) := linExtCard_pos_real P
  let xQ : { u : P // u ≠ y } := ⟨x, hxy⟩
  have hcardQ : Fintype.card { u : P // u ≠ y } + 1 = Fintype.card P := card_subtype_ne y
  have hU_m : Measurable (pinLowerY y xQ) := measurable_pinLowerY y xQ
  have hL_m : Measurable (pinUpperY y xQ) := measurable_pinUpperY y xQ
  have hρ_m : Measurable (pinnedDensity { u : P // u ≠ y } xQ) := measurable_pinnedDensity { u : P // u ≠ y } xQ
  -- Key incompatibility fact: `rank g xQ ≠ erasedPredRank y g` and `rank g xQ ≠ erasedSuccRank y g`.
  have hne_pr : ∀ g : LinExt { u : P // u ≠ y }, rank g xQ ≠ erasedPredRank y g := by
    intro g heq
    have hpos : 0 < erasedPredRank y g := by have := rank_pos g xQ; omega
    have hne : (Finset.univ.filter (fun u : { u : P // u ≠ y } => u.1 < y)).Nonempty := by
      by_contra hemp
      have h0 : erasedPredRank y g = 0 := by
        unfold erasedPredRank
        rw [dite_eq_right_of_eq_false (eq_false hemp)]
      omega
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun u => rank g u)
    have hpr_eq : erasedPredRank y g = rank g u₀ := by
      unfold erasedPredRank
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact hu₀_eq
    have hux : g.1 u₀ = g.1 xQ := Fin.ext (by simp only [rank] at heq hpr_eq; omega)
    have hux_eq : u₀ = xQ := g.1.injective hux
    have hlt : u₀.1 < y := (Finset.mem_filter.mp hu₀_mem).2
    rw [hux_eq] at hlt
    exact h1 hlt.le
  have hne_sr : ∀ g : LinExt { u : P // u ≠ y }, rank g xQ ≠ erasedSuccRank y g := by
    intro g heq
    have hlt_top : rank g xQ < Fintype.card { u : P // u ≠ y } + 1 := by
      have := rank_le_card g xQ; omega
    have hne : (Finset.univ.filter (fun v : { u : P // u ≠ y } => y < v.1)).Nonempty := by
      by_contra hemp
      have htop : erasedSuccRank y g = Fintype.card { u : P // u ≠ y } + 1 := by
        unfold erasedSuccRank
        rw [dite_eq_right_of_eq_false (eq_false hemp)]
        exact (card_subtype_ne y).symm
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun v => rank g v)
    have hsr_eq : erasedSuccRank y g = rank g v₀ := by
      unfold erasedSuccRank
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact hv₀_eq
    have hvx : g.1 v₀ = g.1 xQ := Fin.ext (by simp only [rank] at heq hsr_eq; omega)
    have hvx_eq : v₀ = xQ := g.1.injective hvx
    have hgt : y < v₀.1 := (Finset.mem_filter.mp hv₀_mem).2
    rw [hvx_eq] at hgt
    exact h2 hgt.le
  -- Exact evaluation of `pinLowerY` and `pinUpperY` on `pinnedMap xQ g w` for positive `w`:
  have hUL_diff : ∀ (g : LinExt { u : P // u ≠ y }) {w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ}, (∀ i, 0 < w i) →
      pinUpperY y xQ (pinnedMap xQ g w) - pinLowerY y xQ (pinnedMap xQ g w) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          erasedPredRank y g ≤ i.val ∧ i.val < erasedSuccRank y g), w i := by
    intro g w hw
    rw [pinUpperY_pinnedMap y xQ g hw, pinLowerY_pinnedMap y xQ g hw]
    have hlt := erasedPredRank_lt_erasedSuccRank y g
    have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) ⊆
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hsdiff : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) \
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) =
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          erasedPredRank y g ≤ i.val ∧ i.val < erasedSuccRank y g) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff]; ring
  have hU_sign : ∀ (g : LinExt { u : P // u ≠ y }) {w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ}, (∀ i, 0 < w i) →
      (pinLowerY y xQ (pinnedMap xQ g w) < 0 ↔ erasedPredRank y g < rank g xQ) ∧
      (0 < pinLowerY y xQ (pinnedMap xQ g w) ↔ rank g xQ < erasedPredRank y g) := by
    intro g w hw
    rw [pinLowerY_pinnedMap y xQ g hw]
    have hrew : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val ≤ (g.1 xQ).val) =
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank, Nat.lt_succ_iff]
    rw [hrew]
    have hne := hne_pr g
    have hrx_le : rank g xQ ≤ Fintype.card { u : P // u ≠ y } + 1 := by have := rank_le_card g xQ; omega
    have hpr_le : erasedPredRank y g ≤ Fintype.card { u : P // u ≠ y } + 1 := by
      have := erasedPredRank_lt_erasedSuccRank y g
      have := erasedSuccRank_le_card y g
      omega
    constructor
    · constructor
      · intro hlt
        by_contra hge; push Not at hge
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) ⊆
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (hw i))]
      · intro hlt
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) ⊆
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        have hmem : (⟨erasedPredRank y g, by omega⟩ : Fin (Fintype.card { u : P // u ≠ y } + 1)) ∈
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) \
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) := by
          simp [hlt]
        have hpos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) \
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g), w i :=
          Finset.sum_pos' (fun i _ => le_of_lt (hw i)) ⟨_, hmem, hw _⟩
        rw [← Finset.sum_sdiff hsub]
        linarith
    · constructor
      · intro hgt
        by_contra hle; push Not at hle
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) ⊆
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (hw i))]
      · intro hlt
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) ⊆
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        have hmem : (⟨rank g xQ, by omega⟩ : Fin (Fintype.card { u : P // u ≠ y } + 1)) ∈
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) \
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
          simp [hlt]
        have hpos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) \
            Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ), w i :=
          Finset.sum_pos' (fun i _ => le_of_lt (hw i)) ⟨_, hmem, hw _⟩
        rw [← Finset.sum_sdiff hsub]
        linarith
  have hL_sign : ∀ (g : LinExt { u : P // u ≠ y }) {w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ}, (∀ i, 0 < w i) →
      (0 < pinUpperY y xQ (pinnedMap xQ g w) ↔ rank g xQ < erasedSuccRank y g) := by
    intro g w hw
    rw [pinUpperY_pinnedMap y xQ g hw]
    have hrew : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val ≤ (g.1 xQ).val) =
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank, Nat.lt_succ_iff]
    rw [hrew]
    have hsr_le : erasedSuccRank y g ≤ Fintype.card { u : P // u ≠ y } + 1 := by have := erasedSuccRank_le_card y g; omega
    constructor
    · intro hgt
      by_contra hle; push Not at hle
      have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) ⊆
          Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (hw i))]
    · intro hlt
      have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) ⊆
          Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      have hmem : (⟨rank g xQ, by omega⟩ : Fin (Fintype.card { u : P // u ≠ y } + 1)) ∈
          Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) \
          Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
        simp [hlt]
      have hpos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) \
          Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ), w i :=
        Finset.sum_pos' (fun i _ => le_of_lt (hw i)) ⟨_, hmem, hw _⟩
      rw [← Finset.sum_sdiff hsub]
      linarith
  have hU_pos_eq : ∀ (g : LinExt { u : P // u ≠ y }) {w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ}, (∀ i, 0 < w i) →
      rank g xQ < erasedPredRank y g →
      pinLowerY y xQ (pinnedMap xQ g w) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          rank g xQ ≤ i.val ∧ i.val < erasedPredRank y g), w i := by
    intro g w hw hlt
    rw [pinLowerY_pinnedMap y xQ g hw]
    have hrew : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val ≤ (g.1 xQ).val) =
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank, Nat.lt_succ_iff]
    rw [hrew]
    have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) ⊆
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hsdiff : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedPredRank y g) \
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) =
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => rank g xQ ≤ i.val ∧ i.val < erasedPredRank y g) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff]; ring
  have hL_pos_eq : ∀ (g : LinExt { u : P // u ≠ y }) {w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ}, (∀ i, 0 < w i) →
      rank g xQ < erasedSuccRank y g →
      pinUpperY y xQ (pinnedMap xQ g w) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) =>
          rank g xQ ≤ i.val ∧ i.val < erasedSuccRank y g), w i := by
    intro g w hw hlt
    rw [pinUpperY_pinnedMap y xQ g hw]
    have hrew : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val ≤ (g.1 xQ).val) =
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank, Nat.lt_succ_iff]
    rw [hrew]
    have hsub : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) ⊆
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hsdiff : Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < erasedSuccRank y g) \
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => i.val < rank g xQ) =
        Finset.univ.filter (fun i : Fin (Fintype.card { u : P // u ≠ y } + 1) => rank g xQ ≤ i.val ∧ i.val < erasedSuccRank y g) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff]; ring
  -- Now evaluate the 5 continuum integrals via `lintegral_pinned` and relate to `LinExt P` via `eraseInsertEquiv y`!
  let A_mid : Set (PinCoord { u : P // u ≠ y } xQ → ℝ) := {z | pinLowerY y xQ z < 0 ∧ 0 < pinUpperY y xQ z}
  let A_pos : Set (PinCoord { u : P // u ≠ y } xQ → ℝ) := {z | 0 < pinLowerY y xQ z}
  have hAmid_m : MeasurableSet A_mid :=
    (measurableSet_lt hU_m measurable_const).inter (measurableSet_lt measurable_const hL_m)
  have hApos_m : MeasurableSet A_pos := measurableSet_lt measurable_const hU_m
  -- Helper: relate `LinExt P` sums to `LinExt { u : P // u ≠ y }` sums via `eraseInsertEquiv y`.
  have hcard_b : (Finset.univ.filter (fun g : LinExt { u : P // u ≠ y } =>
        erasedPredRank y g < rank g xQ ∧ rank g xQ < erasedSuccRank y g)).card =
      (Finset.univ.filter (fun f : LinExt P => rank f y = rank f x + 1)).card := by
    refine Finset.card_bij (fun g hg =>
        let hcond := (Finset.mem_filter.mp hg).2
        insertExt y g ⟨rank g xQ - erasedPredRank y g, by unfold legalSlots; omega⟩)
      (fun g hg => by
        have hcond := (Finset.mem_filter.mp hg).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        set s : Fin (legalSlots y g) := ⟨rank g xQ - erasedPredRank y g, by unfold legalSlots; omega⟩
        have hy_val := insertExt_val_self y g s
        have hx_val := insertExt_val_ne y g s hxy
        have hlt : (g.1 ⟨x, hxy⟩).val < erasedPredRank y g + s.val := by
          dsimp only [s, rank, xQ]; omega
        simp only [hlt, ↓reduceIte] at hx_val
        change ((insertExt y g s).1 y).val + 1 = ((insertExt y g s).1 x).val + 1 + 1
        rw [hy_val, hx_val]
        dsimp only [s, rank, xQ] at hcond ⊢; omega)
      (fun g₁ _ g₂ _ heq => by
        have h := congrArg (eraseExt y) heq
        simpa only [eraseExt_insertExt'] using h)
      (fun f hf => by
        have hfy : rank f y = rank f x + 1 := (Finset.mem_filter.mp hf).2
        let g := eraseExt y f
        have hpr_lt : predRank f y < rank f y := predRank_lt_rank f y
        have hrx_eq : rank g xQ = rank f x := by
          dsimp only [g, xQ, rank]; have hv := eraseExt_val y f ⟨x, hxy⟩
          have hlt : (f.1 x).val < (f.1 y).val := by simp only [rank] at hfy; omega
          simp only [hlt, ↓reduceIte] at hv; omega
        have hpr_eq : erasedPredRank y g = predRank f y := erasedPredRank_eraseExt y f
        have hsr_eq : erasedSuccRank y g + 1 = succRank f y := erasedSuccRank_eraseExt y f
        have hysr : rank f y < succRank f y := by
          unfold succRank succSet; split_ifs with hne
          · obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u => rank f u)
            rw [hv_eq]; have := Fin.lt_def.mp (f.2 (Finset.mem_filter.mp hv_mem).2)
            simp only [rank]; omega
          · have := rank_le_card f y; omega
        have hne_pr_f : rank f x ≠ predRank f y := by rw [← hrx_eq, ← hpr_eq]; exact hne_pr g
        have hg_mem : g ∈ Finset.univ.filter (fun g' : LinExt { u : P // u ≠ y } =>
            erasedPredRank y g' < rank g' xQ ∧ rank g' xQ < erasedSuccRank y g') := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        refine ⟨g, hg_mem, ?_⟩
        apply (eraseInsertEquiv y).injective
        set s : Fin (legalSlots y g) := ⟨rank g xQ - erasedPredRank y g, by unfold legalSlots; omega⟩
        have hf1 : (eraseInsertEquiv y (insertExt y g s)).1 = (eraseInsertEquiv y f).1 := by
          simp [eraseInsertEquiv, g, eraseExt_insertExt']
        apply Sigma.ext hf1
        refine (Fin.heq_ext_iff (by rw [hf1])).mpr ?_
        dsimp only [eraseInsertEquiv, Equiv.coe_fn_mk]
        have hval := insertExt_val_self y g s
        have hpr_ins := predRank_insertExt_self y g s
        rw [rank, hval, hpr_ins]
        dsimp only [s, rank] at hfy hrx_eq ⊢; omega)
  have hsum_v : ∑ g ∈ Finset.univ.filter (fun g : LinExt { u : P // u ≠ y } =>
        erasedPredRank y g < rank g xQ ∧ rank g xQ < erasedSuccRank y g),
        (erasedSuccRank y g - rank g xQ) =
      (Finset.univ.filter (fun f : LinExt P =>
        predRank f y < rank f x ∧ rank f x < rank f y)).card := by
    have heq : (Finset.univ.filter (fun f : LinExt P =>
        predRank f y < rank f x ∧ rank f x < rank f y)).card =
      ∑ g : LinExt { u : P // u ≠ y }, (Finset.univ.filter (fun k : Fin (legalSlots y g) =>
        predRank (insertExt y g k) y < rank (insertExt y g k) x ∧
          rank (insertExt y g k) x < rank (insertExt y g k) y)).card := by
      have h1' : (Finset.univ.filter (fun f : LinExt P =>
          predRank f y < rank f x ∧ rank f x < rank f y)).card =
        (Finset.univ.filter (fun s : Sigma (fun g : LinExt { u : P // u ≠ y } => Fin (legalSlots y g)) =>
          predRank (insertExt y s.1 s.2) y < rank (insertExt y s.1 s.2) x ∧
            rank (insertExt y s.1 s.2) x < rank (insertExt y s.1 s.2) y)).card := by
        refine Finset.card_bij (fun f _ => eraseInsertEquiv y f)
          (fun f hf => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            have hinv : insertExt y (eraseInsertEquiv y f).1 (eraseInsertEquiv y f).2 = f :=
              (eraseInsertEquiv y).left_inv f
            rwa [hinv])
          (fun f₁ _ f₂ _ h => (eraseInsertEquiv y).injective h)
          (fun s hs => ⟨(eraseInsertEquiv y).symm s, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact hs, (eraseInsertEquiv y).apply_symm_apply s⟩)
      rw [h1', ← Finset.card_sigma]
      congr 1; ext ⟨g, k⟩; simp
    rw [heq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hcond : erasedPredRank y g < rank g xQ ∧ rank g xQ < erasedSuccRank y g
    · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
      have hcard_k : (Finset.univ.filter (fun k : Fin (legalSlots y g) =>
          predRank (insertExt y g k) y < rank (insertExt y g k) x ∧
            rank (insertExt y g k) x < rank (insertExt y g k) y)).card =
        (Finset.Ico (rank g xQ - erasedPredRank y g) (legalSlots y g)).card := by
        refine Finset.card_bij (fun k _ => k.val)
          (fun k hk => by
            have hk' := (Finset.mem_filter.mp hk).2
            have hy_v := insertExt_val_self y g k
            have hx_v := insertExt_val_ne y g k hxy
            have hpr_v := predRank_insertExt_self y g k
            rw [Finset.mem_Ico]
            refine ⟨?_, k.isLt⟩
            simp only [rank, xQ] at hk' hy_v hx_v hpr_v hcond ⊢
            split_ifs at hx_v <;> omega)
          (fun k₁ _ k₂ _ h => Fin.ext h)
          (fun m hm => by
            rw [Finset.mem_Ico] at hm
            refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hy_v := insertExt_val_self y g ⟨m, hm.2⟩
            have hx_v := insertExt_val_ne y g ⟨m, hm.2⟩ hxy
            have hpr_v := predRank_insertExt_self y g ⟨m, hm.2⟩
            have hlt_x : (g.1 ⟨x, hxy⟩).val < erasedPredRank y g + m := by
              dsimp only [rank, xQ] at hcond hm; omega
            simp only [hlt_x, ↓reduceIte] at hx_v
            dsimp only [rank]
            rw [hpr_v, hy_v, hx_v]
            have hm_val : (⟨m, hm.2⟩ : Fin (legalSlots y g)).val = m := rfl
            rw [hm_val]
            dsimp only [rank, xQ] at hcond hm ⊢; omega)
      rw [hcard_k, Nat.card_Ico]; unfold legalSlots; omega
    · simp only [hcond, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      have hy_v := insertExt_val_self y g k
      have hx_v := insertExt_val_ne y g k hxy
      have hpr_v := predRank_insertExt_self y g k
      have hk_lt := k.isLt
      unfold legalSlots at hk_lt
      simp only [rank, xQ] at hy_v hx_v hpr_v hcond ⊢
      split_ifs at hx_v <;> omega
  have hsum_B : ∑ g ∈ Finset.univ.filter (fun g : LinExt { u : P // u ≠ y } => rank g xQ < erasedPredRank y g),
        legalSlots y g =
      (Finset.univ.filter (fun f : LinExt P => rank f x < predRank f y)).card := by
    have heq : (Finset.univ.filter (fun f : LinExt P => rank f x < predRank f y)).card =
      ∑ g : LinExt { u : P // u ≠ y }, (Finset.univ.filter (fun k : Fin (legalSlots y g) =>
        rank (insertExt y g k) x < predRank (insertExt y g k) y)).card := by
      have h1' : (Finset.univ.filter (fun f : LinExt P => rank f x < predRank f y)).card =
        (Finset.univ.filter (fun s : Sigma (fun g : LinExt { u : P // u ≠ y } => Fin (legalSlots y g)) =>
          rank (insertExt y s.1 s.2) x < predRank (insertExt y s.1 s.2) y)).card := by
        refine Finset.card_bij (fun f _ => eraseInsertEquiv y f)
          (fun f hf => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            have hinv : insertExt y (eraseInsertEquiv y f).1 (eraseInsertEquiv y f).2 = f :=
              (eraseInsertEquiv y).left_inv f
            rwa [hinv])
          (fun f₁ _ f₂ _ h => (eraseInsertEquiv y).injective h)
          (fun s hs => ⟨(eraseInsertEquiv y).symm s, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact hs, (eraseInsertEquiv y).apply_symm_apply s⟩)
      rw [h1', ← Finset.card_sigma]
      congr 1; ext ⟨g, k⟩; simp
    rw [heq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hcond : rank g xQ < erasedPredRank y g
    · simp only [hcond, ↓reduceIte]
      have hall : Finset.univ.filter (fun k : Fin (legalSlots y g) =>
          rank (insertExt y g k) x < predRank (insertExt y g k) y) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hx_v := insertExt_val_ne y g k hxy
        have hpr_v := predRank_insertExt_self y g k
        have hlt_x : (g.1 ⟨x, hxy⟩).val < erasedPredRank y g + k.val := by
          dsimp only [rank, xQ] at hcond ⊢; omega
        simp only [hlt_x, ↓reduceIte] at hx_v
        dsimp only [rank, xQ] at hx_v hpr_v hcond ⊢; omega
      rw [hall, Finset.card_univ, Fintype.card_fin]
    · simp only [hcond, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      have hx_v := insertExt_val_ne y g k hxy
      have hpr_v := predRank_insertExt_self y g k
      simp only [rank, xQ] at hx_v hpr_v hcond ⊢
      split_ifs at hx_v <;> omega
  have hsum_B_mom :
      ∑ g ∈ Finset.univ.filter (fun g : LinExt { u : P // u ≠ y } => rank g xQ < erasedPredRank y g),
        ((legalSlots y g : ℝ) * (2 * ((erasedPredRank y g - rank g xQ : ℕ) : ℝ) +
          (legalSlots y g : ℝ) + 1)) =
      2 * (linExtCard P : ℝ) *
        expect P (fun f : LinExt P =>
          if rank f x < predRank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) := by
    unfold expect
    rw [mul_assoc, mul_div_cancel₀ _ hEP_pos.ne']
    have hbij : ∑ f : LinExt P, (if rank f x < predRank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) =
        ∑ g : LinExt { u : P // u ≠ y }, ∑ k : Fin (legalSlots y g),
          (if rank (insertExt y g k) x < predRank (insertExt y g k) y then
            (rank (insertExt y g k) y : ℝ) - (rank (insertExt y g k) x : ℝ)
          else 0) := by
      rw [← Fintype.sum_sigma (fun s : Sigma (fun g : LinExt { u : P // u ≠ y } => Fin (legalSlots y g)) =>
        if rank (insertExt y s.1 s.2) x < predRank (insertExt y s.1 s.2) y then
          (rank (insertExt y s.1 s.2) y : ℝ) - (rank (insertExt y s.1 s.2) x : ℝ)
        else 0)]
      refine Fintype.sum_equiv (eraseInsertEquiv y) _ _ fun f => ?_
      have hinv : insertExt y (eraseInsertEquiv y f).1 (eraseInsertEquiv y f).2 = f :=
        (eraseInsertEquiv y).left_inv f
      rw [hinv]
    rw [hbij, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hcond : rank g xQ < erasedPredRank y g
    · simp only [hcond, ↓reduceIte]
      have hterm : ∀ k : Fin (legalSlots y g),
          (if rank (insertExt y g k) x < predRank (insertExt y g k) y then
            (rank (insertExt y g k) y : ℝ) - (rank (insertExt y g k) x : ℝ)
          else 0) =
          ((erasedPredRank y g - rank g xQ : ℕ) : ℝ) + (k.val : ℝ) + 1 := fun k => by
        have hy_v := insertExt_val_self y g k
        have hx_v := insertExt_val_ne y g k hxy
        have hpr_v := predRank_insertExt_self y g k
        have hlt_x : (g.1 ⟨x, hxy⟩).val < erasedPredRank y g + k.val := by
          dsimp only [rank, xQ] at hcond ⊢; omega
        simp only [hlt_x, ↓reduceIte] at hx_v
        have h1' : rank (insertExt y g k) x < predRank (insertExt y g k) y := by
          dsimp only [rank, xQ] at hx_v hpr_v hcond ⊢; omega
        simp only [h1', ↓reduceIte]
        have hsub : rank (insertExt y g k) y = rank (insertExt y g k) x +
            (erasedPredRank y g - rank g xQ) + k.val + 1 := by
          dsimp only [rank, xQ] at hy_v hx_v hcond ⊢; omega
        have hr : (rank (insertExt y g k) y : ℝ) =
            (rank (insertExt y g k) x : ℝ) + ((erasedPredRank y g - rank g xQ : ℕ) : ℝ) +
              (k.val : ℝ) + 1 := by exact_mod_cast hsub
        linarith
      simp_rw [hterm]
      set J := legalSlots y g
      set a := ((erasedPredRank y g - rank g xQ : ℕ) : ℝ)
      have hsum_k : 2 * ∑ k : Fin J, (a + (k.val : ℝ) + 1) = (J : ℝ) * (2 * a + (J : ℝ) + 1) := by
        clear hterm hbij hcond
        induction J with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc, mul_add]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          push_cast; ring
      exact hsum_k.symm
    · simp only [hcond, ↓reduceIte]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun k _ => ?_
      have hx_v := insertExt_val_ne y g k hxy
      have hpr_v := predRank_insertExt_self y g k
      have hnot : ¬ rank (insertExt y g k) x < predRank (insertExt y g k) y := by
        simp only [rank, xQ] at hx_v hpr_v hcond ⊢
        split_ifs at hx_v <;> omega
      simp [hnot]
  -- Evaluate the 5 continuum lintegrals via `lintegral_pinned`:
  have hI_mid_1 : ∫⁻ z, A_mid.indicator (fun _ => 1) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume =
      ENNReal.ofReal (b * (linExtCard P : ℝ)) := by
    rw [lintegral_pinned xQ _ (measurable_const.indicator hAmid_m)]
    have hterm : ∀ g : LinExt { u : P // u ≠ y },
        ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ, A_mid.indicator (fun _ => 1) (pinnedMap xQ g w) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          if erasedPredRank y g < rank g xQ ∧ rank g xQ < erasedSuccRank y g then 1 else 0 := by
      intro g
      by_cases hc : erasedPredRank y g < rank g xQ ∧ rank g xQ < erasedSuccRank y g
      · rw [ite_eq_left_iff.mpr fun h => (h hc).elim]
        have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
            A_mid.indicator (fun _ => 1) (pinnedMap xQ g w) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
            ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ, expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume := by
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
          · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
            have hmem : pinnedMap xQ g w ∈ A_mid :=
              ⟨(hU_sign g hw').1.mpr hc.1, (hL_sign g hw').mpr hc.2⟩
            simp [Set.indicator_of_mem hmem]
          · simp [expWeight, Set.indicator_of_notMem hw]
        rw [hcongr, lintegral_expWeight (Fintype.card { u : P // u ≠ y } + 1)]
      · simp only [hc, ↓reduceIte]
        have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
            A_mid.indicator (fun _ => 1) (pinnedMap xQ g w) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume = 0 := by
          rw [← lintegral_zero]
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
          · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
            have hmem : pinnedMap xQ g w ∉ A_mid := fun hm =>
              hc ⟨(hU_sign g hw').1.mp hm.1, (hL_sign g hw').mp hm.2⟩
            simp [Set.indicator_of_notMem hmem]
          · simp [expWeight, Set.indicator_of_notMem hw]
        exact hcongr
    simp_rw [hterm]
    rw [Finset.sum_boole, hcard_b]
    have hb_eq : b * (linExtCard P : ℝ) =
        ((Finset.univ.filter (fun f : LinExt P => rank f y = rank f x + 1)).card : ℝ) := by
      dsimp only [b]; rw [prob_eq_card_div, div_mul_cancel₀ _ hEP_pos.ne']
    rw [hb_eq, ENNReal.ofReal_natCast]
  have hI_mid_L : ∫⁻ z, A_mid.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume = ENNReal.ofReal ((1 - p - B) * (linExtCard P : ℝ)) := by
    rw [lintegral_pinned xQ (fun z => A_mid.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z)
      ((ENNReal.measurable_ofReal.comp hL_m).indicator hAmid_m)]
    have hterm : ∀ g : LinExt { u : P // u ≠ y },
        ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          A_mid.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) (pinnedMap xQ g w) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          if erasedPredRank y g < rank g xQ ∧ rank g xQ < erasedSuccRank y g then
            ((erasedSuccRank y g - rank g xQ : ℕ) : ℝ≥0∞)
          else 0 := by
      intro g
      by_cases hc : erasedPredRank y g < rank g xQ ∧ rank g xQ < erasedSuccRank y g
      · rw [ite_eq_left_iff.mpr fun h => (h hc).elim]
        let S : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
          rank g xQ ≤ i.val ∧ i.val < erasedSuccRank y g
        have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
            A_mid.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) (pinnedMap xQ g w) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
            ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ, ENNReal.ofReal (∑ i ∈ S, w i) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume := by
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
          · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
            have hmem : pinnedMap xQ g w ∈ A_mid :=
              ⟨(hU_sign g hw').1.mpr hc.1, (hL_sign g hw').mpr hc.2⟩
            rw [Set.indicator_of_mem hmem, hL_pos_eq g hw' hc.2]
          · simp [expWeight, Set.indicator_of_notMem hw]
        rw [hcongr, lintegral_expWeight_sum S]
        have hsr_le : erasedSuccRank y g ≤ Fintype.card { u : P // u ≠ y } + 1 := by have := erasedSuccRank_le_card y g; omega
        rw [card_filter_fin_Ico hc.2.le hsr_le]
      · simp only [hc, ↓reduceIte]
        rw [← lintegral_zero]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∉ A_mid := fun hm =>
            hc ⟨(hU_sign g hw').1.mp hm.1, (hL_sign g hw').mp hm.2⟩
          simp [Set.indicator_of_notMem hmem]
        · simp [expWeight, Set.indicator_of_notMem hw]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Nat.cast_sum, hsum_v]
    have hv_eq : (1 - p - B) * (linExtCard P : ℝ) =
        ((Finset.univ.filter (fun f : LinExt P => predRank f y < rank f x ∧ rank f x < rank f y)).card : ℝ) := by
      have := prob_window_eq h1 h2
      rw [← this, prob_eq_card_div, div_mul_cancel₀ _ hEP_pos.ne']
    rw [hv_eq, ENNReal.ofReal_natCast]
  have hI_pos_LU : ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume = ENNReal.ofReal (B * (linExtCard P : ℝ)) := by
    rw [lintegral_pinned xQ (fun z => A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z)
      ((ENNReal.measurable_ofReal.comp (hL_m.sub hU_m)).indicator hApos_m)]
    have hterm : ∀ g : LinExt { u : P // u ≠ y },
        ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          if rank g xQ < erasedPredRank y g then (legalSlots y g : ℝ≥0∞) else 0 := by
      intro g
      by_cases hc : rank g xQ < erasedPredRank y g
      · simp only [hc, ↓reduceIte]
        let S : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
          erasedPredRank y g ≤ i.val ∧ i.val < erasedSuccRank y g
        have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
            A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) (pinnedMap xQ g w) *
              expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
            ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ, ENNReal.ofReal (∑ i ∈ S, w i) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume := by
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
          · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
            have hmem : pinnedMap xQ g w ∈ A_pos := (hU_sign g hw').2.mpr hc
            rw [Set.indicator_of_mem hmem, hUL_diff g hw']
          · simp [expWeight, Set.indicator_of_notMem hw]
        rw [hcongr, lintegral_expWeight_sum S]
        have hlt := erasedPredRank_lt_erasedSuccRank y g
        have hsr_le : erasedSuccRank y g ≤ Fintype.card { u : P // u ≠ y } + 1 := by have := erasedSuccRank_le_card y g; omega
        rw [card_filter_fin_Ico hlt.le hsr_le]; rfl
      · simp only [hc, ↓reduceIte]
        rw [← lintegral_zero]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∉ A_pos := fun hm => hc ((hU_sign g hw').2.mp hm)
          simp [Set.indicator_of_notMem hmem]
        · simp [expWeight, Set.indicator_of_notMem hw]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Nat.cast_sum, hsum_B]
    have hB_eq : B * (linExtCard P : ℝ) =
        ((Finset.univ.filter (fun f : LinExt P => rank f x < predRank f y)).card : ℝ) := by
      dsimp only [B]; rw [prob_eq_card_div, div_mul_cancel₀ _ hEP_pos.ne']
    rw [hB_eq, ENNReal.ofReal_natCast]
  have hI_pos_ULU_ge : ENNReal.ofReal (B * (linExtCard P : ℝ)) ≤
      ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z *
        (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    rw [lintegral_pinned xQ (fun z => A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z *
      (pinUpperY y xQ z - pinLowerY y xQ z))) z)
      ((ENNReal.measurable_ofReal.comp (hU_m.mul (hL_m.sub hU_m))).indicator hApos_m)]
    have hterm : ∀ g : LinExt { u : P // u ≠ y },
        ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z *
              (pinUpperY y xQ z - pinLowerY y xQ z))) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          if rank g xQ < erasedPredRank y g then
            ((erasedPredRank y g - rank g xQ : ℕ) : ℝ≥0∞) * (legalSlots y g : ℝ≥0∞)
          else 0 := by
      intro g
      by_cases hc : rank g xQ < erasedPredRank y g
      · simp only [hc, ↓reduceIte]
        let S₁ : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
          rank g xQ ≤ i.val ∧ i.val < erasedPredRank y g
        let S₂ : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
          erasedPredRank y g ≤ i.val ∧ i.val < erasedSuccRank y g
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
        have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
            A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z *
                (pinUpperY y xQ z - pinLowerY y xQ z))) (pinnedMap xQ g w) *
              expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
            ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
              ENNReal.ofReal ((∑ i ∈ S₁, w i) * (∑ j ∈ S₂, w j)) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume := by
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
          · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
            have hmem : pinnedMap xQ g w ∈ A_pos := (hU_sign g hw').2.mpr hc
            rw [Set.indicator_of_mem hmem, hUL_diff g hw', hU_pos_eq g hw' hc]
          · simp [expWeight, Set.indicator_of_notMem hw]
        rw [hcongr, lintegral_expWeight_sum_mul_sum hdisj]
        have hlt := erasedPredRank_lt_erasedSuccRank y g
        have hsr_le : erasedSuccRank y g ≤ Fintype.card { u : P // u ≠ y } + 1 := by have := erasedSuccRank_le_card y g; omega
        rw [card_filter_fin_Ico hc.le (by omega), card_filter_fin_Ico hlt.le hsr_le]; rfl
      · simp only [hc, ↓reduceIte]
        rw [← lintegral_zero]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∉ A_pos := fun hm => hc ((hU_sign g hw').2.mp hm)
          simp [Set.indicator_of_notMem hmem]
        · simp [expWeight, Set.indicator_of_notMem hw]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hB_eq : ENNReal.ofReal (B * (linExtCard P : ℝ)) =
        ∑ g ∈ Finset.univ.filter (fun g : LinExt { u : P // u ≠ y } => rank g xQ < erasedPredRank y g),
          (legalSlots y g : ℝ≥0∞) := by
      have h1' : B * (linExtCard P : ℝ) =
          ((Finset.univ.filter (fun f : LinExt P => rank f x < predRank f y)).card : ℝ) := by
        dsimp only [B]; rw [prob_eq_card_div, div_mul_cancel₀ _ hEP_pos.ne']
      rw [h1', ENNReal.ofReal_natCast, ← hsum_B, Nat.cast_sum]
    rw [hB_eq]
    refine Finset.sum_le_sum fun g hg => ?_
    have hc : rank g xQ < erasedPredRank y g := (Finset.mem_filter.mp hg).2
    have hge1 : (1 : ℝ≥0∞) ≤ ((erasedPredRank y g - rank g xQ : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ erasedPredRank y g - rank g xQ by omega)
    calc (legalSlots y g : ℝ≥0∞) = 1 * (legalSlots y g : ℝ≥0∞) := (one_mul _).symm
      _ ≤ ((erasedPredRank y g - rank g xQ : ℕ) : ℝ≥0∞) * (legalSlots y g : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_right hge1 zero_le
  have hI_pos_L2U2 : ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
      pinLowerY y xQ z ^ 2)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume =
      ENNReal.ofReal (2 * (linExtCard P : ℝ) *
        expect P (fun f : LinExt P =>
          if rank f x < predRank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0)) := by
    have hm_L2U2 : Measurable (fun z => A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
        pinLowerY y xQ z ^ 2)) z) :=
      (ENNReal.measurable_ofReal.comp ((hL_m.pow_const 2).sub (hU_m.pow_const 2))).indicator hApos_m
    rw [lintegral_pinned xQ _ hm_L2U2]
    have hterm : ∀ g : LinExt { u : P // u ≠ y },
        ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
              pinLowerY y xQ z ^ 2)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          if rank g xQ < erasedPredRank y g then
            ENNReal.ofReal ((legalSlots y g : ℝ) *
              (2 * ((erasedPredRank y g - rank g xQ : ℕ) : ℝ) + (legalSlots y g : ℝ) + 1))
          else 0 := by
      intro g
      by_cases hc : rank g xQ < erasedPredRank y g
      · simp only [hc, ↓reduceIte]
        let S₁ : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
          rank g xQ ≤ i.val ∧ i.val < erasedPredRank y g
        let S₂ : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
          erasedPredRank y g ≤ i.val ∧ i.val < erasedSuccRank y g
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
        have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
            A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
                pinLowerY y xQ z ^ 2)) (pinnedMap xQ g w) *
              expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
            ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
              ((2 : ℝ≥0∞) * (ENNReal.ofReal ((∑ i ∈ S₁, w i) * (∑ j ∈ S₂, w j)) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w) +
                ENNReal.ofReal ((∑ j ∈ S₂, w j) ^ 2) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w) ∂volume := by
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
          · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
            have hmem : pinnedMap xQ g w ∈ A_pos := (hU_sign g hw').2.mpr hc
            rw [Set.indicator_of_mem hmem]
            have hU_e := hU_pos_eq g hw' hc
            have hD_e := hUL_diff g hw'
            have halg : pinUpperY y xQ (pinnedMap xQ g w) ^ 2 - pinLowerY y xQ (pinnedMap xQ g w) ^ 2 =
                2 * ((∑ i ∈ S₁, w i) * (∑ j ∈ S₂, w j)) + (∑ j ∈ S₂, w j) ^ 2 := by
              have hL_e : pinUpperY y xQ (pinnedMap xQ g w) = (∑ i ∈ S₁, w i) + (∑ j ∈ S₂, w j) := by linarith
              rw [hL_e, hU_e]; ring
            have hnn1 : 0 ≤ (∑ i ∈ S₁, w i) * (∑ j ∈ S₂, w j) :=
              mul_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (hw' i))
                (Finset.sum_nonneg fun j _ => le_of_lt (hw' j))
            rw [halg, ENNReal.ofReal_add (by linarith) (sq_nonneg _),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
              add_mul, mul_assoc]
          · simp [expWeight, Set.indicator_of_notMem hw]
        have hm_prod : Measurable (fun w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ =>
            ENNReal.ofReal ((∑ i ∈ S₁, w i) * (∑ j ∈ S₂, w j)) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w) :=
          (ENNReal.measurable_ofReal.comp
            ((Finset.measurable_sum S₁ fun i _ => measurable_pi_apply i).mul
              (Finset.measurable_sum S₂ fun j _ => measurable_pi_apply j))).mul
            (measurable_expWeight (Fintype.card { u : P // u ≠ y } + 1))
        have hm_2prod : Measurable (fun w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ =>
            (2 : ℝ≥0∞) * (ENNReal.ofReal ((∑ i ∈ S₁, w i) * (∑ j ∈ S₂, w j)) *
              expWeight (Fintype.card { u : P // u ≠ y } + 1) w)) :=
          measurable_const.mul hm_prod
        rw [hcongr, lintegral_add_left hm_2prod,
          lintegral_const_mul _ hm_prod,
          lintegral_expWeight_sum_mul_sum hdisj, lintegral_expWeight_sum_sq S₂]
        have hlt := erasedPredRank_lt_erasedSuccRank y g
        have hsr_le : erasedSuccRank y g ≤ Fintype.card { u : P // u ≠ y } + 1 := by have := erasedSuccRank_le_card y g; omega
        have hc1 : S₁.card = erasedPredRank y g - rank g xQ :=
          card_filter_fin_Ico hc.le (by omega)
        have hc2 : S₂.card = legalSlots y g := card_filter_fin_Ico hlt.le hsr_le
        rw [hc1, hc2]
        have hnat : ((2 * ((erasedPredRank y g - rank g xQ) * legalSlots y g) +
            legalSlots y g * (legalSlots y g + 1) : ℕ) : ℝ) =
            (legalSlots y g : ℝ) *
              (2 * ((erasedPredRank y g - rank g xQ : ℕ) : ℝ) + (legalSlots y g : ℝ) + 1) := by
          push_cast; ring
        rw [← hnat, ENNReal.ofReal_natCast]
        push_cast; ring
      · simp only [hc, ↓reduceIte]
        rw [← lintegral_zero]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∉ A_pos := fun hm => hc ((hU_sign g hw').2.mp hm)
          simp [Set.indicator_of_notMem hmem]
        · simp [expWeight, Set.indicator_of_notMem hw]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun g _ => by positivity), hsum_B_mom]
  -- Also note finiteness of `∫_{A_pos} U dρ`, `∫_{L>0} L dρ`, `∫_{L>0} L^2 dρ`:
  have hI_pos_U_lt_top :
      ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤ := by
    rw [lintegral_pinned xQ (fun z => A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z)
      ((ENNReal.measurable_ofReal.comp hU_m).indicator hApos_m)]
    refine ENNReal.sum_lt_top.mpr fun g _ => ?_
    by_cases hc : rank g xQ < erasedPredRank y g
    · let S₁ : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
        rank g xQ ≤ i.val ∧ i.val < erasedPredRank y g
      have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ, ENNReal.ofReal (∑ i ∈ S₁, w i) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume := by
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∈ A_pos := (hU_sign g hw').2.mpr hc
          rw [Set.indicator_of_mem hmem, hU_pos_eq g hw' hc]
        · simp [expWeight, Set.indicator_of_notMem hw]
      rw [hcongr, lintegral_expWeight_sum S₁]
      exact ENNReal.natCast_lt_top _
    · have h0 : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume = 0 := by
        rw [← lintegral_zero]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∉ A_pos := fun hm => hc ((hU_sign g hw').2.mp hm)
          simp [Set.indicator_of_notMem hmem]
        · simp [expWeight, Set.indicator_of_notMem hw]
      rw [h0]; exact ENNReal.zero_lt_top
  have hI_L_all_lt_top :
      ∫⁻ z, {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤ := by
    rw [lintegral_pinned xQ (fun z => {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) z)
      ((ENNReal.measurable_ofReal.comp hL_m).indicator (measurableSet_lt measurable_const hL_m))]
    refine ENNReal.sum_lt_top.mpr fun g _ => ?_
    by_cases hc : rank g xQ < erasedSuccRank y g
    · let S : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
        rank g xQ ≤ i.val ∧ i.val < erasedSuccRank y g
      have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ, ENNReal.ofReal (∑ i ∈ S, w i) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume := by
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∈ {z | 0 < pinUpperY y xQ z} := (hL_sign g hw').mpr hc
          rw [Set.indicator_of_mem hmem, hL_pos_eq g hw' hc]
        · simp [expWeight, Set.indicator_of_notMem hw]
      rw [hcongr, lintegral_expWeight_sum S]
      exact ENNReal.natCast_lt_top _
    · have h0 : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume = 0 := by
        rw [← lintegral_zero]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∉ {z | 0 < pinUpperY y xQ z} := fun hm => hc ((hL_sign g hw').mp hm)
          simp [Set.indicator_of_notMem hmem]
        · simp [expWeight, Set.indicator_of_notMem hw]
      rw [h0]; exact ENNReal.zero_lt_top
  have hI_L2_all_lt_top :
      ∫⁻ z, {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z *
        pinnedDensity { u : P // u ≠ y } xQ z ∂volume < ⊤ := by
    rw [lintegral_pinned xQ (fun z => {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) z)
      ((ENNReal.measurable_ofReal.comp (hL_m.pow_const 2)).indicator (measurableSet_lt measurable_const hL_m))]
    refine ENNReal.sum_lt_top.mpr fun g _ => ?_
    by_cases hc : rank g xQ < erasedSuccRank y g
    · let S : Finset (Fin (Fintype.card { u : P // u ≠ y } + 1)) := Finset.univ.filter fun i =>
        rank g xQ ≤ i.val ∧ i.val < erasedSuccRank y g
      have hcongr : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume =
          ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ, ENNReal.ofReal ((∑ i ∈ S, w i) ^ 2) * expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume := by
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∈ {z | 0 < pinUpperY y xQ z} := (hL_sign g hw').mpr hc
          rw [Set.indicator_of_mem hmem, hL_pos_eq g hw' hc]
        · simp [expWeight, Set.indicator_of_notMem hw]
      rw [hcongr, lintegral_expWeight_sum_sq S]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩)
    · have h0 : ∫⁻ w : Fin (Fintype.card { u : P // u ≠ y } + 1) → ℝ,
          {z | 0 < pinUpperY y xQ z}.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2)) (pinnedMap xQ g w) *
            expWeight (Fintype.card { u : P // u ≠ y } + 1) w ∂volume = 0 := by
        rw [← lintegral_zero]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card { u : P // u ≠ y } + 1) => Set.Ioi (0 : ℝ))
        · have hw' : ∀ i, 0 < w i := fun i => hw i (Set.mem_univ _)
          have hmem : pinnedMap xQ g w ∉ {z | 0 < pinUpperY y xQ z} := fun hm => hc ((hL_sign g hw').mp hm)
          simp [Set.indicator_of_notMem hmem]
        · simp [expWeight, Set.indicator_of_notMem hw]
      rw [h0]; exact ENNReal.zero_lt_top
  -- Steps A & B via hoisted continuum FKG + slab Cauchy-Schwarz lemmas:
  set c₀ : ℝ := (1 - p - B) / b
  have hc0_nn : 0 ≤ c₀ := by
    have hv_nn : 0 ≤ 1 - p - B := by rw [← prob_window_eq h1 h2]; exact prob_nonneg _
    exact div_nonneg hv_nn hb_pos.le
  have hc0_eq : c₀ * (b * (linExtCard P : ℝ)) = (1 - p - B) * (linExtCard P : ℝ) := by
    dsimp only [c₀]; field_simp [hb_pos.ne']
  have hslab_fkg := fun {a d : ℝ} (ha : 0 ≤ a) (had : a < d) =>
    lem_pin_fkg_slab y xQ hc0_nn (mul_pos hb_pos hEP_pos) hc0_eq hI_mid_1 hI_mid_L ha had
  have hmain_δ := fun (δ : ℝ) (hδ : 0 < δ) =>
    lem_pin_slab_bound y xQ hc0_nn hI_L_all_lt_top hI_L2_all_lt_top hslab_fkg hδ
  -- Step C: Let `δ → 0+` and plug in the evaluated moments!
  have hLHS_split :
      ENNReal.ofReal c₀ *
        (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
          pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
      (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z *
        (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) =
      ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) *
        (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
    have hm_LU : Measurable (fun z => A_pos.indicator
        (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) z *
        pinnedDensity { u : P // u ≠ y } xQ z) :=
      ((ENNReal.measurable_ofReal.comp (hL_m.sub hU_m)).indicator hApos_m).mul hρ_m
    have hm_cLU : Measurable (fun a => ENNReal.ofReal c₀ *
        (A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z - pinLowerY y xQ z)) a *
          pinnedDensity { u : P // u ≠ y } xQ a)) :=
      measurable_const.mul hm_LU
    rw [← lintegral_const_mul _ hm_LU, ← lintegral_add_left hm_cLU]
    refine lintegral_congr fun z => ?_
    by_cases hc : z ∈ PinnedCone { u : P // u ≠ y } xQ
    · by_cases h : 0 < pinLowerY y xQ z
      · have hmA : z ∈ A_pos := h
        have hUL := pinLowerY_le_pinUpperY_of_mem_pinnedCone y xQ hc
        simp only [Set.indicator_of_mem hmA]
        rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul hc0_nn,
          ← ENNReal.ofReal_add (mul_nonneg hc0_nn (sub_nonneg.mpr hUL))
            (mul_nonneg h.le (sub_nonneg.mpr hUL))]
        congr 2; ring
      · have hmA : z ∉ A_pos := h
        simp [Set.indicator_of_notMem hmA]
    · simp [pinnedDensity, Set.indicator_of_notMem hc]
  have hL2_eq_ne_top :
      ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
        pinLowerY y xQ z ^ 2)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≠ ⊤ := by
    rw [hI_pos_L2U2]; exact ENNReal.ofReal_ne_top
  have hLU_ne_top :
      ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z -
        pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume ≠ ⊤ := by
    rw [hI_pos_LU]; exact ENNReal.ofReal_ne_top
  have hfinal_enn :
      ENNReal.ofReal ((c₀ + 1) * (B * (linExtCard P : ℝ))) ≤
      ENNReal.ofReal (2 * (linExtCard P : ℝ) *
        expect P (fun f : LinExt P =>
          if rank f x < predRank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0)) := by
    have hlow : ENNReal.ofReal ((c₀ + 1) * (B * (linExtCard P : ℝ))) ≤
        ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal ((c₀ + pinLowerY y xQ z) *
          (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume := by
      rw [← hLHS_split, hI_pos_LU]
      have hB_nn : 0 ≤ B * (linExtCard P : ℝ) := mul_nonneg (prob_nonneg _) hEP_pos.le
      calc ENNReal.ofReal ((c₀ + 1) * (B * (linExtCard P : ℝ)))
          = ENNReal.ofReal (c₀ * (B * (linExtCard P : ℝ))) + ENNReal.ofReal (B * (linExtCard P : ℝ)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hc0_nn hB_nn) hB_nn]; congr 1; ring
        _ = ENNReal.ofReal c₀ * ENNReal.ofReal (B * (linExtCard P : ℝ)) +
            ENNReal.ofReal (B * (linExtCard P : ℝ)) := by
            rw [ENNReal.ofReal_mul hc0_nn]
        _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (B * (linExtCard P : ℝ)) +
            ∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z *
              (pinUpperY y xQ z - pinLowerY y xQ z))) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume :=
            add_le_add le_rfl hI_pos_ULU_ge
    rw [← hI_pos_L2U2]
    set LHS_r := (c₀ + 1) * (B * (linExtCard P : ℝ))
    set RHS_r := (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
      pinLowerY y xQ z ^ 2)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume).toReal
    set K1 := (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
      pinnedDensity { u : P // u ≠ y } xQ z ∂volume).toReal
    set K2 := (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z -
      pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume).toReal
    have hle_δ : ∀ δ : ℝ, 0 < δ → LHS_r ≤ RHS_r + 2 * δ * K1 + δ * K2 := by
      intro δ hδ
      have h_enn : ENNReal.ofReal ((c₀ + 1) * (B * (linExtCard P : ℝ))) ≤
          (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
              pinLowerY y xQ z ^ 2)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
            ENNReal.ofReal (2 * δ) *
              (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
                pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
            ENNReal.ofReal δ *
              (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z -
                pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) :=
        le_trans hlow (hmain_δ δ hδ)
      have hfin_rhs :
          (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z ^ 2 -
              pinLowerY y xQ z ^ 2)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
            ENNReal.ofReal (2 * δ) *
              (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinLowerY y xQ z)) z *
                pinnedDensity { u : P // u ≠ y } xQ z ∂volume) +
            ENNReal.ofReal δ *
              (∫⁻ z, A_pos.indicator (fun z => ENNReal.ofReal (pinUpperY y xQ z -
                pinLowerY y xQ z)) z * pinnedDensity { u : P // u ≠ y } xQ z ∂volume) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hL2_eq_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_pos_U_lt_top.ne⟩,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLU_ne_top⟩
      have hr := ENNReal.toReal_mono hfin_rhs h_enn
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (mul_nonneg (prob_nonneg _) hEP_pos.le)),
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hL2_eq_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_pos_U_lt_top.ne⟩)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLU_ne_top),
        ENNReal.toReal_add hL2_eq_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_pos_U_lt_top.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at hr
      exact hr
    have hLR : LHS_r ≤ RHS_r := by
      by_contra hgt; push Not at hgt
      have hK1_nn : 0 ≤ K1 := ENNReal.toReal_nonneg
      have hK2_nn : 0 ≤ K2 := ENNReal.toReal_nonneg
      let δ₀ : ℝ := (LHS_r - RHS_r) / (2 * K1 + K2 + 1)
      have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by linarith)
      have hcontra := hle_δ δ₀ hδ₀_pos
      have hmul : δ₀ * (2 * K1 + K2 + 1) = LHS_r - RHS_r :=
        div_mul_cancel₀ _ (by linarith)
      nlinarith
    rw [← ENNReal.ofReal_toReal hL2_eq_ne_top]
    exact ENNReal.ofReal_le_ofReal hLR
  have hr_final := (ENNReal.ofReal_le_ofReal_iff (by
    refine mul_nonneg (mul_nonneg (by norm_num) hEP_pos.le) ?_
    unfold expect
    refine div_nonneg (Finset.sum_nonneg fun f _ => ?_) hEP_pos.le
    split_ifs with hf
    · have hpr := predRank_lt_rank f y
      have : (rank f x : ℝ) ≤ (rank f y : ℝ) := by exact_mod_cast (show rank f x ≤ rank f y by omega)
      linarith
    · exact le_rfl)).mp hfinal_enn
  dsimp only [c₀] at hr_final
  have h2E_pos : 0 < 2 * (linExtCard P : ℝ) := by linarith
  have hrew : (1 - p - B) / b + 1 = 1 + (1 - p - B) / b := by ring
  rw [hrew] at hr_final
  nlinarith

/-!
## 3. Lemma 5.1(i): Delayed Gap Inequalities
-/

/-- The delayed-gap slope function `C(B) = (s(s - B)/2 - q^2) / (q + q^2 - q B)` at `q = 311/1000`. -/
noncomputable def delayedC (B : ℝ) : ℝ :=
  (sCut * (sCut - B) / 2 - qCut ^ 2) / (qCut + qCut ^ 2 - qCut * B)

/-- Combined positive/negative lower bound before substituting `qCut`:
    `h_y - h_x ≥ (1 - p)/2 + ((1 - p)(1 - p - B)/2 - p^2)/b`. -/
lemma expRank_sub_ge_delayed_raw {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    let p := probLt P y x
    let B := prob P (fun f : LinExt P => rank f x < predRank f y)
    let b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
    (1 - p) / 2 + ((1 - p) * (1 - p - B) / 2 - p ^ 2) / b ≤
      expRank P y - expRank P x := by
  classical
  intro p B b
  have hpack := lem_packing_bound h1 h2
  have hB_mom := lem_delayed_B_moment h1 h2
  have hneg := expect_neg_diff_pos_le h1 h2
  -- Decompose `expRank P y - expRank P x` into the three disjoint events!
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  have hne_pr : ∀ f : LinExt P, rank f x ≠ predRank f y := by
    intro f heq
    have hpos : 0 < predRank f y := by have := rank_pos f x; omega
    unfold predRank at heq hpos
    by_cases hne : (predSet y).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)] at heq
      obtain ⟨u, hu_mem, hu_eq⟩ := Finset.exists_mem_eq_sup' hne (fun u => rank f u)
      rw [hu_eq] at heq
      have hux : u = x := f.1.injective (Fin.ext (by simp only [rank] at heq; omega))
      have hlt : u < y := (Finset.mem_filter.mp hu_mem).2
      rw [hux] at hlt; exact h1 hlt.le
    · rw [dite_eq_right_of_eq_false (eq_false hne)] at hpos
      omega
  have hdecomp :
      (fun f : LinExt P => (rank f y : ℝ) - (rank f x : ℝ)) =
      fun f =>
        (if predRank f y < rank f x ∧ rank f x < rank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) +
        (if rank f x < predRank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) -
        ((rank f x - rank f y : ℕ) : ℝ) := by
    ext f
    have hpr := predRank_lt_rank f y
    have hnp := hne_pr f
    by_cases h1' : rank f x < predRank f y
    · have h2' : ¬ (predRank f y < rank f x ∧ rank f x < rank f y) := by omega
      have hsub0 : rank f x - rank f y = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [h1', h2', hsub0]
    · by_cases h2' : rank f x < rank f y
      · have h3' : predRank f y < rank f x ∧ rank f x < rank f y := ⟨by omega, h2'⟩
        have hsub0 : rank f x - rank f y = 0 := Nat.sub_eq_zero_of_le h2'.le
        simp [h1', h3', hsub0]
      · have h3' : ¬ (predRank f y < rank f x ∧ rank f x < rank f y) := fun h => h2' h.2
        have hge : rank f y ≤ rank f x := not_lt.mp h2'
        simp only [h1', h3', ↓reduceIte, add_zero, zero_sub]
        rw [Nat.cast_sub hge]; ring
  have hmean : expRank P y - expRank P x =
      expect P (fun f : LinExt P =>
        if predRank f y < rank f x ∧ rank f x < rank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) +
      expect P (fun f : LinExt P =>
        if rank f x < predRank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) -
      expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) := by
    unfold expRank
    rw [← expect_sub, hdecomp, expect_sub, expect_add]
  have halg :
      ((1 - p - B) / 2 + (1 - p - B) ^ 2 / (2 * b)) +
        (B / 2 * (1 + (1 - p - B) / b)) - p * (p / b) =
      (1 - p) / 2 + ((1 - p) * (1 - p - B) / 2 - p ^ 2) / b := by
    ring
  linarith

/-- **Lemma 5.1(i), general form**: for incomparable `x, y` with `probLt P y x ≤ 311/1000`,
    `H_0 = h_x - M_y ≥ 2`, `B = Pr(rank x < predRank y) ≤ t ≤ 150/1000`, and any `0 ≤ c` satisfying
    the two endpoint checks `c ≤ C(t)` and `c * (2 + t) ≤ 2 * C(0)`:
    `h_y - h_x ≥ 344/1000 + C(B)(H_0 + B) ≥ 344/1000 + c(H_0 + t)`. -/
theorem lem_delayed_B_general {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hp_le : probLt P y x ≤ qCut)
    (hH0 : (2 : ℝ) ≤ expRank P x - expPredRank P y)
    {t c : ℝ} (ht_nn : 0 ≤ t) (ht_le : t ≤ 150 / 1000)
    (hB_le : prob P (fun f : LinExt P => rank f x < predRank f y) ≤ t)
    (_hc_nn : 0 ≤ c) (hc_t : c ≤ delayedC t) (hc_0 : c * (2 + t) ≤ delayedC 0 * 2) :
    (344 / 1000 : ℝ) + c * (expRank P x - expPredRank P y + t) ≤
      (344 / 1000 : ℝ) +
        delayedC (prob P (fun f : LinExt P => rank f x < predRank f y)) *
          (expRank P x - expPredRank P y +
            prob P (fun f : LinExt P => rank f x < predRank f y)) ∧
    (344 / 1000 : ℝ) +
        delayedC (prob P (fun f : LinExt P => rank f x < predRank f y)) *
          (expRank P x - expPredRank P y +
            prob P (fun f : LinExt P => rank f x < predRank f y)) ≤
      expRank P y - expRank P x := by
  set p := probLt P y x
  set B := prob P (fun f : LinExt P => rank f x < predRank f y)
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set H₀ := expRank P x - expPredRank P y
  have hp_pos : 0 < p := probLt_pos_of_incomp h2 h1
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  have hB_nn : 0 ≤ B := prob_nonneg _
  have hB_15 : B ≤ 150 / 1000 := le_trans hB_le ht_le
  -- First prove the second inequality: `344/1000 + C(B)(H_0 + B) ≤ h_y - h_x`.
  have hsecond : (344 / 1000 : ℝ) + delayedC B * (H₀ + B) ≤ expRank P y - expRank P x := by
    have hraw := expRank_sub_ge_delayed_raw h1 h2
    have h51 := lem_H0_add_B_le h1 h2
    have hconst : (344 / 1000 : ℝ) ≤ (1 - p) / 2 := by
      unfold qCut at hp_le; linarith
    have hnum_ge : sCut * (sCut - B) / 2 - qCut ^ 2 ≤ (1 - p) * (1 - p - B) / 2 - p ^ 2 := by
      unfold qCut at hp_le ⊢; unfold sCut; nlinarith
    have hnum_pos : 0 < sCut * (sCut - B) / 2 - qCut ^ 2 := by
      unfold qCut sCut; nlinarith
    have hden_le : p * (1 - B + p) ≤ qCut + qCut ^ 2 - qCut * B := by
      unfold qCut at hp_le ⊢; nlinarith
    have hden_pos : 0 < qCut + qCut ^ 2 - qCut * B := by
      unfold qCut; linarith
    have hH0B_le : H₀ + B ≤ (qCut + qCut ^ 2 - qCut * B) / b :=
      le_trans h51 (div_le_div_of_nonneg_right hden_le hb_pos.le)
    have hinv_b : (H₀ + B) / (qCut + qCut ^ 2 - qCut * B) ≤ 1 / b := by
      rw [div_le_div_iff₀ hden_pos hb_pos, one_mul]
      exact (le_div_iff₀ hb_pos).mp hH0B_le
    have hterm : delayedC B * (H₀ + B) ≤ ((1 - p) * (1 - p - B) / 2 - p ^ 2) / b := by
      calc delayedC B * (H₀ + B)
          = (sCut * (sCut - B) / 2 - qCut ^ 2) * ((H₀ + B) / (qCut + qCut ^ 2 - qCut * B)) := by
            unfold delayedC; ring
        _ ≤ (sCut * (sCut - B) / 2 - qCut ^ 2) * (1 / b) :=
            mul_le_mul_of_nonneg_left hinv_b hnum_pos.le
        _ = (sCut * (sCut - B) / 2 - qCut ^ 2) / b := by ring
        _ ≤ ((1 - p) * (1 - p - B) / 2 - p ^ 2) / b :=
            div_le_div_of_nonneg_right hnum_ge hb_pos.le
    linarith
  -- Second prove the first inequality: `c * (H_0 + t) ≤ C(B) * (H_0 + B)`.
  have hfirst : c * (H₀ + t) ≤ delayedC B * (H₀ + B) := by
    have hD_pos : ∀ u : ℝ, u ≤ 150 / 1000 → 0 < qCut + qCut ^ 2 - qCut * u := fun u hu => by
      unfold qCut; linarith
    -- `C` is decreasing on `[0, 0.15]`, so `C(B) ≥ C(t) ≥ c`:
    have hCB_ge_Ct : delayedC t ≤ delayedC B := by
      unfold delayedC
      rw [div_le_div_iff₀ (hD_pos t ht_le) (hD_pos B hB_15)]
      unfold qCut sCut; nlinarith
    have hCB_ge_c : c ≤ delayedC B := le_trans hc_t hCB_ge_Ct
    -- Since `C(B) ≥ c` and `H_0 ≥ 2`, it suffices to show `c * (2 + t) ≤ C(B) * (2 + B)`!
    suffices h2B : c * (2 + t) ≤ delayedC B * (2 + B) by
      have : (delayedC B - c) * 2 ≤ (delayedC B - c) * H₀ :=
        mul_le_mul_of_nonneg_left hH0 (sub_nonneg.mpr hCB_ge_c)
      nlinarith
    -- Clearing denominator `D(B) > 0` yields a concave quadratic in `B`, checked at `B = 0` and `B = t`!
    by_cases ht0 : t = 0
    · have hB0 : B = 0 := le_antisymm (ht0 ▸ hB_le) hB_nn
      rw [ht0, hB0]; simpa [ht0] using hc_0
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      unfold delayedC at hc_t hc_0 ⊢
      have hQ0 : 0 ≤ (sCut * sCut / 2 - qCut ^ 2) * 2 - c * (2 + t) * (qCut + qCut ^ 2) := by
        have h0 := (le_div_iff₀ (hD_pos 0 (by norm_num))).mp (by
          have : c * (2 + t) / 2 ≤ (sCut * (sCut - 0) / 2 - qCut ^ 2) / (qCut + qCut ^ 2 - qCut * 0) := by
            linarith
          simpa using this)
        linarith
      have hQt : 0 ≤ (sCut * (sCut - t) / 2 - qCut ^ 2) * (2 + t) -
          c * (2 + t) * (qCut + qCut ^ 2 - qCut * t) := by
        have ht' := (le_div_iff₀ (hD_pos t ht_le)).mp hc_t
        have h2t : 0 < 2 + t := by linarith
        nlinarith
      -- Concave quadratic identity:
      -- `t * Q(B) = (t - B) * Q(0) + B * Q(t) + (sCut / 2) * t * B * (t - B) ≥ 0`!
      have hid :
          t * ((sCut * (sCut - B) / 2 - qCut ^ 2) * (2 + B) -
              c * (2 + t) * (qCut + qCut ^ 2 - qCut * B)) =
          (t - B) * ((sCut * sCut / 2 - qCut ^ 2) * 2 - c * (2 + t) * (qCut + qCut ^ 2)) +
          B * ((sCut * (sCut - t) / 2 - qCut ^ 2) * (2 + t) -
              c * (2 + t) * (qCut + qCut ^ 2 - qCut * t)) +
          (sCut / 2) * t * B * (t - B) := by ring
      have hs_pos : (0 : ℝ) < sCut := by unfold sCut; norm_num
      have hQB_nn : 0 ≤ (sCut * (sCut - B) / 2 - qCut ^ 2) * (2 + B) -
          c * (2 + t) * (qCut + qCut ^ 2 - qCut * B) := by
        have hmul : 0 ≤ t * ((sCut * (sCut - B) / 2 - qCut ^ 2) * (2 + B) -
            c * (2 + t) * (qCut + qCut ^ 2 - qCut * B)) := by
          rw [hid]
          exact add_nonneg (add_nonneg (mul_nonneg (by linarith) hQ0) (mul_nonneg hB_nn hQt))
            (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ht_pos.le) hB_nn) (by linarith))
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (hD_pos B hB_15)]
      linarith
  exact ⟨by linarith, hsecond⟩

/-- **Lemma 5.1(i)** at `t = 0, c = 344/1000` (when `B = 0`). -/
theorem lem_delayed_B_zero {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hp_le : probLt P y x ≤ qCut)
    (hH0 : (2 : ℝ) ≤ expRank P x - expPredRank P y)
    (hB0 : prob P (fun f : LinExt P => rank f x < predRank f y) = 0) :
    (344 / 1000 : ℝ) + (344 / 1000 : ℝ) * (expRank P x - expPredRank P y) ≤
      expRank P y - expRank P x := by
  have h := lem_delayed_B_general h1 h2 hp_le hH0 (t := 0) (c := 344 / 1000)
    le_rfl (by norm_num) hB0.le (by norm_num)
    (by unfold delayedC qCut sCut; norm_num)
    (by unfold delayedC qCut sCut; norm_num)
  linarith [h.1, h.2]

/-- **Lemma 5.1(i)** at `t = 97/1000, c = 283/1000`. -/
theorem lem_delayed_B_097 {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hp_le : probLt P y x ≤ qCut)
    (hH0 : (2 : ℝ) ≤ expRank P x - expPredRank P y)
    (hB_le : prob P (fun f : LinExt P => rank f x < predRank f y) ≤ 97 / 1000) :
    (344 / 1000 : ℝ) + (283 / 1000 : ℝ) * (expRank P x - expPredRank P y + 97 / 1000) ≤
      expRank P y - expRank P x := by
  have h := lem_delayed_B_general h1 h2 hp_le hH0 (t := 97 / 1000) (c := 283 / 1000)
    (by norm_num) (by norm_num) hB_le (by norm_num)
    (by unfold delayedC qCut sCut; norm_num)
    (by unfold delayedC qCut sCut; norm_num)
  linarith [h.1, h.2]

/-- **Lemma 5.1(i)** at `t = 150/1000, c = 246/1000`. -/
theorem lem_delayed_B_150 {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hp_le : probLt P y x ≤ qCut)
    (hH0 : (2 : ℝ) ≤ expRank P x - expPredRank P y)
    (hB_le : prob P (fun f : LinExt P => rank f x < predRank f y) ≤ 150 / 1000) :
    (344 / 1000 : ℝ) + (246 / 1000 : ℝ) * (expRank P x - expPredRank P y + 150 / 1000) ≤
      expRank P y - expRank P x := by
  have h := lem_delayed_B_general h1 h2 hp_le hH0 (t := 150 / 1000) (c := 246 / 1000)
    (by norm_num) (by norm_num) hB_le (by norm_num)
    (by unfold delayedC qCut sCut; norm_num)
    (by unfold delayedC qCut sCut; norm_num)
  linarith [h.1, h.2]

/-!
## 4. Lemma 5.1(ii): Minimal `y` After Nonminimal `x`
-/

/-- If `y` is minimal and `x` is nonminimal (incomparable), then `b_{-1} ≤ b_{-2}` and `2 b ≤ p`. -/
lemma prob_neg_two_ge_b_of_min_nonmin {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hy_min : ∀ u : P, ¬ u < y) (hx_nmin : ∃ u : P, u < x) :
    prob P (fun f : LinExt P => rank f y = rank f x + 1) ≤
      prob P (fun f : LinExt P => rank f x = rank f y + 2) := by
  classical
  rw [prob_adj_symm h1 h2]
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  have hneP : Nonempty (LinExt P) := Fintype.card_pos_iff.mp (linExtCard_pos (P := P))
  -- For `f` with `rank f x = rank f y + 1`, swap `y` with its immediate predecessor `zOf f` in `f`.
  have hy_ge2 : ∀ f : LinExt P, rank f x = rank f y + 1 → 1 ≤ (f.1 y).val := fun f hf => by
    obtain ⟨u₀, hu₀⟩ := hx_nmin
    have hlt : (f.1 u₀).val < (f.1 x).val := Fin.lt_def.mp (f.2 hu₀)
    have hu₀y : u₀ ≠ y := fun h => h2 (h ▸ hu₀.le)
    have hne_v : (f.1 u₀).val ≠ (f.1 y).val := fun h => hu₀y (f.1.injective (Fin.ext h))
    simp only [rank] at hf; omega
  let zOf : (f : LinExt P) → rank f x = rank f y + 1 → P := fun f hf =>
    f.1.symm ⟨(f.1 y).val - 1, by have := hy_ge2 f hf; have := (f.1 y).isLt; omega⟩
  have hz_val : ∀ (f : LinExt P) (hf : rank f x = rank f y + 1),
      (f.1 (zOf f hf)).val = (f.1 y).val - 1 := fun f hf => by
    simp [zOf]
  have hzy : ∀ (f : LinExt P) (hf : rank f x = rank f y + 1), ¬ zOf f hf ≤ y := fun f hf h => by
    rcases eq_or_lt_of_le h with heq | hlt
    · have h1' := hz_val f hf; have := hy_ge2 f hf; rw [heq] at h1'; omega
    · exact hy_min _ hlt
  have hyz : ∀ (f : LinExt P) (hf : rank f x = rank f y + 1), ¬ y ≤ zOf f hf := fun f hf h => by
    have hle : (f.1 y).val ≤ (f.1 (zOf f hf)).val := by
      rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · exact (Fin.lt_def.mp (f.2 hlt)).le
    have h1' := hz_val f hf; have := hy_ge2 f hf; omega
  have hadj : ∀ (f : LinExt P) (hf : rank f x = rank f y + 1),
      rank f y = rank f (zOf f hf) + 1 := fun f hf => by
    have h1' := hz_val f hf; have := hy_ge2 f hf; simp only [rank]; omega
  let φ : LinExt P → LinExt P := fun f =>
    if hf : rank f x = rank f y + 1 then
      swapAdjacent f (hzy f hf) (hyz f hf) (hadj f hf)
    else Classical.choice hneP
  have hφ_eq : ∀ (f : LinExt P) (hf : rank f x = rank f y + 1),
      φ f = swapAdjacent f (hzy f hf) (hyz f hf) (hadj f hf) := fun f hf => by
    unfold φ; rw [dite_eq_left_of_eq_true (eq_true hf)]
  have hmem : ∀ f : LinExt P, rank f x = rank f y + 1 → rank (φ f) x = rank (φ f) y + 2 := by
    intro f hf
    rw [hφ_eq f hf]
    have hzv := hz_val f hf
    have hge := hy_ge2 f hf
    have hxz : x ≠ zOf f hf := fun h => by
      have : (f.1 x).val = (f.1 (zOf f hf)).val := congrArg (fun u => (f.1 u).val) h
      simp only [rank] at hf; omega
    have h1' : ((swapAdjacent f (hzy f hf) (hyz f hf) (hadj f hf)).1 x).val = (f.1 x).val := by
      rw [swapAdjacent_apply, Equiv.swap_apply_of_ne_of_ne hxz hxy]
    have h2' : ((swapAdjacent f (hzy f hf) (hyz f hf) (hadj f hf)).1 y).val = (f.1 (zOf f hf)).val := by
      rw [swapAdjacent_apply, Equiv.swap_apply_right]
    dsimp only [rank] at hf ⊢
    omega
  refine prob_le_of_inj (fun f => ⟨φ f.1, hmem f.1 f.2⟩) ?_
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq_sub
  apply Subtype.ext
  have heq : swapAdjacent f₁ (hzy f₁ hf₁) (hyz f₁ hf₁) (hadj f₁ hf₁) =
      swapAdjacent f₂ (hzy f₂ hf₂) (hyz f₂ hf₂) (hadj f₂ hf₂) := by
    have h := congrArg Subtype.val heq_sub
    dsimp only at h
    rwa [hφ_eq f₁ hf₁, hφ_eq f₂ hf₂] at h
  have hy1_s : ((swapAdjacent f₁ (hzy f₁ hf₁) (hyz f₁ hf₁) (hadj f₁ hf₁)).1 y).val = (f₁.1 y).val - 1 := by
    rw [swapAdjacent_apply, Equiv.swap_apply_right, hz_val f₁ hf₁]
  have hy2_s : ((swapAdjacent f₂ (hzy f₂ hf₂) (hyz f₂ hf₂) (hadj f₂ hf₂)).1 y).val = (f₂.1 y).val - 1 := by
    rw [swapAdjacent_apply, Equiv.swap_apply_right, hz_val f₂ hf₂]
  have hz1_s : ((swapAdjacent f₁ (hzy f₁ hf₁) (hyz f₁ hf₁) (hadj f₁ hf₁)).1 (zOf f₁ hf₁)).val = (f₁.1 y).val := by
    rw [swapAdjacent_apply, Equiv.swap_apply_left]
  have hz2_s : ((swapAdjacent f₂ (hzy f₂ hf₂) (hyz f₂ hf₂) (hadj f₂ hf₂)).1 (zOf f₂ hf₂)).val = (f₂.1 y).val := by
    rw [swapAdjacent_apply, Equiv.swap_apply_left]
  have hy_val : (f₁.1 y).val = (f₂.1 y).val := by
    have h := congrArg (fun f : LinExt P => (f.1 y).val) heq
    have := hy_ge2 f₁ hf₁; have := hy_ge2 f₂ hf₂
    omega
  have hz_eq : zOf f₁ hf₁ = zOf f₂ hf₂ := by
    have h1' : ((swapAdjacent f₁ (hzy f₁ hf₁) (hyz f₁ hf₁) (hadj f₁ hf₁)).1 (zOf f₁ hf₁)).val =
        ((swapAdjacent f₂ (hzy f₂ hf₂) (hyz f₂ hf₂) (hadj f₂ hf₂)).1 (zOf f₂ hf₂)).val := by
      omega
    rw [heq] at h1'
    exact (swapAdjacent f₂ (hzy f₂ hf₂) (hyz f₂ hf₂) (hadj f₂ hf₂)).1.injective (Fin.ext h1')
  apply Subtype.ext; apply Equiv.ext; intro u; apply Fin.ext
  by_cases huy : u = y
  · rw [huy]; exact hy_val
  · by_cases huz : u = zOf f₁ hf₁
    · rw [huz, hz_val f₁ hf₁, hz_eq, hz_val f₂ hf₂, hy_val]
    · have huz2 : u ≠ zOf f₂ hf₂ := hz_eq ▸ huz
      have h := congrArg (fun f : LinExt P => (f.1 u).val) heq
      have hu1 : ((swapAdjacent f₁ (hzy f₁ hf₁) (hyz f₁ hf₁) (hadj f₁ hf₁)).1 u).val = (f₁.1 u).val := by
        rw [swapAdjacent_apply, Equiv.swap_apply_of_ne_of_ne huz huy]
      have hu2 : ((swapAdjacent f₂ (hzy f₂ hf₂) (hyz f₂ hf₂) (hadj f₂ hf₂)).1 u).val = (f₂.1 u).val := by
        rw [swapAdjacent_apply, Equiv.swap_apply_of_ne_of_ne huz2 huy]
      exact hu1.symm.trans (h.trans hu2)

/-- From Kahn-Saks log-concavity + no internal zeros on `(y, x)`, the negative-distance tail sums
    `S_k = Pr(rank x - rank y ≥ k)` are log-concave (`S_{k-1} * S_{k+1} ≤ S_k^2` for `k ≥ 2`). -/
lemma tail_prob_logconcave {x y : P} (hxy : x ≠ y) {k : ℕ} (hk : 2 ≤ k) :
    prob P (fun f : LinExt P => rank f y + (k - 1) ≤ rank f x) *
      prob P (fun f : LinExt P => rank f y + (k + 1) ≤ rank f x) ≤
    (prob P (fun f : LinExt P => rank f y + k ≤ rank f x)) ^ 2 := by
  classical
  let n := Fintype.card P
  let d : ℕ → ℝ := fun j => prob P (fun f : LinExt P => rank f x = rank f y + j)
  have hd_nn : ∀ j, 0 ≤ d j := fun j => prob_nonneg _
  have hd_zero : ∀ j, n ≤ j → d j = 0 := fun j hj => by
    dsimp only [d]; rw [prob_eq_card_div]
    have hemp : Finset.univ.filter (fun f : LinExt P => rank f x = rank f y + j) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := rank_pos f y; have := rank_le_card f x; omega
    simp [hemp]
  -- Core 2-by-2 determinant from log-concavity + no internal zeros:
  -- `d (k - 1) * d (k + 1 + r) ≤ d k * d (k + r)` for all `r : ℕ`.
  have hdet : ∀ r : ℕ, d (k - 1) * d (k + 1 + r) ≤ d k * d (k + r) := by
    intro r
    induction r with
    | zero =>
      simpa only [Nat.add_zero, sq] using
        (KahnSaks.lem_kahn_saks_logconcave (P := P) hxy.symm hk).le
    | succ r ih =>
      by_cases hkr : d (k + r) = 0
      · -- By no internal zeros, either `d (k - 1) = 0` or `d (k + 1 + (r + 1)) = 0`!
        rcases eq_or_lt_of_le (hd_nn (k - 1)) with h0 | hpos1
        · rw [← h0, zero_mul]; exact mul_nonneg (hd_nn _) (hd_nn _)
        · rcases eq_or_lt_of_le (hd_nn (k + 1 + (r + 1))) with h0 | hpos3
          · rw [← h0, mul_zero]; exact mul_nonneg (hd_nn _) (hd_nn _)
          · exfalso
            have hmid := KahnSaks.lem_kahn_saks_no_internal_zeros (P := P) (x := y) (y := x)
              (j₁ := k - 1) (j₂ := k + r) (j₃ := k + 1 + (r + 1))
              (by omega) (by omega) (by omega) hpos1 hpos3
            linarith
      · have hpos : 0 < d (k + r) := lt_of_le_of_ne (hd_nn _) (Ne.symm hkr)
        have hlc : d (k + r) * d (k + 1 + (r + 1)) ≤ d (k + 1 + r) ^ 2 := by
          have h := KahnSaks.lem_kahn_saks_logconcave (P := P) hxy.symm (j := k + 1 + r) (by omega)
          have h1' : k + 1 + r - 1 = k + r := by omega
          have h2' : k + 1 + r + 1 = k + 1 + (r + 1) := by omega
          rw [h1', h2'] at h
          exact h
        have hmul : d (k - 1) * d (k + 1 + (r + 1)) * d (k + r) ≤
            d k * d (k + (r + 1)) * d (k + r) := by
          have hidx : k + (r + 1) = k + 1 + r := by omega
          rw [hidx]
          calc d (k - 1) * d (k + 1 + (r + 1)) * d (k + r)
              = d (k - 1) * (d (k + r) * d (k + 1 + (r + 1))) := by ring
            _ ≤ d (k - 1) * (d (k + 1 + r) ^ 2) := mul_le_mul_of_nonneg_left hlc (hd_nn _)
            _ = (d (k - 1) * d (k + 1 + r)) * d (k + 1 + r) := by ring
            _ ≤ (d k * d (k + r)) * d (k + 1 + r) := mul_le_mul_of_nonneg_right ih (hd_nn _)
            _ = d k * d (k + 1 + r) * d (k + r) := by ring
        exact le_of_mul_le_mul_right hmul hpos
  -- Express `S_m` as `∑ r ∈ Finset.range n, d (m + r)`:
  have hS_eq : ∀ m : ℕ, 1 ≤ m →
      prob P (fun f : LinExt P => rank f y + m ≤ rank f x) = ∑ r ∈ Finset.range n, d (m + r) := by
    intro m hm
    simp_rw [d, prob_eq_expect]
    unfold expect
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only
    by_cases hle : rank f y + m ≤ rank f x
    · rw [ite_eq_left_iff.mpr fun h => (h hle).elim]
      rw [Finset.sum_eq_single (rank f x - (rank f y + m))]
      · split_ifs <;> first | rfl | omega
      · intro r _ hne
        split_ifs <;> first | rfl | omega
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_range]; have := rank_pos f y; have := rank_le_card f x; omega
    · rw [ite_eq_right_iff.mpr fun h => (hle h).elim]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs <;> first | rfl | omega
  -- Also `S_{k-1} = d (k - 1) + S_k` and `S_k = d k + S_{k+1}`!
  have hS_step : ∀ m : ℕ, 1 ≤ m →
      prob P (fun f : LinExt P => rank f y + m ≤ rank f x) =
        d m + prob P (fun f : LinExt P => rank f y + (m + 1) ≤ rank f x) := by
    intro m hm
    rw [hS_eq m hm, hS_eq (m + 1) (by omega)]
    have h1 : ∑ r ∈ Finset.range n, d (m + r) = ∑ r ∈ Finset.range (n + 1), d (m + r) := by
      rw [Finset.sum_range_succ, hd_zero _ (by omega), add_zero]
    rw [h1, Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by congr 1; omega
  have h1' := hS_step (k - 1) (by omega)
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub] at h1'
  have h2' := hS_step k (by omega)
  -- `S_k^2 - S_{k-1} * S_{k+1} = d k * S_k - d (k - 1) * S_{k+1} = ∑_{r < n} (d k * d (k + r) - d (k - 1) * d (k + 1 + r)) ≥ 0`!
  have hsum_nn : 0 ≤ d k * prob P (fun f : LinExt P => rank f y + k ≤ rank f x) -
      d (k - 1) * prob P (fun f : LinExt P => rank f y + (k + 1) ≤ rank f x) := by
    rw [hS_eq k (by omega), hS_eq (k + 1) (by omega), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun r _ => sub_nonneg.mpr (hdet r)
  have hdiff_eq :
      (prob P (fun f : LinExt P => rank f y + k ≤ rank f x)) ^ 2 -
        prob P (fun f : LinExt P => rank f y + (k - 1) ≤ rank f x) *
          prob P (fun f : LinExt P => rank f y + (k + 1) ≤ rank f x) =
      d k * prob P (fun f : LinExt P => rank f y + k ≤ rank f x) -
        d (k - 1) * prob P (fun f : LinExt P => rank f y + (k + 1) ≤ rank f x) := by
    rw [h1', sq]
    have h2'' : prob P (fun f : LinExt P => rank f y + k ≤ rank f x) *
        prob P (fun f : LinExt P => rank f y + k ≤ rank f x) =
        d k * prob P (fun f : LinExt P => rank f y + k ≤ rank f x) +
        prob P (fun f : LinExt P => rank f y + (k + 1) ≤ rank f x) *
          prob P (fun f : LinExt P => rank f y + k ≤ rank f x) := by
      conv_lhs => arg 1; rw [h2']
      ring
    linarith
  linarith

/-- **Improved negative-tail expectation bound when `y` is minimal and `x` is nonminimal**:
    `E[(rank x - rank y)_+] ≤ p + (p - b)^2 / b ≤ p^2 / b - p / 2`. -/
theorem expect_neg_diff_pos_le_of_min_nonmin {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hy_min : ∀ u : P, ¬ u < y) (hx_nmin : ∃ u : P, u < x) :
    let p := probLt P y x
    let b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
    expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) ≤ p ^ 2 / b - p / 2 := by
  classical
  intro p b
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  have hp_pos : 0 < p := probLt_pos_of_incomp h2 h1
  let n := Fintype.card P
  let S : ℕ → ℝ := fun k => prob P (fun f : LinExt P => rank f y + k ≤ rank f x)
  have hS1 : S 1 = p := by
    dsimp only [S, p, probLt]
    congr 1; ext f; simp only [rank, Fin.lt_def]; omega
  have hS2 : S 2 = p - b := by
    have hdisj : ∀ f : LinExt P, ¬ (rank f x = rank f y + 1 ∧ rank f y + 2 ≤ rank f x) :=
      fun _ h => by omega
    have hunion : (fun f : LinExt P => rank f x = rank f y + 1 ∨ rank f y + 2 ≤ rank f x) =
        (fun f : LinExt P => rank f y + 1 ≤ rank f x) := by
      ext f; omega
    have hu := prob_disjoint_union hdisj
    rw [hunion, ← prob_adj_symm h1 h2] at hu
    change S 2 = p - b
    linarith [hS1, hu]
  have hb2_ge : b ≤ prob P (fun f : LinExt P => rank f x = rank f y + 2) :=
    prob_neg_two_ge_b_of_min_nonmin h1 h2 hy_min hx_nmin
  have hS3_le : S 3 ≤ p - 2 * b := by
    have hdisj : ∀ f : LinExt P, ¬ (rank f x = rank f y + 2 ∧ rank f y + 3 ≤ rank f x) :=
      fun _ h => by omega
    have hunion : (fun f : LinExt P => rank f x = rank f y + 2 ∨ rank f y + 3 ≤ rank f x) =
        (fun f : LinExt P => rank f y + 2 ≤ rank f x) := by
      ext f; omega
    have hu := prob_disjoint_union hdisj
    rw [hunion] at hu
    change S 3 ≤ p - 2 * b
    linarith [hS2, hu, hb2_ge]
  have h2b_le_p : 2 * b ≤ p := by
    have hS3_nn : 0 ≤ S 3 := prob_nonneg _
    linarith
  have hS2_pos : 0 < S 2 := by linarith
  -- Geometric bound `S (2 + r) ≤ S 2 * (1 - b / S 2)^r` for all `r : ℕ` from `tail_prob_logconcave`:
  set ρ : ℝ := 1 - b / S 2
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]; rw [sub_nonneg, div_le_one hS2_pos]; linarith
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]; have : 0 < b / S 2 := div_pos hb_pos hS2_pos; linarith
  have hS3_ρ : S 3 ≤ ρ * S 2 := by
    have h1' : ρ * S 2 = S 2 - b := by dsimp only [ρ]; field_simp [hS2_pos.ne']
    linarith
  have hS_ratio : ∀ r : ℕ, S (2 + (r + 1)) * S 2 ≤ S (2 + r) * S 3 := by
    intro r
    induction r with
    | zero => simp [mul_comm]
    | succ r ih =>
      by_cases h0 : S (2 + (r + 1)) = 0
      · have hnext0 : S (2 + (r + 1 + 1)) = 0 := by
          refine le_antisymm ?_ (prob_nonneg _)
          rw [← h0]
          exact prob_mono fun f hf => by omega
        rw [hnext0, zero_mul]
        exact mul_nonneg (prob_nonneg _) (prob_nonneg _)
      · have hpos : 0 < S (2 + (r + 1)) := lt_of_le_of_ne (prob_nonneg _) (Ne.symm h0)
        have hlc := tail_prob_logconcave hxy (k := 2 + (r + 1)) (by omega)
        have hm1 : 2 + (r + 1) - 1 = 2 + r := by omega
        have hp1 : 2 + (r + 1) + 1 = 2 + (r + 1 + 1) := by omega
        rw [hm1, hp1] at hlc
        have hmul : S (2 + (r + 1 + 1)) * S 2 * S (2 + (r + 1)) ≤
            S (2 + (r + 1)) * S 3 * S (2 + (r + 1)) := by
          have hlc' : S (2 + r) * S (2 + (r + 1 + 1)) ≤ S (2 + (r + 1)) ^ 2 := hlc
          by_cases hprev0 : S (2 + r) = 0
          · have : S (2 + (r + 1)) = 0 := le_antisymm
              (hprev0 ▸ prob_mono fun f hf => by omega) (prob_nonneg _)
            exact (h0 this).elim
          · have hprev_pos : 0 < S (2 + r) := lt_of_le_of_ne (prob_nonneg _) (Ne.symm hprev0)
            have hstep : S (2 + r) * (S (2 + (r + 1 + 1)) * S 2) ≤
                S (2 + r) * (S (2 + (r + 1)) * S 3) := by
              calc S (2 + r) * (S (2 + (r + 1 + 1)) * S 2)
                  = (S (2 + r) * S (2 + (r + 1 + 1))) * S 2 := by ring
                _ ≤ S (2 + (r + 1)) ^ 2 * S 2 := mul_le_mul_of_nonneg_right hlc' hS2_pos.le
                _ = S (2 + (r + 1)) * (S (2 + (r + 1)) * S 2) := by ring
                _ ≤ S (2 + (r + 1)) * (S (2 + r) * S 3) := mul_le_mul_of_nonneg_left ih (prob_nonneg _)
                _ = S (2 + r) * (S (2 + (r + 1)) * S 3) := by ring
            have hcancel := le_of_mul_le_mul_left hstep hprev_pos
            exact mul_le_mul_of_nonneg_right hcancel hpos.le
        exact le_of_mul_le_mul_right hmul hpos
  have hS_geom : ∀ r : ℕ, S (2 + r) ≤ S 2 * ρ ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h1' := hS_ratio r
      have h2' : S (2 + (r + 1)) * S 2 ≤ S (2 + r) * (ρ * S 2) :=
        le_trans h1' (mul_le_mul_of_nonneg_left hS3_ρ (prob_nonneg _))
      have h3' : S (2 + (r + 1)) ≤ S (2 + r) * ρ := by
        have : S (2 + (r + 1)) * S 2 ≤ (S (2 + r) * ρ) * S 2 := by linarith
        exact le_of_mul_le_mul_right this hS2_pos
      calc S (2 + (r + 1)) ≤ S (2 + r) * ρ := h3'
        _ ≤ (S 2 * ρ ^ r) * ρ := mul_le_mul_of_nonneg_right ih hρ_nn
        _ = S 2 * ρ ^ (r + 1) := by rw [pow_succ]; ring
  -- Express `E[(rank x - rank y)_+] = ∑_{k=1}^n S k`:
  have hexp_eq : expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, S k := by
    simp_rw [S, prob_eq_expect]
    unfold expect
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_boole]
    have hcard : (Finset.Icc 1 n).filter (fun k => rank f y + k ≤ rank f x) =
        Finset.Icc 1 (rank f x - rank f y) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := rank_pos f y; have := rank_le_card f x; omega
    rw [hcard, Nat.card_Icc]; simp only [Nat.add_sub_cancel]
  -- Split `∑_{k=1}^n S k = S 1 + ∑_{r < n - 1} S (2 + r)`:
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, S k ≤ p + (p - b) ^ 2 / b := by
    by_cases hn1 : n ≤ 1
    · have hemp : Finset.Icc 1 n = {1} ∨ Finset.Icc 1 n = ∅ := by
        by_cases hn0 : n = 0
        · right; simp [hn0]
        · left; have : n = 1 := by omega
          simp [this]
      rcases hemp with h | h
      · rw [h, Finset.sum_singleton, hS1]; have : 0 ≤ (p - b) ^ 2 / b := by positivity
        linarith
      · rw [h, Finset.sum_empty]; have : 0 ≤ (p - b) ^ 2 / b := by positivity
        linarith
    · push Not at hn1
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), hS1]
      have hreindex : ∑ k ∈ Finset.Icc 2 n, S k = ∑ r ∈ Finset.range (n - 1), S (2 + r) := by
        refine Finset.sum_bij (fun k _ => k - 2)
          (fun k hk => by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun k₁ hk₁ k₂ hk₂ h => by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun r hr => ⟨2 + r, by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega, by omega⟩)
          (fun k hk => by rw [Finset.mem_Icc] at hk; congr 1; omega)
      rw [hreindex]
      have hgeom_sum : ∑ r ∈ Finset.range (n - 1), S (2 + r) ≤ (p - b) ^ 2 / b := by
        calc ∑ r ∈ Finset.range (n - 1), S (2 + r)
            ≤ ∑ r ∈ Finset.range (n - 1), S 2 * ρ ^ r := Finset.sum_le_sum fun r _ => hS_geom r
          _ = S 2 * ∑ r ∈ Finset.range (n - 1), ρ ^ r := (Finset.mul_sum _ _ _).symm
          _ ≤ S 2 * (1 / (1 - ρ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hS2_pos.le
              rw [geom_sum_eq hρ_lt1.ne]
              have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
              have hpow_nn : 0 ≤ ρ ^ (n - 1) := pow_nonneg hρ_nn _
              rw [show (ρ ^ (n - 1) - 1) / (ρ - 1) = (1 - ρ ^ (n - 1)) / (1 - ρ) by
                have hne : ρ - 1 ≠ 0 := by linarith
                have hne2 : 1 - ρ ≠ 0 := by linarith
                rw [div_eq_div_iff hne hne2]; ring]
              exact div_le_div_of_nonneg_right (by linarith) h1ρ.le
          _ = (p - b) ^ 2 / b := by
              have h1ρ : 1 - ρ = b / S 2 := by dsimp only [ρ]; ring
              rw [h1ρ, hS2]
              field_simp [hb_pos.ne']
      linarith
  have hfinal_alg : p + (p - b) ^ 2 / b ≤ p ^ 2 / b - p / 2 := by
    have hdiff : (p ^ 2 / b - p / 2) - (p + (p - b) ^ 2 / b) = (p - 2 * b) / 2 := by
      field_simp [hb_pos.ne']; ring
    linarith
  linarith

/-- **Lemma 5.1(ii)**: If `y` is minimal, `x` is nonminimal, `x, y` are incomparable, and
    `probLt P y x ≤ 311/1000`, then `h_y - h_x > 544/1000 + (344/1000) * h_x`. -/
theorem lem_delayed_min_nonmin {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hy_min : ∀ u : P, ¬ u < y) (hx_nmin : ∃ u : P, u < x)
    (hp_le : probLt P y x ≤ qCut) :
    (544 / 1000 : ℝ) + (344 / 1000 : ℝ) * expRank P x < expRank P y - expRank P x := by
  classical
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  have hp_pos : 0 < p := probLt_pos_of_incomp h2 h1
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  have hM0 : expPredRank P y = 0 := expPredRank_eq_zero_of_isMin hy_min
  have hB0 : prob P (fun f : LinExt P => rank f x < predRank f y) = 0 := by
    rw [prob_eq_card_div]
    have hemp : Finset.univ.filter (fun f : LinExt P => rank f x < predRank f y) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [predRank_eq_zero_of_isMin f hy_min]; omega
    simp [hemp]
  have hb2_ge := prob_neg_two_ge_b_of_min_nonmin h1 h2 hy_min hx_nmin
  have h2b_le_p : 2 * b ≤ p := by
    have hdisj : ∀ f : LinExt P, ¬ (rank f x = rank f y + 1 ∧ rank f x = rank f y + 2) :=
      fun _ h => by omega
    have hsub : prob P (fun f : LinExt P => rank f x = rank f y + 1 ∨ rank f x = rank f y + 2) ≤ p :=
      prob_mono fun f hf => by
        simp only [rank, Fin.lt_def] at hf ⊢; rcases hf with h | h <;> omega
    rw [prob_disjoint_union hdisj, ← prob_adj_symm h1 h2] at hsub
    linarith
  have hneg := expect_neg_diff_pos_le_of_min_nonmin h1 h2 hy_min hx_nmin
  -- Improved Eq. (5.1): `h_x ≤ p (1 + p) / b - p / 2 ≤ qCut (1 + qCut) / b - qCut / 2`!
  have hhx_le_p : expRank P x ≤ p * (1 + p) / b - p / 2 := by
    have hmark := lem_marked_insertion h1 h2
    rw [hB0, sub_zero, one_mul] at hmark
    have hpt : ∀ f : LinExt P,
        (rank f x : ℝ) = ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ) +
          ((rank f x - rank f y : ℕ) : ℝ) := fun f => by
      rw [predRank_eq_zero_of_isMin f hy_min, Nat.sub_zero]
      by_cases hxy : rank f x ≤ rank f y
      · rw [min_eq_left hxy, Nat.sub_eq_zero_of_le hxy, Nat.cast_zero, add_zero]
      · push Not at hxy
        rw [min_eq_right hxy.le, Nat.cast_sub hxy.le]; ring
    have hexp : expRank P x =
        expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) +
        expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) := by
      unfold expRank; rw [← expect_add]; congr 1; ext f; exact hpt f
    have halg : p / b + (p ^ 2 / b - p / 2) = p * (1 + p) / b - p / 2 := by ring
    linarith
  have hhx_le_q : expRank P x + qCut / 2 ≤ (qCut + qCut ^ 2) / b := by
    have hmono : p * (1 + p) / b - p / 2 ≤ qCut * (1 + qCut) / b - qCut / 2 := by
      have hdiff : (qCut * (1 + qCut) / b - qCut / 2) - (p * (1 + p) / b - p / 2) =
          (qCut - p) * ((1 + p + qCut) / b - 1 / 2) := by ring
      have h1' : 1 / 2 ≤ (1 + p + qCut) / b := by
        rw [le_div_iff₀ hb_pos]; unfold qCut at hp_le ⊢; linarith
      have : 0 ≤ (qCut - p) * ((1 + p + qCut) / b - 1 / 2) :=
        mul_nonneg (sub_nonneg.mpr hp_le) (sub_nonneg.mpr h1')
      linarith
    have halg : qCut * (1 + qCut) / b = (qCut + qCut ^ 2) / b := by ring
    linarith
  -- Improved gap lower bound: `h_y - h_x ≥ 1/2 + ((1 - p)^2 / 2 - p^2) / b`:
  have hpack := lem_packing_bound h1 h2
  rw [hB0, sub_zero] at hpack
  have hdecomp :
      (fun f : LinExt P => (rank f y : ℝ) - (rank f x : ℝ)) =
      fun f =>
        (if predRank f y < rank f x ∧ rank f x < rank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) -
        ((rank f x - rank f y : ℕ) : ℝ) := by
    ext f
    rw [predRank_eq_zero_of_isMin f hy_min]
    have hpos := rank_pos f x
    by_cases hlt : rank f x < rank f y
    · have h1' : 0 < rank f x ∧ rank f x < rank f y := ⟨hpos, hlt⟩
      have hsub0 : rank f x - rank f y = 0 := Nat.sub_eq_zero_of_le hlt.le
      simp [h1', hsub0]
    · have h1' : ¬ (0 < rank f x ∧ rank f x < rank f y) := fun h => hlt h.2
      simp only [h1', ↓reduceIte, zero_sub]
      rw [Nat.cast_sub (not_lt.mp hlt)]; ring
  have hgap_raw : 1 / 2 + ((1 - p) ^ 2 / 2 - p ^ 2) / b ≤ expRank P y - expRank P x := by
    have hmean : expRank P y - expRank P x =
        expect P (fun f : LinExt P =>
          if predRank f y < rank f x ∧ rank f x < rank f y then (rank f y : ℝ) - (rank f x : ℝ) else 0) -
        expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) := by
      unfold expRank; rw [← expect_sub, hdecomp, expect_sub]
    have halg : (1 - p) / 2 + (1 - p) ^ 2 / (2 * b) - (p ^ 2 / b - p / 2) =
        1 / 2 + ((1 - p) ^ 2 / 2 - p ^ 2) / b := by ring
    linarith
  have hnum_ge : sCut ^ 2 / 2 - qCut ^ 2 ≤ (1 - p) ^ 2 / 2 - p ^ 2 := by
    unfold qCut at hp_le ⊢; unfold sCut; nlinarith
  have hnum_pos : 0 < sCut ^ 2 / 2 - qCut ^ 2 := by unfold qCut sCut; norm_num
  have hden_pos : 0 < qCut + qCut ^ 2 := by unfold qCut; norm_num
  have hinv_b : (expRank P x + qCut / 2) / (qCut + qCut ^ 2) ≤ 1 / b := by
    rw [div_le_div_iff₀ hden_pos hb_pos, one_mul]
    exact (le_div_iff₀ hb_pos).mp hhx_le_q
  have hC0_ge : (344 / 1000 : ℝ) ≤ delayedC 0 := by unfold delayedC qCut sCut; norm_num
  have hstep : 1 / 2 + delayedC 0 * (expRank P x + qCut / 2) ≤ expRank P y - expRank P x := by
    have hterm : delayedC 0 * (expRank P x + qCut / 2) ≤ ((1 - p) ^ 2 / 2 - p ^ 2) / b := by
      calc delayedC 0 * (expRank P x + qCut / 2)
          = (sCut ^ 2 / 2 - qCut ^ 2) * ((expRank P x + qCut / 2) / (qCut + qCut ^ 2)) := by
            unfold delayedC; ring
        _ ≤ (sCut ^ 2 / 2 - qCut ^ 2) * (1 / b) := mul_le_mul_of_nonneg_left hinv_b hnum_pos.le
        _ = (sCut ^ 2 / 2 - qCut ^ 2) / b := by ring
        _ ≤ ((1 - p) ^ 2 / 2 - p ^ 2) / b := div_le_div_of_nonneg_right hnum_ge hb_pos.le
    linarith
  have hhx_ge1 : (1 : ℝ) ≤ expRank P x := expRank_ge_one x
  have hq_val : qCut = 311 / 1000 := rfl
  rw [hq_val] at hstep
  nlinarith

/-!
## 5. Lemma 5.1(iii): Next-Element Waiting-Time Step
-/

/-- Expected rank of the element after index `i` in `σ`, or the ceiling `n + 1` if `i` is last. -/
noncomputable def nextExpRank (P : Type*) [Fintype P] [PartialOrder P]
    (σ : Fin (Fintype.card P) ≃ P) (i : Fin (Fintype.card P)) : ℝ :=
  if hi : i.val + 1 < Fintype.card P then expRank P (σ ⟨i.val + 1, hi⟩)
  else (Fintype.card P : ℝ) + 1

/-- **Lemma 5.1(iii)**: Under `N(P, σ) ≤ 311/1000`, every element `y = σ i` satisfies
    `h_{i+1} ≥ 1.15 * h_y + 0.430 - 0.15 * M_y` (using ceiling `n + 1` if `i = n - 1`). -/
theorem lem_delayed_next {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    (i : Fin (Fintype.card P)) :
    (115 / 100 : ℝ) * expRank P (σ i) + 430 / 1000 - (15 / 100 : ℝ) * expPredRank P (σ i) ≤
      nextExpRank P σ i := by
  have hw := waitTime_eq_expRank_sub_expPredRank (σ i)
  unfold nextExpRank
  by_cases hi : i.val + 1 < Fintype.card P
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hgw := prop_gap_wait hord hnb hi
    have hi_eq : (⟨i.val, by omega⟩ : Fin (Fintype.card P)) = i := Fin.ext rfl
    rw [hi_eq] at hgw
    have hmax := le_max_left (waitTime P (σ i)) (waitTime P (σ ⟨i.val + 1, hi⟩))
    linarith
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    have hn_pos : 0 < Fintype.card P := by have := i.isLt; omega
    have hgr := (prop_gap_end_right hord hnb hn_pos).2.2
    have hi_eq : (⟨Fintype.card P - 1, by omega⟩ : Fin (Fintype.card P)) = i := by
      apply Fin.ext; dsimp; have := i.isLt; omega
    rw [hi_eq] at hgr
    linarith

/-!
## 6. Exact `q = 1/3` Minimal-Jump Lemma (for Theorem 2, Height `≤ 2`)
-/

/-- For consecutive minimal elements `x, y` with `probLt P y x ≤ 1/3`,
    `h_y - h_x ≥ 1/3 + h_x / 4`. -/
theorem lem_min_jump_third {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hy_min : ∀ u : P, ¬ u < y) (hp_le : probLt P y x ≤ 1 / 3) :
    (1 / 3 : ℝ) + expRank P x / 4 ≤ expRank P y - expRank P x := by
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  have hp_pos : 0 < p := probLt_pos_of_incomp h2 h1
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  have hM0 : expPredRank P y = 0 := expPredRank_eq_zero_of_isMin hy_min
  have hB0 : prob P (fun f : LinExt P => rank f x < predRank f y) = 0 := by
    rw [prob_eq_card_div]
    have hemp : Finset.univ.filter (fun f : LinExt P => rank f x < predRank f y) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [predRank_eq_zero_of_isMin f hy_min]; omega
    simp [hemp]
  have h51 := lem_H0_add_B_le h1 h2
  rw [hM0, hB0, sub_zero, add_zero, sub_zero] at h51
  have hraw := expRank_sub_ge_delayed_raw h1 h2
  dsimp only at hraw
  rw [hB0, sub_zero] at hraw
  have hnum_ge : (1 / 9 : ℝ) ≤ (1 - p) * (1 - p) / 2 - p ^ 2 := by nlinarith
  have hden_le : p * (1 + p) ≤ 4 / 9 := by nlinarith
  have hhx_le : expRank P x ≤ (4 / 9 : ℝ) / b :=
    le_trans h51 (div_le_div_of_nonneg_right hden_le hb_pos.le)
  have hdiv_ge : expRank P x / 4 ≤ (1 / 9 : ℝ) / b := by
    rw [le_div_iff₀ hb_pos]
    have := (le_div_iff₀ hb_pos).mp hhx_le
    linarith
  have hterm_ge : (1 / 9 : ℝ) / b ≤ ((1 - p) * (1 - p) / 2 - p ^ 2) / b :=
    div_le_div_of_nonneg_right hnum_ge hb_pos.le
  linarith

end DelayedGap

end PosetNeighbors0311
