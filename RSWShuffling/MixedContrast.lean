module

public import RSWShuffling.ContrastGrid
public import RSWShuffling.PolyLegendre

@[expose] public section

open scoped BigOperators

namespace RSWShuffling

/-!
# Contrast Separations for Mixed Partitions (Sections 3.2 and 3.3)

This module proves:
1. `fVec_mem_range_K_op` and `zPowVec_mem_range_K_op` (membership of the alternating
   and order-statistic test vectors in `range (K_op lam)`).
2. `eq:D3` through `eq:D5` for `fVec`, giving `fwdDiff_H_grid_A_op_fVec_ne_zero`
   and Proposition `prop:mixed`(1) (`prop_mixed_1`: matching vs mixed on `V^-`).
3. Purely algebraic `eq:D6` for `zPowVec` via `polyInt01` and `polyInt01_beta`,
   giving `prop_mixed_part1_ne` (`part1 lam ≠ part1 gam` on `V^-` or `V^+`).
4. Rodrigues and Legendre forward-difference identities (`fwdDiff_iter_bernsteinB_rodrigues`
   and `fwdDiff_iter_fOrderStat_eq_shiftLeg`), giving `prop_mixed_part2_ne`
   (`part1 lam = part1 gam` and `part2 lam ≠ part2 gam` on `V^+` or `V^-`).
-/

/-! ## Section 1: Test Vectors in `range (K_op lam)` -/

/-- The order-statistic moment vector `z_{ij} = (i + 1)^{\bar l} / (n + 1)^{\bar l}` in `V^+`. -/
noncomputable def zPowVec (n l : ℕ) : PairVec n :=
  fun p => ((Nat.ascFactorial (p.1.1.val + 1) l : ℕ) : ℝ) / ((Nat.ascFactorial (n + 1) l : ℕ) : ℝ)

/-- Left-coordinate binomial vector `e^{(u)}_{ij} = C(i, u)`. -/
def chooseLeftVec (n u : ℕ) : PairVec n :=
  fun p => (p.1.1.val.choose u : ℝ)

/-- Helper: counting colorings with `i < j` colored `A` and a `u`-subset of `< i` colored `A`. -/
lemma sum_choose_left_coloring {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A : Fin L.length) (u : ℕ) (hu : u + 2 ≤ L[A.val]) (i j : Fin n) (hij : i < j) :
    let cnt : Fin L.length → ℕ := fun C => if C = A then L[A.val] - (u + 2) else L[C.val]
    (∑ c ∈ (Finset.univ : Finset (BlockColoring (n := n) L)).filter
        (fun c => c.1 i = A ∧ c.1 j = A),
      ((Finset.univ.filter (fun m : Fin n => m < i ∧ c.1 m = A)).card).choose u) =
      i.val.choose u * Fintype.card (GenColoring (Fin (n - (u + 2))) cnt) := by
  intro cnt
  let pref : Finset (Fin n) := Finset.Iio i
  let Surv := (Finset.univ : Finset (BlockColoring (n := n) L)).filter
    (fun c => c.1 i = A ∧ c.1 j = A)
  have hcard_pref : pref.card = i.val := Fin.card_Iio i
  have hLHS :
      (∑ c ∈ Surv, ((Finset.univ.filter (fun m : Fin n => m < i ∧ c.1 m = A)).card).choose u) =
      ∑ U ∈ pref.powersetCard u, (Surv.filter (fun c => ∀ m ∈ U, c.1 m = A)).card := by
    have hstep : ∀ c ∈ Surv,
        ((Finset.univ.filter (fun m : Fin n => m < i ∧ c.1 m = A)).card).choose u =
        ∑ U ∈ pref.powersetCard u, if ∀ m ∈ U, c.1 m = A then 1 else 0 := by
      intro c _
      let SA := Finset.univ.filter (fun m : Fin n => m < i ∧ c.1 m = A)
      rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
      congr 1; ext U
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · intro ⟨hsub, hcard⟩
        exact ⟨⟨fun m hm => Finset.mem_Iio.mpr (Finset.mem_filter.mp (hsub hm)).2.1, hcard⟩,
          fun m hm => (Finset.mem_filter.mp (hsub hm)).2.2⟩
      · intro ⟨⟨hsub, hcard⟩, hall⟩
        exact ⟨fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_Iio.mp (hsub hm), hall m hm⟩, hcard⟩
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hLHS]
  have hfiber : ∀ U ∈ pref.powersetCard u,
      (Surv.filter (fun c => ∀ m ∈ U, c.1 m = A)).card =
        Fintype.card (GenColoring (Fin (n - (u + 2))) cnt) := by
    intro U hU
    have hUp := Finset.mem_powersetCard.mp hU
    let S : Finset (Fin n) := {i, j} ∪ U
    have hdisj : Disjoint ({i, j} : Finset (Fin n)) U := by
      rw [Finset.disjoint_left]
      intro m hm hmU
      have hlt : m < i := Finset.mem_Iio.mp (hUp.1 hmU)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact lt_irrefl _ hlt
      · exact lt_asymm hij hlt
    have hS_card : S.card = u + 2 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt hij), hUp.2]; omega
    let f : S → Fin L.length := fun _ => A
    have hused : ∀ C : Fin L.length,
        (Finset.univ.filter (fun m : S => f m = C)).card = if C = A then u + 2 else 0 := by
      intro C
      by_cases hCA : C = A
      · subst hCA; simp [f, hS_card]
      · rw [ite_eq_right hCA, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ _; exact Ne.symm hCA
    have hle : ∀ C : Fin L.length, (Finset.univ.filter (fun m : S => f m = C)).card ≤ L[C.val] := by
      intro C; rw [hused C]; split_ifs with hCA
      · subst hCA; exact hu
      · exact Nat.zero_le _
    have hcard_f : (Surv.filter (fun c => ∀ m ∈ U, c.1 m = A)).card =
        Fintype.card { c : BlockColoring (n := n) L // ∀ m : S, c.1 m.1 = f m } := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨c, hc⟩ => ⟨c, by
            intro m
            have h1 := Finset.mem_filter.mp hc
            have h2 := (Finset.mem_filter.mp h1.1).2
            rcases Finset.mem_union.mp m.2 with hijm | hUm
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hijm
              rcases hijm with hm | hm <;> rw [hm]
              · exact h2.1
              · exact h2.2
            · exact h1.2 m.1 hUm⟩
          invFun := fun ⟨c, hc⟩ => ⟨c, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · exact hc ⟨i, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
            · exact hc ⟨j, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            · intro m hmU; exact hc ⟨m, Finset.mem_union_right _ hmU⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard_f]
    have hsumL : (∑ C : Fin L.length, L[C.val]) = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have hc1 := card_genColoring_restrict (fun C : Fin L.length => L[C.val]) hsumL S f hle
    rw [Fintype.card_fin, hS_card] at hc1
    have hcnt_eq : ∀ C : Fin L.length,
        L[C.val] - (Finset.univ.filter (fun m : S => f m = C)).card = cnt C := by
      intro C; rw [hused C]; dsimp only [cnt]
      split_ifs with hCA
      · subst hCA; rfl
      · simp
    rw [Finset.prod_congr rfl fun C _ => by rw [hcnt_eq C]] at hc1
    have hsum_cnt : (∑ C : Fin L.length, cnt C) = Fintype.card (Fin (n - (u + 2))) := by
      rw [Fintype.card_fin]
      have hused_sum : (∑ C : Fin L.length, (Finset.univ.filter (fun m : S => f m = C)).card) = S.card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
          (t := (Finset.univ : Finset (Fin L.length))) (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_coe] using h.symm
      have hadd : (∑ C : Fin L.length, cnt C) + S.card = n := by
        rw [← hused_sum, ← Finset.sum_add_distrib]
        have : ∀ C : Fin L.length, cnt C + (Finset.univ.filter (fun m : S => f m = C)).card = L[C.val] := by
          intro C; rw [← hcnt_eq C]; exact Nat.sub_add_cancel (hle C)
        rw [Finset.sum_congr rfl fun C _ => this C]
        simpa [Fintype.card_fin] using hsumL
      omega
    have hc2 := card_genColoring_mul_prod_fact (Fin (n - (u + 2))) cnt hsum_cnt
    rw [Fintype.card_fin] at hc2
    have hprod_pos : 0 < ∏ C : Fin L.length, (cnt C).factorial :=
      Finset.prod_pos fun C _ => Nat.factorial_pos _
    exact Nat.eq_of_mul_eq_mul_right hprod_pos (hc1.trans hc2.symm)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, hcard_pref, smul_eq_mul]

/-- Both `fVec` (for `eps = -1`, `u = 0`) and `chooseLeftVec n u` (for `eps = 1`, `u + 2 ≤ part1 lam`)
lie in `LinearMap.range (K_op n eps heps lam)`. -/
theorem chooseLeftVec_mem_range_K_op {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (lam : Nat.Partition n) (u : ℕ) (hu : u + 2 ≤ part1 lam) :
    chooseLeftVec n u ∈ LinearMap.range (K_op n eps heps lam) := by
  let L := sortedParts lam
  let hsum := sortedParts_sum lam
  have hLpos : 0 < L.length := by
    by_contra h0
    have hlen : L.length = 0 := by omega
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    have hp1 : part1 lam = 0 := by unfold part1; simp [L, hnil]
    omega
  let A : Fin L.length := ⟨0, hLpos⟩
  have hLA : L[A.val] = part1 lam := by
    have hget : ∀ (l : List ℕ) (h : 0 < l.length), l[0] = l.getD 0 0 := by
      rintro (_ | ⟨a, rest⟩) h
      · simp at h
      · rfl
    exact hget L hLpos
  have huA : u + 2 ≤ L[A.val] := by omega
  let cnt : Fin L.length → ℕ := fun C => if C = A then L[A.val] - (u + 2) else L[C.val]
  let M : ℕ := Fintype.card (GenColoring (Fin (n - (u + 2))) cnt)
  have hM_pos : 0 < M := by
    have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by
      simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have hle_n : L[A.val] ≤ n := by
      have h1 := Finset.single_le_sum (f := fun C : Fin L.length => L[C.val])
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
      omega
    have hsum_cnt : (∑ C : Fin L.length, cnt C) = Fintype.card (Fin (n - (u + 2))) := by
      rw [Fintype.card_fin]
      have hsplit1 := Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ A)
      have hsplit2 := Finset.add_sum_erase Finset.univ (fun C : Fin L.length => L[C.val]) (Finset.mem_univ A)
      have hrest : ∑ C ∈ Finset.univ.erase A, cnt C = ∑ C ∈ Finset.univ.erase A, L[C.val] := by
        refine Finset.sum_congr rfl fun C hC => ?_
        have hCA : C ≠ A := (Finset.mem_erase.mp hC).1
        simp [cnt, hCA]
      have hA : cnt A = L[A.val] - (u + 2) := by simp [cnt]
      omega
    have hcard := card_genColoring_mul_prod_fact (Fin (n - (u + 2))) cnt hsum_cnt
    by_contra h0
    push Not at h0
    have hz : M = 0 := Nat.eq_zero_of_le_zero h0
    change M * _ = _ at hcard
    rw [hz, zero_mul] at hcard
    exact Nat.factorial_ne_zero _ hcard.symm
  -- Build input vector `v` supported on increasing pairs inside block `A` weighted by `C(rank(x), u)`.
  let v : PairVec n := fun q =>
    if h1 : blockOf L hsum q.1.1 = A ∧ blockOf L hsum q.1.2 = A then
      let r := (Finset.univ.filter (fun z : Fin n => z < q.1.1 ∧ blockOf L hsum z = A)).card
      (r.choose u : ℝ) / (M : ℝ)
    else 0
  refine ⟨v, ?_⟩
  funext p
  have hp_lt : p.1.1 < p.1.2 := p.2
  have hK_eval : (K_op n eps heps lam v) p =
      ∑ s : LabeledWord L hsum, pairExt eps v (s.1⁻¹ p.1.1) (s.1⁻¹ p.1.2) := by
    rw [← pairDot_pairBasis_left (v := K_op n eps heps lam v) p, ← pairDot_K_op_adj]
    exact pairDot_K_elem_adj_pairBasis heps p v
  rw [hK_eval]
  -- Transport sum through `e = labeledWordEquivColoring L hsum`.
  let e := labeledWordEquivColoring L hsum
  have hterm : ∀ s : LabeledWord L hsum,
      pairExt eps v (s.1⁻¹ p.1.1) (s.1⁻¹ p.1.2) =
        if (e s).1 p.1.1 = A ∧ (e s).1 p.1.2 = A then
          (((Finset.univ.filter (fun m : Fin n => m < p.1.1 ∧ (e s).1 m = A)).card).choose u : ℝ) / (M : ℝ)
        else 0 := by
    intro s
    have hck : ∀ k, (e s).1 k = blockOf L hsum (s.1⁻¹ k) := labeledWordEquivColoring_apply L hsum s
    by_cases hAA : (e s).1 p.1.1 = A ∧ (e s).1 p.1.2 = A
    · rw [ite_eq_left hAA]
      have hblk1 : blockOf L hsum (s.1⁻¹ p.1.1) = A := (hck p.1.1).symm.trans hAA.1
      have hblk2 : blockOf L hsum (s.1⁻¹ p.1.2) = A := (hck p.1.2).symm.trans hAA.2
      -- Since `s` is block-increasing and `p.1.1 < p.1.2` have the same block `A`, `s⁻¹ p.1.1 < s⁻¹ p.1.2`.
      have hlt : s.1⁻¹ p.1.1 < s.1⁻¹ p.1.2 := by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
        · exact ne_of_lt hp_lt (s.1⁻¹.injective heq.symm)
        · have := s.2 (s.1⁻¹ p.1.2) (s.1⁻¹ p.1.1) (hblk2.trans hblk1.symm) hgt
          have h1 : s.1 (s.1⁻¹ p.1.2) = p.1.2 := by change s.1 (s.1.symm p.1.2) = p.1.2; exact s.1.apply_symm_apply _
          have h2 : s.1 (s.1⁻¹ p.1.1) = p.1.1 := by change s.1 (s.1.symm p.1.1) = p.1.1; exact s.1.apply_symm_apply _
          rw [h1, h2] at this
          exact lt_asymm hp_lt this
      rw [pairExt_lt eps v hlt]
      dsimp only [v]
      rw [dite_eq_left ⟨hblk1, hblk2⟩]
      -- Show the two rank cardinalities match.
      have hrcard : (Finset.univ.filter (fun z : Fin n => z < s.1⁻¹ p.1.1 ∧ blockOf L hsum z = A)).card =
          (Finset.univ.filter (fun m : Fin n => m < p.1.1 ∧ (e s).1 m = A)).card := by
        refine Finset.card_bij (fun z _ => s.1 z) ?_ ?_ ?_
        · intro z hz
          have h := (Finset.mem_filter.mp hz).2
          have hlt' := s.2 z (s.1⁻¹ p.1.1) (h.2.trans hblk1.symm) h.1
          have h1 : s.1 (s.1⁻¹ p.1.1) = p.1.1 := by change s.1 (s.1.symm p.1.1) = p.1.1; exact s.1.apply_symm_apply _
          rw [h1] at hlt'
          have h2 : s.1⁻¹ (s.1 z) = z := by change s.1.symm (s.1 z) = z; exact s.1.symm_apply_apply _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', (hck (s.1 z)).trans (by rw [h2]; exact h.2)⟩
        · intro z₁ _ z₂ _ h; exact s.1.injective h
        · intro m hm
          have h := (Finset.mem_filter.mp hm).2
          have hmA : blockOf L hsum (s.1⁻¹ m) = A := (hck m).symm.trans h.2
          have h1 : s.1 (s.1⁻¹ m) = m := by change s.1 (s.1.symm m) = m; exact s.1.apply_symm_apply _
          refine ⟨s.1⁻¹ m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hmA⟩, h1⟩
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
          · exact ne_of_lt h.1 (s.1⁻¹.injective heq.symm)
          · have h2 := s.2 (s.1⁻¹ p.1.1) (s.1⁻¹ m) (hblk1.trans hmA.symm) hgt
            have hp1 : s.1 (s.1⁻¹ p.1.1) = p.1.1 := by change s.1 (s.1.symm p.1.1) = p.1.1; exact s.1.apply_symm_apply _
            rw [hp1, h1] at h2
            exact lt_asymm h.1 h2
      rw [hrcard]
    · rw [ite_eq_right hAA]
      have hne : s.1⁻¹ p.1.1 ≠ s.1⁻¹ p.1.2 := fun h => ne_of_lt hp_lt (s.1⁻¹.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [pairExt_lt eps v hlt]; dsimp only [v]
        rw [dite_eq_right]; rintro ⟨h1, h2⟩
        exact hAA ⟨(hck p.1.1).trans h1, (hck p.1.2).trans h2⟩
      · rw [pairExt_gt eps v hgt]; dsimp only [v]
        rw [dite_eq_right]; · ring
        · rintro ⟨h1, h2⟩
          exact hAA ⟨(hck p.1.1).trans h2, (hck p.1.2).trans h1⟩
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  have hbij :
      (∑ s : LabeledWord L hsum,
        if (e s).1 p.1.1 = A ∧ (e s).1 p.1.2 = A then
          (((Finset.univ.filter (fun m : Fin n => m < p.1.1 ∧ (e s).1 m = A)).card).choose u : ℝ) / (M : ℝ)
        else 0) =
      ∑ c ∈ (Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => c.1 p.1.1 = A ∧ c.1 p.1.2 = A),
        (((Finset.univ.filter (fun m : Fin n => m < p.1.1 ∧ c.1 m = A)).card).choose u : ℝ) / (M : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ => e s) ?_ ?_ ?_ ?_
    · intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    · intro s₁ _ s₂ _ h; exact e.injective h
    · intro c hc
      exact ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hc).2⟩,
        e.apply_symm_apply c⟩
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_div]
  have hsum_nat := sum_choose_left_coloring L hsum A u huA p.1.1 p.1.2 hp_lt
  have hsum_real :
      (∑ c ∈ (Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => c.1 p.1.1 = A ∧ c.1 p.1.2 = A),
        (((Finset.univ.filter (fun m : Fin n => m < p.1.1 ∧ c.1 m = A)).card).choose u : ℝ)) =
      (p.1.1.val.choose u : ℝ) * (M : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hsum_nat
    push_cast at h
    exact h
  rw [hsum_real]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  unfold chooseLeftVec
  field_simp [hM_ne]

/-- `fVec n ∈ range (K_op n eps heps lam)` whenever `2 ≤ part1 lam`. -/
theorem fVec_mem_range_K_op {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (lam : Nat.Partition n) (h2 : 2 ≤ part1 lam) :
    fVec n ∈ LinearMap.range (K_op n eps heps lam) := by
  have h := chooseLeftVec_mem_range_K_op heps lam 0 (by omega)
  have heq : chooseLeftVec n 0 = fVec n := by ext p; simp [chooseLeftVec, fVec]
  rwa [heq] at h

/-- Forward differences of order `> l` kill `i ↦ (i + c)^{\bar l}`. -/
lemma fwdDiff_iter_ascFactorial_eq_zero :
    ∀ (l c k : ℕ), l < k → fwdDiff^[k] (fun i => ((Nat.ascFactorial (i + c) l : ℕ) : ℝ)) 0 = 0
  | 0, c, k, hk => by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
      rw [Function.iterate_succ_apply]
      have h0 : fwdDiff (fun _ : ℕ => ((Nat.ascFactorial (0 + c) 0 : ℕ) : ℝ)) = fun _ => 0 := by
        ext i; simp [fwdDiff]
      have h1 : (fun i : ℕ => ((Nat.ascFactorial (i + c) 0 : ℕ) : ℝ)) = fun _ => 1 := by
        ext i; simp
      rw [h1]
      have h2 : fwdDiff (fun _ : ℕ => (1 : ℝ)) = fun _ => 0 := by ext i; simp [fwdDiff]
      rw [h2, fwdDiff_iter_zero]
  | l + 1, c, k, hk => by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
      rw [Function.iterate_succ_apply]
      have hdiff : fwdDiff (fun i => ((Nat.ascFactorial (i + c) (l + 1) : ℕ) : ℝ)) =
          fun i => ((l + 1 : ℕ) : ℝ) * ((Nat.ascFactorial (i + (c + 1)) l : ℕ) : ℝ) := by
        ext i
        simp only [fwdDiff]
        have h1 : (i + 1 + c).ascFactorial (l + 1) = (i + c + 1 + l) * (i + c + 1).ascFactorial l := by
          have : i + 1 + c = i + c + 1 := by omega
          rw [this, Nat.ascFactorial_succ]
        have h2 : (i + c).ascFactorial (l + 1) = (i + c) * (i + c + 1).ascFactorial l := by
          clear h1 hk
          induction l with
          | zero => simp [Nat.ascFactorial_succ]
          | succ r ihr =>
              rw [@Nat.ascFactorial_succ (i + c) (r + 1), ihr, @Nat.ascFactorial_succ (i + c + 1) r]
              ring
        have h3 : i + (c + 1) = i + c + 1 := by omega
        rw [h3, h1, h2]
        push_cast
        ring
      rw [hdiff, fwdDiff_iter_const_mul, fwdDiff_iter_ascFactorial_eq_zero l (c + 1) m (by omega), mul_zero]

/-- `zPowVec n l ∈ range (K_op n 1 _ lam)` whenever `l + 2 ≤ part1 lam`. -/
theorem zPowVec_mem_range_K_op {n : ℕ} (lam : Nat.Partition n) (l : ℕ)
    (hl : l + 2 ≤ part1 lam) :
    zPowVec n l ∈ LinearMap.range (K_op n 1 (by norm_num) lam) := by
  have hexp : zPowVec n l =
      ∑ u ∈ Finset.range (l + 1),
        (fwdDiff^[u] (fun i => ((Nat.ascFactorial (i + 1) l : ℕ) : ℝ)) 0 /
          ((Nat.ascFactorial (n + 1) l : ℕ) : ℝ)) • chooseLeftVec n u := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zPowVec, chooseLeftVec]
    have hnewt := newton_expansion (fun i => ((Nat.ascFactorial (i + 1) l : ℕ) : ℝ))
      p.1.1.val (max p.1.1.val l) (le_max_left _ _)
    have hcut :
        ∑ u ∈ Finset.range (max p.1.1.val l + 1),
          fwdDiff^[u] (fun i => ((Nat.ascFactorial (i + 1) l : ℕ) : ℝ)) 0 * (p.1.1.val.choose u : ℝ) =
        ∑ u ∈ Finset.range (l + 1),
          fwdDiff^[u] (fun i => ((Nat.ascFactorial (i + 1) l : ℕ) : ℝ)) 0 * (p.1.1.val.choose u : ℝ) := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) ?_).symm
      intro u hu hnot
      have hgt : l < u := by simp only [Finset.mem_range] at hu hnot; omega
      rw [fwdDiff_iter_ascFactorial_eq_zero l 1 u hgt, zero_mul]
    rw [hcut] at hnewt
    rw [hnewt, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hexp]
  refine Submodule.sum_mem _ fun u hu => ?_
  have hule : u + 2 ≤ part1 lam := by have := Finset.mem_range.mp hu; omega
  exact Submodule.smul_mem _ _ (chooseLeftVec_mem_range_K_op (by norm_num) lam u hule)

/-! ## Section 2: `fVec` Contrasts (`eq:D3` - `eq:D5`) and Proposition `prop:mixed`(1) -/

/-- Same-block contrasts vanish identically for `fVec` (`eps = -1`). -/
lemma blockPairContrast_fVec_same {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A : Fin L.length) (p r : ℕ) :
    blockPairContrast L hsum
      (fun a b => ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 a) (t.1 b))
      A A p (p + 2 + r) = 0 := by
  unfold blockPairContrast
  split_ifs with hp hq
  · have hlt : ∀ (r₁ r₂ : ℕ) (h₁ : r₁ < L[A.val]) (h₂ : r₂ < L[A.val]), r₁ < r₂ →
        (∑ t : LabeledWord L hsum,
          pairExt (-1) (fVec n) (t.1 (blockElem L hsum A r₁ h₁)) (t.1 (blockElem L hsum A r₂ h₂))) =
        (Fintype.card (LabeledWord L hsum) : ℝ) := by
      intro r₁ r₂ h₁ h₂ hlt12
      have h1 : ∀ t : LabeledWord L hsum,
          pairExt (-1) (fVec n) (t.1 (blockElem L hsum A r₁ h₁)) (t.1 (blockElem L hsum A r₂ h₂)) = 1 := by
        intro t
        have htlt : t.1 (blockElem L hsum A r₁ h₁) < t.1 (blockElem L hsum A r₂ h₂) :=
          t.2 _ _ ((blockOf_blockElem L hsum A r₁ h₁).trans (blockOf_blockElem L hsum A r₂ h₂).symm)
            (blockElem_strictMono L hsum A h₁ h₂ hlt12)
        rw [pairExt_lt (-1) (fVec n) htlt]; rfl
      rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp only
    rw [hlt p (p + 2 + r + 1) _ _ (by omega), hlt (p + 1) (p + 2 + r) _ _ (by omega),
        hlt p (p + 2 + r) _ _ (by omega), hlt (p + 1) (p + 2 + r + 1) _ _ (by omega)]
    ring
  · rfl
  · rfl

/-- Ratio `G_{a, b}(q) = (b - 1)_q / (a + b - 2)_q` from Section 3.2. -/
noncomputable def G_ratio (a b q : ℕ) : ℝ :=
  ((b - 1).descFactorial q : ℝ) / ((a + b - 2).descFactorial q : ℝ)

/-- Equation `eq:D4`: `Δ^u G_{a,b}(d) = (-1)^u (b - 1)_d (a - 1)_u / (a + b - 2)_{d + u}`. -/
lemma fwdDiff_iter_G_ratio (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ (u d : ℕ), d + u ≤ b - 1 →
      fwdDiff^[u] (G_ratio a b) d =
        (-1 : ℝ) ^ u * ((b - 1).descFactorial d : ℝ) * ((a - 1).descFactorial u : ℝ) /
          ((a + b - 2).descFactorial (d + u) : ℝ)
  | 0, d, _ => by simp [G_ratio]
  | u + 1, d, hdu => by
      rw [Function.iterate_succ_apply']
      dsimp only [fwdDiff]
      rw [fwdDiff_iter_G_ratio a b ha hb u (d + 1) (by omega),
          fwdDiff_iter_G_ratio a b ha hb u d (by omega)]
      have hd1 : d + 1 + u = d + (u + 1) := by omega
      have hden1 : ((a + b - 2).descFactorial (d + u) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
      have hden2 : ((a + b - 2).descFactorial (d + (u + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
      have hdesc_s : ((a + b - 2).descFactorial (d + (u + 1)) : ℝ) =
          (((a + b - 2 - (d + u) : ℕ) : ℝ)) * ((a + b - 2).descFactorial (d + u) : ℝ) := by
        have h := Nat.descFactorial_succ (a + b - 2) (d + u)
        have : d + (u + 1) = (d + u) + 1 := by omega
        rw [this, h]; push_cast; ring
      have hdesc_b : ((b - 1).descFactorial (d + 1) : ℝ) =
          (((b - 1 - d : ℕ) : ℝ)) * ((b - 1).descFactorial d : ℝ) := by
        rw [Nat.descFactorial_succ]; push_cast; ring
      have hdesc_a : ((a - 1).descFactorial (u + 1) : ℝ) =
          (((a - 1 - u : ℕ) : ℝ)) * ((a - 1).descFactorial u : ℝ) := by
        rw [Nat.descFactorial_succ]; push_cast; ring
      rw [hd1, hdesc_b, hdesc_a]
      rw [hdesc_s] at hden2 ⊢
      have hf : ((a + b - 2 - (d + u) : ℕ) : ℝ) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hden2; exact hden2 rfl
      by_cases hau : u ≤ a - 1
      · have h1 : (b - 1 - d : ℕ) + (a - 1 - u : ℕ) = a + b - 2 - (d + u) := by omega
        have h2 : ((b - 1 - d : ℕ) : ℝ) + ((a - 1 - u : ℕ) : ℝ) = ((a + b - 2 - (d + u) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [pow_succ]
        field_simp [hden1, hf]
        rw [← h2]; ring
      · have hzero : (a - 1).descFactorial u = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]

/-- Discrete Leibniz rule for `q ↦ (q + 1) * g q`. -/
lemma fwdDiff_iter_mul_succ (g : ℕ → ℝ) :
    ∀ (k n : ℕ),
      fwdDiff^[k + 1] (fun q => ((q + 1 : ℕ) : ℝ) * g q) n =
        ((n + 1 : ℕ) : ℝ) * fwdDiff^[k + 1] g n + ((k + 1 : ℕ) : ℝ) * fwdDiff^[k] g (n + 1)
  | 0, n => by
      change fwdDiff (fun q => ((q + 1 : ℕ) : ℝ) * g q) n =
        ((n + 1 : ℕ) : ℝ) * fwdDiff g n + ((0 + 1 : ℕ) : ℝ) * g (n + 1)
      simp only [fwdDiff]
      push_cast; ring
  | k + 1, n => by
      rw [Function.iterate_succ_apply' (n := k + 1)]
      dsimp only [fwdDiff]
      rw [fwdDiff_iter_mul_succ g k (n + 1), fwdDiff_iter_mul_succ g k n]
      have h1 : fwdDiff^[k + 1 + 1] g n = fwdDiff^[k + 1] g (n + 1) - fwdDiff^[k + 1] g n := by
        rw [Function.iterate_succ_apply']; rfl
      have h2 : fwdDiff^[k + 1] g (n + 1) = fwdDiff^[k] g (n + 2) - fwdDiff^[k] g (n + 1) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [h1, h2]
      push_cast; ring

/-- Equation `eq:D3`: exact expression for `blockPairContrast` of `fVec` at `p = 0`. -/
lemma blockPairContrast_fVec_zero {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A B : Fin L.length) (hAB : A ≠ B) (ha : 2 ≤ L[A.val]) (hb : 2 ≤ L[B.val])
    (q : ℕ) (hq : q + 1 < L[B.val]) :
    let a := L[A.val]
    let b := L[B.val]
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
    blockPairContrast L hsum F A B 0 q =
      (Fintype.card (LabeledWord L hsum) : ℝ) *
        (2 * (a : ℝ) * (b : ℝ) / (((a + b : ℕ) : ℝ) * ((a + b - 1 : ℕ) : ℝ))) *
        fwdDiff (fun t => ((t + 1 : ℕ) : ℝ) * G_ratio a b t) q := by
  intro a b F
  unfold blockPairContrast
  rw [dite_eq_left (by omega : 0 + 1 < L[A.val]), dite_eq_left hq]
  have h0 := F_fVec_diff_q (hsum := hsum) A B hAB 0 q (by omega) hq
  have h1 := F_fVec_diff_q (hsum := hsum) A B hAB 1 q (by omega) hq
  dsimp only at h0 h1
  have hch_ne : ((a + b).choose a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  -- Express `C(a + b - q - 2, a - 1) / C(a + b, a)` and `(q + 2) C(a + b - q - 3, a - 2) / C(a + b, a)`
  -- in terms of `G_ratio a b q` and `G_ratio a b (q + 1)`.
  have hterm_eq : ∀ (r : ℕ) (hr : r ≤ b - 1),
      ((a + b - 2 - r).choose (a - 1) : ℝ) / ((a + b).choose a : ℝ) =
        ((a : ℝ) * (b : ℝ) / (((a + b : ℕ) : ℝ) * ((a + b - 1 : ℕ) : ℝ))) *
          ((b - 1).descFactorial r : ℝ) / ((a + b - 2).descFactorial r : ℝ) := by
    intro r hr
    -- Use factorial identity: `C(s - 2 - r, a - 1) * (s - 2)_r * s * (s - 1) = C(s, a) * a * b * (b - 1)_r`.
    have hnat : (a + b - 2 - r).choose (a - 1) * (a + b - 2).descFactorial r * ((a + b) * (a + b - 1)) =
        (a + b).choose a * (a * b * (b - 1).descFactorial r) := by
      have hpos : 0 < (a - 1).factorial * (b - 1 - r).factorial * (a + b - 2 - r).factorial := by
        positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hc1 := Nat.choose_mul_factorial_mul_factorial (n := a + b - 2 - r) (k := a - 1) (by omega)
      have hsub1 : a + b - 2 - r - (a - 1) = b - 1 - r := by omega
      rw [hsub1] at hc1
      have hc2 := Nat.choose_mul_factorial_mul_factorial (n := a + b) (k := a) (by omega)
      have hsub2 : a + b - a = b := by omega
      rw [hsub2] at hc2
      have hd1 := Nat.factorial_mul_descFactorial (n := a + b - 2) (k := r) (by omega)
      have hd2 := Nat.factorial_mul_descFactorial (n := b - 1) (k := r) (by omega)
      have hfa : a.factorial = a * (a - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      have hfb : b.factorial = b * (b - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      have hfs1 : (a + b).factorial = (a + b) * (a + b - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      have hfs2 : (a + b - 1).factorial = (a + b - 1) * (a + b - 2).factorial := by
        have h := (Nat.mul_factorial_pred (n := a + b - 1) (by omega)).symm
        have : a + b - 1 - 1 = a + b - 2 := by omega
        rwa [this] at h
      have hLHS :
          (a + b - 2 - r).choose (a - 1) * (a + b - 2).descFactorial r * ((a + b) * (a + b - 1)) *
            ((a - 1).factorial * (b - 1 - r).factorial * (a + b - 2 - r).factorial) =
          (a + b).factorial * (a + b - 2 - r).factorial := by
        calc
          _ = ((a + b - 2 - r).choose (a - 1) * (a - 1).factorial * (b - 1 - r).factorial) *
              ((a + b - 2 - r).factorial * (a + b - 2).descFactorial r) * ((a + b) * (a + b - 1)) := by ring
          _ = (a + b - 2 - r).factorial * (a + b - 2).factorial * ((a + b) * (a + b - 1)) := by rw [hc1, hd1]
          _ = ((a + b) * ((a + b - 1) * (a + b - 2).factorial)) * (a + b - 2 - r).factorial := by ring
          _ = (a + b).factorial * (a + b - 2 - r).factorial := by rw [← hfs2, ← hfs1]
      have hRHS :
          (a + b).choose a * (a * b * (b - 1).descFactorial r) *
            ((a - 1).factorial * (b - 1 - r).factorial * (a + b - 2 - r).factorial) =
          (a + b).factorial * (a + b - 2 - r).factorial := by
        calc
          _ = ((a + b).choose a * (a * (a - 1).factorial) * (b * ((b - 1 - r).factorial * (b - 1).descFactorial r))) *
              (a + b - 2 - r).factorial := by ring
          _ = ((a + b).choose a * a.factorial * b.factorial) * (a + b - 2 - r).factorial := by rw [hd2, ← hfa, ← hfb]
          _ = (a + b).factorial * (a + b - 2 - r).factorial := by rw [hc2]
      exact hLHS.trans hRHS.symm
    have hdesc_ne : ((a + b - 2).descFactorial r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
    have hs1_ne : ((a + b : ℕ) : ℝ) ≠ 0 := by positivity
    have hs2_ne : ((a + b - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((a + b - 2 - r).choose (a - 1) : ℝ) * ((a + b - 2).descFactorial r : ℝ) *
        (((a + b : ℕ) : ℝ) * ((a + b - 1 : ℕ) : ℝ)) =
        ((a + b).choose a : ℝ) * ((a : ℝ) * (b : ℝ) * ((b - 1).descFactorial r : ℝ)) := by
      exact_mod_cast hnat
    field_simp [hch_ne, hdesc_ne, hs1_ne, hs2_ne]
    linarith
  -- Directly verify the difference identity in `ℝ`:
  -- `C(s-2-q, a-1) - (q+2) C(s-3-q, a-2) = (a*b*C(s,a) / (s*(s-1))) * [(q+2) G(q+1) - (q+1) G(q)]`.
  have hdiff_id :
      (((a + b - 0 - q - 2).choose (a - 0 - 1) : ℝ) -
        ((q + 2 : ℕ) : ℝ) * ((a + b - 1 - q - 2).choose (a - 1 - 1) : ℝ)) / ((a + b).choose a : ℝ) =
      ((a : ℝ) * (b : ℝ) / (((a + b : ℕ) : ℝ) * ((a + b - 1 : ℕ) : ℝ))) *
        (((q + 2 : ℕ) : ℝ) * G_ratio a b (q + 1) - ((q + 1 : ℕ) : ℝ) * G_ratio a b q) := by
    -- Use Pascal on `(a + b - q - 2).choose (a - 1) = (a + b - q - 3).choose (a - 1) + (a + b - q - 3).choose (a - 2)`!
    have hpas : ((a + b - 2 - q).choose (a - 1) : ℝ) =
        ((a + b - 2 - (q + 1)).choose (a - 1) : ℝ) + ((a + b - 3 - q).choose (a - 2) : ℝ) := by
      have h1 : a + b - 2 - q = (a + b - 3 - q) + 1 := by omega
      have h2 : a - 1 = (a - 2) + 1 := by omega
      have h3 : a + b - 2 - (q + 1) = a + b - 3 - q := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ]
      push_cast; ring
    have hsubA : a + b - 0 - q - 2 = a + b - 2 - q := by omega
    have hsubB : a + b - 1 - q - 2 = a + b - 3 - q := by omega
    have hsubC : a - 0 - 1 = a - 1 := by omega
    have hsubD : a - 1 - 1 = a - 2 := by omega
    rw [hsubA, hsubB, hsubC, hsubD]
    have hq0 := hterm_eq q (by omega)
    have hq1 := hterm_eq (q + 1) (by omega)
    dsimp only [G_ratio]
    have hcomb :
        (((a + b - 2 - q).choose (a - 1) : ℝ) - ((q + 2 : ℕ) : ℝ) * ((a + b - 3 - q).choose (a - 2) : ℝ)) /
          ((a + b).choose a : ℝ) =
        ((q + 2 : ℕ) : ℝ) * (((a + b - 2 - (q + 1)).choose (a - 1) : ℝ) / ((a + b).choose a : ℝ)) -
        ((q + 1 : ℕ) : ℝ) * (((a + b - 2 - q).choose (a - 1) : ℝ) / ((a + b).choose a : ℝ)) := by
      have hsub_pas : ((a + b - 3 - q).choose (a - 2) : ℝ) =
          ((a + b - 2 - q).choose (a - 1) : ℝ) - ((a + b - 2 - (q + 1)).choose (a - 1) : ℝ) := by
        linarith
      rw [hsub_pas]
      push_cast
      ring
    rw [hcomb, hq0, hq1]
    ring
  have hLHS :
      F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B (q + 1) hq) +
      F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B q (by omega)) -
      F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B q (by omega)) -
      F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B (q + 1) hq) =
      (F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B (q + 1) hq) -
       F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B q (by omega))) -
      (F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B (q + 1) hq) -
       F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B q (by omega))) := by ring
  rw [hLHS]
  have h0' : F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B (q + 1) hq) -
      F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B q (by omega)) =
      2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
        ((a + b - 0 - q - 2).choose (a - 0 - 1) : ℝ) / ((a + b).choose a : ℝ) := by
    have hch0 : (0 + q + 1).choose 0 = 1 := Nat.choose_zero_right _
    rw [hch0, Nat.cast_one, mul_one] at h0
    field_simp [hch_ne] at h0 ⊢; linarith
  have h1' : F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B (q + 1) hq) -
      F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B q (by omega)) =
      2 * (Fintype.card (LabeledWord L hsum) : ℝ) * ((q + 2 : ℕ) : ℝ) *
        ((a + b - 1 - q - 2).choose (a - 1 - 1) : ℝ) / ((a + b).choose a : ℝ) := by
    have hch1 : (1 + q + 1).choose 1 = q + 2 := by rw [Nat.choose_one_right]; omega
    rw [hch1] at h1
    field_simp [hch_ne] at h1 ⊢; linarith
  rw [h0', h1']
  dsimp only [fwdDiff]
  have hcomb2 :
      2 * (Fintype.card (LabeledWord L hsum) : ℝ) * ((a + b - 0 - q - 2).choose (a - 0 - 1) : ℝ) / ((a + b).choose a : ℝ) -
      2 * (Fintype.card (LabeledWord L hsum) : ℝ) * ((q + 2 : ℕ) : ℝ) * ((a + b - 1 - q - 2).choose (a - 1 - 1) : ℝ) / ((a + b).choose a : ℝ) =
      2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
        ((((a + b - 0 - q - 2).choose (a - 0 - 1) : ℝ) - ((q + 2 : ℕ) : ℝ) * ((a + b - 1 - q - 2).choose (a - 1 - 1) : ℝ)) /
          ((a + b).choose a : ℝ)) := by ring
  rw [hcomb2, hdiff_id]
  push_cast
  ring

/-- Equation `eq:D5`: exact `k`-th forward difference of `blockPairContrast` for `fVec` at `(0, 0)`. -/
lemma fwdDiff_blockPairContrast_fVec_zero {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A B : Fin L.length) (hAB : A ≠ B) (ha : 2 ≤ L[A.val]) (hb : 2 ≤ L[B.val])
    (k : ℕ) (hk : k + 2 ≤ L[B.val]) :
    let a := L[A.val]
    let b := L[B.val]
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
    fwdDiff^[k] (blockPairContrast L hsum F A B 0) 0 =
      (Fintype.card (LabeledWord L hsum) : ℝ) *
        (2 * (a : ℝ) * (b : ℝ) / (((a + b : ℕ) : ℝ) * ((a + b - 1 : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ (k + 1) * ((a - 1).descFactorial k : ℝ) * ((a : ℝ) - ((k + 1 : ℕ) : ℝ) * (b : ℝ)) /
          ((a + b - 2).descFactorial (k + 1) : ℝ)) := by
  intro a b F
  let c : ℝ := (Fintype.card (LabeledWord L hsum) : ℝ) *
    (2 * (a : ℝ) * (b : ℝ) / (((a + b : ℕ) : ℝ) * ((a + b - 1 : ℕ) : ℝ)))
  have hcongr : fwdDiff^[k] (blockPairContrast L hsum F A B 0) 0 =
      fwdDiff^[k] (fun q => c * fwdDiff (fun t => ((t + 1 : ℕ) : ℝ) * G_ratio a b t) q) 0 := by
    refine fwdDiff_iter_congr fun q _ hq => ?_
    exact blockPairContrast_fVec_zero L hsum A B hAB ha hb q (by omega)
  rw [hcongr, fwdDiff_iter_const_mul]
  congr 1
  have hiter : fwdDiff^[k] (fwdDiff (fun t => ((t + 1 : ℕ) : ℝ) * G_ratio a b t)) 0 =
      fwdDiff^[k + 1] (fun t => ((t + 1 : ℕ) : ℝ) * G_ratio a b t) 0 := by
    rw [← Function.iterate_succ_apply]
  rw [hiter, fwdDiff_iter_mul_succ (G_ratio a b) k 0,
      fwdDiff_iter_G_ratio a b (by omega) (by omega) (k + 1) 0 (by omega),
      fwdDiff_iter_G_ratio a b (by omega) (by omega) k 1 (by omega)]
  have h1k : 1 + k = k + 1 := by omega
  have h0k : 0 + (k + 1) = k + 1 := by omega
  rw [h1k, h0k]
  simp only [Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_one, mul_one]
  by_cases hak : k ≤ a - 1
  · have hda : ((a - 1).descFactorial (k + 1) : ℝ) = (((a - 1 - k : ℕ) : ℝ)) * ((a - 1).descFactorial k : ℝ) := by
      rw [Nat.descFactorial_succ]; push_cast; ring
    have hsub_a : ((a - 1 - k : ℕ) : ℝ) = (a : ℝ) - 1 - (k : ℝ) := by
      have h : (a - 1 - k : ℕ) + (k + 1) = a := by omega
      have h' : ((a - 1 - k : ℕ) : ℝ) + ((k : ℝ) + 1) = (a : ℝ) := by exact_mod_cast h
      linarith
    have hsub_b : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      have h : (b - 1 : ℕ) + 1 = b := by omega
      have h' : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast h
      linarith
    rw [hda, hsub_a, hsub_b, pow_succ]
    push_cast
    ring
  · have hzero1 : (a - 1).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have hzero2 : (a - 1).descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero1, hzero2]; simp

lemma fVec_x0_term_flip (D : ℕ) (W a b d1 d2 da ds dm : ℝ) :
    (-1 : ℝ) ^ D *
      (W * (2 * a * b / (d1 * d2)) *
        ((-1 : ℝ) ^ (D + 1) * da * (a - ((D + 1 : ℕ) : ℝ) * b) / ds) * dm) =
    W * (2 * a * b / (d1 * d2)) * (da * (((D + 1 : ℕ) : ℝ) * b - a) / ds) * dm := by
  have hsign : (-1 : ℝ) ^ D * (-1 : ℝ) ^ (D + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← pow_add, show D + D = 2 * D by omega, pow_mul]
    norm_num
  have hpull : (-1 : ℝ) ^ D *
      (W * (2 * a * b / (d1 * d2)) *
        ((-1 : ℝ) ^ (D + 1) * da * (a - ((D + 1 : ℕ) : ℝ) * b) / ds) * dm) =
      ((-1 : ℝ) ^ D * (-1 : ℝ) ^ (D + 1)) *
        (W * (2 * a * b / (d1 * d2)) * (da * (a - ((D + 1 : ℕ) : ℝ) * b) / ds) * dm) := by ring
  rw [hpull, hsign]
  ring

/-- Key nonvanishing along `x = 0` for `fVec`: for every mixed partition `gam`, with
`D = min (part1 gam - 2) (part2 gam - 1) ≥ 1`, `fwdDiff^[D] (H_grid (A_op (-1) gam (fVec n)) 0) 0 ≠ 0`. -/
theorem fwdDiff_H_grid_A_op_fVec_ne_zero {n : ℕ} (gam : Nat.Partition n) (hmix : IsMixed gam) :
    let D := min (part1 gam - 2) (part2 gam - 1)
    1 ≤ D ∧ D + 4 ≤ n ∧
      fwdDiff^[D] (H_grid (A_op n (-1) (by norm_num) gam (fVec n)) 0) 0 ≠ 0 := by
  rcases (isMixed_iff_parts gam).mp hmix with ⟨hp1, hp2⟩
  let L := sortedParts gam
  let hsum := sortedParts_sum gam
  have hparts : ∃ tail, L = part1 gam :: part2 gam :: tail := by
    dsimp only [L]
    cases hL : sortedParts gam with
    | nil => simp [part2, hL] at hp2
    | cons a rest =>
        cases rest with
        | nil => simp [part2, hL] at hp2
        | cons b tail => refine ⟨tail, ?_⟩; simp [part1, part2, hL]
  rcases hparts with ⟨tail, htail⟩
  have htail_sp : sortedParts gam = part1 gam :: part2 gam :: tail := htail
  have hp2_le_p1 : part2 gam ≤ part1 gam := by
    have hpw := sortedParts_pairwise gam
    rw [htail_sp] at hpw
    exact List.rel_of_pairwise_cons hpw (List.mem_cons_self ..)
  have hsum_ge : part1 gam + part2 gam ≤ n := by
    have hs : L.sum = n := hsum
    rw [htail] at hs
    simp only [List.sum_cons] at hs
    omega
  set D := min (part1 gam - 2) (part2 gam - 1)
  have hD1 : 1 ≤ D := by omega
  have hDn : D + 4 ≤ n := by omega
  refine ⟨hD1, hDn, ?_⟩
  have hD_fac : (D_factor gam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (D_factor_pos gam))
  intro hzero
  have hLHS : (D_factor gam : ℝ) * fwdDiff^[D] (H_grid (A_op n (-1) (by norm_num) gam (fVec n)) 0) 0 = 0 := by
    rw [hzero, mul_zero]
  rw [fwdDiff_H_grid_A_op_x0 (by norm_num) gam (fVec n) D hDn
    (fun A p r => blockPairContrast_fVec_same L hsum A p r)] at hLHS
  -- Show every nonzero term has strict sign `(-1)^D`, and at least one term `(A, B) = (1, 0)` is strictly nonzero!
  let F : Fin n → Fin n → ℝ := fun a b =>
    ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 a) (t.1 b)
  let term : Fin L.length → Fin L.length → ℝ := fun A B =>
    if A ≠ B ∧ 2 ≤ L[A.val] ∧ D + 2 ≤ L[B.val] then
      fwdDiff^[D] (blockPairContrast L hsum F A B 0) 0 * (diffBlockMult L hsum A B 0 D : ℝ)
    else 0
  have hterm_nonneg : ∀ A B : Fin L.length, 0 ≤ (-1 : ℝ) ^ D * term A B := by
    intro A B
    dsimp only [term]
    by_cases hcond : A ≠ B ∧ 2 ≤ L[A.val] ∧ D + 2 ≤ L[B.val]
    · rw [ite_eq_left hcond]
      rw [fwdDiff_blockPairContrast_fVec_zero L hsum A B hcond.1 hcond.2.1 (by omega) D hcond.2.2]
      have hA_le : L[A.val] ≤ part1 gam := sortedParts_get_le_part1 gam A
      have hB_le : L[B.val] ≤ part1 gam := sortedParts_get_le_part1 gam B
      have hAB_le : L[A.val] + L[B.val] ≤ part1 gam + part2 gam :=
        sortedParts_distinct_sum_le gam A B hcond.1
      -- Show `(D + 1) * L[B] - L[A] ≥ 0`, and `(-1)^D * (-1)^(D+1) = -1` flips `(a - (D+1)b)` to `((D+1)b - a) ≥ 0`!
      rw [fVec_x0_term_flip D]
      have hdiff_nn : 0 ≤ ((D + 1 : ℕ) : ℝ) * (L[B.val] : ℝ) - (L[A.val] : ℝ) := by
        have hnat : L[A.val] ≤ (D + 1) * L[B.val] := by
          have hBle_A : L[A.val] ≤ L[B.val] := by
            by_cases heq : part1 gam = part2 gam
            · omega
            · have hDval : D = part2 gam - 1 := by omega
              have hBgt : part2 gam < L[B.val] := by omega
              have hB0 : B.val = 0 := by
                by_contra hne
                have hB_le2 : L[B.val] ≤ part2 gam := by
                  have h0lt : 0 < (sortedParts gam).length := by rw [htail_sp]; simp
                  have h0ne : (⟨0, h0lt⟩ : Fin (sortedParts gam).length) ≠ B :=
                    fun h => hne (congrArg Fin.val h).symm
                  have hs := sortedParts_distinct_sum_le gam ⟨0, h0lt⟩ B h0ne
                  have h0v : (sortedParts gam)[0] = part1 gam := by simp [htail_sp]
                  change L[0] + L[B.val] ≤ part1 gam + part2 gam at hs
                  have h0vL : L[0] = part1 gam := h0v
                  omega
                omega
              have hBv : L[B.val] = part1 gam := by simp [hB0, htail]
              omega
          nlinarith
        have hreal : (L[A.val] : ℝ) ≤ ((D + 1 : ℕ) : ℝ) * (L[B.val] : ℝ) := by exact_mod_cast hnat
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hdiff_nn) (Nat.cast_nonneg _)))
        (Nat.cast_nonneg _)
    · rw [ite_eq_right hcond, mul_zero]
  -- Pick `B0 = ⟨0, _⟩` (`L[B0] = part1 gam`) and `A0 = ⟨1, _⟩` (`L[A0] = part2 gam`) and show strict positivity!
  have hlen2 : 2 ≤ L.length := by rw [htail]; simp
  let B0 : Fin L.length := ⟨0, by omega⟩
  let A0 : Fin L.length := ⟨1, by omega⟩
  have hA0B0 : A0 ≠ B0 := by intro h; have := congrArg Fin.val h; dsimp [A0, B0] at this; omega
  have hLA0 : L[A0.val] = part2 gam := by simp [A0, htail]
  have hLB0 : L[B0.val] = part1 gam := by simp [B0, htail]
  have hterm_pos : 0 < (-1 : ℝ) ^ D * term A0 B0 := by
    dsimp only [term]
    rw [ite_eq_left ⟨hA0B0, by omega, by omega⟩]
    rw [fwdDiff_blockPairContrast_fVec_zero L hsum A0 B0 hA0B0 (by omega) (by omega) D (by omega)]
    rw [fVec_x0_term_flip D]
    have hLW_pos : (0 : ℝ) < (Fintype.card (LabeledWord L hsum) : ℝ) := by
      have hcard := card_labeledWord_mul_prod_fact L hsum
      have hpos : 0 < Fintype.card (LabeledWord L hsum) := by
        by_contra h0; push Not at h0
        rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hcard
        exact Nat.factorial_ne_zero _ hcard.symm
      exact Nat.cast_pos.mpr hpos
    have hda_pos : (0 : ℝ) < ((L[A0.val] - 1).descFactorial D : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hds_pos : (0 : ℝ) < ((L[A0.val] + L[B0.val] - 2).descFactorial (D + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hdm_pos : (0 : ℝ) < (diffBlockMult L hsum A0 B0 0 D : ℝ) :=
      Nat.cast_pos.mpr (diffBlockMult_pos L hsum A0 B0 hA0B0 (by omega) (by omega))
    have hdiff_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) * (L[B0.val] : ℝ) - (L[A0.val] : ℝ) := by
      have hnat : L[A0.val] < (D + 1) * L[B0.val] := by nlinarith
      have hreal : (L[A0.val] : ℝ) < ((D + 1 : ℕ) : ℝ) * (L[B0.val] : ℝ) := by exact_mod_cast hnat
      linarith
    have hA0_pos : (0 : ℝ) < (L[A0.val] : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB0_pos : (0 : ℝ) < (L[B0.val] : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs1_pos : (0 : ℝ) < ((L[A0.val] + L[B0.val] : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs2_pos : (0 : ℝ) < ((L[A0.val] + L[B0.val] - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos (mul_pos hLW_pos
        (div_pos (mul_pos (mul_pos two_pos hA0_pos) hB0_pos) (mul_pos hs1_pos hs2_pos)))
      (div_pos (mul_pos hda_pos hdiff_pos) hds_pos)) hdm_pos
  have hsum_pos : 0 < ∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ D * term A B := by
    calc (0 : ℝ) < (-1 : ℝ) ^ D * term A0 B0 := hterm_pos
      _ ≤ ∑ B : Fin L.length, (-1 : ℝ) ^ D * term A0 B :=
            Finset.single_le_sum (fun B _ => hterm_nonneg A0 B) (Finset.mem_univ B0)
      _ ≤ ∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ D * term A B :=
            Finset.single_le_sum (fun A _ => Finset.sum_nonneg fun B _ => hterm_nonneg A B) (Finset.mem_univ A0)
  have hsum_zero : ∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ D * term A B = 0 := by
    have h1 : (∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ D * term A B) =
        (-1 : ℝ) ^ D * ∑ A : Fin L.length, ∑ B : Fin L.length, term A B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
    rw [h1]
    change (-1 : ℝ) ^ D * (∑ A : Fin L.length, ∑ B : Fin L.length,
      if A ≠ B ∧ 2 ≤ L[A.val] ∧ D + 2 ≤ L[B.val] then
        fwdDiff^[D] (blockPairContrast L hsum F A B 0) 0 * (diffBlockMult L hsum A B 0 D : ℝ)
      else 0) = 0
    rw [hLHS, mul_zero]
  linarith

/-- Proposition `prop:mixed`(1): a nontrivial partition with parts at most 2 never commutes
with a mixed partition (detected on `V^-`). -/
theorem prop_mixed_1 {n : ℕ} (lam gam : Nat.Partition n)
    (hlam_nt : IsNontrivial lam) (hlam : HasPartsLeTwo lam) (hgam : IsMixed gam) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  refine noncomm_ord_and_complex_of_pair (eps := -1) (by norm_num) lam gam ?_
  intro hcomm
  -- Since `lam` is nontrivial and has parts ≤ 2, `part1 lam = 2`.
  have hp1_lam : part1 lam = 2 := by
    rcases (hasPartsLeTwo_iff_exists lam).mp hlam with ⟨k, hk, hparts⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      apply hlam_nt.2
      rw [hparts]
      subst hk0
      apply Nat.Partition.ext
      simp [matchingPartition, discretePartition]
    have hmem2 : 2 ∈ sortedParts lam := by
      rw [← Multiset.mem_coe, sortedParts_coe, hparts]
      simp only [matchingPartition, Multiset.mem_add]
      left; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    have hle2 : ∀ b ∈ sortedParts lam, b ≤ 2 := by
      intro b hb
      rw [← Multiset.mem_coe, sortedParts_coe, hparts] at hb
      simp only [matchingPartition, Multiset.mem_add] at hb
      rcases hb with h | h
      · rw [Multiset.mem_replicate] at h; omega
      · rw [Multiset.mem_replicate] at h; omega
    have hpw := sortedParts_pairwise lam
    unfold part1
    cases hL : sortedParts lam with
    | nil => simp [hL] at hmem2
    | cons a rest =>
        simp only [List.getD_cons_zero]
        have ha_le : a ≤ 2 := hle2 a (by rw [hL]; exact List.mem_cons_self ..)
        rw [hL] at hmem2 hpw
        rcases List.mem_cons.mp hmem2 with rfl | hrest
        · rfl
        · have : 2 ≤ a := List.rel_of_pairwise_cons hpw hrest
          omega
  have hf_mem : fVec n ∈ LinearMap.range (K_op n (-1) (by norm_num) lam) :=
    fVec_mem_range_K_op (by norm_num) lam (by omega)
  have hAgf_mem : A_op n (-1) (by norm_num) gam (fVec n) ∈ LinearMap.range (K_op n (-1) (by norm_num) lam) :=
    mem_range_K_op_of_comm (by norm_num) hcomm hf_mem
  rcases fwdDiff_H_grid_A_op_fVec_ne_zero gam hgam with ⟨hD1, hDn, hne⟩
  exact hne (fwdDiff_H_grid_x0_eq_zero_of_mem_range (by norm_num) lam hAgf_mem _ (by omega) hDn)

/-! ## Section 3: Algebraic `eq:D6` for `zPowVec` and `part1 lam ≠ part1 gam` -/

/-- Bernstein polynomial `B_{a, p}(u) = C(a, p + 1) u^{p + 1} (1 - u)^{a - p - 1}` over `ℚ`. -/
noncomputable def bernsteinB (a p : ℕ) : Polynomial ℚ :=
  Polynomial.C ((a.choose (p + 1) : ℕ) : ℚ) *
    Polynomial.X ^ (p + 1) * (1 - Polynomial.X) ^ (a - p - 1)

/-- Order-statistic density polynomial `f_{a, p}(u) = a C(a - 1, p) u^p (1 - u)^{a - 1 - p}`. -/
noncomputable def fOrderStat (a p : ℕ) : Polynomial ℚ :=
  Polynomial.C (((a * (a - 1).choose p : ℕ) : ℚ)) *
    Polynomial.X ^ p * (1 - Polynomial.X) ^ (a - 1 - p)

/-- Telescoping derivative of the upper Bernstein tail `I_k(u) = ∑_{j = k + 1}^s C(s, j) u^j (1 - u)^{s - j}`:
its derivative equals `fOrderStat s k`! -/
lemma derivative_bernstein_tail (s k : ℕ) (hks : k < s) :
    Polynomial.derivative
      (∑ j ∈ Finset.Icc (k + 1) s,
        Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)) =
      fOrderStat s k := by
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.Icc (k + 1) s,
      Polynomial.derivative
        (Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)) =
      (if j = k + 1 then fOrderStat s k else
        Polynomial.C (((s * (s - 1).choose (j - 1) : ℕ) : ℚ)) * Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (s - j)) -
      (if j = s then 0 else
        Polynomial.C (((s * (s - 1).choose j : ℕ) : ℚ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - 1 - j)) := by
    intro j hj
    have hj1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hmul1 : s.choose j * j = s * (s - 1).choose (j - 1) := by
      have hpos : 0 < (j - 1).factorial * (s - j).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hc1 := Nat.choose_mul_factorial_mul_factorial hjs
      have hc2 := Nat.choose_mul_factorial_mul_factorial (n := s - 1) (k := j - 1) (by omega)
      have hsub : s - 1 - (j - 1) = s - j := by omega
      rw [hsub] at hc2
      have hfj : j.factorial = j * (j - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      have hfs : s.factorial = s * (s - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      calc
        s.choose j * j * ((j - 1).factorial * (s - j).factorial)
            = s.choose j * (j * (j - 1).factorial) * (s - j).factorial := by ring
        _ = s.choose j * j.factorial * (s - j).factorial := by rw [← hfj]
        _ = s.factorial := hc1
        _ = s * (s - 1).factorial := hfs
        _ = s * ((s - 1).choose (j - 1) * (j - 1).factorial * (s - j).factorial) := by rw [← hc2]
        _ = s * (s - 1).choose (j - 1) * ((j - 1).factorial * (s - j).factorial) := by ring
    have hmul2 : j < s → s.choose j * (s - j) = s * (s - 1).choose j := by
      intro hlt
      have hpos : 0 < j.factorial * (s - 1 - j).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hc1 := Nat.choose_mul_factorial_mul_factorial hjs
      have hc2 := Nat.choose_mul_factorial_mul_factorial (n := s - 1) (k := j) (by omega)
      have hfsj : (s - j).factorial = (s - j) * (s - 1 - j).factorial := by
        have h := (Nat.mul_factorial_pred (n := s - j) (by omega)).symm
        have : s - j - 1 = s - 1 - j := by omega
        rwa [this] at h
      have hfs : s.factorial = s * (s - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      calc
        s.choose j * (s - j) * (j.factorial * (s - 1 - j).factorial)
            = s.choose j * j.factorial * ((s - j) * (s - 1 - j).factorial) := by ring
        _ = s.choose j * j.factorial * (s - j).factorial := by rw [← hfsj]
        _ = s.factorial := hc1
        _ = s * (s - 1).factorial := hfs
        _ = s * ((s - 1).choose j * j.factorial * (s - 1 - j).factorial) := by rw [← hc2]
        _ = s * (s - 1).choose j * (j.factorial * (s - 1 - j).factorial) := by ring
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
    have h1 : Polynomial.C ((s.choose j : ℕ) : ℚ) * (Polynomial.C (j : ℚ) * Polynomial.X ^ (j - 1)) * (1 - Polynomial.X) ^ (s - j) =
        Polynomial.C (((s * (s - 1).choose (j - 1) : ℕ) : ℚ)) * Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (s - j) := by
      have hq : ((s.choose j : ℕ) : ℚ) * (j : ℚ) = ((s * (s - 1).choose (j - 1) : ℕ) : ℚ) := by
        exact_mod_cast hmul1
      rw [← mul_assoc, ← map_mul, hq]
    rw [h1]
    by_cases hjeq : j = k + 1
    · rw [ite_eq_left hjeq]
      have hf : fOrderStat s k =
          Polynomial.C (((s * (s - 1).choose (j - 1) : ℕ) : ℚ)) * Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (s - j) := by
        subst hjeq; simp [fOrderStat, show s - (k + 1) = s - 1 - k by omega]
      rw [← hf]
      by_cases hjs_eq : j = s
      · rw [ite_eq_left hjs_eq]; subst hjs_eq; simp
      · rw [ite_eq_right hjs_eq]
        have h2 := hmul2 (lt_of_le_of_ne hjs hjs_eq)
        have h2q : ((s.choose j : ℕ) : ℚ) * ((s - j : ℕ) : ℚ) = ((s * (s - 1).choose j : ℕ) : ℚ) := by
          exact_mod_cast h2
        have hsub : s - j - 1 = s - 1 - j := by omega
        rw [hsub, ← h2q, map_mul]
        simp only [Polynomial.C_eq_natCast]
        ring
    · rw [ite_eq_right hjeq]
      by_cases hjs_eq : j = s
      · rw [ite_eq_left hjs_eq]; subst hjs_eq; simp
      · rw [ite_eq_right hjs_eq]
        have h2 := hmul2 (lt_of_le_of_ne hjs hjs_eq)
        have h2q : ((s.choose j : ℕ) : ℚ) * ((s - j : ℕ) : ℚ) = ((s * (s - 1).choose j : ℕ) : ℚ) := by
          exact_mod_cast h2
        have hsub : s - j - 1 = s - 1 - j := by omega
        rw [hsub, ← h2q, map_mul]
        simp only [Polynomial.C_eq_natCast]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  -- Telescope! Reindex first sum `j ↦ j + 1` on `Icc (k + 2) s` to cancel `Icc (k + 1) (s - 1)` in second sum.
  let g : ℕ → Polynomial ℚ := fun j =>
    Polynomial.C (((s * (s - 1).choose j : ℕ) : ℚ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - 1 - j)
  have hS1 : ∑ j ∈ Finset.Icc (k + 1) s,
      (if j = k + 1 then fOrderStat s k else
        Polynomial.C (((s * (s - 1).choose (j - 1) : ℕ) : ℚ)) * Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (s - j)) =
      fOrderStat s k + ∑ j ∈ Finset.Icc (k + 1) (s - 1), g j := by
    have hsplit : Finset.Icc (k + 1) s = insert (k + 1) (Finset.Icc (k + 2) s) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [ite_eq_left rfl]
    congr 1
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [ite_eq_right (by omega)]
      dsimp only [g]
      have : s - 1 - (j - 1) = s - j := by omega
      rw [this]
  have hS2 : ∑ j ∈ Finset.Icc (k + 1) s, (if j = s then 0 else g j) =
      ∑ j ∈ Finset.Icc (k + 1) (s - 1), g j := by
    have hsplit : Finset.Icc (k + 1) s = insert s (Finset.Icc (k + 1) (s - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), ite_eq_left rfl, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    rw [ite_eq_right (by omega)]
  rw [hS1, hS2]
  ring

/-- Purely algebraic polynomial integral representation of `(k + 1)^{\bar l} / (s + 1)^{\bar l}`
via Bernstein lower tails (`1 ≤ l`, `k < s`). -/
lemma polyInt01_ascFactorial_bernstein (s l k : ℕ) (hl : 1 ≤ l) (hks : k < s) :
    ((Nat.ascFactorial (k + 1) l : ℕ) : ℚ) / ((Nat.ascFactorial (s + 1) l : ℕ) : ℚ) =
      (l : ℚ) * polyInt01 (Polynomial.X ^ (l - 1) *
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)) := by
  let tail : Polynomial ℚ :=
    ∑ j ∈ Finset.Icc (k + 1) s,
      Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)
  let head : Polynomial ℚ :=
    ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)
  have hpart : head + tail = 1 := by
    have hsum : head + tail =
        ∑ j ∈ Finset.range (s + 1),
          Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j) := by
      have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) s) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2; omega
      have hunion : Finset.range (k + 1) ∪ Finset.Icc (k + 1) s = Finset.range (s + 1) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsum]
    have hbin := add_pow (Polynomial.X : Polynomial ℚ) (1 - Polynomial.X) s
    rw [add_sub_cancel, one_pow] at hbin
    conv_rhs => rw [hbin]
    refine Finset.sum_congr rfl fun j _ => by simp; ring
  -- Evaluate `polyInt01 (X^l * fOrderStat s k)` two ways: directly via `polyInt01_beta`,
  -- and via `polyInt01_ibp` using `derivative tail = fOrderStat s k`.
  have hbeta : polyInt01 (Polynomial.X ^ l * fOrderStat s k) =
      ((Nat.ascFactorial (k + 1) l : ℕ) : ℚ) / ((Nat.ascFactorial (s + 1) l : ℕ) : ℚ) := by
    unfold fOrderStat
    have heq : Polynomial.X ^ l *
        (Polynomial.C (((s * (s - 1).choose k : ℕ) : ℚ)) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (s - 1 - k)) =
        Polynomial.C (((s * (s - 1).choose k : ℕ) : ℚ)) * (Polynomial.X ^ (l + k) * (1 - Polynomial.X) ^ (s - 1 - k)) := by
      rw [pow_add]; ring
    rw [heq, polyInt01_C_mul, polyInt01_beta]
    have hnat : s * (s - 1).choose k * ((l + k).factorial * (s - 1 - k).factorial) * (s + 1).ascFactorial l =
        (k + 1).ascFactorial l * (l + k + (s - 1 - k) + 1).factorial := by
      have hadd : l + k + (s - 1 - k) + 1 = s + l := by omega
      rw [hadd]
      have hc := Nat.choose_mul_factorial_mul_factorial (n := s - 1) (k := k) (by omega)
      have hfa := Nat.factorial_mul_ascFactorial k l
      have hfs := Nat.factorial_mul_ascFactorial s l
      have hfs1 : s.factorial = s * (s - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      have hlk : l + k = k + l := by omega
      rw [hlk]
      have hpos : 0 < k.factorial := Nat.factorial_pos k
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        s * (s - 1).choose k * ((k + l).factorial * (s - 1 - k).factorial) * (s + 1).ascFactorial l * k.factorial
            = (s * ((s - 1).choose k * k.factorial * (s - 1 - k).factorial)) * (s + 1).ascFactorial l * (k + l).factorial := by ring
        _ = (s * (s - 1).factorial) * (s + 1).ascFactorial l * (k + l).factorial := by rw [hc]
        _ = (s.factorial * (s + 1).ascFactorial l) * (k + l).factorial := by rw [← hfs1]
        _ = (s + l).factorial * (k + l).factorial := by rw [hfs]
        _ = (s + l).factorial * (k.factorial * (k + 1).ascFactorial l) := by rw [hfa]
        _ = (k + 1).ascFactorial l * (s + l).factorial * k.factorial := by ring
    have hd1 : (((l + k + (s - 1 - k) + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have hd2 : ((Nat.ascFactorial (s + 1) l : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.ascFactorial_pos s l))
    have hq : ((s * (s - 1).choose k : ℕ) : ℚ) * (((l + k).factorial : ℕ) : ℚ) * (((s - 1 - k).factorial : ℕ) : ℚ) *
        ((Nat.ascFactorial (s + 1) l : ℕ) : ℚ) =
        ((Nat.ascFactorial (k + 1) l : ℕ) : ℚ) * (((l + k + (s - 1 - k) + 1).factorial : ℕ) : ℚ) := by
      have hnat' : s * (s - 1).choose k * (l + k).factorial * (s - 1 - k).factorial * (s + 1).ascFactorial l =
          (k + 1).ascFactorial l * (l + k + (s - 1 - k) + 1).factorial := by
        simpa [mul_assoc] using hnat
      exact_mod_cast hnat'
    push_cast at hq ⊢
    field_simp [hd1, hd2]
    linear_combination hq
  have hibp : polyInt01 (Polynomial.X ^ l * fOrderStat s k) =
      (l : ℚ) * polyInt01 (Polynomial.X ^ (l - 1) * head) := by
    rw [← derivative_bernstein_tail s k hks, polyInt01_ibp]
    have htail1 : tail.eval 1 = 1 := by
      have h1 : (head + tail).eval 1 = 1 := by rw [hpart, Polynomial.eval_one]
      have hhead1 : head.eval 1 = 0 := by
        simp only [head, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < s := by have := Finset.mem_range.mp hj; omega
        rw [zero_pow (by omega), mul_zero]
      rw [Polynomial.eval_add, hhead1, zero_add] at h1
      exact h1
    have hX0 : (Polynomial.X ^ l : Polynomial ℚ).eval 0 = 0 := by
      rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]
    have hX1 : (Polynomial.X ^ l : Polynomial ℚ).eval 1 = 1 := by
      rw [Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hX1, htail1, hX0, mul_one, zero_mul, sub_zero]
    rw [Polynomial.derivative_X_pow]
    have htail_eq : tail = 1 - head := eq_sub_of_add_eq' hpart
    change 1 - polyInt01 (Polynomial.C (l : ℚ) * Polynomial.X ^ (l - 1) * tail) = _
    rw [htail_eq]
    have hsmul : Polynomial.C (l : ℚ) * Polynomial.X ^ (l - 1) * (1 - head) =
        Polynomial.C (l : ℚ) * (Polynomial.X ^ (l - 1) - Polynomial.X ^ (l - 1) * head) := by
      ring
    rw [hsmul, polyInt01_C_mul, polyInt01_sub, polyInt01_X_pow]
    have hsub1 : (l - 1 + 1 : ℕ) = l := by omega
    rw [hsub1]
    have hl_ne : (l : ℚ) ≠ 0 := by positivity
    field_simp [hl_ne]
    ring
  rw [← hbeta, hibp]

/-- Same-block contrasts vanish identically for `zPowVec` (`eps = 1`). -/
lemma blockPairContrast_zPowVec_same {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (l : ℕ)
    (A : Fin L.length) (p r : ℕ) :
    blockPairContrast L hsum
      (fun a b => ∑ t : LabeledWord L hsum, pairExt 1 (zPowVec n l) (t.1 a) (t.1 b))
      A A p (p + 2 + r) = 0 := by
  unfold blockPairContrast
  split_ifs with hp hq
  · have hval : ∀ (r₁ r₂ : ℕ) (h₁ : r₁ < L[A.val]) (h₂ : r₂ < L[A.val]), r₁ < r₂ →
        (∑ t : LabeledWord L hsum,
          pairExt 1 (zPowVec n l) (t.1 (blockElem L hsum A r₁ h₁)) (t.1 (blockElem L hsum A r₂ h₂))) =
        ∑ t : LabeledWord L hsum,
          ((Nat.ascFactorial ((t.1 (blockElem L hsum A r₁ h₁)).val + 1) l : ℕ) : ℝ) /
            ((Nat.ascFactorial (n + 1) l : ℕ) : ℝ) := by
      intro r₁ r₂ h₁ h₂ hlt12
      refine Finset.sum_congr rfl fun t _ => ?_
      have htlt : t.1 (blockElem L hsum A r₁ h₁) < t.1 (blockElem L hsum A r₂ h₂) :=
        t.2 _ _ ((blockOf_blockElem L hsum A r₁ h₁).trans (blockOf_blockElem L hsum A r₂ h₂).symm)
          (blockElem_strictMono L hsum A h₁ h₂ hlt12)
      rw [pairExt_lt 1 (zPowVec n l) htlt]; rfl
    dsimp only
    rw [hval p (p + 2 + r + 1) _ _ (by omega), hval (p + 1) (p + 2 + r) _ _ (by omega),
        hval p (p + 2 + r) _ _ (by omega), hval (p + 1) (p + 2 + r + 1) _ _ (by omega)]
    ring
  · rfl
  · rfl

lemma orderEmbOfFin_ge_val {m k : ℕ} (T : Finset (Fin m)) (hT : T.card = k) (j : Fin k) :
    j.val ≤ (T.orderEmbOfFin hT j).val := by
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => exact Nat.zero_le _
  | succ jv ih =>
      have h1 := ih (by omega)
      have h2 : (T.orderEmbOfFin hT ⟨jv, by omega⟩).val < (T.orderEmbOfFin hT ⟨jv + 1, hjv⟩).val :=
        (T.orderEmbOfFin hT).strictMono (by simp [Fin.lt_def])
      dsimp only at h1 h2 ⊢
      omega

lemma orderEmbOfFin_add_le {m k : ℕ} (T : Finset (Fin m)) (hT : T.card = k)
    (i d : ℕ) (hi : i < k) (hd : i + d < k) :
    (T.orderEmbOfFin hT ⟨i, hi⟩).val + d ≤ (T.orderEmbOfFin hT ⟨i + d, hd⟩).val := by
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 := ih (by omega)
      have h2 : (T.orderEmbOfFin hT ⟨i + d, by omega⟩).val <
          (T.orderEmbOfFin hT ⟨i + (d + 1), hd⟩).val :=
        (T.orderEmbOfFin hT).strictMono (by simp [Fin.lt_def])
      omega

/-- Chu-Vandermonde upper-index identity for rising factorials:
`∑_{r = k}^{n - s + k} C(r, k) * C(n - 1 - r, s - 1 - k) * (r + 1)^{\bar l} = (k + 1)^{\bar l} * C(n + l, s + l)`. -/
lemma sum_choose_ascFactorial_chu_vandermonde (n s l k : ℕ) (hks : k < s) (hsn : s ≤ n) :
    (∑ r ∈ Finset.Icc k (n - s + k),
      r.choose k * (n - 1 - r).choose (s - 1 - k) * (r + 1).ascFactorial l) =
      (k + 1).ascFactorial l * (n + l).choose (s + l) := by
  -- First rewrite `r.choose k * (r + 1).ascFactorial l = (k + 1).ascFactorial l * (r + l).choose (k + l)`.
  have hrew : ∀ r ∈ Finset.Icc k (n - s + k),
      r.choose k * (n - 1 - r).choose (s - 1 - k) * (r + 1).ascFactorial l =
      (k + 1).ascFactorial l * ((r + l).choose (k + l) * (n - 1 - r).choose (s - 1 - k)) := by
    intro r hr
    have hrk : k ≤ r := (Finset.mem_Icc.mp hr).1
    have hid : r.choose k * (r + 1).ascFactorial l = (k + 1).ascFactorial l * (r + l).choose (k + l) := by
      have hpos : 0 < k.factorial * (r - k).factorial * (k + l).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hc1 := Nat.choose_mul_factorial_mul_factorial hrk
      have hc2 := Nat.choose_mul_factorial_mul_factorial (n := r + l) (k := k + l) (by omega)
      have hsub : r + l - (k + l) = r - k := by omega
      rw [hsub] at hc2
      have hfa1 := Nat.factorial_mul_ascFactorial r l
      have hfa2 := Nat.factorial_mul_ascFactorial k l
      calc
        r.choose k * (r + 1).ascFactorial l * (k.factorial * (r - k).factorial * (k + l).factorial)
            = (r.choose k * k.factorial * (r - k).factorial) * (r + 1).ascFactorial l * (k + l).factorial := by ring
        _ = (r.factorial * (r + 1).ascFactorial l) * (k + l).factorial := by rw [hc1]
        _ = (r + l).factorial * (k + l).factorial := by rw [hfa1]
        _ = ((r + l).choose (k + l) * (k + l).factorial * (r - k).factorial) * (k.factorial * (k + 1).ascFactorial l) := by
            rw [hc2, hfa2]
        _ = (k + 1).ascFactorial l * (r + l).choose (k + l) * (k.factorial * (r - k).factorial * (k + l).factorial) := by ring
    calc _ = (r.choose k * (r + 1).ascFactorial l) * (n - 1 - r).choose (s - 1 - k) := by ring
      _ = (k + 1).ascFactorial l * (r + l).choose (k + l) * (n - 1 - r).choose (s - 1 - k) := by rw [hid]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  congr 1
  -- Standard upper-index Chu-Vandermonde: count `(s + l)`-subsets of `Fin (n + l)` by their `(k + l)`-th element!
  have hbij :
      (Finset.univ.powersetCard (s + l) : Finset (Finset (Fin (n + l)))).card =
      ∑ r ∈ Finset.Icc k (n - s + k), (r + l).choose (k + l) * (n - 1 - r).choose (s - 1 - k) := by
    let pivot (T : Finset (Fin (n + l))) : ℕ :=
      if h : T.card = s + l then ((T.orderEmbOfFin h ⟨k + l, by omega⟩).val - l) else 0
    have hmaps : ∀ T ∈ (Finset.univ : Finset (Fin (n + l))).powersetCard (s + l),
        pivot T ∈ Finset.Icc k (n - s + k) := by
      intro T hT
      have hcard : T.card = s + l := (Finset.mem_powersetCard.mp hT).2
      dsimp only [pivot]; rw [dite_eq_left hcard]
      let emb := T.orderEmbOfFin hcard
      have hlo : k + l ≤ (emb ⟨k + l, by omega⟩).val :=
        orderEmbOfFin_ge_val T hcard ⟨k + l, by omega⟩
      have hhi : (emb ⟨k + l, by omega⟩).val + (s - 1 - k) < n + l := by
        have hlast := orderEmbOfFin_add_le T hcard (k + l) (s - 1 - k) (by omega) (by omega)
        have hlt := (T.orderEmbOfFin hcard ⟨k + l + (s - 1 - k), by omega⟩).isLt
        dsimp only [emb]
        omega
      dsimp only [emb] at hlo hhi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : k ≤ r := (Finset.mem_Icc.mp hr).1
    have hr2 : r ≤ n - s + k := (Finset.mem_Icc.mp hr).2
    let p : Fin (n + l) := ⟨r + l, by omega⟩
    let lo : Finset (Fin (n + l)) := Finset.Iio p
    let hi : Finset (Fin (n + l)) := Finset.Ioi p
    have hlo_card : lo.card = r + l := Fin.card_Iio p
    have hhi_card : hi.card = n - 1 - r := by
      have hdisj : Disjoint (insert p lo) hi := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, lo, hi, Finset.mem_Iio, Finset.mem_Ioi] at hx1 hx2
        rcases hx1 with rfl | hlt
        · exact lt_irrefl _ hx2
        · exact lt_asymm hlt hx2
      have hunion : insert p lo ∪ hi = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, lo, hi, Finset.mem_Iio, Finset.mem_Ioi,
          Finset.mem_univ, iff_true]
        rcases lt_trichotomy x p with h | h | h
        · left; right; exact h
        · left; left; exact h
        · right; exact h
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem (by simp [lo]),
          hlo_card, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rw [← hlo_card, ← hhi_card, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
    refine Finset.card_bij (fun T _ => (T.filter (· < p), T.filter (p < ·))) ?_ ?_ ?_
    · intro T hT
      have hTm := Finset.mem_filter.mp hT
      have hcard : T.card = s + l := (Finset.mem_powersetCard.mp hTm.1).2
      have hpiv : ((T.orderEmbOfFin hcard ⟨k + l, by omega⟩).val - l) = r := by
        have hp' := hTm.2; dsimp only [pivot] at hp'; rwa [dite_eq_left hcard] at hp'
      have hlo_ge : k + l ≤ (T.orderEmbOfFin hcard ⟨k + l, by omega⟩).val :=
        orderEmbOfFin_ge_val T hcard ⟨k + l, by omega⟩
      have hp_eq : T.orderEmbOfFin hcard ⟨k + l, by omega⟩ = p := Fin.ext (by dsimp [p]; omega)
      have hp_mem : p ∈ T := hp_eq ▸ Finset.orderEmbOfFin_mem T hcard _
      have hfl_card : (T.filter (· < p)).card = k + l := by
        have hbij1 : (T.filter (· < p)).card = (Finset.Iio (⟨k + l, by omega⟩ : Fin (s + l))).card := by
          refine Finset.card_bij (fun x hx => (T.orderIsoOfFin hcard).symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_Iio, ← (T.orderIsoOfFin hcard).lt_iff_lt]
            simp only [OrderIso.apply_symm_apply]
            have h2 : (T.orderIsoOfFin hcard ⟨k + l, by omega⟩).1 = p := hp_eq
            show x < (T.orderIsoOfFin hcard ⟨k + l, by omega⟩).1
            rw [h2]; exact (Finset.mem_filter.mp hx).2
          · intro x₁ _ x₂ _ h
            have := congrArg (fun z => (T.orderIsoOfFin hcard z).1) h
            simpa using this
          · intro j hj
            have hlt : (T.orderIsoOfFin hcard j).1 < p :=
              hp_eq ▸ (T.orderIsoOfFin hcard).strictMono (Finset.mem_Iio.mp hj)
            refine ⟨(T.orderIsoOfFin hcard j).1, Finset.mem_filter.mpr ⟨(T.orderIsoOfFin hcard j).2, hlt⟩, ?_⟩
            exact (T.orderIsoOfFin hcard).symm_apply_apply j
        rw [hbij1, Fin.card_Iio]
      have hfg_card : (T.filter (p < ·)).card = s - 1 - k := by
        have hdisj : Disjoint (insert p (T.filter (· < p))) (T.filter (p < ·)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_filter] at hx1 hx2
          rcases hx1 with rfl | ⟨_, hlt⟩
          · exact lt_irrefl _ hx2.2
          · exact lt_asymm hlt hx2.2
        have hunion : insert p (T.filter (· < p)) ∪ T.filter (p < ·) = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ((rfl | ⟨h, _⟩) | ⟨h, _⟩) <;> assumption
          · intro hx
            rcases lt_trichotomy x p with h | rfl | h
            · left; right; exact ⟨hx, h⟩
            · left; left; rfl
            · right; exact ⟨hx, h⟩
        have hc := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem (by simp), hfl_card, hcard] at hc
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2, hfl_card⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_Ioi.mpr (Finset.mem_filter.mp hx).2, hfg_card⟩⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : T₁.filter (· < p) = T₂.filter (· < p) := congrArg Prod.fst heq
      have h2 : T₁.filter (p < ·) = T₂.filter (p < ·) := congrArg Prod.snd heq
      have hpm : ∀ T ∈ ((Finset.univ : Finset (Fin (n + l))).powersetCard (s + l)).filter (fun T => pivot T = r), p ∈ T := by
        intro T hT
        have hTm := Finset.mem_filter.mp hT
        have hcard : T.card = s + l := (Finset.mem_powersetCard.mp hTm.1).2
        have hpiv : ((T.orderEmbOfFin hcard ⟨k + l, by omega⟩).val - l) = r := by
          have hp' := hTm.2; dsimp only [pivot] at hp'; rwa [dite_eq_left hcard] at hp'
        have hlo_ge : k + l ≤ (T.orderEmbOfFin hcard ⟨k + l, by omega⟩).val :=
          orderEmbOfFin_ge_val T hcard ⟨k + l, by omega⟩
        have hp_eq : T.orderEmbOfFin hcard ⟨k + l, by omega⟩ = p := Fin.ext (by dsimp [p]; omega)
        exact hp_eq ▸ Finset.orderEmbOfFin_mem T hcard _
      ext x
      rcases lt_trichotomy x p with hlt | rfl | hgt
      · have := Finset.ext_iff.mp h1 x; simpa [Finset.mem_filter, hlt] using this
      · exact ⟨fun _ => hpm T₂ hT₂, fun _ => hpm T₁ hT₁⟩
      · have := Finset.ext_iff.mp h2 x; simpa [Finset.mem_filter, hgt] using this
    · intro ⟨A, B⟩ hAB
      rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      have hAp := Finset.mem_powersetCard.mp hA
      have hBp := Finset.mem_powersetCard.mp hB
      let T : Finset (Fin (n + l)) := insert p (A ∪ B)
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        exact lt_asymm (Finset.mem_Iio.mp (hAp.1 hxA)) (Finset.mem_Ioi.mp (hBp.1 hxB))
      have hpnot : p ∉ A ∪ B := by
        intro hm; rcases Finset.mem_union.mp hm with h1 | h2
        · exact lt_irrefl _ (Finset.mem_Iio.mp (hAp.1 h1))
        · exact lt_irrefl _ (Finset.mem_Ioi.mp (hBp.1 h2))
      have hTcard : T.card = s + l := by
        rw [Finset.card_insert_of_notMem hpnot, Finset.card_union_of_disjoint hdisjAB, hAp.2, hBp.2]
        omega
      have hTlt : T.filter (· < p) = A := by
        ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hxA | hxB, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact hxA
          · exact absurd hlt (lt_asymm (Finset.mem_Ioi.mp (hBp.1 hxB)))
        · intro hxA; exact ⟨Or.inr (Or.inl hxA), Finset.mem_Iio.mp (hAp.1 hxA)⟩
      have hTgt : T.filter (p < ·) = B := by
        ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hxA | hxB, hgt⟩
          · exact absurd hgt (lt_irrefl _)
          · exact absurd hgt (lt_asymm (Finset.mem_Iio.mp (hAp.1 hxA)))
          · exact hxB
        · intro hxB; exact ⟨Or.inr (Or.inr hxB), Finset.mem_Ioi.mp (hBp.1 hxB)⟩
      have hp_emb : T.orderEmbOfFin hTcard ⟨k + l, by omega⟩ = p := by
        let j := (T.orderIsoOfFin hTcard).symm ⟨p, Finset.mem_insert_self _ _⟩
        have hjval : j.val = k + l := by
          have hcard1 : (Finset.Iio j).card = (T.filter (· < p)).card := by
            refine Finset.card_bij (fun i _ => (T.orderIsoOfFin hTcard i).1) ?_ ?_ ?_
            · intro i hi
              have hlt := (T.orderIsoOfFin hTcard).strictMono (Finset.mem_Iio.mp hi)
              have hj2 : (T.orderIsoOfFin hTcard j).1 = p :=
                congrArg Subtype.val ((T.orderIsoOfFin hTcard).apply_symm_apply _)
              exact Finset.mem_filter.mpr ⟨(T.orderIsoOfFin hTcard i).2, hj2 ▸ hlt⟩
            · intro i₁ _ i₂ _ h
              exact (T.orderIsoOfFin hTcard).injective (Subtype.ext h)
            · intro x hx
              have hxm := Finset.mem_filter.mp hx
              refine ⟨(T.orderIsoOfFin hTcard).symm ⟨x, hxm.1⟩, ?_,
                congrArg Subtype.val ((T.orderIsoOfFin hTcard).apply_symm_apply _)⟩
              rw [Finset.mem_Iio, ← (T.orderIsoOfFin hTcard).lt_iff_lt]
              have hj2 : (T.orderIsoOfFin hTcard j).1 = p :=
                congrArg Subtype.val ((T.orderIsoOfFin hTcard).apply_symm_apply _)
              simp only [OrderIso.apply_symm_apply]
              show x < (T.orderIsoOfFin hTcard j).1
              rw [hj2]; exact hxm.2
          rw [Fin.card_Iio, hTlt, hAp.2] at hcard1
          exact hcard1
        have hjeq : (⟨k + l, by omega⟩ : Fin (s + l)) = j := Fin.ext hjval.symm
        rw [hjeq]
        exact congrArg Subtype.val ((T.orderIsoOfFin hTcard).apply_symm_apply _)
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_⟩,
        Prod.ext hTlt hTgt⟩
      dsimp only [pivot]; rw [dite_eq_left hTcard, hp_emb]; dsimp [p]; omega
  rw [← hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

abbrev ShufSet (a b : ℕ) := { S : Finset (Fin (a + b)) // S.card = a }

lemma shufComplCard {a b : ℕ} (S : ShufSet a b) : S.1ᶜ.card = b := by
  rw [Finset.card_compl, Fintype.card_fin, S.2]; omega

def shufPosA {a b : ℕ} (p' : ℕ) (hp' : p' < a) (S : ShufSet a b) : Fin (a + b) :=
  S.1.orderEmbOfFin S.2 ⟨p', hp'⟩

def shufPosB {a b : ℕ} (q' : ℕ) (hq' : q' < b) (S : ShufSet a b) : Fin (a + b) :=
  S.1ᶜ.orderEmbOfFin (shufComplCard S) ⟨q', hq'⟩

def shufMinRank {a b : ℕ} (p' q' : ℕ) (hp' : p' < a) (hq' : q' < b) (S : ShufSet a b) : ℕ :=
  min (shufPosA p' hp' S).val (shufPosB q' hq' S).val

lemma shufMinRank_lt {a b : ℕ} (p' q' : ℕ) (hp' : p' < a) (hq' : q' < b) (S : ShufSet a b) :
    shufMinRank p' q' hp' hq' S < a + b :=
  lt_of_le_of_lt (min_le_left _ _) (shufPosA p' hp' S).isLt

lemma sum_ascFactorial_powersetCard (n s l k : ℕ) (hks : k < s) (hsn : s ≤ n) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      if hT : T.card = s then
        ((T.orderEmbOfFin hT ⟨k, hks⟩).val + 1).ascFactorial l
      else 0) =
    (k + 1).ascFactorial l * (n + l).choose (s + l) := by
  let piv (T : Finset (Fin n)) : ℕ :=
    if hT : T.card = s then (T.orderEmbOfFin hT ⟨k, hks⟩).val else 0
  have hmaps : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      piv T ∈ Finset.Icc k (n - s + k) := by
    intro T hT
    have hc : T.card = s := (Finset.mem_powersetCard.mp hT).2
    dsimp only [piv]; rw [dite_eq_left hc]
    have hlo : k ≤ (T.orderEmbOfFin hc ⟨k, hks⟩).val := orderEmbOfFin_ge_val T hc ⟨k, hks⟩
    have hhi : (T.orderEmbOfFin hc ⟨k, hks⟩).val + (s - 1 - k) < n := by
      have hlast := orderEmbOfFin_add_le T hc k (s - 1 - k) hks (by omega)
      have hlt := (T.orderEmbOfFin hc ⟨k + (s - 1 - k), by omega⟩).isLt
      omega
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [← sum_choose_ascFactorial_chu_vandermonde n s l k hks hsn]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : k ≤ r := (Finset.mem_Icc.mp hr).1
  have hr2 : r ≤ n - s + k := (Finset.mem_Icc.mp hr).2
  have hconst : ∀ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun T => piv T = r),
      (if hT : T.card = s then ((T.orderEmbOfFin hT ⟨k, hks⟩).val + 1).ascFactorial l else 0) =
      (r + 1).ascFactorial l := by
    intro T hT
    have hm := Finset.mem_filter.mp hT
    have hc : T.card = s := (Finset.mem_powersetCard.mp hm.1).2
    rw [dite_eq_left hc]
    have hp := hm.2; dsimp only [piv] at hp; rw [dite_eq_left hc] at hp
    rw [hp]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcard_r : (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun T => piv T = r)).card =
      r.choose k * (n - 1 - r).choose (s - 1 - k) := by
    let pr : Fin n := ⟨r, by omega⟩
    let lo := Finset.Iio pr
    let hi := Finset.Ioi pr
    have hlo_c : lo.card = r := Fin.card_Iio pr
    have hhi_c : hi.card = n - 1 - r := by
      have hdisj : Disjoint (insert pr lo) hi := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, lo, hi, Finset.mem_Iio, Finset.mem_Ioi] at hx1 hx2
        rcases hx1 with rfl | hlt
        · exact lt_irrefl _ hx2
        · exact lt_asymm hlt hx2
      have hun : insert pr lo ∪ hi = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, lo, hi, Finset.mem_Iio, Finset.mem_Ioi,
          Finset.mem_univ, iff_true]
        rcases lt_trichotomy x pr with h | rfl | h
        · left; right; exact h
        · left; left; rfl
        · right; exact h
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem (by simp [lo]),
          hlo_c, Finset.card_univ, Fintype.card_fin] at hc
      omega
    conv_rhs => rw [← hhi_c, ← hlo_c, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
    refine Finset.card_bij (fun T _ => (T.filter (· < pr), T.filter (pr < ·))) ?_ ?_ ?_
    · intro T hT
      have hm := Finset.mem_filter.mp hT
      have hc : T.card = s := (Finset.mem_powersetCard.mp hm.1).2
      have hpeq : T.orderEmbOfFin hc ⟨k, hks⟩ = pr := by
        have hp := hm.2; dsimp only [piv] at hp; rw [dite_eq_left hc] at hp
        exact Fin.ext hp
      have hfl : (T.filter (· < pr)).card = k := by
        have hb : (T.filter (· < pr)).card = (Finset.Iio (⟨k, hks⟩ : Fin s)).card := by
          refine Finset.card_bij (fun x hx => (T.orderIsoOfFin hc).symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_Iio, ← (T.orderIsoOfFin hc).lt_iff_lt]
            simp only [OrderIso.apply_symm_apply]
            have h2 : (T.orderIsoOfFin hc ⟨k, hks⟩).1 = pr := hpeq
            show x < (T.orderIsoOfFin hc ⟨k, hks⟩).1
            rw [h2]; exact (Finset.mem_filter.mp hx).2
          · intro x₁ _ x₂ _ h
            have := congrArg (fun z => (T.orderIsoOfFin hc z).1) h; simpa using this
          · intro j hj
            refine ⟨(T.orderIsoOfFin hc j).1,
              Finset.mem_filter.mpr ⟨(T.orderIsoOfFin hc j).2, hpeq ▸ (T.orderIsoOfFin hc).strictMono (Finset.mem_Iio.mp hj)⟩,
              (T.orderIsoOfFin hc).symm_apply_apply j⟩
        rw [hb, Fin.card_Iio]
      have hfg : (T.filter (pr < ·)).card = s - 1 - k := by
        have hpm : pr ∈ T := hpeq ▸ Finset.orderEmbOfFin_mem T hc _
        have hd : Disjoint (insert pr (T.filter (· < pr))) (T.filter (pr < ·)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_filter] at hx1 hx2
          rcases hx1 with rfl | ⟨_, hlt⟩
          · exact lt_irrefl _ hx2.2
          · exact lt_asymm hlt hx2.2
        have hu : insert pr (T.filter (· < pr)) ∪ T.filter (pr < ·) = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ((rfl | ⟨h, _⟩) | ⟨h, _⟩) <;> assumption
          · intro hx; rcases lt_trichotomy x pr with h | rfl | h
            · left; right; exact ⟨hx, h⟩
            · left; left; rfl
            · right; exact ⟨hx, h⟩
        have hcu := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp), hfl, hc] at hcu
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2, hfl⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_Ioi.mpr (Finset.mem_filter.mp hx).2, hfg⟩⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hpm : ∀ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun T => piv T = r), pr ∈ T := by
        intro T hT; have hm := Finset.mem_filter.mp hT
        have hc : T.card = s := (Finset.mem_powersetCard.mp hm.1).2
        have hp := hm.2; dsimp only [piv] at hp; rw [dite_eq_left hc] at hp
        exact (Fin.ext hp : T.orderEmbOfFin hc ⟨k, hks⟩ = pr) ▸ Finset.orderEmbOfFin_mem T hc _
      ext x; rcases lt_trichotomy x pr with hlt | rfl | hgt
      · have := Finset.ext_iff.mp h1 x; simpa [Finset.mem_filter, hlt] using this
      · exact ⟨fun _ => hpm T₂ hT₂, fun _ => hpm T₁ hT₁⟩
      · have := Finset.ext_iff.mp h2 x; simpa [Finset.mem_filter, hgt] using this
    · intro ⟨A1, B1⟩ hAB1
      rcases Finset.mem_product.mp hAB1 with ⟨hA1, hB1⟩
      have hA1p := Finset.mem_powersetCard.mp hA1
      have hB1p := Finset.mem_powersetCard.mp hB1
      let T := insert pr (A1 ∪ B1)
      have hd : Disjoint A1 B1 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact lt_asymm (Finset.mem_Iio.mp (hA1p.1 hx1)) (Finset.mem_Ioi.mp (hB1p.1 hx2))
      have hpn : pr ∉ A1 ∪ B1 := by
        intro hm; rcases Finset.mem_union.mp hm with h1 | h2
        · exact lt_irrefl _ (Finset.mem_Iio.mp (hA1p.1 h1))
        · exact lt_irrefl _ (Finset.mem_Ioi.mp (hB1p.1 h2))
      have hTc : T.card = s := by
        rw [Finset.card_insert_of_notMem hpn, Finset.card_union_of_disjoint hd, hA1p.2, hB1p.2]; omega
      have hTl : T.filter (· < pr) = A1 := by
        ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h1 | h2, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact h1
          · exact absurd hlt (lt_asymm (Finset.mem_Ioi.mp (hB1p.1 h2)))
        · intro h1; exact ⟨Or.inr (Or.inl h1), Finset.mem_Iio.mp (hA1p.1 h1)⟩
      have hTg : T.filter (pr < ·) = B1 := by
        ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h1 | h2, hgt⟩
          · exact absurd hgt (lt_irrefl _)
          · exact absurd hgt (lt_asymm (Finset.mem_Iio.mp (hA1p.1 h1)))
          · exact h2
        · intro h2; exact ⟨Or.inr (Or.inr h2), Finset.mem_Ioi.mp (hB1p.1 h2)⟩
      have hpe : T.orderEmbOfFin hTc ⟨k, hks⟩ = pr := by
        let j := (T.orderIsoOfFin hTc).symm ⟨pr, Finset.mem_insert_self _ _⟩
        have hjv : j.val = k := by
          have hc1 : (Finset.Iio j).card = (T.filter (· < pr)).card := by
            refine Finset.card_bij (fun i _ => (T.orderIsoOfFin hTc i).1) ?_ ?_ ?_
            · intro i hi
              have hlt := (T.orderIsoOfFin hTc).strictMono (Finset.mem_Iio.mp hi)
              have h2 : (T.orderIsoOfFin hTc j).1 = pr :=
                congrArg Subtype.val ((T.orderIsoOfFin hTc).apply_symm_apply _)
              exact Finset.mem_filter.mpr ⟨(T.orderIsoOfFin hTc i).2, h2 ▸ hlt⟩
            · intro i₁ _ i₂ _ h; exact (T.orderIsoOfFin hTc).injective (Subtype.ext h)
            · intro x hx
              have hxm := Finset.mem_filter.mp hx
              refine ⟨(T.orderIsoOfFin hTc).symm ⟨x, hxm.1⟩, ?_,
                congrArg Subtype.val ((T.orderIsoOfFin hTc).apply_symm_apply _)⟩
              rw [Finset.mem_Iio, ← (T.orderIsoOfFin hTc).lt_iff_lt]
              have h2 : (T.orderIsoOfFin hTc j).1 = pr :=
                congrArg Subtype.val ((T.orderIsoOfFin hTc).apply_symm_apply _)
              simp only [OrderIso.apply_symm_apply]
              show x < (T.orderIsoOfFin hTc j).1
              rw [h2]; exact hxm.2
          rw [Fin.card_Iio, hTl, hA1p.2] at hc1; exact hc1
        rw [show (⟨k, hks⟩ : Fin s) = j from Fin.ext hjv.symm]
        exact congrArg Subtype.val ((T.orderIsoOfFin hTc).apply_symm_apply _)
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, ?_⟩,
        Prod.ext hTl hTg⟩
      dsimp only [piv]; rw [dite_eq_left hTc, hpe]
  rw [hcard_r]

/-- Step 1a of `blockPairContrast_zPowVec_diff`: reduce `F (A_{p'}) (B_{q'})` from `LabeledWord L hsum`
to the `(a, b)`-shuffle sum. -/
lemma zPowVec_shuf_reduction {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (l : ℕ)
    (A B : Fin L.length) (hAB : A ≠ B)
    (p' q' : ℕ) (hp' : p' < L[A.val]) (hq' : q' < L[B.val]) :
    let a := L[A.val]
    let b := L[B.val]
    let s := a + b
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt 1 (zPowVec n l) (t.1 x) (t.1 y)
    F (blockElem L hsum A p' hp') (blockElem L hsum B q' hq') * (s.choose a : ℝ) =
      (Fintype.card (LabeledWord L hsum) : ℝ) *
        ∑ S : ShufSet a b,
          ((Nat.ascFactorial (shufMinRank p' q' hp' hq' S + 1) l : ℕ) : ℝ) /
            ((Nat.ascFactorial (s + 1) l : ℕ) : ℝ) := by
  intro a b s F
  let xA := blockElem L hsum A p' hp'
  let yB := blockElem L hsum B q' hq'
  have hxy : xA ≠ yB := by
    intro h
    dsimp only [xA, yB] at h
    have hB := blockOf_blockElem L hsum B q' hq'
    rw [← h] at hB
    exact hAB ((blockOf_blockElem L hsum A p' hp').symm.trans hB)
  let Shuf := ShufSet a b
  let posA : Shuf → Fin s := shufPosA p' hp'
  let posB : Shuf → Fin s := shufPosB q' hq'
  have hSc_card : ∀ S : Shuf, S.1ᶜ.card = b := shufComplCard
  let minRank : Shuf → ℕ := shufMinRank p' q' hp' hq'
  have hmin_lt : ∀ S : Shuf, minRank S < s := shufMinRank_lt p' q' hp' hq'
  have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by
    simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have hsn : s ≤ n := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val])
      (show ({A, B} : Finset (Fin L.length)) ⊆ Finset.univ from Finset.subset_univ _)
    rw [Finset.sum_pair hAB, hsumL] at h1
    exact h1
  have hpair : ∀ t : LabeledWord L hsum,
      pairExt 1 (zPowVec n l) (t.1 xA) (t.1 yB) =
        ((Nat.ascFactorial (min (t.1 xA).val (t.1 yB).val + 1) l : ℕ) : ℝ) /
          ((Nat.ascFactorial (n + 1) l : ℕ) : ℝ) := by
    intro t
    have hne : t.1 xA ≠ t.1 yB := fun h => hxy (t.1.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [pairExt_lt 1 (zPowVec n l) hlt, min_eq_left (Fin.le_iff_val_le_val.mp (le_of_lt hlt))]; rfl
    · rw [pairExt_gt 1 (zPowVec n l) hgt, one_mul, min_eq_right (Fin.le_iff_val_le_val.mp (le_of_lt hgt))]; rfl
  have hF_rw : F xA yB =
      (∑ t : LabeledWord L hsum, ((Nat.ascFactorial (min (t.1 xA).val (t.1 yB).val + 1) l : ℕ) : ℝ)) /
        ((Nat.ascFactorial (n + 1) l : ℕ) : ℝ) := by
    dsimp only [F]; rw [Finset.sum_congr rfl fun t _ => hpair t, ← Finset.sum_div]
  rw [hF_rw]
  let cntRest : Fin L.length → ℕ := fun C => if C = A ∨ C = B then 0 else L[C.val]
  let Mrest : ℕ := Fintype.card (GenColoring (Fin (n - s)) cntRest)
  have hsum_rest : (∑ C : Fin L.length, cntRest C) = Fintype.card (Fin (n - s)) := by
    rw [Fintype.card_fin]
    have h1 := Finset.add_sum_erase Finset.univ cntRest (Finset.mem_univ A)
    have hBmem : B ∈ (Finset.univ : Finset (Fin L.length)).erase A :=
      Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase _ cntRest hBmem
    have h3 := Finset.add_sum_erase Finset.univ (fun C : Fin L.length => L[C.val]) (Finset.mem_univ A)
    have h4 := Finset.add_sum_erase _ (fun C : Fin L.length => L[C.val]) hBmem
    have hrest : ∑ C ∈ (Finset.univ.erase A).erase B, cntRest C =
        ∑ C ∈ (Finset.univ.erase A).erase B, L[C.val] := by
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCB : C ≠ B := (Finset.mem_erase.mp hC).1
      have hCA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).1
      simp [cntRest, hCA, hCB]
    have hA0 : cntRest A = 0 := by simp [cntRest]
    have hB0 : cntRest B = 0 := by simp [cntRest]
    omega
  have hLW_fact : Fintype.card (LabeledWord L hsum) = n.choose s * s.choose a * Mrest := by
    have h1 := card_labeledWord_mul_prod_fact L hsum
    have h2 := card_genColoring_mul_prod_fact (Fin (n - s)) cntRest hsum_rest
    rw [Fintype.card_fin] at h2
    have hprod : (∏ C : Fin L.length, (L[C.val]).factorial) =
        a.factorial * b.factorial * ∏ C : Fin L.length, (cntRest C).factorial := by
      have hBmem : B ∈ (Finset.univ : Finset (Fin L.length)).erase A :=
        Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ A),
          ← Finset.mul_prod_erase _ _ hBmem]
      rw [← Finset.mul_prod_erase Finset.univ (fun C => (cntRest C).factorial) (Finset.mem_univ A),
          ← Finset.mul_prod_erase _ (fun C => (cntRest C).factorial) hBmem]
      have hrest : ∏ C ∈ (Finset.univ.erase A).erase B, (L[C.val]).factorial =
          ∏ C ∈ (Finset.univ.erase A).erase B, (cntRest C).factorial := by
        refine Finset.prod_congr rfl fun C hC => ?_
        have hCB : C ≠ B := (Finset.mem_erase.mp hC).1
        have hCA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).1
        simp [cntRest, hCA, hCB]
      simp only [cntRest, true_or, or_true, ↓reduceIte, Nat.factorial_zero, one_mul, hrest]
      ring
    have hpos : 0 < ∏ C : Fin L.length, (L[C.val]).factorial :=
      Finset.prod_pos fun C _ => Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, hprod]
    have hc1 := Nat.choose_mul_factorial_mul_factorial hsn
    have hc2 := Nat.choose_mul_factorial_mul_factorial (n := s) (k := a) (by omega)
    have hsub : s - a = b := by omega
    rw [hsub] at hc2
    calc
      n.factorial = n.choose s * s.factorial * (n - s).factorial := hc1.symm
      _ = n.choose s * (s.choose a * a.factorial * b.factorial) * (Mrest * ∏ C, (cntRest C).factorial) := by
          rw [← hc2, ← h2]
      _ = n.choose s * s.choose a * Mrest * (a.factorial * b.factorial * ∏ C, (cntRest C).factorial) := by ring
  have hsum_nat :
      (∑ t : LabeledWord L hsum, (min (t.1 xA).val (t.1 yB).val + 1).ascFactorial l) =
      Mrest * ∑ S : Shuf, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        if hT : T.card = s then
          ((T.orderEmbOfFin hT ⟨minRank S, hmin_lt S⟩).val + 1).ascFactorial l
        else 0 := by
    let e := labeledWordEquivColoring L hsum
    -- Map each `t : LabeledWord` to `(T, S)` where `T = {k | c k = A ∨ c k = B}` and `S = {j | c (T_j) = A}`.
    let PT := (Finset.univ : Finset (Fin n)).powersetCard s
    let pairOf (c : BlockColoring (n := n) L) : PT × Shuf :=
      let T := Finset.univ.filter (fun k : Fin n => c.1 k = A ∨ c.1 k = B)
      have hT : T.card = s := by
        have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => c.1 k = A))
            (Finset.univ.filter (fun k : Fin n => c.1 k = B)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          exact hAB ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hun : T = Finset.univ.filter (fun k : Fin n => c.1 k = A) ∪
            Finset.univ.filter (fun k : Fin n => c.1 k = B) := by
          ext k; simp [T]
        rw [hun, Finset.card_union_of_disjoint hdisj, c.2 A, c.2 B]
      let emb := T.orderEmbOfFin hT
      let S := Finset.univ.filter (fun j : Fin s => c.1 (emb j) = A)
      have hS : S.card = a := by
        have hbij : S.card = (Finset.univ.filter (fun k : Fin n => c.1 k = A)).card := by
          refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact emb.injective h
          · intro k hk
            have hkA : c.1 k = A := (Finset.mem_filter.mp hk).2
            have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hkA⟩
            let j := (T.orderIsoOfFin hT).symm ⟨k, hkT⟩
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hj : emb j = k := congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
              rw [hj]; exact hkA
            · exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
        rw [hbij, c.2 A]
      (⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩, ⟨S, hS⟩)
    -- Key property: for `t : LabeledWord`, `min (t xA).val (t yB).val = (T.orderEmbOfFin hT ⟨minRank S, _⟩).val`!
    have hpos_eq : ∀ t : LabeledWord L hsum,
        let pTS := pairOf (e t)
        min (t.1 xA).val (t.1 yB).val =
          (pTS.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp pTS.1.2).2
            ⟨minRank pTS.2, hmin_lt pTS.2⟩).val := by
      intro t pTS
      set c := e t
      set T := pTS.1.1
      have hT : T.card = s := (Finset.mem_powersetCard.mp pTS.1.2).2
      set emb := T.orderEmbOfFin hT
      set S := pTS.2
      have hck : ∀ k, c.1 k = blockOf L hsum (t.1⁻¹ k) := labeledWordEquivColoring_apply L hsum t
      -- Show `t xA = emb (posA S)` and `t yB = emb (posB S)`.
      have hA_eq : t.1 xA = emb (posA S) := by
        have hxT : t.1 xA ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
          rw [hck, show t.1⁻¹ (t.1 xA) = xA by change t.1.symm (t.1 xA) = xA; exact t.1.symm_apply_apply _]
          exact blockOf_blockElem L hsum A p' hp'
        let jA : Fin s := (T.orderIsoOfFin hT).symm ⟨t.1 xA, hxT⟩
        have hjA_emb : emb jA = t.1 xA := congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
        have hjA_mem : jA ∈ S.1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hjA_emb, hck, show t.1⁻¹ (t.1 xA) = xA by change t.1.symm (t.1 xA) = xA; exact t.1.symm_apply_apply _]
          exact blockOf_blockElem L hsum A p' hp'
        -- Show `jA` has rank `p'` inside `S.1`!
        have hrank_jA : (S.1.filter (· < jA)).card = p' := by
          have hbij : (S.1.filter (· < jA)).card =
              (Finset.univ.filter (fun m : Fin n => m < t.1 xA ∧ c.1 m = A)).card := by
            refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
            · intro j hj
              have h := Finset.mem_filter.mp hj
              have hlt : emb j < t.1 xA := hjA_emb ▸ emb.strictMono h.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (Finset.mem_filter.mp h.1).2⟩
            · intro j₁ _ j₂ _ h; exact emb.injective h
            · intro m hm
              have h := (Finset.mem_filter.mp hm).2
              have hmT : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.2⟩
              let jm := (T.orderIsoOfFin hT).symm ⟨m, hmT⟩
              have hjm_emb : emb jm = m := congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
              refine ⟨jm, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm_emb.symm ▸ h.2⟩, ?_⟩, hjm_emb⟩
              rw [← emb.lt_iff_lt, hjm_emb, hjA_emb]; exact h.1
          rw [hbij]
          rcases labeledWord_inv_eq_blockElem L hsum t (t.1 xA) with ⟨hr, heq⟩
          have hinv : t.1⁻¹ (t.1 xA) = xA := by change t.1.symm (t.1 xA) = xA; exact t.1.symm_apply_apply _
          have hcA : (e t).1 (t.1 xA) = A := by rw [hck, hinv]; exact blockOf_blockElem L hsum A p' hp'
          rw [hinv] at heq
          have hcongr : ∀ (b₁ b₂ : Fin L.length) (r₁ r₂ : ℕ) (h₁ : r₁ < L[b₁.val]) (h₂ : r₂ < L[b₂.val]),
              b₁ = b₂ → r₁ = r₂ → blockElem L hsum b₁ r₁ h₁ = blockElem L hsum b₂ r₂ h₂ := by
            rintro b _ r _ _ _ rfl rfl; rfl
          have hfiltA : Finset.univ.filter (fun m : Fin n => m < t.1 xA ∧ c.1 m = A) =
              Finset.univ.filter (fun m : Fin n => m < t.1 xA ∧ (e t).1 m = (e t).1 (t.1 xA)) := by
            ext m; simp [c, hcA]
          have hrA : (Finset.univ.filter (fun m : Fin n => m < t.1 xA ∧ c.1 m = A)).card < L[A.val] := by
            have hlen_eq : L[((e t).1 (t.1 xA)).val] = L[A.val] := congrArg (fun b : Fin L.length => L[b.val]) hcA
            rw [hfiltA, ← hlen_eq]; exact hr
          have hbe : blockElem L hsum A p' hp' = blockElem L hsum A
              ((Finset.univ.filter (fun m : Fin n => m < t.1 xA ∧ c.1 m = A)).card) hrA := by
            exact heq.trans (hcongr _ _ _ _ hr hrA hcA (congrArg Finset.card hfiltA).symm)
          have heq_r := (blockElem_eq_iff L hsum A hp' hrA).mp hbe
          exact heq_r.symm
        have hposA_eq : posA S = jA := by
          let i0 := (S.1.orderIsoOfFin S.2).symm ⟨jA, hjA_mem⟩
          have hi0 : i0.val = p' := by
            have hc1 : (Finset.Iio i0).card = (S.1.filter (· < jA)).card := by
              refine Finset.card_bij (fun i _ => (S.1.orderIsoOfFin S.2 i).1) ?_ ?_ ?_
              · intro i hi
                have hlt := (S.1.orderIsoOfFin S.2).strictMono (Finset.mem_Iio.mp hi)
                have h2 : (S.1.orderIsoOfFin S.2 i0).1 = jA :=
                  congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply _)
                exact Finset.mem_filter.mpr ⟨(S.1.orderIsoOfFin S.2 i).2, h2 ▸ hlt⟩
              · intro i₁ _ i₂ _ h; exact (S.1.orderIsoOfFin S.2).injective (Subtype.ext h)
              · intro j hj
                have hjm := Finset.mem_filter.mp hj
                refine ⟨(S.1.orderIsoOfFin S.2).symm ⟨j, hjm.1⟩, ?_,
                  congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply _)⟩
                rw [Finset.mem_Iio, ← (S.1.orderIsoOfFin S.2).lt_iff_lt]
                have h2 : (S.1.orderIsoOfFin S.2 i0).1 = jA :=
                  congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply _)
                simp only [OrderIso.apply_symm_apply]
                show j < (S.1.orderIsoOfFin S.2 i0).1
                rw [h2]; exact hjm.2
            rw [Fin.card_Iio, hrank_jA] at hc1; exact hc1
          have hfin : (⟨p', hp'⟩ : Fin a) = i0 := Fin.ext hi0.symm
          dsimp only [posA, shufPosA]; rw [hfin]
          exact congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply _)
        rw [hposA_eq, hjA_emb]
      have hB_eq : t.1 yB = emb (posB S) := by
        have hyT : t.1 yB ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
          rw [hck, show t.1⁻¹ (t.1 yB) = yB by change t.1.symm (t.1 yB) = yB; exact t.1.symm_apply_apply _]
          exact blockOf_blockElem L hsum B q' hq'
        let jB : Fin s := (T.orderIsoOfFin hT).symm ⟨t.1 yB, hyT⟩
        have hjB_emb : emb jB = t.1 yB := congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
        have hjB_mem : jB ∈ S.1ᶜ := by
          rw [Finset.mem_compl]; intro hm
          have hA := (Finset.mem_filter.mp hm).2
          rw [hjB_emb, hck, show t.1⁻¹ (t.1 yB) = yB by change t.1.symm (t.1 yB) = yB; exact t.1.symm_apply_apply _] at hA
          exact hAB (hA.symm.trans (blockOf_blockElem L hsum B q' hq'))
        have hSc_iff : ∀ j : Fin s, j ∈ S.1ᶜ ↔ c.1 (emb j) = B := by
          intro j
          have hjT : emb j ∈ T := Finset.orderEmbOfFin_mem T hT j
          have hor : c.1 (emb j) = A ∨ c.1 (emb j) = B := (Finset.mem_filter.mp hjT).2
          have hSmem : j ∈ S.1 ↔ c.1 (emb j) = A := by
            change j ∈ Finset.univ.filter (fun j : Fin s => c.1 (emb j) = A) ↔ c.1 (emb j) = A
            simp
          rw [Finset.mem_compl, hSmem]
          constructor
          · intro hne; exact hor.resolve_left hne
          · intro hB hA; exact hAB (hA.symm.trans hB)
        have hrank_jB : (S.1ᶜ.filter (· < jB)).card = q' := by
          have hbij : (S.1ᶜ.filter (· < jB)).card =
              (Finset.univ.filter (fun m : Fin n => m < t.1 yB ∧ c.1 m = B)).card := by
            refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
            · intro j hj
              have h := Finset.mem_filter.mp hj
              have hlt : emb j < t.1 yB := hjB_emb ▸ emb.strictMono h.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hSc_iff j).mp h.1⟩
            · intro j₁ _ j₂ _ h; exact emb.injective h
            · intro m hm
              have h := (Finset.mem_filter.mp hm).2
              have hmT : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.2⟩
              let jm := (T.orderIsoOfFin hT).symm ⟨m, hmT⟩
              have hjm_emb : emb jm = m := congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
              refine ⟨jm, Finset.mem_filter.mpr ⟨(hSc_iff jm).mpr (hjm_emb.symm ▸ h.2), ?_⟩, hjm_emb⟩
              rw [← emb.lt_iff_lt, hjm_emb, hjB_emb]; exact h.1
          rw [hbij]
          rcases labeledWord_inv_eq_blockElem L hsum t (t.1 yB) with ⟨hr, heq⟩
          have hinv : t.1⁻¹ (t.1 yB) = yB := by change t.1.symm (t.1 yB) = yB; exact t.1.symm_apply_apply _
          have hcB : (e t).1 (t.1 yB) = B := by rw [hck, hinv]; exact blockOf_blockElem L hsum B q' hq'
          rw [hinv] at heq
          have hcongr : ∀ (b₁ b₂ : Fin L.length) (r₁ r₂ : ℕ) (h₁ : r₁ < L[b₁.val]) (h₂ : r₂ < L[b₂.val]),
              b₁ = b₂ → r₁ = r₂ → blockElem L hsum b₁ r₁ h₁ = blockElem L hsum b₂ r₂ h₂ := by
            rintro b _ r _ _ _ rfl rfl; rfl
          have hfiltB : Finset.univ.filter (fun m : Fin n => m < t.1 yB ∧ c.1 m = B) =
              Finset.univ.filter (fun m : Fin n => m < t.1 yB ∧ (e t).1 m = (e t).1 (t.1 yB)) := by
            ext m; simp [c, hcB]
          have hrB : (Finset.univ.filter (fun m : Fin n => m < t.1 yB ∧ c.1 m = B)).card < L[B.val] := by
            have hlen_eq : L[((e t).1 (t.1 yB)).val] = L[B.val] := congrArg (fun b : Fin L.length => L[b.val]) hcB
            rw [hfiltB, ← hlen_eq]; exact hr
          have hbe : blockElem L hsum B q' hq' = blockElem L hsum B
              ((Finset.univ.filter (fun m : Fin n => m < t.1 yB ∧ c.1 m = B)).card) hrB := by
            exact heq.trans (hcongr _ _ _ _ hr hrB hcB (congrArg Finset.card hfiltB).symm)
          have heq_r := (blockElem_eq_iff L hsum B hq' hrB).mp hbe
          exact heq_r.symm
        have hposB_eq : posB S = jB := by
          let i0 := (S.1ᶜ.orderIsoOfFin (hSc_card S)).symm ⟨jB, hjB_mem⟩
          have hi0 : i0.val = q' := by
            have hc1 : (Finset.Iio i0).card = (S.1ᶜ.filter (· < jB)).card := by
              refine Finset.card_bij (fun i _ => (S.1ᶜ.orderIsoOfFin (hSc_card S) i).1) ?_ ?_ ?_
              · intro i hi
                have hlt := (S.1ᶜ.orderIsoOfFin (hSc_card S)).strictMono (Finset.mem_Iio.mp hi)
                have h2 : (S.1ᶜ.orderIsoOfFin (hSc_card S) i0).1 = jB :=
                  congrArg Subtype.val ((S.1ᶜ.orderIsoOfFin (hSc_card S)).apply_symm_apply _)
                exact Finset.mem_filter.mpr ⟨(S.1ᶜ.orderIsoOfFin (hSc_card S) i).2, h2 ▸ hlt⟩
              · intro i₁ _ i₂ _ h; exact (S.1ᶜ.orderIsoOfFin (hSc_card S)).injective (Subtype.ext h)
              · intro j hj
                have hjm := Finset.mem_filter.mp hj
                refine ⟨(S.1ᶜ.orderIsoOfFin (hSc_card S)).symm ⟨j, hjm.1⟩, ?_,
                  congrArg Subtype.val ((S.1ᶜ.orderIsoOfFin (hSc_card S)).apply_symm_apply _)⟩
                rw [Finset.mem_Iio, ← (S.1ᶜ.orderIsoOfFin (hSc_card S)).lt_iff_lt]
                have h2 : (S.1ᶜ.orderIsoOfFin (hSc_card S) i0).1 = jB :=
                  congrArg Subtype.val ((S.1ᶜ.orderIsoOfFin (hSc_card S)).apply_symm_apply _)
                simp only [OrderIso.apply_symm_apply]
                show j < (S.1ᶜ.orderIsoOfFin (hSc_card S) i0).1
                rw [h2]; exact hjm.2
            rw [Fin.card_Iio, hrank_jB] at hc1; exact hc1
          have hfin : (⟨q', hq'⟩ : Fin b) = i0 := Fin.ext hi0.symm
          dsimp only [posB, shufPosB]; rw [hfin]
          exact congrArg Subtype.val ((S.1ᶜ.orderIsoOfFin (hSc_card S)).apply_symm_apply _)
        rw [hposB_eq, hjB_emb]
      rw [hA_eq, hB_eq]
      by_cases hle : (posA S).val ≤ (posB S).val
      · have hmin1 : minRank S = (posA S).val := min_eq_left hle
        have hmin2 : min (emb (posA S)).val (emb (posB S)).val = (emb (posA S)).val :=
          min_eq_left (emb.monotone hle)
        rw [hmin2]
        exact congrArg (fun j : Fin s => (emb j).val) (Fin.ext hmin1.symm)
      · have hge : (posB S).val ≤ (posA S).val := le_of_not_ge hle
        have hmin1 : minRank S = (posB S).val := min_eq_right hge
        have hmin2 : min (emb (posA S)).val (emb (posB S)).val = (emb (posB S)).val :=
          min_eq_right (emb.monotone hge)
        rw [hmin2]
        exact congrArg (fun j : Fin s => (emb j).val) (Fin.ext hmin1.symm)
    -- Fiber cardinality of `pairOf` over `(T, S)` is `Mrest`!
    have hfiber_card : ∀ (T : PT) (S : Shuf),
        ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => pairOf c = (T, S))).card = Mrest := by
      intro T S
      have hT : T.1.card = s := (Finset.mem_powersetCard.mp T.2).2
      let emb := T.1.orderEmbOfFin hT
      let f : T.1 → Fin L.length := fun k =>
        if ((T.1.orderIsoOfFin hT).symm k) ∈ S.1 then A else B
      have hused : ∀ C : Fin L.length,
          (Finset.univ.filter (fun k : T.1 => f k = C)).card =
            if C = A then a else if C = B then b else 0 := by
        intro C
        by_cases hCA : C = A
        · subst hCA; rw [ite_eq_left rfl]
          have hb1 : (Finset.univ.filter (fun k : T.1 => f k = C)).card = S.1.card := by
            refine Finset.card_bij (fun k _ => (T.1.orderIsoOfFin hT).symm k) ?_ ?_ ?_
            · intro k hk
              have hfk := (Finset.mem_filter.mp hk).2
              by_contra hnot; dsimp only [f] at hfk; rw [ite_eq_right hnot] at hfk; exact hAB hfk.symm
            · intro k₁ _ k₂ _ h; exact (T.1.orderIsoOfFin hT).symm.injective h
            · intro j hj
              refine ⟨T.1.orderIsoOfFin hT j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                (T.1.orderIsoOfFin hT).symm_apply_apply j⟩
              dsimp only [f]; rw [(T.1.orderIsoOfFin hT).symm_apply_apply j, ite_eq_left hj]
          rw [hb1, S.2]
        · rw [ite_eq_right hCA]
          by_cases hCB : C = B
          · subst hCB; rw [ite_eq_left rfl]
            have hb2 : (Finset.univ.filter (fun k : T.1 => f k = C)).card = S.1ᶜ.card := by
              refine Finset.card_bij (fun k _ => (T.1.orderIsoOfFin hT).symm k) ?_ ?_ ?_
              · intro k hk
                have hfk := (Finset.mem_filter.mp hk).2
                rw [Finset.mem_compl]; intro hm
                dsimp only [f] at hfk; rw [ite_eq_left hm] at hfk; exact hAB hfk
              · intro k₁ _ k₂ _ h; exact (T.1.orderIsoOfFin hT).symm.injective h
              · intro j hj
                refine ⟨T.1.orderIsoOfFin hT j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  (T.1.orderIsoOfFin hT).symm_apply_apply j⟩
                dsimp only [f]
                rw [(T.1.orderIsoOfFin hT).symm_apply_apply j, ite_eq_right (Finset.mem_compl.mp hj)]
            rw [hb2, hSc_card S]
          · rw [ite_eq_right hCB, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _; dsimp only [f]; split_ifs
            · exact Ne.symm hCA
            · exact Ne.symm hCB
      have hle : ∀ C : Fin L.length, (Finset.univ.filter (fun k : T.1 => f k = C)).card ≤ L[C.val] := by
        intro C; rw [hused C]; split_ifs with h1 h2
        · subst h1; exact le_rfl
        · subst h2; exact le_rfl
        · exact Nat.zero_le _
      have hcard_eq : ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => pairOf c = (T, S))).card =
          Fintype.card { c : BlockColoring (n := n) L // ∀ k : T.1, c.1 k.1 = f k } := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨c, hc⟩ => ⟨c, by
              intro k
              have hp := (Finset.mem_filter.mp hc).2
              have hT_eq : Finset.univ.filter (fun m : Fin n => c.1 m = A ∨ c.1 m = B) = T.1 :=
                congrArg (fun x => x.1.1) hp
              have hS_eq : ∀ j : Fin s, (c.1 (emb j) = A ↔ j ∈ S.1) := by
                have hpS := congrArg Prod.snd hp
                -- Unpack `pairOf c = (T, S)` on `j`:
                have hS_set : Finset.univ.filter (fun j : Fin s => c.1 (emb j) = A) = S.1 := by
                  have hcongr_emb : ∀ (U₁ U₂ : Finset (Fin n)) (h₁ : U₁.card = s) (h₂ : U₂.card = s),
                      U₁ = U₂ → ∀ j : Fin s, U₁.orderEmbOfFin h₁ j = U₂.orderEmbOfFin h₂ j := by
                    rintro U _ h₁ _ rfl j; rfl
                  have h1 := congrArg (fun x => x.2.1) hp
                  dsimp only [pairOf] at h1
                  rw [← h1]; ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hcongr_emb _ _ _ hT hT_eq j]
                intro j
                rw [← hS_set]; simp
              have hk_or : c.1 k.1 = A ∨ c.1 k.1 = B := by
                have hk' : k.1 ∈ Finset.univ.filter (fun m : Fin n => c.1 m = A ∨ c.1 m = B) := by
                  rw [hT_eq]; exact k.2
                exact (Finset.mem_filter.mp hk').2
              let j := (T.1.orderIsoOfFin hT).symm k
              have hj_emb : emb j = k.1 := congrArg Subtype.val ((T.1.orderIsoOfFin hT).apply_symm_apply k)
              dsimp only [f]
              by_cases hjS : j ∈ S.1
              · rw [ite_eq_left hjS]; exact hj_emb ▸ (hS_eq j).mpr hjS
              · rw [ite_eq_right hjS]
                exact hk_or.resolve_left (fun hA => hjS ((hS_eq j).mp (hj_emb.symm ▸ hA)))⟩
            invFun := fun ⟨c, hc⟩ => ⟨c, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hT_eq : Finset.univ.filter (fun m : Fin n => c.1 m = A ∨ c.1 m = B) = T.1 := by
                have hsub : T.1 ⊆ Finset.univ.filter (fun m : Fin n => c.1 m = A ∨ c.1 m = B) := by
                  intro m hm
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hcm := hc ⟨m, hm⟩; dsimp only [f] at hcm; split_ifs at hcm
                  · exact Or.inl hcm
                  · exact Or.inr hcm
                have hcard_f : (Finset.univ.filter (fun m : Fin n => c.1 m = A ∨ c.1 m = B)).card = s := by
                  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => c.1 k = A))
                      (Finset.univ.filter (fun k : Fin n => c.1 k = B)) := by
                    rw [Finset.disjoint_left]; intro k h1 h2
                    exact hAB ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
                  have hun : Finset.univ.filter (fun m : Fin n => c.1 m = A ∨ c.1 m = B) =
                      Finset.univ.filter (fun k : Fin n => c.1 k = A) ∪
                      Finset.univ.filter (fun k : Fin n => c.1 k = B) := by ext k; simp
                  rw [hun, Finset.card_union_of_disjoint hdisj, c.2 A, c.2 B]
                exact (Finset.eq_of_subset_of_card_le hsub (by rw [hT, hcard_f])).symm
              refine Prod.ext (Subtype.ext hT_eq) (Subtype.ext ?_)
              dsimp only [pairOf]
              have hcongr_emb : ∀ (U₁ U₂ : Finset (Fin n)) (h₁ : U₁.card = s) (h₂ : U₂.card = s),
                  U₁ = U₂ → ∀ j : Fin s, U₁.orderEmbOfFin h₁ j = U₂.orderEmbOfFin h₂ j := by
                rintro U _ h₁ _ rfl j; rfl
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hcongr_emb _ _ _ hT hT_eq j]
              have hcj := hc (T.1.orderIsoOfFin hT j)
              dsimp only [f] at hcj
              rw [(T.1.orderIsoOfFin hT).symm_apply_apply j] at hcj
              have hembj : emb j = (T.1.orderIsoOfFin hT j).1 := rfl
              rw [hembj, hcj]
              by_cases hjS : j ∈ S.1
              · simp [hjS]
              · simp [hjS, hAB.symm]⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [hcard_eq]
      have hsumF : (∑ C : Fin L.length, L[C.val]) = Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hsumL
      have hc1 := card_genColoring_restrict (fun C : Fin L.length => L[C.val]) hsumF T.1 f hle
      rw [Fintype.card_fin, hT] at hc1
      have hcnt_eq : ∀ C : Fin L.length,
          L[C.val] - (Finset.univ.filter (fun k : T.1 => f k = C)).card = cntRest C := by
        intro C; rw [hused C]; dsimp only [cntRest, a, b]
        by_cases hCA : C = A
        · subst hCA; simp
        · by_cases hCB : C = B
          · subst hCB; simp [hCA]
          · simp [hCA, hCB]
      rw [Finset.prod_congr rfl fun C _ => by rw [hcnt_eq C]] at hc1
      have hc2 := card_genColoring_mul_prod_fact (Fin (n - s)) cntRest hsum_rest
      rw [Fintype.card_fin] at hc2
      have hprod_pos : 0 < ∏ C : Fin L.length, (cntRest C).factorial :=
        Finset.prod_pos fun C _ => Nat.factorial_pos _
      exact Nat.eq_of_mul_eq_mul_right hprod_pos (hc1.trans hc2.symm)
    -- Assemble sum over `t` by pushing through `e` and fibering by `pairOf`.
    have hstep1 : (∑ t : LabeledWord L hsum, (min (t.1 xA).val (t.1 yB).val + 1).ascFactorial l) =
        ∑ c : BlockColoring (n := n) L,
          ((pairOf c).1.1.orderEmbOfFin (Finset.mem_powersetCard.mp (pairOf c).1.2).2
            ⟨minRank (pairOf c).2, hmin_lt (pairOf c).2⟩).val.succ.ascFactorial l := by
      refine Finset.sum_bij (fun t _ => e t) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e.injective h) (fun c _ => ⟨e.symm c, Finset.mem_univ _, e.apply_symm_apply c⟩) ?_
      intro t _; rw [hpos_eq t]
    rw [hstep1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := pairOf)
      (t := (Finset.univ : Finset (PT × Shuf))) (fun _ _ => Finset.mem_univ _)]
    have hfiber_val : ∀ pTS : PT × Shuf,
        (∑ c ∈ Finset.univ.filter (fun c => pairOf c = pTS),
          ((pairOf c).1.1.orderEmbOfFin (Finset.mem_powersetCard.mp (pairOf c).1.2).2
            ⟨minRank (pairOf c).2, hmin_lt (pairOf c).2⟩).val.succ.ascFactorial l) =
        Mrest * ((pTS.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp pTS.1.2).2
          ⟨minRank pTS.2, hmin_lt pTS.2⟩).val + 1).ascFactorial l := by
      intro ⟨T, S⟩
      have hcongr : ∀ c ∈ Finset.univ.filter (fun c => pairOf c = (T, S)),
          ((pairOf c).1.1.orderEmbOfFin (Finset.mem_powersetCard.mp (pairOf c).1.2).2
            ⟨minRank (pairOf c).2, hmin_lt (pairOf c).2⟩).val.succ.ascFactorial l =
          ((T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 ⟨minRank S, hmin_lt S⟩).val + 1).ascFactorial l := by
        intro c hc; rw [(Finset.mem_filter.mp hc).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfiber_card T S, smul_eq_mul]
    rw [Finset.sum_congr rfl fun pTS _ => hfiber_val pTS, Fintype.sum_prod_type_right]
    simp_rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_coe_sort PT]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [dite_eq_left (Finset.mem_powersetCard.mp T.2).2]
  have hinner_T : ∀ S : Shuf,
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        if hT : T.card = s then
          ((T.orderEmbOfFin hT ⟨minRank S, hmin_lt S⟩).val + 1).ascFactorial l
        else 0) =
      (minRank S + 1).ascFactorial l * (n + l).choose (s + l) :=
    fun S => sum_ascFactorial_powersetCard n s l (minRank S) (hmin_lt S) hsn
  -- Combine `hsum_nat`, `hinner_T`, `hLW_fact`, and `C(n+l, s+l) / (n+1)^{\bar l} = C(n, s) / (s+1)^{\bar l}`!
  have hcomb_nat :
      (∑ t : LabeledWord L hsum, (min (t.1 xA).val (t.1 yB).val + 1).ascFactorial l) *
        (s.choose a * (s + 1).ascFactorial l) =
      Fintype.card (LabeledWord L hsum) * (n + 1).ascFactorial l *
        ∑ S : Shuf, (minRank S + 1).ascFactorial l := by
    rw [hsum_nat, Finset.sum_congr rfl fun S _ => hinner_T S, ← Finset.sum_mul, hLW_fact]
    have hch_asc : (n + l).choose (s + l) * (s + 1).ascFactorial l = n.choose s * (n + 1).ascFactorial l := by
      have hpos : 0 < s.factorial * (n - s).factorial * (s + l).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hc1 := Nat.choose_mul_factorial_mul_factorial hsn
      have hc2 := Nat.choose_mul_factorial_mul_factorial (n := n + l) (k := s + l) (by omega)
      have hsub : n + l - (s + l) = n - s := by omega
      rw [hsub] at hc2
      have hfa1 := Nat.factorial_mul_ascFactorial s l
      have hfa2 := Nat.factorial_mul_ascFactorial n l
      calc
        (n + l).choose (s + l) * (s + 1).ascFactorial l * (s.factorial * (n - s).factorial * (s + l).factorial)
            = ((n + l).choose (s + l) * (s + l).factorial * (n - s).factorial) * (s.factorial * (s + 1).ascFactorial l) := by ring
        _ = (n + l).factorial * (s + l).factorial := by rw [hc2, hfa1]
        _ = (n.factorial * (n + 1).ascFactorial l) * (s + l).factorial := by rw [hfa2]
        _ = (n.choose s * s.factorial * (n - s).factorial) * (n + 1).ascFactorial l * (s + l).factorial := by rw [hc1]
        _ = n.choose s * (n + 1).ascFactorial l * (s.factorial * (n - s).factorial * (s + l).factorial) := by ring
    calc
      Mrest * ((∑ S : Shuf, (minRank S + 1).ascFactorial l) * (n + l).choose (s + l)) *
          (s.choose a * (s + 1).ascFactorial l)
          = Mrest * s.choose a * ((n + l).choose (s + l) * (s + 1).ascFactorial l) *
            ∑ S : Shuf, (minRank S + 1).ascFactorial l := by ring
      _ = Mrest * s.choose a * (n.choose s * (n + 1).ascFactorial l) *
            ∑ S : Shuf, (minRank S + 1).ascFactorial l := by rw [hch_asc]
      _ = n.choose s * s.choose a * Mrest * (n + 1).ascFactorial l *
            ∑ S : Shuf, (minRank S + 1).ascFactorial l := by ring
  have hdn : ((Nat.ascFactorial (n + 1) l : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.ascFactorial_pos n l))
  have hds : ((Nat.ascFactorial (s + 1) l : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.ascFactorial_pos s l))
  rw [← Finset.sum_div]
  have hcast :
      (∑ t : LabeledWord L hsum, ((Nat.ascFactorial (min (t.1 xA).val (t.1 yB).val + 1) l : ℕ) : ℝ)) *
        ((s.choose a : ℝ) * ((Nat.ascFactorial (s + 1) l : ℕ) : ℝ)) =
      (Fintype.card (LabeledWord L hsum) : ℝ) * ((Nat.ascFactorial (n + 1) l : ℕ) : ℝ) *
        ∑ S : Shuf, ((Nat.ascFactorial (minRank S + 1) l : ℕ) : ℝ) := by
    exact_mod_cast hcomb_nat
  field_simp [hdn, hds]
  linarith

/-- Step 1b of `blockPairContrast_zPowVec_diff`: evaluate the `(a, b)`-shuffle sum via `polyInt01_ascFactorial_bernstein`. -/
lemma shuf_sum_polyInt01 (a b l p' q' : ℕ) (hl : 1 ≤ l) (hp' : p' < a) (hq' : q' < b) :
    let s := a + b
    (∑ S : ShufSet a b, ((Nat.ascFactorial (shufMinRank p' q' hp' hq' S + 1) l : ℕ) : ℚ) /
      ((Nat.ascFactorial (s + 1) l : ℕ) : ℚ)) =
    ((s.choose a : ℕ) : ℚ) * (l : ℚ) *
      polyInt01 (Polynomial.X ^ (l - 1) *
        (∑ r ∈ Finset.range (p' + 1), Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r)) *
        (∑ t ∈ Finset.range (q' + 1), Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t))) := by
  intro s
  let Shuf := ShufSet a b
  let posA : Shuf → Fin s := shufPosA p' hp'
  let posB : Shuf → Fin s := shufPosB q' hq'
  have hSc_card : ∀ S : Shuf, S.1ᶜ.card = b := shufComplCard
  let minRank : Shuf → ℕ := shufMinRank p' q' hp' hq'
  have hmin_lt : ∀ S : Shuf, minRank S < s := shufMinRank_lt p' q' hp' hq'
  have h1 : ∀ S : Shuf,
      ((Nat.ascFactorial (minRank S + 1) l : ℕ) : ℚ) / ((Nat.ascFactorial (s + 1) l : ℕ) : ℚ) =
      (l : ℚ) * polyInt01 (Polynomial.X ^ (l - 1) *
        ∑ j ∈ Finset.range s,
          if j ≤ minRank S then Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)
          else 0) := by
    intro S
    rw [polyInt01_ascFactorial_bernstein s l (minRank S) hl (hmin_lt S)]
    congr 2
    have hsub : ∑ j ∈ Finset.range (minRank S + 1),
        Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j) =
      ∑ j ∈ Finset.range s,
        if j ≤ minRank S then Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)
        else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; have := hmin_lt S; omega
    rw [hsub]
  rw [Finset.sum_congr rfl fun S _ => h1 S, ← Finset.mul_sum, ← polyInt01_sum, ← Finset.mul_sum]
  -- Swap sums over `S` and `j`:
  have hswap :
      (∑ S : Shuf, ∑ j ∈ Finset.range s,
        if j ≤ minRank S then Polynomial.C ((s.choose j : ℕ) : ℚ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)
        else 0) =
      ∑ j ∈ Finset.range s,
        Polynomial.C ((((Finset.univ : Finset Shuf).filter (fun S => j ≤ minRank S)).card * s.choose j : ℕ) : ℚ) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast]; ring
  rw [hswap]
  -- Count `{S : Shuf | j ≤ minRank S}` = `∑ r ≤ p', if j - r ≤ q' then C(j, r) C(s - j, a - r) else 0`!
  have hcount_j : ∀ j ∈ Finset.range s,
      ((Finset.univ : Finset Shuf).filter (fun S => j ≤ minRank S)).card * s.choose j =
      s.choose a * ∑ r ∈ Finset.range (p' + 1),
        if r ≤ j ∧ j - r ≤ q' then a.choose r * b.choose (j - r) else 0 := by
    intro j hj
    have hjs : j < s := Finset.mem_range.mp hj
    -- `j ≤ minRank S ↔ (S ∩ Iio j).card ≤ p' ∧ (Sᶜ ∩ Iio j).card ≤ q'`.
    have hiff : ∀ S : Shuf,
        j ≤ minRank S ↔
          (S.1.filter (fun x : Fin s => x.val < j)).card ≤ p' ∧
          (S.1ᶜ.filter (fun x : Fin s => x.val < j)).card ≤ q' := by
      intro S
      have hA_iff : j ≤ (posA S).val ↔ (S.1.filter (fun x : Fin s => x.val < j)).card ≤ p' := by
        -- `p'`-th element of `S` is `≥ j` iff at most `p'` elements of `S` are `< j`.
        constructor
        · intro hge
          have hsub : S.1.filter (fun x : Fin s => x.val < j) ⊆ S.1.filter (· < posA S) := by
            intro x hx; have hm := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hm.1, show x.val < (posA S).val by omega⟩
          have hcard_lt : (S.1.filter (· < posA S)).card = p' := by
            have hb : (S.1.filter (· < posA S)).card = (Finset.Iio (⟨p', hp'⟩ : Fin a)).card := by
              refine Finset.card_bij (fun x hx => (S.1.orderIsoOfFin S.2).symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
              · intro x hx
                rw [Finset.mem_Iio, ← (S.1.orderIsoOfFin S.2).lt_iff_lt]
                simp only [OrderIso.apply_symm_apply]; exact (Finset.mem_filter.mp hx).2
              · intro x₁ _ x₂ _ h
                have := congrArg (fun z => (S.1.orderIsoOfFin S.2 z).1) h; simpa using this
              · intro i hi
                exact ⟨(S.1.orderIsoOfFin S.2 i).1,
                  Finset.mem_filter.mpr ⟨(S.1.orderIsoOfFin S.2 i).2, (S.1.orderIsoOfFin S.2).strictMono (Finset.mem_Iio.mp hi)⟩,
                  (S.1.orderIsoOfFin S.2).symm_apply_apply i⟩
            rw [hb, Fin.card_Iio]
          exact hcard_lt ▸ Finset.card_le_card hsub
        · intro hle
          by_contra hlt; push Not at hlt
          have hsub : insert (posA S) (S.1.filter (· < posA S)) ⊆ S.1.filter (fun x : Fin s => x.val < j) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1 S.2 _, hlt⟩
            · have hm := Finset.mem_filter.mp hx'
              exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hm.2 hlt⟩
          have hcard_lt : (S.1.filter (· < posA S)).card = p' := by
            have hb : (S.1.filter (· < posA S)).card = (Finset.Iio (⟨p', hp'⟩ : Fin a)).card := by
              refine Finset.card_bij (fun x hx => (S.1.orderIsoOfFin S.2).symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
              · intro x hx
                rw [Finset.mem_Iio, ← (S.1.orderIsoOfFin S.2).lt_iff_lt]
                simp only [OrderIso.apply_symm_apply]; exact (Finset.mem_filter.mp hx).2
              · intro x₁ _ x₂ _ h
                have := congrArg (fun z => (S.1.orderIsoOfFin S.2 z).1) h; simpa using this
              · intro i hi
                exact ⟨(S.1.orderIsoOfFin S.2 i).1,
                  Finset.mem_filter.mpr ⟨(S.1.orderIsoOfFin S.2 i).2, (S.1.orderIsoOfFin S.2).strictMono (Finset.mem_Iio.mp hi)⟩,
                  (S.1.orderIsoOfFin S.2).symm_apply_apply i⟩
            rw [hb, Fin.card_Iio]
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp), hcard_lt] at hc
          omega
      have hB_iff : j ≤ (posB S).val ↔ (S.1ᶜ.filter (fun x : Fin s => x.val < j)).card ≤ q' := by
        constructor
        · intro hge
          have hsub : S.1ᶜ.filter (fun x : Fin s => x.val < j) ⊆ S.1ᶜ.filter (· < posB S) := by
            intro x hx; have hm := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hm.1, show x.val < (posB S).val by omega⟩
          have hcard_lt : (S.1ᶜ.filter (· < posB S)).card = q' := by
            have hb : (S.1ᶜ.filter (· < posB S)).card = (Finset.Iio (⟨q', hq'⟩ : Fin b)).card := by
              refine Finset.card_bij (fun x hx => (S.1ᶜ.orderIsoOfFin (hSc_card S)).symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
              · intro x hx
                rw [Finset.mem_Iio, ← (S.1ᶜ.orderIsoOfFin (hSc_card S)).lt_iff_lt]
                simp only [OrderIso.apply_symm_apply]; exact (Finset.mem_filter.mp hx).2
              · intro x₁ _ x₂ _ h
                have := congrArg (fun z => (S.1ᶜ.orderIsoOfFin (hSc_card S) z).1) h; simpa using this
              · intro i hi
                exact ⟨(S.1ᶜ.orderIsoOfFin (hSc_card S) i).1,
                  Finset.mem_filter.mpr ⟨(S.1ᶜ.orderIsoOfFin (hSc_card S) i).2,
                    (S.1ᶜ.orderIsoOfFin (hSc_card S)).strictMono (Finset.mem_Iio.mp hi)⟩,
                  (S.1ᶜ.orderIsoOfFin (hSc_card S)).symm_apply_apply i⟩
            rw [hb, Fin.card_Iio]
          exact hcard_lt ▸ Finset.card_le_card hsub
        · intro hle
          by_contra hlt; push Not at hlt
          have hsub : insert (posB S) (S.1ᶜ.filter (· < posB S)) ⊆ S.1ᶜ.filter (fun x : Fin s => x.val < j) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1ᶜ (hSc_card S) _, hlt⟩
            · have hm := Finset.mem_filter.mp hx'
              exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hm.2 hlt⟩
          have hcard_lt : (S.1ᶜ.filter (· < posB S)).card = q' := by
            have hb : (S.1ᶜ.filter (· < posB S)).card = (Finset.Iio (⟨q', hq'⟩ : Fin b)).card := by
              refine Finset.card_bij (fun x hx => (S.1ᶜ.orderIsoOfFin (hSc_card S)).symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
              · intro x hx
                rw [Finset.mem_Iio, ← (S.1ᶜ.orderIsoOfFin (hSc_card S)).lt_iff_lt]
                simp only [OrderIso.apply_symm_apply]; exact (Finset.mem_filter.mp hx).2
              · intro x₁ _ x₂ _ h
                have := congrArg (fun z => (S.1ᶜ.orderIsoOfFin (hSc_card S) z).1) h; simpa using this
              · intro i hi
                exact ⟨(S.1ᶜ.orderIsoOfFin (hSc_card S) i).1,
                  Finset.mem_filter.mpr ⟨(S.1ᶜ.orderIsoOfFin (hSc_card S) i).2,
                    (S.1ᶜ.orderIsoOfFin (hSc_card S)).strictMono (Finset.mem_Iio.mp hi)⟩,
                  (S.1ᶜ.orderIsoOfFin (hSc_card S)).symm_apply_apply i⟩
            rw [hb, Fin.card_Iio]
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp), hcard_lt] at hc
          omega
      dsimp only [minRank, shufMinRank]; rw [le_min_iff, hA_iff, hB_iff]
    -- Group `{S | j ≤ minRank S}` by `r = (S ∩ Iio j).card` (`r ≤ p'` and `j - r ≤ q'`):
    let lo : Finset (Fin s) := Finset.univ.filter (fun x : Fin s => x.val < j)
    let hi : Finset (Fin s) := Finset.univ.filter (fun x : Fin s => j ≤ x.val)
    have hlo_card : lo.card = j := by
      have heq : lo = Finset.Iio (⟨j, hjs⟩ : Fin s) := by ext x; simp [lo, Fin.lt_def]
      rw [heq, Fin.card_Iio]
    have hhi_card : hi.card = s - j := by
      have hd : Disjoint lo hi := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hu : lo ∪ hi = Finset.univ := by
        ext x; simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, hlo_card, Finset.card_univ, Fintype.card_fin] at hc; omega
    have hcard_shuf : ((Finset.univ : Finset Shuf).filter (fun S => j ≤ minRank S)).card =
        ∑ r ∈ Finset.range (p' + 1), if r ≤ j ∧ j - r ≤ q' then j.choose r * (s - j).choose (a - r) else 0 := by
      have hmaps : ∀ S ∈ (Finset.univ : Finset Shuf).filter (fun S => j ≤ minRank S),
          (S.1.filter (fun x : Fin s => x.val < j)).card ∈ Finset.range (p' + 1) := by
        intro S hS
        have h := (hiff S).mp (Finset.mem_filter.mp hS).2
        exact Finset.mem_range.mpr (by omega)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrp : r ≤ p' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcomp : ∀ S : Shuf,
          (S.1.filter (fun x : Fin s => x.val < j)).card +
          (S.1ᶜ.filter (fun x : Fin s => x.val < j)).card = j := by
        intro S
        have hd : Disjoint (S.1.filter (fun x : Fin s => x.val < j)) (S.1ᶜ.filter (fun x : Fin s => x.val < j)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
        have hu : S.1.filter (fun x : Fin s => x.val < j) ∪ S.1ᶜ.filter (fun x : Fin s => x.val < j) = lo := by
          ext x; simp only [lo, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.card_union_of_disjoint hd, hu, hlo_card]
      by_cases hcond : r ≤ j ∧ j - r ≤ q'
      · rw [ite_eq_left hcond]
        conv_rhs => rw [← hhi_card, ← hlo_card, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
        refine Finset.card_bij (fun S _ => (S.1 ∩ lo, S.1 ∩ hi)) ?_ ?_ ?_
        · intro S hS
          have hm := Finset.mem_filter.mp hS
          have hrc : (S.1 ∩ lo).card = r := by
            have heq : S.1 ∩ lo = S.1.filter (fun x : Fin s => x.val < j) := by ext x; simp [lo]
            rw [heq]; exact hm.2
          have hhc : (S.1 ∩ hi).card = a - r := by
            have hd : Disjoint (S.1 ∩ lo) (S.1 ∩ hi) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
              have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
            have hu : (S.1 ∩ lo) ∪ (S.1 ∩ hi) = S.1 := by
              ext x; simp only [lo, hi, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro h; by_cases hx : x.val < j
                · left; exact ⟨h, hx⟩
                · right; exact ⟨h, by omega⟩
            have hc := congrArg Finset.card hu
            rw [Finset.card_union_of_disjoint hd, hrc, S.2] at hc; omega
          exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hrc⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hhc⟩⟩
        · intro S₁ _ S₂ _ heq
          apply Subtype.ext; ext x
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          by_cases hx : x.val < j
          · have := Finset.ext_iff.mp h1 x; simpa [lo, hx] using this
          · have := Finset.ext_iff.mp h2 x; simpa [hi, show j ≤ x.val by omega] using this
        · intro ⟨U, V⟩ hUV
          rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
          have hUp := Finset.mem_powersetCard.mp hU; have hVp := Finset.mem_powersetCard.mp hV
          have hd : Disjoint U V := by
            rw [Finset.disjoint_left]; intro x hxU hxV
            have := (Finset.mem_filter.mp (hUp.1 hxU)).2
            have := (Finset.mem_filter.mp (hVp.1 hxV)).2; omega
          have hcard : (U ∪ V).card = a := by
            rw [Finset.card_union_of_disjoint hd, hUp.2, hVp.2]; omega
          let S : Shuf := ⟨U ∪ V, hcard⟩
          have hSlo : S.1 ∩ lo = U := by
            ext x; simp only [S, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxU | hxV, hxlo⟩
              · exact hxU
              · exfalso; have := (Finset.mem_filter.mp (hVp.1 hxV)).2
                have := (Finset.mem_filter.mp hxlo).2; omega
            · intro hxU; exact ⟨Or.inl hxU, hUp.1 hxU⟩
          have hShi : S.1 ∩ hi = V := by
            ext x; simp only [S, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxU | hxV, hxhi⟩
              · exfalso; have := (Finset.mem_filter.mp (hUp.1 hxU)).2
                have := (Finset.mem_filter.mp hxhi).2; omega
              · exact hxV
            · intro hxV; exact ⟨Or.inr hxV, hVp.1 hxV⟩
          have hrc : (S.1.filter (fun x : Fin s => x.val < j)).card = r := by
            have heq : S.1.filter (fun x : Fin s => x.val < j) = S.1 ∩ lo := by ext x; simp [lo]
            rw [heq, hSlo, hUp.2]
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff S).mpr ⟨by omega, ?_⟩⟩, hrc⟩,
            Prod.ext hSlo hShi⟩
          have := hcomp S; omega
      · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hrS
        have h1 := (hiff S).mp (Finset.mem_filter.mp hS).2
        have h2 := hcomp S
        exact hcond ⟨by omega, by omega⟩
    rw [hcard_shuf, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrp : r ≤ p' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    split_ifs with hcond
    · -- Combinatorial identity: `C(j, r) * C(s - j, a - r) * C(s, j) = C(s, a) * C(a, r) * C(b, j - r)`!
      by_cases hra : a < r
      · omega
      · by_cases hjb : b < j - r
        · have hlt : s - j < a - r := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hjb]; ring
        · have hpos : 0 < r.factorial * (j - r).factorial * (a - r).factorial * (b - (j - r)).factorial := by
            positivity
          apply Nat.eq_of_mul_eq_mul_right hpos
          have hc1 := Nat.choose_mul_factorial_mul_factorial hcond.1
          have hc2 := Nat.choose_mul_factorial_mul_factorial (n := s - j) (k := a - r) (by omega)
          have hc3 := Nat.choose_mul_factorial_mul_factorial (n := s) (k := j) (by omega)
          have hc4 := Nat.choose_mul_factorial_mul_factorial (n := s) (k := a) (by omega)
          have hc5 := Nat.choose_mul_factorial_mul_factorial (n := a) (k := r) (by omega)
          have hc6 := Nat.choose_mul_factorial_mul_factorial (n := b) (k := j - r) (by omega)
          have hsub1 : s - j - (a - r) = b - (j - r) := by omega
          have hsub2 : s - a = b := by omega
          rw [hsub1] at hc2; rw [hsub2] at hc4
          calc
            j.choose r * (s - j).choose (a - r) * s.choose j *
                (r.factorial * (j - r).factorial * (a - r).factorial * (b - (j - r)).factorial)
                = (j.choose r * r.factorial * (j - r).factorial) *
                  ((s - j).choose (a - r) * (a - r).factorial * (b - (j - r)).factorial) * s.choose j := by ring
            _ = s.choose j * j.factorial * (s - j).factorial := by rw [hc1, hc2]; ring
            _ = s.factorial := hc3
            _ = s.choose a * a.factorial * b.factorial := hc4.symm
            _ = s.choose a * (a.choose r * r.factorial * (a - r).factorial) *
                (b.choose (j - r) * (j - r).factorial * (b - (j - r)).factorial) := by rw [← hc5, ← hc6]
            _ = s.choose a * (a.choose r * b.choose (j - r)) *
                (r.factorial * (j - r).factorial * (a - r).factorial * (b - (j - r)).factorial) := by ring
    · ring
  -- Substitute `hcount_j` into the polynomial sum and factor!
  have hpoly_eq :
      (∑ j ∈ Finset.range s,
        Polynomial.C ((((Finset.univ : Finset Shuf).filter (fun S => j ≤ minRank S)).card * s.choose j : ℕ) : ℚ) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)) =
      Polynomial.C ((s.choose a : ℕ) : ℚ) *
        ((∑ r ∈ Finset.range (p' + 1), Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r)) *
         (∑ t ∈ Finset.range (q' + 1), Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t))) := by
    rw [Finset.sum_mul]
    have hR :
        Polynomial.C ((s.choose a : ℕ) : ℚ) *
          ∑ r ∈ Finset.range (p' + 1),
            Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r) *
            ∑ t ∈ Finset.range (q' + 1),
              Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t) =
        ∑ r ∈ Finset.range (p' + 1), ∑ t ∈ Finset.range (q' + 1),
          Polynomial.C ((s.choose a * (a.choose r * b.choose t) : ℕ) : ℚ) *
            Polynomial.X ^ (r + t) * (1 - Polynomial.X) ^ (s - (r + t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ p' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htle : t ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hsub : (a - r) + (b - t) = s - (r + t) := by omega
      simp only [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast, pow_add, ← hsub]
      ring
    rw [hR]
    -- Group the LHS by `j = r + t` (`r + t ≤ p' + q' < a + b = s`!).
    have hL :
        (∑ j ∈ Finset.range s,
          Polynomial.C ((((Finset.univ : Finset Shuf).filter (fun S => j ≤ minRank S)).card * s.choose j : ℕ) : ℚ) *
            Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)) =
        ∑ j ∈ Finset.range s, ∑ r ∈ Finset.range (p' + 1),
          if r ≤ j ∧ j - r ≤ q' then
            Polynomial.C ((s.choose a * (a.choose r * b.choose (j - r)) : ℕ) : ℚ) *
              Polynomial.X ^ j * (1 - Polynomial.X) ^ (s - j)
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcount_j j hj, Finset.mul_sum]
      simp only [Nat.cast_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · rfl
      · simp
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ p' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
    · intro j hj; have h := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2; omega
    · intro t ht
      have htle : t ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      refine ⟨r + t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have hadd : r + (j - r) = j := by omega
      rw [hadd]
  rw [hpoly_eq]
  have hmul : Polynomial.X ^ (l - 1) * (Polynomial.C ((s.choose a : ℕ) : ℚ) *
      ((∑ r ∈ Finset.range (p' + 1), Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r)) *
       (∑ t ∈ Finset.range (q' + 1), Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t)))) =
      Polynomial.C ((s.choose a : ℕ) : ℚ) * (Polynomial.X ^ (l - 1) *
        (∑ r ∈ Finset.range (p' + 1), Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r)) *
        (∑ t ∈ Finset.range (q' + 1), Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t))) := by
    ring
  rw [hmul, polyInt01_C_mul]
  ring

/-- Reduction of `∑_t zPowVec n l (t(A_p), t(B_q))` from `LabeledWord L hsum` to `(a, b)`-shuffles,
followed by evaluation via `polyInt01` on `bernsteinB` (`eq:D6`). -/
theorem blockPairContrast_zPowVec_diff {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (l : ℕ) (hl : 1 ≤ l)
    (A B : Fin L.length) (hAB : A ≠ B) (_ha : 2 ≤ L[A.val]) (_hb : 2 ≤ L[B.val])
    (p q : ℕ) (hp : p + 1 < L[A.val]) (hq : q + 1 < L[B.val]) :
    let a := L[A.val]
    let b := L[B.val]
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt 1 (zPowVec n l) (t.1 x) (t.1 y)
    blockPairContrast L hsum F A B p q =
      -(Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
        ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB a p * bernsteinB b q) : ℚ) : ℝ) := by
  intro a b F
  let s := a + b
  have hF_eval : ∀ (p' q' : ℕ) (hp' : p' < a) (hq' : q' < b),
      F (blockElem L hsum A p' hp') (blockElem L hsum B q' hq') =
        (Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
          ((polyInt01 (Polynomial.X ^ (l - 1) *
            (∑ r ∈ Finset.range (p' + 1), Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r)) *
            (∑ t ∈ Finset.range (q' + 1), Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t))) : ℚ) : ℝ) := by
    intro p' q' hp' hq'
    have hreduce := zPowVec_shuf_reduction L hsum l A B hAB p' q' hp' hq'
    dsimp only at hreduce
    have hshuf_poly := shuf_sum_polyInt01 a b l p' q' hl hp' hq'
    have hshuf_real :
        (∑ S : ShufSet a b, ((Nat.ascFactorial (shufMinRank p' q' hp' hq' S + 1) l : ℕ) : ℝ) /
          ((Nat.ascFactorial (s + 1) l : ℕ) : ℝ)) =
        (s.choose a : ℝ) * (l : ℝ) *
          ((polyInt01 (Polynomial.X ^ (l - 1) *
            (∑ r ∈ Finset.range (p' + 1), Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r)) *
            (∑ t ∈ Finset.range (q' + 1), Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t))) : ℚ) : ℝ) := by
      have h := congrArg (Rat.cast (K := ℝ)) hshuf_poly
      push_cast at h
      exact h
    rw [hshuf_real] at hreduce
    have hch_ne : (s.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    apply mul_right_cancel₀ hch_ne
    linarith
  -- Step 2: Take the 4-term alternating contrast at `(p, q)` -- only `r = p + 1, t = q + 1` survives!
  unfold blockPairContrast
  rw [dite_eq_left hp, dite_eq_left hq]
  rw [hF_eval p (q + 1) (by omega) hq, hF_eval (p + 1) q hp (by omega),
      hF_eval p q (by omega) (by omega), hF_eval (p + 1) (q + 1) hp hq]
  let PA (m : ℕ) : Polynomial ℚ :=
    ∑ r ∈ Finset.range (m + 1), Polynomial.C ((a.choose r : ℕ) : ℚ) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (a - r)
  let PB (m : ℕ) : Polynomial ℚ :=
    ∑ t ∈ Finset.range (m + 1), Polynomial.C ((b.choose t : ℕ) : ℚ) * Polynomial.X ^ t * (1 - Polynomial.X) ^ (b - t)
  have hPA_step : PA (p + 1) - PA p = bernsteinB a p := by
    dsimp only [PA, bernsteinB]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    have : a - (p + 1) = a - p - 1 := by omega
    rw [this]
  have hPB_step : PB (q + 1) - PB q = bernsteinB b q := by
    dsimp only [PB, bernsteinB]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    have : b - (q + 1) = b - q - 1 := by omega
    rw [this]
  have hpoly_diff :
      polyInt01 (Polynomial.X ^ (l - 1) * PA p * PB (q + 1)) +
      polyInt01 (Polynomial.X ^ (l - 1) * PA (p + 1) * PB q) -
      polyInt01 (Polynomial.X ^ (l - 1) * PA p * PB q) -
      polyInt01 (Polynomial.X ^ (l - 1) * PA (p + 1) * PB (q + 1)) =
      - polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB a p * bernsteinB b q) := by
    rw [← polyInt01_add, ← polyInt01_sub, ← polyInt01_sub, ← hPA_step, ← hPB_step]
    have hneg :
        Polynomial.X ^ (l - 1) * PA p * PB (q + 1) + Polynomial.X ^ (l - 1) * PA (p + 1) * PB q -
        Polynomial.X ^ (l - 1) * PA p * PB q - Polynomial.X ^ (l - 1) * PA (p + 1) * PB (q + 1) =
        (-1 : ℚ) • (Polynomial.X ^ (l - 1) * (PA (p + 1) - PA p) * (PB (q + 1) - PB q)) := by
      simp [neg_smul]; ring
    rw [hneg, polyInt01_smul]; ring
  have hreal_diff := congrArg (Rat.cast (K := ℝ)) hpoly_diff
  push_cast at hreal_diff
  calc
    (Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) * ((polyInt01 (Polynomial.X ^ (l - 1) * PA p * PB (q + 1)) : ℚ) : ℝ) +
    (Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) * ((polyInt01 (Polynomial.X ^ (l - 1) * PA (p + 1) * PB q) : ℚ) : ℝ) -
    (Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) * ((polyInt01 (Polynomial.X ^ (l - 1) * PA p * PB q) : ℚ) : ℝ) -
    (Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) * ((polyInt01 (Polynomial.X ^ (l - 1) * PA (p + 1) * PB (q + 1)) : ℚ) : ℝ)
        = (Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
          (((polyInt01 (Polynomial.X ^ (l - 1) * PA p * PB (q + 1)) : ℚ) : ℝ) +
           ((polyInt01 (Polynomial.X ^ (l - 1) * PA (p + 1) * PB q) : ℚ) : ℝ) -
           ((polyInt01 (Polynomial.X ^ (l - 1) * PA p * PB q) : ℚ) : ℝ) -
           ((polyInt01 (Polynomial.X ^ (l - 1) * PA (p + 1) * PB (q + 1)) : ℚ) : ℝ)) := by ring
    _ = (Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
          (-((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB a p * bernsteinB b q) : ℚ) : ℝ)) := by rw [hreal_diff]
    _ = -(Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
          ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB a p * bernsteinB b q) : ℚ) : ℝ) := by ring

/-- Discrete product rule for iterated forward differences:
`Δ^k (f * g)(n) = ∑_{j=0}^k C(k, j) (Δ^j f)(n) (Δ^{k-j} g)(n + j)`. -/
lemma fwdDiff_iter_mul (f g : ℕ → ℝ) :
    ∀ (k n : ℕ),
      fwdDiff^[k] (fun m => f m * g m) n =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * fwdDiff^[j] f n * fwdDiff^[k - j] g (n + j)
  | 0, n => by simp
  | k + 1, n => by
      rw [Function.iterate_succ_apply' (n := k)]
      dsimp only [fwdDiff]
      rw [fwdDiff_iter_mul f g k (n + 1), fwdDiff_iter_mul f g k n]
      -- Use `f (n + 1) * g (n + 1) - f n * g n` on each term:
      -- `fwdDiff^[j] f (n + 1) = fwdDiff^[j] f n + fwdDiff^[j + 1] f n`,
      -- `fwdDiff^[k - j] g (n + 1 + j) - fwdDiff^[k - j] g (n + j) = fwdDiff^[k + 1 - j] g (n + j)`.
      have hsplit :
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * fwdDiff^[j] f (n + 1) * fwdDiff^[k - j] g (n + 1 + j) -
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * fwdDiff^[j] f n * fwdDiff^[k - j] g (n + j) =
          (∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * fwdDiff^[j + 1] f n * fwdDiff^[k - j] g (n + 1 + j)) +
          (∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * fwdDiff^[j] f n * fwdDiff^[k + 1 - j] g (n + j)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : fwdDiff^[j + 1] f n = fwdDiff^[j] f (n + 1) - fwdDiff^[j] f n := by
          rw [Function.iterate_succ_apply']; rfl
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        have h2 : fwdDiff^[k + 1 - j] g (n + j) = fwdDiff^[k - j] g (n + j + 1) - fwdDiff^[k - j] g (n + j) := by
          rw [hsub, Function.iterate_succ_apply']; rfl
        have hadd : n + 1 + j = n + j + 1 := by omega
        rw [h1, h2, hadd]; ring
      rw [hsplit]
      -- Combine via Pascal's identity!
      rw [Finset.sum_range_succ' (f := fun j => ((k + 1).choose j : ℝ) * fwdDiff^[j] f n * fwdDiff^[k + 1 - j] g (n + j))]
      rw [Finset.sum_range_succ (f := fun j => ((k + 1).choose (j + 1) : ℝ) * fwdDiff^[j + 1] f n * fwdDiff^[k + 1 - (j + 1)] g (n + (j + 1)))]
      rw [Finset.sum_range_succ (f := fun j => (k.choose j : ℝ) * fwdDiff^[j + 1] f n * fwdDiff^[k - j] g (n + 1 + j))]
      rw [Finset.sum_range_succ' (f := fun j => (k.choose j : ℝ) * fwdDiff^[j] f n * fwdDiff^[k + 1 - j] g (n + j))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one, one_mul, add_zero]
      have hmid :
          ∑ x ∈ Finset.range k,
            (k.choose x : ℝ) * fwdDiff^[x + 1] f n * fwdDiff^[k - x] g (n + 1 + x) +
          ∑ x ∈ Finset.range k,
            (k.choose (x + 1) : ℝ) * fwdDiff^[x + 1] f n * fwdDiff^[k + 1 - (x + 1)] g (n + (x + 1)) =
          ∑ x ∈ Finset.range k,
            ((k + 1).choose (x + 1) : ℝ) * fwdDiff^[x + 1] f n * fwdDiff^[k + 1 - (x + 1)] g (n + (x + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : k + 1 - (x + 1) = k - x := by omega
        have h2 : n + 1 + x = n + (x + 1) := by omega
        rw [h1, h2, Nat.choose_succ_succ, Nat.cast_add]; ring
      have haddk : n + 1 + k = n + (k + 1) := by omega
      rw [haddk]
      linarith

/-- Forward difference of `q ↦ (q + c)^{\bar l}` at `l` equals `l!`, and vanishes above `l`. -/
lemma fwdDiff_iter_ascFactorial_self :
    ∀ (l c : ℕ), fwdDiff^[l] (fun q => ((Nat.ascFactorial (q + c) l : ℕ) : ℝ)) 0 = (l.factorial : ℝ)
  | 0, c => by simp
  | l + 1, c => by
      rw [Function.iterate_succ_apply]
      have hdiff : fwdDiff (fun q => ((Nat.ascFactorial (q + c) (l + 1) : ℕ) : ℝ)) =
          fun q => ((l + 1 : ℕ) : ℝ) * ((Nat.ascFactorial (q + (c + 1)) l : ℕ) : ℝ) := by
        ext q; simp only [fwdDiff]
        have h1 : (q + 1 + c).ascFactorial (l + 1) = (q + c + 1 + l) * (q + c + 1).ascFactorial l := by
          have : q + 1 + c = q + c + 1 := by omega
          rw [this, Nat.ascFactorial_succ]
        have h2 : (q + c).ascFactorial (l + 1) = (q + c) * (q + c + 1).ascFactorial l := by
          clear h1; induction l with
          | zero => simp [Nat.ascFactorial_succ]
          | succ r ihr => rw [@Nat.ascFactorial_succ (q + c) (r + 1), ihr, @Nat.ascFactorial_succ (q + c + 1) r]; ring
        have h3 : q + (c + 1) = q + c + 1 := by omega
        rw [h3, h1, h2]; push_cast; ring
      rw [hdiff, fwdDiff_iter_const_mul, fwdDiff_iter_ascFactorial_self l (c + 1), Nat.factorial_succ]
      push_cast; ring

/-- Exact sign and vanishing of `fwdDiff^[k] (blockPairContrast F_{zPow} A B 0) 0` for `zPowVec n l`! -/
lemma fwdDiff_blockPairContrast_zPowVec_zero {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (l : ℕ) (hl : 1 ≤ l) (A B : Fin L.length) (hAB : A ≠ B)
    (ha : 2 ≤ L[A.val]) (hb : 2 ≤ L[B.val]) (k : ℕ) (hk : k + 2 ≤ L[B.val]) :
    let a := L[A.val]
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt 1 (zPowVec n l) (t.1 x) (t.1 y)
    (a - 1 + l < k → fwdDiff^[k] (blockPairContrast L hsum F A B 0) 0 = 0) ∧
    (k = a - 1 + l → 0 < (-1 : ℝ) ^ a * fwdDiff^[k] (blockPairContrast L hsum F A B 0) 0) := by
  intro a F
  let b := L[B.val]
  let s := a + b
  -- `F(0, q) = - |LW| * (l * a * b * (s - 2)! / (s + l)!) * (q + 2)^{\bar l} * G_ratio a b q`!
  let C0 : ℝ := (Fintype.card (LabeledWord L hsum) : ℝ) *
    ((l : ℝ) * (a : ℝ) * (b : ℝ) * ((s - 2).factorial : ℝ) / ((s + l).factorial : ℝ))
  have hC0_pos : 0 < C0 := by
    have hLW : 0 < Fintype.card (LabeledWord L hsum) := by
      have hcard := card_labeledWord_mul_prod_fact L hsum
      by_contra h0; push Not at h0
      rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hcard
      exact Nat.factorial_ne_zero _ hcard.symm
    have hLW_r : (0 : ℝ) < (Fintype.card (LabeledWord L hsum) : ℝ) := by exact_mod_cast hLW
    have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hl_r : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    positivity
  have hF0 : ∀ q : ℕ, q + 1 < b →
      blockPairContrast L hsum F A B 0 q =
        -C0 * (((Nat.ascFactorial (q + 2) l : ℕ) : ℝ) * G_ratio a b q) := by
    intro q hq
    rw [blockPairContrast_zPowVec_diff L hsum l hl A B hAB ha hb 0 q (by omega) hq]
    unfold bernsteinB
    have hmul : Polynomial.X ^ (l - 1) *
        (Polynomial.C ((a.choose (0 + 1) : ℕ) : ℚ) * Polynomial.X ^ (0 + 1) * (1 - Polynomial.X) ^ (a - 0 - 1)) *
        (Polynomial.C ((b.choose (q + 1) : ℕ) : ℚ) * Polynomial.X ^ (q + 1) * (1 - Polynomial.X) ^ (b - q - 1)) =
        Polynomial.C (((a * b.choose (q + 1) : ℕ) : ℚ)) *
          (Polynomial.X ^ (l + q + 1) * (1 - Polynomial.X) ^ (s - 2 - q)) := by
      have h1 : (l - 1) + (0 + 1) + (q + 1) = l + q + 1 := by omega
      have h2 : (a - 0 - 1) + (b - q - 1) = s - 2 - q := by omega
      have hca : a.choose (0 + 1) = a := Nat.choose_one_right a
      rw [hca]
      simp only [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast]
      rw [show Polynomial.X ^ (l + q + 1) =
            Polynomial.X ^ (l - 1) * Polynomial.X ^ (0 + 1) * Polynomial.X ^ (q + 1) by
          rw [← pow_add, ← pow_add, h1],
        show (1 - Polynomial.X : Polynomial ℚ) ^ (s - 2 - q) =
            (1 - Polynomial.X) ^ (a - 0 - 1) * (1 - Polynomial.X) ^ (b - q - 1) by
          rw [← pow_add, h2]]
      ring
    rw [hmul, polyInt01_C_mul, polyInt01_beta]
    have hadd_s : l + q + 1 + (s - 2 - q) + 1 = s + l := by omega
    rw [hadd_s]
    -- Verify the rational identity via `Nat` factorial cancellation!
    have hnat : b.choose (q + 1) * (l + q + 1).factorial * (s - 2 - q).factorial * (s - 2).descFactorial q =
        b * (s - 2).factorial * (q + 2).ascFactorial l * (b - 1).descFactorial q := by
      have hpos : 0 < (q + 1).factorial * (b - 1 - q).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hc := Nat.choose_mul_factorial_mul_factorial (n := b) (k := q + 1) (by omega)
      have hsub1 : b - (q + 1) = b - 1 - q := by omega
      rw [hsub1] at hc
      have hfa := Nat.factorial_mul_ascFactorial (q + 1) l
      have hql : q + 1 + l = l + q + 1 := by omega
      rw [hql] at hfa
      have hd1 := Nat.factorial_mul_descFactorial (n := s - 2) (k := q) (by omega)
      have hd2 := Nat.factorial_mul_descFactorial (n := b - 1) (k := q) (by omega)
      have hfb : b.factorial = b * (b - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      calc
        b.choose (q + 1) * (l + q + 1).factorial * (s - 2 - q).factorial * (s - 2).descFactorial q *
            ((q + 1).factorial * (b - 1 - q).factorial)
            = (b.choose (q + 1) * (q + 1).factorial * (b - 1 - q).factorial) *
              (l + q + 1).factorial * ((s - 2 - q).factorial * (s - 2).descFactorial q) := by ring
        _ = b.factorial * (l + q + 1).factorial * (s - 2).factorial := by rw [hc, hd1]
        _ = (b * (b - 1).factorial) * ((q + 1).factorial * (q + 2).ascFactorial l) * (s - 2).factorial := by rw [hfb, ← hfa]
        _ = b * ((b - 1 - q).factorial * (b - 1).descFactorial q) * ((q + 1).factorial * (q + 2).ascFactorial l) * (s - 2).factorial := by rw [hd2]
        _ = b * (s - 2).factorial * (q + 2).ascFactorial l * (b - 1).descFactorial q *
            ((q + 1).factorial * (b - 1 - q).factorial) := by ring
    have hcast : ((b.choose (q + 1) : ℕ) : ℝ) * (((l + q + 1).factorial : ℕ) : ℝ) *
        (((s - 2 - q).factorial : ℕ) : ℝ) * (((s - 2).descFactorial q : ℕ) : ℝ) =
        (b : ℝ) * (((s - 2).factorial : ℕ) : ℝ) * ((Nat.ascFactorial (q + 2) l : ℕ) : ℝ) *
        (((b - 1).descFactorial q : ℕ) : ℝ) := by exact_mod_cast hnat
    have hds_ne : (((s - 2).descFactorial q : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
    have hsl_ne : (((s + l).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [C0, G_ratio]
    push_cast
    have hq_eq :
        ((a : ℝ) * (b.choose (q + 1) : ℝ)) * ((((l + q + 1).factorial : ℕ) : ℝ) * (((s - 2 - q).factorial : ℕ) : ℝ) /
          (((s + l).factorial : ℕ) : ℝ)) =
        (a : ℝ) * (b : ℝ) * (((s - 2).factorial : ℕ) : ℝ) / (((s + l).factorial : ℕ) : ℝ) *
          (((Nat.ascFactorial (q + 2) l : ℕ) : ℝ) * (((b - 1).descFactorial q : ℕ) : ℝ) /
            (((s - 2).descFactorial q : ℕ) : ℝ)) := by
      field_simp [hds_ne, hsl_ne]
      linear_combination (a : ℝ) * hcast
    calc
      -(Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
          (((a : ℝ) * (b.choose (q + 1) : ℝ)) *
            ((((l + q + 1).factorial : ℕ) : ℝ) * (((s - 2 - q).factorial : ℕ) : ℝ) / (((s + l).factorial : ℕ) : ℝ)))
          = -(Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
            ((a : ℝ) * (b : ℝ) * (((s - 2).factorial : ℕ) : ℝ) / (((s + l).factorial : ℕ) : ℝ) *
              (((Nat.ascFactorial (q + 2) l : ℕ) : ℝ) * (((b - 1).descFactorial q : ℕ) : ℝ) /
                (((s - 2).descFactorial q : ℕ) : ℝ))) := by rw [hq_eq]
      _ = _ := by ring
  have hcongr : fwdDiff^[k] (blockPairContrast L hsum F A B 0) 0 =
      -C0 * fwdDiff^[k] (fun q => ((Nat.ascFactorial (q + 2) l : ℕ) : ℝ) * G_ratio a b q) 0 := by
    have h1 := fwdDiff_iter_congr (k := k) (n := 0)
      (f := blockPairContrast L hsum F A B 0)
      (g := fun q => -C0 * (((Nat.ascFactorial (q + 2) l : ℕ) : ℝ) * G_ratio a b q))
      (fun q _ hq => hF0 q (by omega))
    rw [h1, fwdDiff_iter_const_mul]
  rw [hcongr, fwdDiff_iter_mul]
  constructor
  · intro hgt
    suffices hsum0 :
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * fwdDiff^[j] (fun q => ((Nat.ascFactorial (q + 2) l : ℕ) : ℝ)) 0 *
            fwdDiff^[k - j] (G_ratio a b) (0 + j) = 0 by
      rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjl : l < j
    · rw [fwdDiff_iter_ascFactorial_eq_zero l 2 j hjl, mul_zero, zero_mul]
    · -- Then `k - j > a - 1`, so `fwdDiff^[k - j] (G_ratio a b) j = 0`!
      rw [zero_add, fwdDiff_iter_G_ratio a b (by omega) (by omega) (k - j) j (by omega)]
      have hz : (a - 1).descFactorial (k - j) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hz]
  · intro hkeq
    -- Only `j = l` survives in the Leibniz sum!
    have honly :
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * fwdDiff^[j] (fun q => ((Nat.ascFactorial (q + 2) l : ℕ) : ℝ)) 0 *
            fwdDiff^[k - j] (G_ratio a b) (0 + j) =
        (k.choose l : ℝ) * (l.factorial : ℝ) *
          ((-1 : ℝ) ^ (a - 1) * ((b - 1).descFactorial l : ℝ) * ((a - 1).descFactorial (a - 1) : ℝ) /
            ((a + b - 2).descFactorial (a - 1 + l) : ℝ)) := by
      rw [Finset.sum_eq_single l]
      · have hkj : k - l = a - 1 := by omega
        rw [zero_add, hkj, fwdDiff_iter_ascFactorial_self l 2,
            fwdDiff_iter_G_ratio a b (by omega) (by omega) (a - 1) l (by omega)]
        have : l + (a - 1) = a - 1 + l := by omega
        rw [this]
      · intro j hj hjl
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases lt_or_gt_of_ne hjl with hlt | hgt
        · rw [zero_add, fwdDiff_iter_G_ratio a b (by omega) (by omega) (k - j) j (by omega)]
          have hz : (a - 1).descFactorial (k - j) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          simp [hz]
        · rw [fwdDiff_iter_ascFactorial_eq_zero l 2 j hgt, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [honly]
    have hsign : (-1 : ℝ) ^ a * (-1) * (-1 : ℝ) ^ (a - 1) = 1 := by
      have ha1 : a = (a - 1) + 1 := by omega
      rw [ha1, pow_succ]
      have hsq : (-1 : ℝ) ^ (a - 1) * (-1 : ℝ) ^ (a - 1) = 1 := by
        rw [← pow_add, show (a - 1) + (a - 1) = 2 * (a - 1) by omega, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (a - 1) * (-1) * (-1) * (-1 : ℝ) ^ (a - 1)
          = ((-1 : ℝ) ^ (a - 1) * (-1 : ℝ) ^ (a - 1)) * 1 := by ring
        _ = 1 := by rw [hsq]; ring
    have hsimp :
        (-1 : ℝ) ^ a * (-C0 * ((k.choose l : ℝ) * (l.factorial : ℝ) *
          ((-1 : ℝ) ^ (a - 1) * ((b - 1).descFactorial l : ℝ) * ((a - 1).descFactorial (a - 1) : ℝ) /
            ((a + b - 2).descFactorial (a - 1 + l) : ℝ)))) =
        C0 * ((k.choose l : ℝ) * (l.factorial : ℝ) *
          (((b - 1).descFactorial l : ℝ) * ((a - 1).descFactorial (a - 1) : ℝ) /
            ((a + b - 2).descFactorial (a - 1 + l) : ℝ))) := by
      have hpull : ∀ x y z : ℝ, (-1 : ℝ) ^ a * (-x * (y * ((-1 : ℝ) ^ (a - 1) * z))) =
          ((-1 : ℝ) ^ a * (-1) * (-1 : ℝ) ^ (a - 1)) * (x * (y * z)) := fun _ _ _ => by ring
      rw [show (-1 : ℝ) ^ (a - 1) * ((b - 1).descFactorial l : ℝ) * ((a - 1).descFactorial (a - 1) : ℝ) /
          ((a + b - 2).descFactorial (a - 1 + l) : ℝ) =
          (-1 : ℝ) ^ (a - 1) * (((b - 1).descFactorial l : ℝ) * ((a - 1).descFactorial (a - 1) : ℝ) /
            ((a + b - 2).descFactorial (a - 1 + l) : ℝ)) by ring,
        hpull, hsign, one_mul]
    rw [hsimp]
    have hch_pos : (0 : ℝ) < (k.choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hdb_pos : (0 : ℝ) < ((b - 1).descFactorial l : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hda_pos : (0 : ℝ) < ((a - 1).descFactorial (a - 1) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr le_rfl
    have hds_pos : (0 : ℝ) < ((a + b - 2).descFactorial (a - 1 + l) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    positivity

/-- Noncommutativity when `lam, gam` are mixed with `part1 lam < part1 gam`. -/
lemma prop_mixed_part1_lt {n : ℕ} (lam gam : Nat.Partition n)
    (hlam : IsMixed lam) (hgam : IsMixed gam) (hlt : part1 lam < part1 gam) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  rcases (isMixed_iff_parts lam).mp hlam with ⟨hp1_l, _⟩
  rcases (isMixed_iff_parts gam).mp hgam with ⟨hp1_g, hp2_g⟩
  by_cases hcase : part1 lam ≤ part2 gam
  · -- Subcase 1: `part2 gam ≥ part1 lam`, separated on `V^-` by `fVec n`!
    refine noncomm_ord_and_complex_of_pair (eps := -1) (by norm_num) lam gam ?_
    intro hcomm
    have hf_mem : fVec n ∈ LinearMap.range (K_op n (-1) (by norm_num) lam) :=
      fVec_mem_range_K_op (by norm_num) lam (by omega)
    have hAgf : A_op n (-1) (by norm_num) gam (fVec n) ∈ LinearMap.range (K_op n (-1) (by norm_num) lam) :=
      mem_range_K_op_of_comm (by norm_num) hcomm hf_mem
    rcases fwdDiff_H_grid_A_op_fVec_ne_zero gam hgam with ⟨_, hDn, hne⟩
    exact hne (fwdDiff_H_grid_x0_eq_zero_of_mem_range (by norm_num) lam hAgf _ (by omega) hDn)
  · -- Subcase 2: `2 ≤ t := part2 gam < L := part1 lam < part1 gam`, separated on `V^+` by `zPowVec n (L - t)`!
    push Not at hcase
    refine noncomm_ord_and_complex_of_pair (eps := 1) (by norm_num) lam gam ?_
    intro hcomm
    set Lt := part1 lam
    set t := part2 gam
    set l := Lt - t
    have hl1 : 1 ≤ l := by omega
    have hl_le : l + 2 ≤ Lt := by omega
    let L := sortedParts gam
    let hsum := sortedParts_sum gam
    have hparts : ∃ tail, L = part1 gam :: t :: tail := by
      dsimp only [L]
      cases hL : sortedParts gam with
      | nil => simp [t, part2, hL] at hp2_g
      | cons a rest =>
          cases rest with
          | nil => simp [t, part2, hL] at hp2_g
          | cons b tail => refine ⟨tail, ?_⟩; simp [t, part1, part2, hL]
    rcases hparts with ⟨tail, htail⟩
    have hsum_ge : part1 gam + t ≤ n := by
      have hs : L.sum = n := hsum; rw [htail] at hs; simp only [List.sum_cons] at hs; omega
    have hkn : (Lt - 1) + 4 ≤ n := by omega
    have hz_mem : zPowVec n l ∈ LinearMap.range (K_op n 1 (by norm_num) lam) :=
      zPowVec_mem_range_K_op lam l hl_le
    have hAgz : A_op n 1 (by norm_num) gam (zPowVec n l) ∈ LinearMap.range (K_op n 1 (by norm_num) lam) :=
      mem_range_K_op_of_comm (by norm_num) hcomm hz_mem
    have hzero : fwdDiff^[Lt - 1] (H_grid (A_op n 1 (by norm_num) gam (zPowVec n l)) 0) 0 = 0 :=
      fwdDiff_H_grid_x0_eq_zero_of_mem_range (by norm_num) lam hAgz (Lt - 1) (by omega) hkn
    have hLHS : (D_factor gam : ℝ) * fwdDiff^[Lt - 1] (H_grid (A_op n 1 (by norm_num) gam (zPowVec n l)) 0) 0 = 0 := by
      rw [hzero, mul_zero]
    rw [fwdDiff_H_grid_A_op_x0 (by norm_num) gam (zPowVec n l) (Lt - 1) hkn
      (fun A p r => blockPairContrast_zPowVec_same L hsum l A p r)] at hLHS
    let F : Fin n → Fin n → ℝ := fun a b =>
      ∑ s : LabeledWord L hsum, pairExt 1 (zPowVec n l) (s.1 a) (s.1 b)
    let term : Fin L.length → Fin L.length → ℝ := fun A B =>
      if A ≠ B ∧ 2 ≤ L[A.val] ∧ (Lt - 1) + 2 ≤ L[B.val] then
        fwdDiff^[Lt - 1] (blockPairContrast L hsum F A B 0) 0 * (diffBlockMult L hsum A B 0 (Lt - 1) : ℝ)
      else 0
    have hlen2 : 2 ≤ L.length := by rw [htail]; simp
    let B0 : Fin L.length := ⟨0, by omega⟩
    let A0 : Fin L.length := ⟨1, by omega⟩
    have hA0B0 : A0 ≠ B0 := by intro h; have := congrArg Fin.val h; dsimp [A0, B0] at this; omega
    have hLA0 : L[A0.val] = t := by simp [A0, htail]
    have hLB0 : L[B0.val] = part1 gam := by simp [B0, htail]
    -- Every nonzero term has `B = B0` (since `L[B] ≥ Lt + 1 > t`) and `L[A] = t` (since `L[A] ≤ t` and `L[A] < t` gives `0`)!
    have hterm_nn : ∀ A B : Fin L.length, 0 ≤ (-1 : ℝ) ^ t * term A B := by
      intro A B
      dsimp only [term]
      by_cases hcond : A ≠ B ∧ 2 ≤ L[A.val] ∧ (Lt - 1) + 2 ≤ L[B.val]
      · rw [ite_eq_left hcond]
        have hB0 : B = B0 := by
          by_contra hne
          have hsumAB := sortedParts_distinct_sum_le gam B0 B (Ne.symm hne)
          change L[B0.val] + L[B.val] ≤ part1 gam + t at hsumAB
          have hLB_le : L[B.val] ≤ t := by omega
          omega
        have hA_le : L[A.val] ≤ t := by
          have hsumAB := sortedParts_distinct_sum_le gam B0 A (by rw [← hB0]; exact hcond.1.symm)
          change L[B0.val] + L[A.val] ≤ part1 gam + t at hsumAB
          omega
        rcases eq_or_lt_of_le hA_le with hAt | hAlt
        · have hpos := (fwdDiff_blockPairContrast_zPowVec_zero L hsum l hl1 A B hcond.1 hcond.2.1 (by omega)
            (Lt - 1) hcond.2.2).2 (by omega)
          rw [hAt] at hpos
          have hdm : (0 : ℝ) ≤ (diffBlockMult L hsum A B 0 (Lt - 1) : ℝ) := Nat.cast_nonneg _
          have hmul : (-1 : ℝ) ^ t * (fwdDiff^[Lt - 1] (blockPairContrast L hsum F A B 0) 0 *
              (diffBlockMult L hsum A B 0 (Lt - 1) : ℝ)) =
              ((-1 : ℝ) ^ t * fwdDiff^[Lt - 1] (blockPairContrast L hsum F A B 0) 0) *
                (diffBlockMult L hsum A B 0 (Lt - 1) : ℝ) := by ring
          rw [hmul]; exact mul_nonneg (le_of_lt hpos) hdm
        · have hz := (fwdDiff_blockPairContrast_zPowVec_zero L hsum l hl1 A B hcond.1 hcond.2.1 (by omega)
            (Lt - 1) hcond.2.2).1 (by omega)
          rw [hz, zero_mul, mul_zero]
      · rw [ite_eq_right hcond, mul_zero]
    have hterm_pos : 0 < (-1 : ℝ) ^ t * term A0 B0 := by
      dsimp only [term]
      rw [ite_eq_left ⟨hA0B0, by omega, by omega⟩]
      have hpos := (fwdDiff_blockPairContrast_zPowVec_zero L hsum l hl1 A0 B0 hA0B0 (by omega) (by omega)
        (Lt - 1) (by omega)).2 (by omega)
      rw [hLA0] at hpos
      have hdm : (0 : ℝ) < (diffBlockMult L hsum A0 B0 0 (Lt - 1) : ℝ) := by
        exact_mod_cast diffBlockMult_pos L hsum A0 B0 hA0B0 (by omega) (by omega)
      have hmul : (-1 : ℝ) ^ t * (fwdDiff^[Lt - 1] (blockPairContrast L hsum F A0 B0 0) 0 *
          (diffBlockMult L hsum A0 B0 0 (Lt - 1) : ℝ)) =
          ((-1 : ℝ) ^ t * fwdDiff^[Lt - 1] (blockPairContrast L hsum F A0 B0 0) 0) *
            (diffBlockMult L hsum A0 B0 0 (Lt - 1) : ℝ) := by ring
      rw [hmul]; exact mul_pos hpos hdm
    have hsum_pos : 0 < ∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ t * term A B := by
      calc (0 : ℝ) < (-1 : ℝ) ^ t * term A0 B0 := hterm_pos
        _ ≤ ∑ B : Fin L.length, (-1 : ℝ) ^ t * term A0 B :=
              Finset.single_le_sum (fun B _ => hterm_nn A0 B) (Finset.mem_univ B0)
        _ ≤ ∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ t * term A B :=
              Finset.single_le_sum (fun A _ => Finset.sum_nonneg fun B _ => hterm_nn A B) (Finset.mem_univ A0)
    have hsum_zero : ∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ t * term A B = 0 := by
      have h1 : (∑ A : Fin L.length, ∑ B : Fin L.length, (-1 : ℝ) ^ t * term A B) =
          (-1 : ℝ) ^ t * ∑ A : Fin L.length, ∑ B : Fin L.length, term A B := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
      rw [h1]
      change (-1 : ℝ) ^ t * (∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B ∧ 2 ≤ L[A.val] ∧ (Lt - 1) + 2 ≤ L[B.val] then
          fwdDiff^[Lt - 1] (blockPairContrast L hsum F A B 0) 0 * (diffBlockMult L hsum A B 0 (Lt - 1) : ℝ)
        else 0) = 0
      rw [hLHS, mul_zero]
    linarith

/-- Symmetric wrapper: mixed partitions with `part1 lam ≠ part1 gam` never commute. -/
theorem prop_mixed_part1_ne {n : ℕ} (lam gam : Nat.Partition n)
    (hlam : IsMixed lam) (hgam : IsMixed gam) (hne : part1 lam ≠ part1 gam) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact prop_mixed_part1_lt lam gam hlam hgam hlt
  · have h := prop_mixed_part1_lt gam lam hgam hlam hgt
    exact ⟨Ne.symm h.1, Ne.symm h.2⟩

/-! ## Section 4: Rodrigues Identities and `part2 lam ≠ part2 gam` (Section 3.3) -/

/-- General Leibniz rule for iterated polynomial derivatives. -/
lemma iterate_derivative_mul_poly (m : ℕ) :
    ∀ (P Q : Polynomial ℚ),
      Polynomial.derivative^[m] (P * Q) =
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((m.choose j : ℕ) : ℚ) *
            Polynomial.derivative^[j] P * Polynomial.derivative^[m - j] Q := by
  induction m with
  | zero => intro P Q; simp
  | succ m ih =>
      intro P Q
      rw [Function.iterate_succ_apply', ih P Q, map_sum]
      have hderiv : ∀ j ∈ Finset.range (m + 1),
          Polynomial.derivative (Polynomial.C ((m.choose j : ℕ) : ℚ) *
            Polynomial.derivative^[j] P * Polynomial.derivative^[m - j] Q) =
          Polynomial.C ((m.choose j : ℕ) : ℚ) * Polynomial.derivative^[j + 1] P * Polynomial.derivative^[m - j] Q +
          Polynomial.C ((m.choose j : ℕ) : ℚ) * Polynomial.derivative^[j] P * Polynomial.derivative^[m + 1 - j] Q := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 1 - j = (m - j).succ := by omega
        rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
        rw [← Function.iterate_succ_apply' Polynomial.derivative j P,
            ← Function.iterate_succ_apply' Polynomial.derivative (m - j) Q, ← hsub]
      rw [Finset.sum_congr rfl hderiv, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (f := fun j => Polynomial.C (((m + 1).choose j : ℕ) : ℚ) *
        Polynomial.derivative^[j] P * Polynomial.derivative^[m + 1 - j] Q)]
      rw [Finset.sum_range_succ (f := fun j => Polynomial.C (((m + 1).choose (j + 1) : ℕ) : ℚ) *
        Polynomial.derivative^[j + 1] P * Polynomial.derivative^[m + 1 - (j + 1)] Q)]
      rw [Finset.sum_range_succ (f := fun j => Polynomial.C ((m.choose j : ℕ) : ℚ) *
        Polynomial.derivative^[j + 1] P * Polynomial.derivative^[m - j] Q)]
      rw [Finset.sum_range_succ' (f := fun j => Polynomial.C ((m.choose j : ℕ) : ℚ) *
        Polynomial.derivative^[j] P * Polynomial.derivative^[m + 1 - j] Q)]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one, map_one, one_mul]
      have hmid :
          ∑ x ∈ Finset.range m,
            Polynomial.C ((m.choose x : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[m - x] Q +
          ∑ x ∈ Finset.range m,
            Polynomial.C ((m.choose (x + 1) : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[m + 1 - (x + 1)] Q =
          ∑ x ∈ Finset.range m,
            Polynomial.C (((m + 1).choose (x + 1) : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[m + 1 - (x + 1)] Q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : m + 1 - (x + 1) = m - x := by omega
        rw [h1, Nat.choose_succ_succ, Nat.cast_add, map_add]; ring
      calc _ = (∑ x ∈ Finset.range m,
              Polynomial.C ((m.choose x : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[m - x] Q +
            ∑ x ∈ Finset.range m,
              Polynomial.C ((m.choose (x + 1) : ℕ) : ℚ) * Polynomial.derivative^[x + 1] P * Polynomial.derivative^[m + 1 - (x + 1)] Q) +
            Polynomial.derivative^[m + 1] P * Polynomial.derivative^[0] Q +
            Polynomial.derivative^[0] P * Polynomial.derivative^[m + 1] Q := by ring
        _ = _ := by rw [hmid]

/-- Iterated derivative of `(Polynomial.X - C r) ^ k`. -/
lemma iterate_derivative_X_sub_C_pow (r : ℚ) :
    ∀ (j k : ℕ),
      Polynomial.derivative^[j] ((Polynomial.X - Polynomial.C r) ^ k) =
        Polynomial.C ((k.descFactorial j : ℕ) : ℚ) * (Polynomial.X - Polynomial.C r) ^ (k - j)
  | 0, k => by simp
  | j + 1, k => by
      rw [Function.iterate_succ_apply', iterate_derivative_X_sub_C_pow r j k,
          Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, mul_one]
      have hsub : k - j - 1 = k - (j + 1) := by omega
      rw [hsub, Nat.descFactorial_succ, Nat.cast_mul, map_mul]
      simp only [Polynomial.C_eq_natCast]
      ring

/-- Iterated derivative of `X ^ k`. -/
lemma iterate_derivative_X_pow (j k : ℕ) :
    Polynomial.derivative^[j] (Polynomial.X ^ k : Polynomial ℚ) =
      Polynomial.C ((k.descFactorial j : ℕ) : ℚ) * Polynomial.X ^ (k - j) := by
  simpa using iterate_derivative_X_sub_C_pow 0 j k

/-- Exact leading derivative identity: if `P.natDegree = k`, then `derivative^[k] P = C (k! * P.leadingCoeff)`. -/
lemma iterate_derivative_eq_C_of_natDegree (k : ℕ) :
    ∀ (P : Polynomial ℚ), P.natDegree = k →
      Polynomial.derivative^[k] P = Polynomial.C ((k.factorial : ℕ) : ℚ) * Polynomial.C P.leadingCoeff := by
  induction k with
  | zero =>
      intro P hP
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hP
      conv_lhs => rw [hC]
      simp [Polynomial.leadingCoeff, hP]
  | succ k ih =>
      intro P hP
      rw [Function.iterate_succ_apply]
      have hdeg' : (Polynomial.derivative P).natDegree = k := by
        rw [Polynomial.natDegree_derivative P, hP]; simp
      have hlc' : (Polynomial.derivative P).leadingCoeff = ((k + 1 : ℕ) : ℚ) * P.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg', Polynomial.coeff_derivative, Polynomial.leadingCoeff, hP]
        push_cast; ring
      rw [ih (Polynomial.derivative P) hdeg', hlc', Nat.factorial_succ, Nat.cast_mul, map_mul, map_mul]
      ring

/-- Rodrigues identity for `m`-th forward difference of `bernsteinB (m + 2)` at `p = 0`:
`∑_{p=0}^m (-1)^(m - p) C(m, p) bernsteinB (m + 2) p = C (-(m + 2) / (m + 1)!) * derivative^[m] (X^(m + 1) * (X - 1)^(m + 1))`. -/
lemma fwdDiff_iter_bernsteinB_rodrigues (m : ℕ) :
    (∑ p ∈ Finset.range (m + 1),
      Polynomial.C ((-1 : ℚ) ^ (m - p) * (m.choose p : ℚ)) * bernsteinB (m + 2) p) =
    Polynomial.C (-((m + 2 : ℕ) : ℚ) / (((m + 1).factorial : ℕ) : ℚ)) *
      Polynomial.derivative^[m] (Polynomial.X ^ (m + 1) * (Polynomial.X - 1) ^ (m + 1)) := by
  rw [iterate_derivative_mul_poly m (Polynomial.X ^ (m + 1)) ((Polynomial.X - 1) ^ (m + 1))]
  rw [Finset.mul_sum]
  -- Reindex RHS by `p = m - j` (`j = m - p`).
  conv_rhs => rw [← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have href : m + 1 - 1 - p = m - p := by omega
  have hsub1 : m - (m - p) = p := by omega
  have hsub2 : m + 1 - (m - p) = p + 1 := by omega
  have hsub3 : m + 1 - p = m + 2 - p - 1 := by omega
  rw [href, hsub1, iterate_derivative_X_pow (m - p) (m + 1),
      show (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 by simp,
      iterate_derivative_X_sub_C_pow 1 p (m + 1), hsub2, hsub3]
  have hsign_X : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ (m + 2 - p - 1) =
      Polynomial.C ((-1 : ℚ) ^ (m + 1 - p)) * (1 - Polynomial.X) ^ (m + 2 - p - 1) := by
    have heq : (Polynomial.X - Polynomial.C (1 : ℚ)) = Polynomial.C (-1 : ℚ) * (1 - Polynomial.X) := by
      simp
    rw [heq, mul_pow, ← map_pow, show m + 2 - p - 1 = m + 1 - p by omega]
  rw [hsign_X]
  unfold bernsteinB
  have hsym : m.choose (m - p) = m.choose p := Nat.choose_symm hpm
  rw [hsym]
  -- Check rational scalar equality!
  have hfact_ne : (((m + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hnat : (m + 2).choose (p + 1) * (m + 1).factorial =
      (m + 2) * (m + 1).descFactorial (m - p) * (m + 1).descFactorial p := by
    have hpos : 0 < (p + 1).factorial * (m + 1 - p).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hc := Nat.choose_mul_factorial_mul_factorial (n := m + 2) (k := p + 1) (by omega)
    have hsubc : m + 2 - (p + 1) = m + 1 - p := by omega
    rw [hsubc] at hc
    have hd1 := Nat.factorial_mul_descFactorial (n := m + 1) (k := m - p) (by omega)
    have hd2 := Nat.factorial_mul_descFactorial (n := m + 1) (k := p) (by omega)
    have hs1 : m + 1 - (m - p) = p + 1 := by omega
    rw [hs1] at hd1
    have hf2 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
    calc
      (m + 2).choose (p + 1) * (m + 1).factorial * ((p + 1).factorial * (m + 1 - p).factorial)
          = ((m + 2).choose (p + 1) * (p + 1).factorial * (m + 1 - p).factorial) * (m + 1).factorial := by ring
      _ = (m + 2).factorial * (m + 1).factorial := by rw [hc]
      _ = (m + 2) * ((m + 1).factorial * (m + 1).factorial) := by rw [hf2]; ring
      _ = (m + 2) * (((p + 1).factorial * (m + 1).descFactorial (m - p)) *
          ((m + 1 - p).factorial * (m + 1).descFactorial p)) := by rw [hd1, hd2]
      _ = (m + 2) * (m + 1).descFactorial (m - p) * (m + 1).descFactorial p *
          ((p + 1).factorial * (m + 1 - p).factorial) := by ring
  have hscal :
      (-1 : ℚ) ^ (m - p) * (m.choose p : ℚ) * ((m + 2).choose (p + 1) : ℚ) =
      (-((m + 2 : ℕ) : ℚ) / (((m + 1).factorial : ℕ) : ℚ)) *
        (m.choose p : ℚ) * (((m + 1).descFactorial (m - p) : ℕ) : ℚ) *
        (((m + 1).descFactorial p : ℕ) : ℚ) * (-1 : ℚ) ^ (m + 1 - p) := by
    have hpow : (-1 : ℚ) ^ (m + 1 - p) = -((-1 : ℚ) ^ (m - p)) := by
      have : m + 1 - p = (m - p) + 1 := by omega
      rw [this, pow_succ]; ring
    have hq : ((m + 2).choose (p + 1) : ℚ) * (((m + 1).factorial : ℕ) : ℚ) =
        ((m + 2 : ℕ) : ℚ) * (((m + 1).descFactorial (m - p) : ℕ) : ℚ) *
        (((m + 1).descFactorial p : ℕ) : ℚ) := by exact_mod_cast hnat
    rw [hpow]
    have hneg :
        (-((m + 2 : ℕ) : ℚ) / (((m + 1).factorial : ℕ) : ℚ)) *
          (m.choose p : ℚ) * (((m + 1).descFactorial (m - p) : ℕ) : ℚ) *
          (((m + 1).descFactorial p : ℕ) : ℚ) * -((-1 : ℚ) ^ (m - p)) =
        (((m + 2 : ℕ) : ℚ) * (((m + 1).descFactorial (m - p) : ℕ) : ℚ) *
          (((m + 1).descFactorial p : ℕ) : ℚ) * ((-1 : ℚ) ^ (m - p) * (m.choose p : ℚ))) /
          (((m + 1).factorial : ℕ) : ℚ) := by ring
    rw [hneg, eq_div_iff hfact_ne]
    linear_combination (-1 : ℚ) ^ (m - p) * (m.choose p : ℚ) * hq
  have hpoly_lhs :
      Polynomial.C ((-1 : ℚ) ^ (m - p) * (m.choose p : ℚ)) *
        (Polynomial.C (((m + 2).choose (p + 1) : ℕ) : ℚ) * Polynomial.X ^ (p + 1) * (1 - Polynomial.X) ^ (m + 2 - p - 1)) =
      Polynomial.C ((-1 : ℚ) ^ (m - p) * (m.choose p : ℚ) * ((m + 2).choose (p + 1) : ℚ)) *
        (Polynomial.X ^ (p + 1) * (1 - Polynomial.X) ^ (m + 2 - p - 1)) := by
    simp only [map_mul]; ring
  have hpoly_rhs :
      Polynomial.C (-((m + 2 : ℕ) : ℚ) / (((m + 1).factorial : ℕ) : ℚ)) *
        (Polynomial.C ((m.choose p : ℕ) : ℚ) *
          (Polynomial.C (((m + 1).descFactorial (m - p) : ℕ) : ℚ) * Polynomial.X ^ (p + 1)) *
          (Polynomial.C (((m + 1).descFactorial p : ℕ) : ℚ) *
            (Polynomial.C ((-1 : ℚ) ^ (m + 1 - p)) * (1 - Polynomial.X) ^ (m + 2 - p - 1)))) =
      Polynomial.C ((-((m + 2 : ℕ) : ℚ) / (((m + 1).factorial : ℕ) : ℚ)) *
        (m.choose p : ℚ) * (((m + 1).descFactorial (m - p) : ℕ) : ℚ) *
        (((m + 1).descFactorial p : ℕ) : ℚ) * (-1 : ℚ) ^ (m + 1 - p)) *
        (Polynomial.X ^ (p + 1) * (1 - Polynomial.X) ^ (m + 2 - p - 1)) := by
    simp only [map_mul]; ring
  rw [hpoly_lhs, hpoly_rhs, hscal]

/-- Rodrigues identity for `(a - 1)`-th forward difference of `fOrderStat a` at `p = 0`:
equals `a * shiftLeg (a - 1)`! -/
lemma fwdDiff_iter_fOrderStat_eq_shiftLeg (a : ℕ) (ha : 1 ≤ a) :
    (∑ p ∈ Finset.range a,
      Polynomial.C ((-1 : ℚ) ^ (a - 1 - p) * ((a - 1).choose p : ℚ)) * fOrderStat a p) =
    Polynomial.C (a : ℚ) * shiftLeg (a - 1) := by
  set n := a - 1
  have han : a = n + 1 := by omega
  have hrod := shiftLeg_rodrigues n
  -- `C n! * shiftLeg n = derivative^[n] (X^n * (X - 1)^n)`!
  have hfact_ne : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  suffices hmul :
      Polynomial.C ((n.factorial : ℕ) : ℚ) *
        (∑ p ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℚ) ^ (n - p) * (n.choose p : ℚ)) * fOrderStat (n + 1) p) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.derivative^[n] (Polynomial.X ^ n * (Polynomial.X - 1) ^ n) by
    rw [← han] at hmul
    rw [← hrod] at hmul
    have hmul2 : Polynomial.C ((n.factorial : ℕ) : ℚ) *
        (∑ p ∈ Finset.range a, Polynomial.C ((-1 : ℚ) ^ (a - 1 - p) * ((a - 1).choose p : ℚ)) * fOrderStat a p) =
        Polynomial.C ((n.factorial : ℕ) : ℚ) * (Polynomial.C (a : ℚ) * shiftLeg n) := by
      calc _ = Polynomial.C (a : ℚ) * (Polynomial.C ((n.factorial : ℕ) : ℚ) * shiftLeg n) := hmul
        _ = _ := by ring
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hfact_ne) hmul2
  rw [iterate_derivative_mul_poly n (Polynomial.X ^ n) ((Polynomial.X - 1) ^ n), Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have href : n + 1 - 1 - p = n - p := by omega
  have hsub1 : n - (n - p) = p := by omega
  rw [href, hsub1, iterate_derivative_X_pow (n - p) n,
      show (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 by simp,
      iterate_derivative_X_sub_C_pow 1 p n, hsub1]
  have hsign_X : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ (n - p) =
      Polynomial.C ((-1 : ℚ) ^ (n - p)) * (1 - Polynomial.X) ^ (n - p) := by
    have heq : (Polynomial.X - Polynomial.C (1 : ℚ)) = Polynomial.C (-1 : ℚ) * (1 - Polynomial.X) := by
      simp
    rw [heq, mul_pow, ← map_pow]
  rw [hsign_X]
  unfold fOrderStat
  have hsym : n.choose (n - p) = n.choose p := Nat.choose_symm hpn
  rw [hsym]
  have hnat : n.factorial * n.choose p = n.descFactorial (n - p) * n.descFactorial p := by
    have hpos : 0 < p.factorial * (n - p).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hc := Nat.choose_mul_factorial_mul_factorial hpn
    have hd1 := Nat.factorial_mul_descFactorial (n := n) (k := n - p) (by omega)
    have hd2 := Nat.factorial_mul_descFactorial (n := n) (k := p) hpn
    rw [hsub1] at hd1
    calc
      n.factorial * n.choose p * (p.factorial * (n - p).factorial)
          = n.factorial * (n.choose p * p.factorial * (n - p).factorial) := by ring
      _ = n.factorial * n.factorial := by rw [hc]
      _ = (p.factorial * n.descFactorial (n - p)) * ((n - p).factorial * n.descFactorial p) := by rw [hd1, hd2]
      _ = n.descFactorial (n - p) * n.descFactorial p * (p.factorial * (n - p).factorial) := by ring
  have hq : ((n.factorial : ℕ) : ℚ) * (n.choose p : ℚ) =
      (((n.descFactorial (n - p) : ℕ) : ℚ)) * (((n.descFactorial p : ℕ) : ℚ)) := by exact_mod_cast hnat
  simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast, Nat.cast_mul, map_mul]
  have hscal :
      ((n.factorial : ℕ) : ℚ) * ((-1 : ℚ) ^ (n - p) * (n.choose p : ℚ)) * (((n + 1 : ℕ) : ℚ) * (n.choose p : ℚ)) =
      ((n + 1 : ℕ) : ℚ) * ((n.choose p : ℕ) : ℚ) * (((n.descFactorial (n - p) : ℕ) : ℚ)) *
        (((n.descFactorial p : ℕ) : ℚ)) * (-1 : ℚ) ^ (n - p) := by
    linear_combination (-1 : ℚ) ^ (n - p) * ((n + 1 : ℕ) : ℚ) * (n.choose p : ℚ) * hq
  have hC_eq :
      Polynomial.C (((n.factorial : ℕ) : ℚ) * ((-1 : ℚ) ^ (n - p) * (n.choose p : ℚ)) * (((n + 1 : ℕ) : ℚ) * (n.choose p : ℚ))) =
      Polynomial.C (((n + 1 : ℕ) : ℚ) * ((n.choose p : ℕ) : ℚ) * (((n.descFactorial (n - p) : ℕ) : ℚ)) *
        (((n.descFactorial p : ℕ) : ℚ)) * (-1 : ℚ) ^ (n - p)) := congrArg Polynomial.C hscal
  simp only [map_mul, Polynomial.C_eq_natCast] at hC_eq
  calc _ = ((n.factorial : ℕ) : Polynomial ℚ) * (Polynomial.C ((-1 : ℚ) ^ (n - p)) * (n.choose p : Polynomial ℚ)) *
            (((n + 1 : ℕ) : Polynomial ℚ) * (n.choose p : Polynomial ℚ)) *
            (Polynomial.X ^ p * (1 - Polynomial.X) ^ (n - p)) := by ring
    _ = (((n + 1 : ℕ) : Polynomial ℚ) * (n.choose p : Polynomial ℚ) * (n.descFactorial (n - p) : Polynomial ℚ) *
          (n.descFactorial p : Polynomial ℚ) * Polynomial.C ((-1 : ℚ) ^ (n - p))) *
          (Polynomial.X ^ p * (1 - Polynomial.X) ^ (n - p)) := by rw [hC_eq]
    _ = _ := by ring

/-- Exact degree and nonzero leading coefficient of `derivative^[m] (X^(m + 1) * (X - 1)^(m + 1))`:
it has exact `natDegree = m + 2` and nonzero leading coefficient! -/
lemma rodrigues_shift_deg (m : ℕ) :
    (Polynomial.derivative^[m] (Polynomial.X ^ (m + 1) * (Polynomial.X - 1 : Polynomial ℚ) ^ (m + 1))).natDegree = m + 2 ∧
    Polynomial.derivative^[m] (Polynomial.X ^ (m + 1) * (Polynomial.X - 1 : Polynomial ℚ) ^ (m + 1)) ≠ 0 := by
  have hbase_deg : (Polynomial.X ^ (m + 1) * (Polynomial.X - 1 : Polynomial ℚ) ^ (m + 1)).natDegree = 2 * m + 2 := by
    have h1 : (Polynomial.X ^ (m + 1) : Polynomial ℚ).Monic := Polynomial.monic_X_pow (m + 1)
    have h2 : ((Polynomial.X - 1 : Polynomial ℚ) ^ (m + 1)).Monic :=
      (Polynomial.monic_X_sub_C (1 : ℚ)).pow (m + 1)
    rw [Polynomial.natDegree_mul (h1.ne_zero) (h2.ne_zero),
        Polynomial.natDegree_X_pow,
        show (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 by simp,
        (Polynomial.monic_X_sub_C (1 : ℚ)).natDegree_pow (m + 1),
        Polynomial.natDegree_X_sub_C]
    omega
  have hiter_deg : ∀ (k : ℕ) (P : Polynomial ℚ), k ≤ P.natDegree → P ≠ 0 →
      (Polynomial.derivative^[k] P).natDegree = P.natDegree - k ∧ Polynomial.derivative^[k] P ≠ 0 := by
    intro k
    induction k with
    | zero => intro P _ hne; exact ⟨by simp, hne⟩
    | succ k ih =>
        intro P hk hne
        rw [Function.iterate_succ_apply]
        have hPpos : 0 < P.natDegree := by omega
        have hd_ne : Polynomial.derivative P ≠ 0 := by
          intro h0
          have hc : (Polynomial.derivative P).coeff (P.natDegree - 1) = 0 := by rw [h0]; simp
          rw [Polynomial.coeff_derivative, show P.natDegree - 1 + 1 = P.natDegree by omega] at hc
          have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
          have hcast : (((P.natDegree - 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          exact mul_ne_zero hlc hcast hc
        have hd_deg : (Polynomial.derivative P).natDegree = P.natDegree - 1 :=
          Polynomial.natDegree_derivative P
        have hrec := ih (Polynomial.derivative P) (by omega) hd_ne
        exact ⟨by rw [hrec.1, hd_deg]; omega, hrec.2⟩
  have hne0 : (Polynomial.X ^ (m + 1) * (Polynomial.X - 1 : Polynomial ℚ) ^ (m + 1)) ≠ 0 := by
    have h1 : (Polynomial.X ^ (m + 1) : Polynomial ℚ).Monic := Polynomial.monic_X_pow (m + 1)
    have h2 : ((Polynomial.X - 1 : Polynomial ℚ) ^ (m + 1)).Monic :=
      (Polynomial.monic_X_sub_C (1 : ℚ)).pow (m + 1)
    exact (h1.mul h2).ne_zero
  have h := hiter_deg m _ (by omega) hne0
  exact ⟨by rw [h.1, hbase_deg]; omega, h.2⟩

/-- Nonvanishing of `fwdDiff2 (t - 2) (Lt - 2) (blockPairContrast F A B) 0 0` for Case 1
(`Lt = t` or `Lt ≥ t + 2`) using `zPowVec n l`, and Case 2 (`Lt = t + 1`) using `fVec n`! -/
lemma prop_mixed_part2_lt_case2 {n : ℕ} (lam gam : Nat.Partition n)
    (hlam : IsMixed lam) (hgam : IsMixed gam)
    (h1 : part1 lam = part1 gam) (h2lt : part2 lam < part2 gam)
    (hcase2 : part1 gam = part2 gam + 1) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  rcases (isMixed_iff_parts lam).mp hlam with ⟨hp1_l, hp2_l⟩
  rcases (isMixed_iff_parts gam).mp hgam with ⟨hp1_g, hp2_g⟩
  set Lt := part1 gam
  set t := part2 gam
  have ht3 : 3 ≤ t := by omega
  let L := sortedParts gam
  let hsum := sortedParts_sum gam
  have hparts : ∃ tail, L = Lt :: t :: tail := by
    dsimp only [L]
    cases hL : sortedParts gam with
    | nil => simp [t, part2, hL] at hp2_g
    | cons a rest =>
        cases rest with
        | nil => simp [t, part2, hL] at hp2_g
        | cons b tail => refine ⟨tail, ?_⟩; simp [Lt, t, part1, part2, hL]
  rcases hparts with ⟨tail, htail⟩
  have htail_sp : sortedParts gam = Lt :: t :: tail := htail
  have htL : t ≤ Lt := by
    have hpw := sortedParts_pairwise gam
    rw [htail_sp] at hpw
    exact List.rel_of_pairwise_cons hpw (List.mem_cons_self ..)
  have hsum_ge : Lt + t ≤ n := by
    have hs : L.sum = n := hsum; rw [htail] at hs; simp only [List.sum_cons] at hs; omega
  have hlen2 : 2 ≤ L.length := by rw [htail]; simp
  let B0 : Fin L.length := ⟨0, by omega⟩
  let A0 : Fin L.length := ⟨1, by omega⟩
  have hA0B0 : A0 ≠ B0 := by intro h; have := congrArg Fin.val h; dsimp [A0, B0] at this; omega
  have hLA0 : L[A0.val] = t := by simp [A0, htail]
  have hLB0 : L[B0.val] = Lt := by simp [B0, htail]
  have hLW_pos : (0 : ℝ) < (Fintype.card (LabeledWord L hsum) : ℝ) := by
    have hcard := card_labeledWord_mul_prod_fact L hsum
    have hpos : 0 < Fintype.card (LabeledWord L hsum) := by
      by_contra h0; push Not at h0
      rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hcard
      exact Nat.factorial_ne_zero _ hcard.symm
    exact_mod_cast hpos
  · -- Case 2: `Lt = t + 1`, use `fVec n` on `V^-`!
    refine noncomm_ord_and_complex_of_pair (eps := -1) (by norm_num) lam gam ?_
    intro hcomm
    have hf_mem : fVec n ∈ LinearMap.range (K_op n (-1) (by norm_num) lam) :=
      fVec_mem_range_K_op (by norm_num) lam (by omega)
    have hAgf : A_op n (-1) (by norm_num) gam (fVec n) ∈ LinearMap.range (K_op n (-1) (by norm_num) lam) :=
      mem_range_K_op_of_comm (by norm_num) hcomm hf_mem
    have hzero : fwdDiff2 (t - 2) (Lt - 2) (H_grid (A_op n (-1) (by norm_num) gam (fVec n))) 0 0 = 0 :=
      fwdDiff2_H_grid_eq_zero_of_mem_range (by norm_num) lam hp2_l hAgf (t - 2) (Lt - 2) (by omega) (by omega)
    have hLHS : (D_factor gam : ℝ) * fwdDiff2 (t - 2) (Lt - 2) (H_grid (A_op n (-1) (by norm_num) gam (fVec n))) 0 0 = 0 := by
      rw [hzero, mul_zero]
    rw [fwdDiff2_H_grid_A_op_top (by norm_num) gam (fVec n) rfl rfl ht3 htL
      (fun A p r => blockPairContrast_fVec_same L hsum A p r)] at hLHS
    let F : Fin n → Fin n → ℝ := fun a b =>
      ∑ s : LabeledWord L hsum, pairExt (-1) (fVec n) (s.1 a) (s.1 b)
    -- Compute `fwdDiff2 (t - 2) (Lt - 2) (blockPairContrast L hsum F A B) 0 0` for ANY `A ≠ B` with `L[A] = t, L[B] = Lt = t + 1`:
    -- it equals a universal nonzero constant `K_val`!
    let K_val : ℝ :=
      -2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
        ((polyInt01 ((Polynomial.C (t : ℚ) * shiftLeg (t - 1)) *
          (Polynomial.C (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) *
            Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t))) : ℚ) : ℝ)
    have hK_eq : ∀ A B : Fin L.length, A ≠ B → L[A.val] = t → L[B.val] = Lt →
        fwdDiff2 (t - 2) (Lt - 2) (blockPairContrast L hsum F A B) 0 0 = K_val := by
      intro A B hAB hLA hLB
      -- Express `blockPairContrast F A B p q = -2 * |LW| * polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q)`!
      have hcontr : ∀ p q : ℕ, p + 1 < t → q + 1 < Lt →
          blockPairContrast L hsum F A B p q =
          -2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
            ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q) : ℚ) : ℝ) := by
        intro p q hp hq
        unfold blockPairContrast
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        have hstep : ∀ (p' : ℕ) (hp' : p' < t),
            F (blockElem L hsum A p' (by omega)) (blockElem L hsum B (q + 1) (by omega)) -
            F (blockElem L hsum A p' (by omega)) (blockElem L hsum B q (by omega)) =
            2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
              ((polyInt01 (fOrderStat t p' * bernsteinB Lt q) : ℚ) : ℝ) := by
          intro p' hp'
          have hf := F_fVec_diff_q (hsum := hsum) A B hAB p' q (by rw [hLA]; omega) (by rw [hLB]; omega)
          dsimp only at hf
          have hch_eq : ((sortedParts gam)[A.val] + (sortedParts gam)[B.val]).choose (sortedParts gam)[A.val] =
              (t + Lt).choose t := by
            rw [show (sortedParts gam)[A.val] = t from hLA, show (sortedParts gam)[B.val] = Lt from hLB]
          have hsub_eq : ((sortedParts gam)[A.val] + (sortedParts gam)[B.val] - p' - q - 2).choose
              ((sortedParts gam)[A.val] - p' - 1) = (t + Lt - p' - q - 2).choose (t - p' - 1) := by
            rw [show (sortedParts gam)[A.val] = t from hLA, show (sortedParts gam)[B.val] = Lt from hLB]
          rw [hch_eq, hsub_eq] at hf
          have hch_ne : ((t + Lt).choose t : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
          -- Compute `polyInt01 (fOrderStat t p' * bernsteinB Lt q)` via `polyInt01_beta`!
          have hbeta : polyInt01 (fOrderStat t p' * bernsteinB Lt q) =
              ((p' + q + 1).choose p' * (t + Lt - p' - q - 2).choose (t - p' - 1) : ℚ) /
                ((t + Lt).choose t : ℚ) := by
            unfold fOrderStat bernsteinB
            have hmul :
                (Polynomial.C (((t * (t - 1).choose p' : ℕ) : ℚ)) * Polynomial.X ^ p' * (1 - Polynomial.X) ^ (t - 1 - p')) *
                (Polynomial.C ((Lt.choose (q + 1) : ℕ) : ℚ) * Polynomial.X ^ (q + 1) * (1 - Polynomial.X) ^ (Lt - q - 1)) =
                Polynomial.C (((t * (t - 1).choose p' * Lt.choose (q + 1) : ℕ) : ℚ)) *
                  (Polynomial.X ^ (p' + q + 1) * (1 - Polynomial.X) ^ (t + Lt - p' - q - 2)) := by
              have h1 : p' + (q + 1) = p' + q + 1 := by omega
              have h2 : (t - 1 - p') + (Lt - q - 1) = t + Lt - p' - q - 2 := by omega
              simp only [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast]
              rw [show Polynomial.X ^ (p' + q + 1) = Polynomial.X ^ p' * Polynomial.X ^ (q + 1) by
                    rw [← pow_add, h1],
                  show (1 - Polynomial.X : Polynomial ℚ) ^ (t + Lt - p' - q - 2) =
                    (1 - Polynomial.X) ^ (t - 1 - p') * (1 - Polynomial.X) ^ (Lt - q - 1) by
                    rw [← pow_add, h2]]
              ring
            rw [hmul, polyInt01_C_mul, polyInt01_beta]
            have hsum_s : p' + q + 1 + (t + Lt - p' - q - 2) + 1 = t + Lt := by omega
            rw [hsum_s]
            have hnat : t * (t - 1).choose p' * Lt.choose (q + 1) *
                ((p' + q + 1).factorial * (t + Lt - p' - q - 2).factorial) * (t + Lt).choose t =
                (p' + q + 1).choose p' * (t + Lt - p' - q - 2).choose (t - p' - 1) * (t + Lt).factorial := by
              have hpos : 0 < p'.factorial * (t - 1 - p').factorial * (q + 1).factorial * (Lt - 1 - q).factorial := by
                positivity
              apply Nat.eq_of_mul_eq_mul_right hpos
              have hc1 := Nat.choose_mul_factorial_mul_factorial (n := t - 1) (k := p') (by omega)
              have hc2 := Nat.choose_mul_factorial_mul_factorial (n := Lt) (k := q + 1) (by omega)
              have hc3 := Nat.choose_mul_factorial_mul_factorial (n := t + Lt) (k := t) (by omega)
              have hc4 := Nat.choose_mul_factorial_mul_factorial (n := p' + q + 1) (k := p') (by omega)
              have hc5 := Nat.choose_mul_factorial_mul_factorial (n := t + Lt - p' - q - 2) (k := t - p' - 1) (by omega)
              have hft : t.factorial = t * (t - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
              have hs1 : Lt - (q + 1) = Lt - 1 - q := by omega
              have hs2 : t + Lt - t = Lt := by omega
              have hs3 : p' + q + 1 - p' = q + 1 := by omega
              have hs4 : t + Lt - p' - q - 2 - (t - p' - 1) = Lt - 1 - q := by omega
              have hs5 : t - p' - 1 = t - 1 - p' := by omega
              rw [hs1] at hc2; rw [hs2] at hc3; rw [hs3] at hc4; rw [hs4, hs5] at hc5
              calc
                t * (t - 1).choose p' * Lt.choose (q + 1) *
                    ((p' + q + 1).factorial * (t + Lt - p' - q - 2).factorial) * (t + Lt).choose t *
                    (p'.factorial * (t - 1 - p').factorial * (q + 1).factorial * (Lt - 1 - q).factorial)
                    = (t * ((t - 1).choose p' * p'.factorial * (t - 1 - p').factorial)) *
                      (Lt.choose (q + 1) * (q + 1).factorial * (Lt - 1 - q).factorial) *
                      (t + Lt).choose t * (p' + q + 1).factorial * (t + Lt - p' - q - 2).factorial := by ring
                _ = ((t + Lt).choose t * (t * (t - 1).factorial) * Lt.factorial) *
                    (p' + q + 1).factorial * (t + Lt - p' - q - 2).factorial := by rw [hc1, hc2]; ring
                _ = (t + Lt).factorial * (p' + q + 1).factorial * (t + Lt - p' - q - 2).factorial := by rw [← hft, hc3]
                _ = (t + Lt).factorial *
                    ((p' + q + 1).choose p' * p'.factorial * (q + 1).factorial) *
                    ((t + Lt - p' - q - 2).choose (t - 1 - p') * (t - 1 - p').factorial * (Lt - 1 - q).factorial) := by
                      rw [← hc4, ← hc5]
                _ = (p' + q + 1).choose p' * (t + Lt - p' - q - 2).choose (t - p' - 1) * (t + Lt).factorial *
                    (p'.factorial * (t - 1 - p').factorial * (q + 1).factorial * (Lt - 1 - q).factorial) := by
                      rw [hs5]; ring
            have hq_nat : ((t * (t - 1).choose p' * Lt.choose (q + 1) : ℕ) : ℚ) *
                ((((p' + q + 1).factorial : ℕ) : ℚ) * (((t + Lt - p' - q - 2).factorial : ℕ) : ℚ)) *
                ((t + Lt).choose t : ℚ) =
                (((p' + q + 1).choose p' : ℚ) * ((t + Lt - p' - q - 2).choose (t - p' - 1) : ℚ)) *
                (((t + Lt).factorial : ℕ) : ℚ) := by exact_mod_cast hnat
            have hd1 : (((t + Lt).factorial : ℕ) : ℚ) ≠ 0 := by positivity
            have hd2 : ((t + Lt).choose t : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
            push_cast at hq_nat ⊢
            field_simp [hd1, hd2]
            linear_combination hq_nat
          have hbetaR := congrArg (Rat.cast (K := ℝ)) hbeta
          push_cast at hbetaR
          rw [hbetaR]
          field_simp [hch_ne] at hf ⊢
          linarith
        have h0 := hstep p (by omega)
        have h1 := hstep (p + 1) hp
        have hdiff :
            ((polyInt01 (fOrderStat t p * bernsteinB Lt q) : ℚ) : ℝ) -
            ((polyInt01 (fOrderStat t (p + 1) * bernsteinB Lt q) : ℚ) : ℝ) =
            -((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q) : ℚ) : ℝ) := by
          have hq_eq : polyInt01 (fOrderStat t p * bernsteinB Lt q) -
              polyInt01 (fOrderStat t (p + 1) * bernsteinB Lt q) =
              -polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q) := by
            rw [← polyInt01_sub]
            have hneg : fOrderStat t p * bernsteinB Lt q - fOrderStat t (p + 1) * bernsteinB Lt q =
                (-1 : ℚ) • ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q) := by
              simp [neg_smul]; ring
            rw [hneg, polyInt01_smul]; ring
          have hr := congrArg (Rat.cast (K := ℝ)) hq_eq
          push_cast at hr; exact hr
        calc
          F (blockElem L hsum A p (by omega)) (blockElem L hsum B (q + 1) (by omega)) +
          F (blockElem L hsum A (p + 1) (by omega)) (blockElem L hsum B q (by omega)) -
          F (blockElem L hsum A p (by omega)) (blockElem L hsum B q (by omega)) -
          F (blockElem L hsum A (p + 1) (by omega)) (blockElem L hsum B (q + 1) (by omega))
              = (F (blockElem L hsum A p (by omega)) (blockElem L hsum B (q + 1) (by omega)) -
                 F (blockElem L hsum A p (by omega)) (blockElem L hsum B q (by omega))) -
                (F (blockElem L hsum A (p + 1) (by omega)) (blockElem L hsum B (q + 1) (by omega)) -
                 F (blockElem L hsum A (p + 1) (by omega)) (blockElem L hsum B q (by omega))) := by ring
          _ = 2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
                (((polyInt01 (fOrderStat t p * bernsteinB Lt q) : ℚ) : ℝ) -
                 ((polyInt01 (fOrderStat t (p + 1) * bernsteinB Lt q) : ℚ) : ℝ)) := by rw [h0, h1]; ring
          _ = _ := by rw [hdiff]; ring
      -- Apply `fwdDiff2 (t - 2) (Lt - 2)` to `hcontr`!
      rw [fwdDiff2_congr (fun p q _ hp _ hq => hcontr p q (by omega) (by omega))]
      rw [fwdDiff2_const_mul]
      dsimp only [K_val]
      congr 1
      -- Expand `fwdDiff2 (t - 2) (Lt - 2)` on `polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q)`:
      -- Notice `fwdDiff^[t - 2] (fun p => f (p + 1) - f p) 0 = fwdDiff^[t - 1] f 0`!
      have hinner : ∀ p : ℕ,
          fwdDiff^[Lt - 2] (fun q => ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q) : ℚ) : ℝ)) 0 =
          ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) *
            (Polynomial.C (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) *
              Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t))) : ℚ) : ℝ) := by
        intro p
        rw [fwdDiff_iter_eq]
        have hsum_q :
            ∑ j ∈ Finset.range ((Lt - 2) + 1),
              (-1 : ℝ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℝ) *
                ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt (0 + j)) : ℚ) : ℝ) =
            ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) *
              ∑ j ∈ Finset.range ((Lt - 2) + 1),
                Polynomial.C ((-1 : ℚ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℚ)) * bernsteinB Lt j) : ℚ) : ℝ) := by
          rw [Finset.mul_sum, polyInt01_sum]
          push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          have hrew_j : (fOrderStat t (p + 1) - fOrderStat t p) *
              (Polynomial.C ((-1 : ℚ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℚ)) * bernsteinB Lt j) =
              Polynomial.C ((-1 : ℚ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℚ)) *
                ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt j) := by ring
          rw [zero_add, hrew_j, polyInt01_C_mul]
          push_cast; ring
        rw [hsum_q]
        have hrodB := fwdDiff_iter_bernsteinB_rodrigues (t - 1)
        have h1 : Lt - 2 = t - 1 := by omega
        have h2 : (t - 1) + 2 = Lt := by omega
        have h3 : (t - 1) + 1 = t := by omega
        rw [h1, ← h2]
        rw [hrodB, h3, show (t - 1) + 2 = t + 1 by omega]
      unfold fwdDiff2
      rw [show (fun p => fwdDiff^[Lt - 2] (fun q =>
            ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * bernsteinB Lt q) : ℚ) : ℝ)) 0) =
          fun p =>
            ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) *
              (Polynomial.C (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) *
                Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t))) : ℚ) : ℝ)
        from funext hinner]
      set Q : Polynomial ℚ := Polynomial.C (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) *
        Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t)
      have hstep_f : (fun p => ((polyInt01 ((fOrderStat t (p + 1) - fOrderStat t p) * Q) : ℚ) : ℝ)) =
          fwdDiff (fun p => ((polyInt01 (fOrderStat t p * Q) : ℚ) : ℝ)) := by
        ext p; dsimp only [fwdDiff]
        rw [sub_mul, polyInt01_sub]; push_cast; rfl
      rw [hstep_f, ← Function.iterate_succ_apply, show (t - 2).succ = t - 1 by omega, fwdDiff_iter_eq]
      have hsum_p :
          ∑ p ∈ Finset.range ((t - 1) + 1),
            (-1 : ℝ) ^ ((t - 1) - p) * (((t - 1).choose p : ℕ) : ℝ) *
              ((polyInt01 (fOrderStat t (0 + p) * Q) : ℚ) : ℝ) =
          ((polyInt01 ((∑ p ∈ Finset.range t,
              Polynomial.C ((-1 : ℚ) ^ (t - 1 - p) * (((t - 1).choose p : ℕ) : ℚ)) * fOrderStat t p) * Q) : ℚ) : ℝ) := by
        rw [show (t - 1) + 1 = t by omega, Finset.sum_mul, polyInt01_sum]
        push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        have hrew : Polynomial.C ((-1 : ℚ) ^ (t - 1 - p) * (((t - 1).choose p : ℕ) : ℚ)) * fOrderStat t p * Q =
            Polynomial.C ((-1 : ℚ) ^ (t - 1 - p) * (((t - 1).choose p : ℕ) : ℚ)) * (fOrderStat t p * Q) := by ring
        rw [zero_add, hrew, polyInt01_C_mul]; push_cast; ring
      rw [hsum_p, fwdDiff_iter_fOrderStat_eq_shiftLeg t (by omega)]
    -- Prove `K_val ≠ 0` using `polyInt01_rodrigues_general`!
    have hK_ne : K_val ≠ 0 := by
      dsimp only [K_val]
      have hint_ne : polyInt01 ((Polynomial.C (t : ℚ) * shiftLeg (t - 1)) *
          (Polynomial.C (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) *
            Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t))) ≠ 0 := by
        have hrew :
            (Polynomial.C (t : ℚ) * shiftLeg (t - 1)) *
            (Polynomial.C (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) *
              Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t)) =
            Polynomial.C ((t : ℚ) * (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ))) *
              (Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t) * shiftLeg (t - 1)) := by
          rw [map_mul]; ring
        rw [hrew, polyInt01_C_mul, polyInt01_rodrigues_general (t - 1) t t (by omega) (by omega) (shiftLeg (t - 1))]
        rw [iterate_derivative_eq_C_of_natDegree (t - 1) (shiftLeg (t - 1)) (shiftLeg_natDegree (t - 1))]
        have hrew2 :
            Polynomial.X ^ t * (Polynomial.X - 1) ^ t *
              (Polynomial.C (((t - 1).factorial : ℕ) : ℚ) * Polynomial.C (shiftLeg (t - 1)).leadingCoeff) =
            Polynomial.C ((-1 : ℚ) ^ t * (((t - 1).factorial : ℕ) : ℚ) * (shiftLeg (t - 1)).leadingCoeff) *
              (Polynomial.X ^ t * (1 - Polynomial.X) ^ t) := by
          have hs : (Polynomial.X - 1 : Polynomial ℚ) ^ t = Polynomial.C ((-1 : ℚ) ^ t) * (1 - Polynomial.X) ^ t := by
            have : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * (1 - Polynomial.X) := by simp
            rw [this, mul_pow, ← map_pow]
          rw [hs]; simp only [map_mul]; ring
        rw [hrew2, polyInt01_C_mul, polyInt01_beta]
        have hlc_ne : (shiftLeg (t - 1)).leadingCoeff ≠ 0 := by
          rw [shiftLeg_leadingCoeff]
          exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        have hfact_ne : ((t.factorial : ℕ) : ℚ) ≠ 0 := by positivity
        have h1 : (t : ℚ) * (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) ≠ 0 := by
          apply mul_ne_zero (by positivity)
          exact div_ne_zero (neg_ne_zero.mpr (by positivity)) hfact_ne
        have h2 : (-1 : ℚ) ^ (t - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h3 : (-1 : ℚ) ^ t * (((t - 1).factorial : ℕ) : ℚ) * (shiftLeg (t - 1)).leadingCoeff ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) hlc_ne
        have h4 : (((t.factorial * t.factorial : ℕ) : ℚ)) / (((t + t + 1).factorial : ℕ) : ℚ) ≠ 0 := by
          positivity
        exact mul_ne_zero h1 (mul_ne_zero h2 (mul_ne_zero h3 h4))
      have hint_neR : ((polyInt01 ((Polynomial.C (t : ℚ) * shiftLeg (t - 1)) *
          (Polynomial.C (-((t + 1 : ℕ) : ℚ) / ((t.factorial : ℕ) : ℚ)) *
            Polynomial.derivative^[t - 1] (Polynomial.X ^ t * (Polynomial.X - 1) ^ t))) : ℚ) : ℝ) ≠ 0 :=
        Rat.cast_ne_zero.mpr hint_ne
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hLW_pos)) hint_neR
    -- Every term in `hLHS` is `K_val * diffBlockMult ≥ 0`, with `(A0, B0)` strictly positive!
    have hfactor :
        (∑ A : Fin L.length, ∑ B : Fin L.length,
          if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
            fwdDiff2 (t - 2) (Lt - 2) (blockPairContrast L hsum F A B) 0 0 *
              (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ)
          else 0) =
        K_val * ∑ A : Fin L.length, ∑ B : Fin L.length,
          if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
            (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ)
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      split_ifs with h
      · rw [hK_eq A B h.1 h.2.1 h.2.2]
      · ring
    rw [hfactor] at hLHS
    have hdm_sum_pos : 0 < ∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
          (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ)
        else 0 := by
      have hterm0 : 0 < (if A0 ≠ B0 ∧ L[A0.val] = t ∧ L[B0.val] = Lt then
          (diffBlockMult L hsum A0 B0 (t - 2) (Lt - 2) : ℝ) else 0) := by
        rw [ite_eq_left ⟨hA0B0, hLA0, hLB0⟩]
        exact_mod_cast diffBlockMult_pos L hsum A0 B0 hA0B0 (by omega) (by omega)
      calc (0 : ℝ) < _ := hterm0
        _ ≤ ∑ B : Fin L.length, if A0 ≠ B ∧ L[A0.val] = t ∧ L[B.val] = Lt then
              (diffBlockMult L hsum A0 B (t - 2) (Lt - 2) : ℝ) else 0 :=
            Finset.single_le_sum (f := fun B : Fin L.length =>
              if A0 ≠ B ∧ L[A0.val] = t ∧ L[B.val] = Lt then
                (diffBlockMult L hsum A0 B (t - 2) (Lt - 2) : ℝ) else 0)
              (fun B _ => by split_ifs <;> positivity) (Finset.mem_univ B0)
        _ ≤ _ :=
            Finset.single_le_sum (f := fun A : Fin L.length =>
              ∑ B : Fin L.length, if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
                (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ) else 0)
              (fun A _ => Finset.sum_nonneg fun B _ => by split_ifs <;> positivity)
              (Finset.mem_univ A0)
    exact (mul_ne_zero hK_ne (ne_of_gt hdm_sum_pos)) hLHS

lemma prop_mixed_part2_lt_case1 {n : ℕ} (lam gam : Nat.Partition n)
    (hlam : IsMixed lam) (hgam : IsMixed gam)
    (h1 : part1 lam = part1 gam) (h2lt : part2 lam < part2 gam)
    (hcase2 : part1 gam ≠ part2 gam + 1) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  rcases (isMixed_iff_parts lam).mp hlam with ⟨hp1_l, hp2_l⟩
  rcases (isMixed_iff_parts gam).mp hgam with ⟨hp1_g, hp2_g⟩
  set Lt := part1 gam
  set t := part2 gam
  have ht3 : 3 ≤ t := by omega
  let L := sortedParts gam
  let hsum := sortedParts_sum gam
  have hparts : ∃ tail, L = Lt :: t :: tail := by
    dsimp only [L]
    cases hL : sortedParts gam with
    | nil => simp [t, part2, hL] at hp2_g
    | cons a rest =>
        cases rest with
        | nil => simp [t, part2, hL] at hp2_g
        | cons b tail => refine ⟨tail, ?_⟩; simp [Lt, t, part1, part2, hL]
  rcases hparts with ⟨tail, htail⟩
  have htail_sp : sortedParts gam = Lt :: t :: tail := htail
  have htL : t ≤ Lt := by
    have hpw := sortedParts_pairwise gam
    rw [htail_sp] at hpw
    exact List.rel_of_pairwise_cons hpw (List.mem_cons_self ..)
  have hsum_ge : Lt + t ≤ n := by
    have hs : L.sum = n := hsum; rw [htail] at hs; simp only [List.sum_cons] at hs; omega
  have hlen2 : 2 ≤ L.length := by rw [htail]; simp
  let B0 : Fin L.length := ⟨0, by omega⟩
  let A0 : Fin L.length := ⟨1, by omega⟩
  have hA0B0 : A0 ≠ B0 := by intro h; have := congrArg Fin.val h; dsimp [A0, B0] at this; omega
  have hLA0 : L[A0.val] = t := by simp [A0, htail]
  have hLB0 : L[B0.val] = Lt := by simp [B0, htail]
  have hLW_pos : (0 : ℝ) < (Fintype.card (LabeledWord L hsum) : ℝ) := by
    have hcard := card_labeledWord_mul_prod_fact L hsum
    have hpos : 0 < Fintype.card (LabeledWord L hsum) := by
      by_contra h0; push Not at h0
      rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hcard
      exact Nat.factorial_ne_zero _ hcard.symm
    exact_mod_cast hpos
  · -- Case 1: `Lt = t` (set `l = 1`) or `Lt ≥ t + 2` (set `l = Lt - t - 1`), use `zPowVec n l` on `V^+`!
    refine noncomm_ord_and_complex_of_pair (eps := 1) (by norm_num) lam gam ?_
    intro hcomm
    let l : ℕ := if Lt = t then 1 else Lt - t - 1
    have hl1 : 1 ≤ l := by dsimp only [l]; split_ifs <;> omega
    have hl_le : l + 2 ≤ part1 lam := by dsimp only [l]; split_ifs <;> omega
    have hz_mem : zPowVec n l ∈ LinearMap.range (K_op n 1 (by norm_num) lam) :=
      zPowVec_mem_range_K_op lam l hl_le
    have hAgz : A_op n 1 (by norm_num) gam (zPowVec n l) ∈ LinearMap.range (K_op n 1 (by norm_num) lam) :=
      mem_range_K_op_of_comm (by norm_num) hcomm hz_mem
    have hzero : fwdDiff2 (t - 2) (Lt - 2) (H_grid (A_op n 1 (by norm_num) gam (zPowVec n l))) 0 0 = 0 :=
      fwdDiff2_H_grid_eq_zero_of_mem_range (by norm_num) lam hp2_l hAgz (t - 2) (Lt - 2) (by omega) (by omega)
    have hLHS : (D_factor gam : ℝ) * fwdDiff2 (t - 2) (Lt - 2) (H_grid (A_op n 1 (by norm_num) gam (zPowVec n l))) 0 0 = 0 := by
      rw [hzero, mul_zero]
    rw [fwdDiff2_H_grid_A_op_top (by norm_num) gam (zPowVec n l) rfl rfl ht3 htL
      (fun A p r => blockPairContrast_zPowVec_same L hsum l A p r)] at hLHS
    let F : Fin n → Fin n → ℝ := fun a b =>
      ∑ s : LabeledWord L hsum, pairExt 1 (zPowVec n l) (s.1 a) (s.1 b)
    let Rt : Polynomial ℚ := Polynomial.derivative^[t - 2] (Polynomial.X ^ (t - 1) * (Polynomial.X - 1) ^ (t - 1))
    let RL : Polynomial ℚ := Polynomial.derivative^[Lt - 2] (Polynomial.X ^ (Lt - 1) * (Polynomial.X - 1) ^ (Lt - 1))
    let ct : ℚ := -((t : ℕ) : ℚ) / (((t - 1).factorial : ℕ) : ℚ)
    let cL : ℚ := -((Lt : ℕ) : ℚ) / (((Lt - 1).factorial : ℕ) : ℚ)
    let K_val : ℝ := -(Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
      ((polyInt01 (Polynomial.X ^ (l - 1) * (Polynomial.C ct * Rt) * (Polynomial.C cL * RL)) : ℚ) : ℝ)
    have hK_eq : ∀ A B : Fin L.length, A ≠ B → L[A.val] = t → L[B.val] = Lt →
        fwdDiff2 (t - 2) (Lt - 2) (blockPairContrast L hsum F A B) 0 0 = K_val := by
      intro A B hAB hLA hLB
      have hcontr : ∀ p q : ℕ, p + 1 < t → q + 1 < Lt →
          blockPairContrast L hsum F A B p q =
          -(Fintype.card (LabeledWord L hsum) : ℝ) * (l : ℝ) *
            ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t p * bernsteinB Lt q) : ℚ) : ℝ) := by
        intro p q hp hq
        have h := blockPairContrast_zPowVec_diff L hsum l hl1 A B hAB (by omega) (by omega) p q (by omega) (by omega)
        rwa [hLA, hLB] at h
      rw [fwdDiff2_congr (fun p q _ hp _ hq => hcontr p q (by omega) (by omega)), fwdDiff2_const_mul]
      dsimp only [K_val]; congr 1
      have hinner : ∀ p : ℕ,
          fwdDiff^[Lt - 2] (fun q => ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t p * bernsteinB Lt q) : ℚ) : ℝ)) 0 =
          ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t p * (Polynomial.C cL * RL)) : ℚ) : ℝ) := by
        intro p
        rw [fwdDiff_iter_eq]
        have hsum_q :
            ∑ j ∈ Finset.range ((Lt - 2) + 1),
              (-1 : ℝ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℝ) *
                ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t p * bernsteinB Lt (0 + j)) : ℚ) : ℝ) =
            ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t p *
              ∑ j ∈ Finset.range ((Lt - 2) + 1),
                Polynomial.C ((-1 : ℚ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℚ)) * bernsteinB Lt j) : ℚ) : ℝ) := by
          rw [Finset.mul_sum, polyInt01_sum]
          push_cast; refine Finset.sum_congr rfl fun j _ => ?_
          have hrew_j : Polynomial.X ^ (l - 1) * bernsteinB t p *
              (Polynomial.C ((-1 : ℚ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℚ)) * bernsteinB Lt j) =
              Polynomial.C ((-1 : ℚ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℚ)) *
                (Polynomial.X ^ (l - 1) * bernsteinB t p * bernsteinB Lt j) := by ring
          rw [zero_add, hrew_j, polyInt01_C_mul]
          push_cast; ring
        rw [hsum_q]
        have h1 : (Lt - 2) + 2 = Lt := by omega
        have h2 : (Lt - 2) + 1 = Lt - 1 := by omega
        have hrodL' :
            (∑ j ∈ Finset.range ((Lt - 2) + 1),
              Polynomial.C ((-1 : ℚ) ^ ((Lt - 2) - j) * (((Lt - 2).choose j : ℕ) : ℚ)) * bernsteinB Lt j) =
            Polynomial.C cL * RL := by
          have h := fwdDiff_iter_bernsteinB_rodrigues (Lt - 2)
          rw [h1, h2] at h
          rw [h2]; exact h
        rw [hrodL']
      unfold fwdDiff2
      rw [show (fun p => fwdDiff^[Lt - 2] (fun q =>
            ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t p * bernsteinB Lt q) : ℚ) : ℝ)) 0) =
          fun p => ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t p * (Polynomial.C cL * RL)) : ℚ) : ℝ)
        from funext hinner]
      rw [fwdDiff_iter_eq]
      have hsum_p :
          ∑ p ∈ Finset.range ((t - 2) + 1),
            (-1 : ℝ) ^ ((t - 2) - p) * (((t - 2).choose p : ℕ) : ℝ) *
              ((polyInt01 (Polynomial.X ^ (l - 1) * bernsteinB t (0 + p) * (Polynomial.C cL * RL)) : ℚ) : ℝ) =
          ((polyInt01 (Polynomial.X ^ (l - 1) *
            (∑ p ∈ Finset.range ((t - 2) + 1),
              Polynomial.C ((-1 : ℚ) ^ ((t - 2) - p) * (((t - 2).choose p : ℕ) : ℚ)) * bernsteinB t p) *
            (Polynomial.C cL * RL)) : ℚ) : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul, polyInt01_sum]
        push_cast; refine Finset.sum_congr rfl fun p _ => ?_
        have hrew : Polynomial.X ^ (l - 1) *
            (Polynomial.C ((-1 : ℚ) ^ ((t - 2) - p) * (((t - 2).choose p : ℕ) : ℚ)) * bernsteinB t p) *
            (Polynomial.C cL * RL) =
            Polynomial.C ((-1 : ℚ) ^ ((t - 2) - p) * (((t - 2).choose p : ℕ) : ℚ)) *
            (Polynomial.X ^ (l - 1) * bernsteinB t p * (Polynomial.C cL * RL)) := by ring
        rw [zero_add, hrew, polyInt01_C_mul]; push_cast; ring
      rw [hsum_p]
      have h1 : (t - 2) + 2 = t := by omega
      have h2 : (t - 2) + 1 = t - 1 := by omega
      have hrodt' :
          (∑ p ∈ Finset.range ((t - 2) + 1),
            Polynomial.C ((-1 : ℚ) ^ ((t - 2) - p) * (((t - 2).choose p : ℕ) : ℚ)) * bernsteinB t p) =
          Polynomial.C ct * Rt := by
        have h := fwdDiff_iter_bernsteinB_rodrigues (t - 2)
        rw [h1, h2] at h
        rw [h2]; exact h
      rw [hrodt']
    -- Show `K_val ≠ 0`!
    have hK_ne : K_val ≠ 0 := by
      dsimp only [K_val]
      have hct_ne : ct ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
      have hcL_ne : cL ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
      have hint_ne : polyInt01 (Polynomial.X ^ (l - 1) * (Polynomial.C ct * Rt) * (Polynomial.C cL * RL)) ≠ 0 := by
        have hrew : Polynomial.X ^ (l - 1) * (Polynomial.C ct * Rt) * (Polynomial.C cL * RL) =
            Polynomial.C (ct * cL) * (RL * (Polynomial.X ^ (l - 1) * Rt)) := by
          rw [map_mul]; ring
        rw [hrew, polyInt01_C_mul]
        apply mul_ne_zero (mul_ne_zero hct_ne hcL_ne)
        have ht1 : (t - 2) + 1 = t - 1 := by omega
        have hRt_info : Rt.natDegree = t ∧ Rt ≠ 0 := by
          have h := rodrigues_shift_deg (t - 2)
          rw [ht1] at h
          exact ⟨by dsimp only [Rt]; rw [h.1]; omega, h.2⟩
        by_cases hEq : Lt = t
        · -- Subcase 1a: `Lt = t`, `l = 1`, integrand is `Rt * Rt`, positive by `polyInt01_sq_pos`!
          have hl_eq : l = 1 := by dsimp only [l]; rw [ite_eq_left hEq]
          have hRL_eq : RL = Rt := by dsimp only [RL, Rt]; rw [hEq]
          rw [hl_eq, hRL_eq, Nat.sub_self, pow_zero, one_mul]
          exact ne_of_gt (polyInt01_sq_pos hRt_info.2)
        · -- Subcase 1b: `Lt ≥ t + 2`, `l = Lt - t - 1`, `G = X^(l - 1) * Rt` has exact degree `Lt - 2`!
          have hl_eq : l = Lt - t - 1 := by dsimp only [l]; rw [ite_eq_right hEq]
          have hLt_ge : t + 2 ≤ Lt := by omega
          dsimp only [RL]
          rw [polyInt01_rodrigues_general (Lt - 2) (Lt - 1) (Lt - 1) (by omega) (by omega) (Polynomial.X ^ (l - 1) * Rt)]
          have hRt_deg : Rt.natDegree = t := hRt_info.1
          have hRt_ne : Rt ≠ 0 := hRt_info.2
          have hG_deg : (Polynomial.X ^ (l - 1) * Rt).natDegree = Lt - 2 := by
            rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow (l - 1)).ne_zero hRt_ne,
                Polynomial.natDegree_X_pow, hRt_deg]
            omega
          have hG_ne : Polynomial.X ^ (l - 1) * Rt ≠ 0 :=
            mul_ne_zero (Polynomial.monic_X_pow (l - 1)).ne_zero hRt_ne
          rw [iterate_derivative_eq_C_of_natDegree (Lt - 2) _ hG_deg]
          have hrew2 :
              Polynomial.X ^ (Lt - 1) * (Polynomial.X - 1) ^ (Lt - 1) *
                (Polynomial.C (((Lt - 2).factorial : ℕ) : ℚ) * Polynomial.C (Polynomial.X ^ (l - 1) * Rt).leadingCoeff) =
              Polynomial.C ((-1 : ℚ) ^ (Lt - 1) * (((Lt - 2).factorial : ℕ) : ℚ) *
                (Polynomial.X ^ (l - 1) * Rt).leadingCoeff) *
                (Polynomial.X ^ (Lt - 1) * (1 - Polynomial.X) ^ (Lt - 1)) := by
            have hs : (Polynomial.X - 1 : Polynomial ℚ) ^ (Lt - 1) =
                Polynomial.C ((-1 : ℚ) ^ (Lt - 1)) * (1 - Polynomial.X) ^ (Lt - 1) := by
              have : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * (1 - Polynomial.X) := by simp
              rw [this, mul_pow, ← map_pow]
            rw [hs]; simp only [map_mul]; ring
          rw [hrew2, polyInt01_C_mul, polyInt01_beta]
          have h1 : (-1 : ℚ) ^ (Lt - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
          have h2 : (-1 : ℚ) ^ (Lt - 1) * (((Lt - 2).factorial : ℕ) : ℚ) *
              (Polynomial.X ^ (l - 1) * Rt).leadingCoeff ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
              (Polynomial.leadingCoeff_ne_zero.mpr hG_ne)
          have h3 : ((((Lt - 1).factorial * (Lt - 1).factorial : ℕ) : ℚ)) /
              ((((Lt - 1) + (Lt - 1) + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
          exact mul_ne_zero h1 (mul_ne_zero h2 h3)
      have hint_neR : ((polyInt01 (Polynomial.X ^ (l - 1) * (Polynomial.C ct * Rt) * (Polynomial.C cL * RL)) : ℚ) : ℝ) ≠ 0 :=
        Rat.cast_ne_zero.mpr hint_ne
      have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hLW_pos)) hl_ne) hint_neR
    have hfactor :
        (∑ A : Fin L.length, ∑ B : Fin L.length,
          if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
            fwdDiff2 (t - 2) (Lt - 2) (blockPairContrast L hsum F A B) 0 0 *
              (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ)
          else 0) =
        K_val * ∑ A : Fin L.length, ∑ B : Fin L.length,
          if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
            (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ)
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      split_ifs with h
      · rw [hK_eq A B h.1 h.2.1 h.2.2]
      · ring
    rw [hfactor] at hLHS
    have hdm_sum_pos : 0 < ∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
          (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ)
        else 0 := by
      have hterm0 : 0 < (if A0 ≠ B0 ∧ L[A0.val] = t ∧ L[B0.val] = Lt then
          (diffBlockMult L hsum A0 B0 (t - 2) (Lt - 2) : ℝ) else 0) := by
        rw [ite_eq_left ⟨hA0B0, hLA0, hLB0⟩]
        exact_mod_cast diffBlockMult_pos L hsum A0 B0 hA0B0 (by omega) (by omega)
      calc (0 : ℝ) < _ := hterm0
        _ ≤ ∑ B : Fin L.length, if A0 ≠ B ∧ L[A0.val] = t ∧ L[B.val] = Lt then
              (diffBlockMult L hsum A0 B (t - 2) (Lt - 2) : ℝ) else 0 :=
            Finset.single_le_sum (f := fun B : Fin L.length =>
              if A0 ≠ B ∧ L[A0.val] = t ∧ L[B.val] = Lt then
                (diffBlockMult L hsum A0 B (t - 2) (Lt - 2) : ℝ) else 0)
              (fun B _ => by split_ifs <;> positivity) (Finset.mem_univ B0)
        _ ≤ _ :=
            Finset.single_le_sum (f := fun A : Fin L.length =>
              ∑ B : Fin L.length, if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
                (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ) else 0)
              (fun A _ => Finset.sum_nonneg fun B _ => by split_ifs <;> positivity)
              (Finset.mem_univ A0)
    exact (mul_ne_zero hK_ne (ne_of_gt hdm_sum_pos)) hLHS

lemma prop_mixed_part2_lt {n : ℕ} (lam gam : Nat.Partition n)
    (hlam : IsMixed lam) (hgam : IsMixed gam)
    (h1 : part1 lam = part1 gam) (h2lt : part2 lam < part2 gam) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  by_cases hcase2 : part1 gam = part2 gam + 1
  · exact prop_mixed_part2_lt_case2 lam gam hlam hgam h1 h2lt hcase2
  · exact prop_mixed_part2_lt_case1 lam gam hlam hgam h1 h2lt hcase2

/-- Symmetric wrapper: mixed partitions with `part1 lam = part1 gam` and `part2 lam ≠ part2 gam`
never commute. -/
theorem prop_mixed_part2_ne {n : ℕ} (lam gam : Nat.Partition n)
    (hlam : IsMixed lam) (hgam : IsMixed gam)
    (h1 : part1 lam = part1 gam) (h2 : part2 lam ≠ part2 gam) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · exact prop_mixed_part2_lt lam gam hlam hgam h1 hlt
  · have h := prop_mixed_part2_lt gam lam hgam hlam h1.symm hgt
    exact ⟨Ne.symm h.1, Ne.symm h.2⟩

end RSWShuffling
