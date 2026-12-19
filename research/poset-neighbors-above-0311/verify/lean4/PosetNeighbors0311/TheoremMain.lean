module

public import PosetNeighbors0311.PrefixSoundness
public import PosetNeighbors0311.DelayedGap
import PosetNeighbors0311.PrefixCerts1
import PosetNeighbors0311.PrefixCerts2
import PosetNeighbors0311.PrefixCerts3
import PosetNeighbors0311.PrefixCerts4
import PosetNeighbors0311.PrefixCerts5

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

/-!
# Proof of Theorem 1 (`thm_neighbor_gt_311`)

Every finite nonchain poset `P` and every expected-rank nondecreasing ordering `σ` satisfy
`neighborBalance P σ > 311 / 1000`.

Follows Section 6 of the paper verbatim:
1. Strip unique minima (`reduce_no_unique_min`) and pad with a 10-element top chain
   (`OrdSum Q (Fin 10)`), preserving `neighborBalance`, `IsExpectedRankOrder`, and `≥ 2` minima.
2. Elementary opening bounds (`1` minimal, `h_2 ≥ 2`, `2` minimal ⇒ `¬ (2 < 3)`).
3. Step 1 (rows 1–17 + `lem_delayed_min_nonmin` + `lem_delayed_next` + `lem_deletion_min`):
   `1, 2` are the sole minima, `p_3 = 1`, `h_1 < 1.452`, and `x ≻ 2 ⇒ Pr(x ◁ 1) < 0.097`.
4. Step 2 (rows 18–59 + row 11 + `lem_delayed_B_zero` + `lem_delayed_B_097` + `lem_delayed_next`):
   `p_4 = 1`, `(p_5, p_6) = (7, 7)`.
5. Step 3 (rows 60–63 + `lem_delayed_B_097` + `lem_delayed_B_150` + `lem_delayed_next`):
   contradiction with `prop_disp_lt_975`.
-/

section Helpers

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Pad a poset `Q` on top with a `10`-element chain `Fin 10`, preserving `IsExpectedRankOrder`,
    `neighborBalance`, nonchain property, and having no unique minimum. -/
private lemma pad_top_chain10 {Q : Type} [Fintype Q] [PartialOrder Q]
    (hnc : IsNonchain Q) (hno : ∀ m : Q, ¬ ∀ x : Q, m ≤ x)
    {τ : Fin (Fintype.card Q) ≃ Q} (hord : IsExpectedRankOrder Q τ)
    (hnb : neighborBalance Q τ ≤ qCut) :
    ∃ (R : Type) (_ : Fintype R) (_ : PartialOrder R) (σ : Fin (Fintype.card R) ≃ R),
      12 ≤ Fintype.card R ∧
      IsNonchain R ∧
      (∀ m : R, ¬ ∀ x : R, m ≤ x) ∧
      IsExpectedRankOrder R σ ∧
      neighborBalance R σ = neighborBalance Q τ := by
  let R := OrdSum Q (Fin 10)
  have hcardR : Fintype.card R = Fintype.card Q + 10 := by
    rw [card_ordSum, Fintype.card_fin]
  have hQ_ge2 : 2 ≤ Fintype.card Q := by
    rcases hnc with ⟨x, y, hxy, hyx⟩
    have hne : x ≠ y := fun h => hxy (le_of_eq h)
    have h1 := Fintype.one_lt_card_iff.mpr ⟨x, y, hne⟩
    omega
  -- Chain ordering on `Fin 10` is identity:
  let τ2 : Fin (Fintype.card (Fin 10)) ≃ Fin 10 := finCongr (Fintype.card_fin 10)
  have hord2 : IsExpectedRankOrder (Fin 10) τ2 := by
    intro i j hij
    -- On `Fin 10`, `expRank (Fin 10) k = k + 1`:
    have hexp_fin : ∀ k : Fin 10, expRank (Fin 10) k = ((k.val + 1 : ℕ) : ℝ) := by
      intro k
      unfold expRank
      have hconst : (fun f : LinExt (Fin 10) => (rank f k : ℝ)) = fun _ => ((k.val + 1 : ℕ) : ℝ) := by
        funext f
        have hfid : f.1 = finCongr (Fintype.card_fin 10).symm := by
          apply Equiv.ext
          -- Any strictly monotone bijection `Fin 10 ≃ Fin 10` is the identity!
          have hval : ∀ x : Fin 10, (f.1 x).val = x.val := by
            intro x
            have hge : ∀ n (hn : n < 10), n ≤ (f.1 ⟨n, hn⟩).val := by
              intro n; induction n with
              | zero => intro _; exact Nat.zero_le _
              | succ n ih =>
                intro hn
                have hlt := Fin.lt_def.mp (f.2 (show (⟨n, by omega⟩ : Fin 10) < ⟨n + 1, hn⟩ from
                  Fin.lt_def.mpr (Nat.lt_succ_self n)))
                have := ih (by omega); omega
            have hle : ∀ d (hd : d ≤ 9), (f.1 ⟨9 - d, by omega⟩).val ≤ 9 - d := by
              intro d; induction d with
              | zero => intro _; have := (f.1 ⟨9, by omega⟩).isLt; have hc : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10; omega
              | succ d ih =>
                intro hd
                have hlt := Fin.lt_def.mp (f.2 (show (⟨9 - (d + 1), by omega⟩ : Fin 10) < ⟨9 - d, by omega⟩ from
                  Fin.lt_def.mpr (by dsimp only; omega)))
                have := ih (by omega); omega
            have h1 := hge x.val x.isLt
            have h2 := hle (9 - x.val) (by omega)
            have hsub : 9 - (9 - x.val) = x.val := by have := x.isLt; omega
            have h2' : (f.1 ⟨x.val, x.isLt⟩).val ≤ x.val := by
              simpa [hsub] using h2
            change (f.1 x).val = x.val
            have hx_eq : (⟨x.val, x.isLt⟩ : Fin 10) = x := Fin.ext rfl
            rw [hx_eq] at h1 h2'
            omega
          intro x; apply Fin.ext; exact hval x
        unfold rank; rw [hfid]; simp
      rw [hconst, expect_const]
    have hfin1 : expRank (Fin 10) (τ2 i) = ((τ2 i).val + 1 : ℕ) := hexp_fin (τ2 i)
    have hfin2 : expRank (Fin 10) (τ2 j) = ((τ2 j).val + 1 : ℕ) := hexp_fin (τ2 j)
    change expRank (Fin 10) (τ2 i) ≤ expRank (Fin 10) (τ2 j)
    rw [hfin1, hfin2]
    have hle : (τ2 i).val ≤ (τ2 j).val := by
      simp only [τ2, finCongr_apply, Fin.val_cast]
      exact Fin.le_def.mp hij
    exact_mod_cast Nat.succ_le_succ hle
  have hnb2 : neighborBalance (Fin 10) τ2 = 0 := by
    unfold neighborBalance
    have hgt1 : 1 < Fintype.card (Fin 10) := by simp
    simp only [hgt1, ↓reduceDIte]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      unfold pairBalance
      have hlt : τ2 ⟨i.val, by omega⟩ < τ2 ⟨i.val + 1, by omega⟩ := by
        rw [Fin.lt_def]; simp [τ2]
      have hprob0 : probLt (Fin 10) (τ2 ⟨i.val + 1, by omega⟩) (τ2 ⟨i.val, by omega⟩) = 0 := by
        unfold probLt; rw [prob_eq_expect]
        have hz : (fun f : LinExt (Fin 10) =>
            if f.1 (τ2 ⟨i.val + 1, by omega⟩) < f.1 (τ2 ⟨i.val, by omega⟩) then (1 : ℝ) else 0) = fun _ => 0 := by
          funext f
          have := f.2 hlt
          simp [not_lt_of_gt this]
        rw [hz, expect_const]
      rw [hprob0]; exact min_le_right _ _
    · refine le_trans ?_ (Finset.le_sup' (fun i : Fin (Fintype.card (Fin 10) - 1) =>
          pairBalance (Fin 10) (τ2 ⟨i.val, by omega⟩) (τ2 ⟨i.val + 1, by omega⟩))
        (Finset.mem_univ ⟨0, by simp⟩))
      unfold pairBalance
      exact le_min (prob_nonneg _) (prob_nonneg _)
  let σ : Fin (Fintype.card R) ≃ R :=
    (finCongr hcardR).trans
      ((finSumFinEquiv.symm).trans
        ((Equiv.sumCongr τ ((finCongr (Fintype.card_fin 10).symm).trans τ2)).trans
          ⟨OrdSum.mk, OrdSum.val, fun _ => rfl, fun _ => rfl⟩))
  have hσ_inl : ∀ i : Fin (Fintype.card Q), σ ⟨i.val, by omega⟩ = OrdSum.mk (Sum.inl (τ i)) := fun i => by
    simp only [σ, Equiv.trans_apply, finCongr_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply]
    have h1 : finSumFinEquiv.symm (Fin.cast hcardR ⟨i.val, by omega⟩) = Sum.inl i := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext; simp [finSumFinEquiv]
    rw [h1]; rfl
  have hσ_inr : ∀ j : Fin 10, σ ⟨Fintype.card Q + j.val, by omega⟩ = OrdSum.mk (Sum.inr j) := fun j => by
    simp only [σ, Equiv.trans_apply, finCongr_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply]
    have h1 : finSumFinEquiv.symm (Fin.cast hcardR ⟨Fintype.card Q + j.val, by omega⟩) = Sum.inr j := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext; simp [finSumFinEquiv]
    rw [h1]; simp [τ2]
  have hordR : IsExpectedRankOrder R σ := by
    intro i j hij
    have hij' := Fin.le_def.mp hij
    by_cases hi : i.val < Fintype.card Q <;> by_cases hj : j.val < Fintype.card Q
    · have hsi : σ i = OrdSum.mk (Sum.inl (τ ⟨i.val, hi⟩)) := hσ_inl ⟨i.val, hi⟩
      have hsj : σ j = OrdSum.mk (Sum.inl (τ ⟨j.val, hj⟩)) := hσ_inl ⟨j.val, hj⟩
      change expRank R (σ i) ≤ expRank R (σ j)
      rw [hsi, hsj, expRank_ordSum_inl, expRank_ordSum_inl]
      exact hord (Fin.le_def.mpr hij')
    · have hsi : σ i = OrdSum.mk (Sum.inl (τ ⟨i.val, hi⟩)) := hσ_inl ⟨i.val, hi⟩
      have hj_sub : j.val - Fintype.card Q < 10 := by omega
      have hsj : σ j = OrdSum.mk (Sum.inr ⟨j.val - Fintype.card Q, hj_sub⟩) := by
        have hjeq : j = ⟨Fintype.card Q + (j.val - Fintype.card Q), by omega⟩ := Fin.ext (by dsimp only; omega)
        exact (congrArg σ hjeq).trans (hσ_inr ⟨j.val - Fintype.card Q, hj_sub⟩)
      change expRank R (σ i) ≤ expRank R (σ j)
      rw [hsi, hsj, expRank_ordSum_inl, expRank_ordSum_inr]
      have h1 : expRank Q (τ ⟨i.val, hi⟩) ≤ (Fintype.card Q : ℝ) := expRank_le_card _
      have h2 : (1 : ℝ) ≤ expRank (Fin 10) ⟨j.val - Fintype.card Q, hj_sub⟩ := expRank_ge_one _
      linarith
    · omega
    · have hi_sub : i.val - Fintype.card Q < 10 := by omega
      have hj_sub : j.val - Fintype.card Q < 10 := by omega
      have hsi : σ i = OrdSum.mk (Sum.inr ⟨i.val - Fintype.card Q, hi_sub⟩) := by
        have hieq : i = ⟨Fintype.card Q + (i.val - Fintype.card Q), by omega⟩ := Fin.ext (by dsimp only; omega)
        exact (congrArg σ hieq).trans (hσ_inr ⟨i.val - Fintype.card Q, hi_sub⟩)
      have hsj : σ j = OrdSum.mk (Sum.inr ⟨j.val - Fintype.card Q, hj_sub⟩) := by
        have hjeq : j = ⟨Fintype.card Q + (j.val - Fintype.card Q), by omega⟩ := Fin.ext (by dsimp only; omega)
        exact (congrArg σ hjeq).trans (hσ_inr ⟨j.val - Fintype.card Q, hj_sub⟩)
      change expRank R (σ i) ≤ expRank R (σ j)
      rw [hsi, hsj, expRank_ordSum_inr, expRank_ordSum_inr]
      have hmono := hord2 (show (⟨i.val - Fintype.card Q, by simp; omega⟩ : Fin (Fintype.card (Fin 10))) ≤
        ⟨j.val - Fintype.card Q, by simp; omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
      have h1 : τ2 ⟨i.val - Fintype.card Q, by simp; omega⟩ = ⟨i.val - Fintype.card Q, hi_sub⟩ := by
        ext; simp [τ2]
      have h2 : τ2 ⟨j.val - Fintype.card Q, by simp; omega⟩ = ⟨j.val - Fintype.card Q, hj_sub⟩ := by
        ext; simp [τ2]
      change expRank (Fin 10) (τ2 ⟨i.val - Fintype.card Q, by simp; omega⟩) ≤
        expRank (Fin 10) (τ2 ⟨j.val - Fintype.card Q, by simp; omega⟩) at hmono
      rw [h1, h2] at hmono
      linarith
  have hnbR : neighborBalance R σ = neighborBalance Q τ := by
    obtain ⟨σP, σQ, hordP, hordQ, hmax⟩ := neighborBalance_ordSum Q (Fin 10) σ hordR
    have hfin_id : ∀ {n : ℕ} (g : Fin n → Fin n), StrictMono g → ∀ i : Fin n, g i = i := fun {n} g hg => by
      have hge : ∀ k (hk : k < n), k ≤ (g ⟨k, hk⟩).val := by
        intro k; induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 : (g ⟨k, by omega⟩).val < (g ⟨k + 1, hk⟩).val :=
            Fin.lt_def.mp (hg (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Fin.lt_def.mpr (Nat.lt_succ_self k)))
          have h2 := ih (by omega); omega
      have hle : ∀ d (hd : d < n), (g ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d := by
        intro d; induction d with
        | zero => intro _; have := (g ⟨n - 1, by omega⟩).isLt; omega
        | succ d ih =>
          intro hd
          have h1 : (g ⟨n - 1 - (d + 1), by omega⟩).val < (g ⟨n - 1 - d, by omega⟩).val :=
            Fin.lt_def.mp (hg (show (⟨n - 1 - (d + 1), by omega⟩ : Fin n) < ⟨n - 1 - d, by omega⟩ from Fin.lt_def.mpr (by dsimp only; omega)))
          have h2 := ih (by omega); omega
      intro i
      apply Fin.ext
      have h1 := hge i.val i.isLt
      have h2 := hle (n - 1 - i.val) (by omega)
      have hsub : n - 1 - (n - 1 - i.val) = i.val := by omega
      have heq_i : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext hsub
      have hx_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
      rw [hx_eq] at h1; rw [heq_i, hsub] at h2; omega
    have hsmQ : StrictMono (fun i => expRank Q (τ i)) :=
      expRank_strictMono_of_le_third hord (le_trans hnb (by unfold qCut; norm_num))
    have hσP_eq : σP = τ := by
      have hmono : Monotone (fun i => τ.symm (σP i)) := fun i j hij => by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (hordP hij) (by simpa using hsmQ hlt)
      have hsm_bij : StrictMono (fun i => τ.symm (σP i)) :=
        hmono.strictMono_of_injective (τ.symm.injective.comp σP.injective)
      exact Equiv.ext fun i => by simpa using congrArg τ (hfin_id _ hsm_bij i)
    have hσQ_eq : σQ = τ2 := by
      have hexp_fin : ∀ k : Fin 10, expRank (Fin 10) k = ((k.val + 1 : ℕ) : ℝ) := fun k => by
        unfold expRank
        have hconst : (fun f : LinExt (Fin 10) => (rank f k : ℝ)) = fun _ => ((k.val + 1 : ℕ) : ℝ) := by
          funext f
          have hfid : f.1 = finCongr (Fintype.card_fin 10).symm := by
            apply Equiv.ext; intro x; apply Fin.ext
            have hg : StrictMono (fun i : Fin 10 => Fin.cast (Fintype.card_fin 10) (f.1 i)) :=
              fun a b hab => Fin.lt_def.mpr (Fin.lt_def.mp (f.2 hab))
            have h := congrArg Fin.val (hfin_id _ hg x)
            simpa using h
          unfold rank; rw [hfid]; simp
        rw [hconst, expect_const]
      have hsm2 : StrictMono (fun i => expRank (Fin 10) (τ2 i)) := fun i j hij => by
        change expRank (Fin 10) (τ2 i) < expRank (Fin 10) (τ2 j)
        rw [hexp_fin, hexp_fin]; exact_mod_cast Nat.succ_lt_succ (Fin.lt_def.mp hij)
      have hmono : Monotone (fun i => τ2.symm (σQ i)) := fun i j hij => by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (hordQ hij) (by simpa using hsm2 hlt)
      have hsm_bij : StrictMono (fun i => τ2.symm (σQ i)) :=
        hmono.strictMono_of_injective (τ2.symm.injective.comp σQ.injective)
      exact Equiv.ext fun i => by simpa using congrArg τ2 (hfin_id _ hsm_bij i)
    rw [hmax, hσP_eq, hσQ_eq, hnb2]
    have hnn : 0 ≤ neighborBalance Q τ := by
      unfold neighborBalance
      have hgt1 : 1 < Fintype.card Q := by omega
      simp only [hgt1, ↓reduceDIte]
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ⟨0, by omega⟩))
      exact le_min (prob_nonneg _) (prob_nonneg _)
    exact max_eq_left hnn
  have hncR : IsNonchain R := by
    rcases hnc with ⟨x, y, hxy, hyx⟩
    exact ⟨OrdSum.mk (Sum.inl x), OrdSum.mk (Sum.inl y), fun h => hxy h, fun h => hyx h⟩
  have hnoR : ∀ m : R, ¬ ∀ x : R, m ≤ x := by
    intro ⟨m⟩ hall
    cases m with
    | inl q =>
      exact hno q fun x => hall (OrdSum.mk (Sum.inl x))
    | inr k =>
      rcases hnc with ⟨x, _⟩
      exact hall (OrdSum.mk (Sum.inl x))
  exact ⟨R, inferInstance, inferInstance, σ, by omega, hncR, hnoR, hordR, hnbR⟩

/-- If `x` is minimal in `P`, then `Pr(rank f x = 1) ≤ Pr(x ◁ y)` for any `y ≠ x`. -/
private lemma prob_rank_one_le_probLt {x y : P} (hxy : x ≠ y) :
    prob P (fun f : LinExt P => rank f x = 1) ≤ probLt P x y := by
  classical
  unfold probLt
  rw [prob_eq_expect, prob_eq_expect]
  refine expect_mono fun f => ?_
  by_cases h1 : rank f x = 1
  · have hlt : f.1 x < f.1 y := by
      rw [← rank_lt_rank_iff]
      have hne : rank f x ≠ rank f y := fun heq => hxy ((rank_eq_rank_iff f x y).mp heq)
      have hpos := rank_pos f y
      omega
    simp [h1, hlt]
  · split_ifs <;> norm_num

/-- If `x` is minimal with `firstSlotProb P x ≤ qCut = 311/1000`, then `h_x ≥ 4 - 6 * qCut = 2.134`. -/
private lemma expRank_ge_of_min_firstSlot_le {x : P} (hmin : ∀ u : P, ¬ u < x)
    (ha : firstSlotProb P x ≤ qCut) :
    (4 - 6 * qCut : ℝ) ≤ expRank P x := by
  classical
  have hle : ∀ k : ℕ, prob P (fun f : LinExt P => rank f x = k) ≤ qCut := fun k =>
    le_trans (prob_rank_eq_le_firstSlotProb x k) ha
  have hpt : ∀ f : LinExt P,
      (4 : ℝ) - 3 * (if rank f x = 1 then (1 : ℝ) else 0) -
        2 * (if rank f x = 2 then (1 : ℝ) else 0) -
        1 * (if rank f x = 3 then (1 : ℝ) else 0) ≤ (rank f x : ℝ) := fun f => by
    have hpos := rank_pos f x
    by_cases h1 : rank f x = 1
    · simp only [h1, ↓reduceIte, Nat.cast_one]; norm_num
    · by_cases h2 : rank f x = 2
      · simp only [h2, ↓reduceIte, Nat.cast_ofNat]; norm_num
      · by_cases h3 : rank f x = 3
        · simp only [h3, ↓reduceIte, Nat.cast_ofNat]; norm_num
        · have hge4 : (4 : ℝ) ≤ (rank f x : ℝ) := by exact_mod_cast (show 4 ≤ rank f x by omega)
          simp only [h1, h2, h3, ↓reduceIte]; linarith
  have hexp := expect_mono hpt
  rw [expect_sub, expect_sub, expect_sub, expect_const,
    expect_mul_left, expect_mul_left, expect_mul_left,
    ← prob_eq_expect, ← prob_eq_expect, ← prob_eq_expect] at hexp
  have h1 := hle 1
  have h2 := hle 2
  have h3 := hle 3
  have _ := hmin
  unfold expRank; linarith

/-- Deleting minimal `u` when `u, v` are the sole minima of `P` gives `Pr_P(x ◁ v) ≤ q^2`
    for any `x > u` provided `Pr_P(u ◁ v) ≤ q`. -/
private lemma probLt_le_sq_of_sole_minima {u v x : P}
    (hu_min : ∀ z : P, ¬ z < u) (hv_min : ∀ z : P, ¬ z < v)
    (hsole : ∀ z : P, (∀ w : P, ¬ w < z) → z = u ∨ z = v)
    (huv : u ≠ v) (hux : u < x) (hq : probLt P u v ≤ qCut) :
    probLt P x v ≤ qCut ^ 2 := by
  classical
  have hxv : x ≠ v := fun h => hv_min u (h ▸ hux)
  have hxu : x ≠ u := ne_of_gt hux
  let P' := { z : P // z ≠ u }
  have hvu' : v ≠ u := huv.symm
  -- Bijection `{f : LinExt P | rank f u = 1} ≃ LinExt P'` (scoped so `toP', ofP', eDel` stay hidden)!
  have hcounts :
      (Finset.univ.filter fun f : LinExt P => rank f u = 1).card = linExtCard P' ∧
      (Finset.univ.filter fun f : LinExt P => f.1 x < f.1 v).card ≤
        (Finset.univ.filter fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1).card := by
    have hcard : Fintype.card P' + 1 = Fintype.card P := card_subtype_ne u
    have hto_val : ∀ (f : { f : LinExt P // rank f u = 1 }) (z : P'),
        0 < (f.1.1 z.1).val := fun f z => by
      have hf0 : (f.1.1 u).val = 0 := by have := f.2; unfold rank at this; omega
      have hne : (f.1.1 z.1).val ≠ 0 := fun h => z.2 (f.1.1.injective (Fin.ext (by omega)))
      omega
    let gFun (f : { f : LinExt P // rank f u = 1 }) (z : P') : Fin (Fintype.card P') :=
      ⟨(f.1.1 z.1).val - 1, by have := (f.1.1 z.1).isLt; have := hto_val f z; omega⟩
    have gInj (f : { f : LinExt P // rank f u = 1 }) : Function.Injective (gFun f) := fun z1 z2 h => by
      have h1 := congrArg Fin.val h; dsimp only [gFun] at h1
      have hp1 := hto_val f z1; have hp2 := hto_val f z2
      exact Subtype.ext (f.1.1.injective (Fin.ext (by omega)))
    have gBij (f : { f : LinExt P // rank f u = 1 }) : Function.Bijective (gFun f) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨gInj f, by rw [Fintype.card_fin]⟩
    let toP' (f : { f : LinExt P // rank f u = 1 }) : LinExt P' :=
      ⟨Equiv.ofBijective (gFun f) (gBij f),
       fun z1 z2 hlt => by
         rw [Fin.lt_def, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
         dsimp only [gFun]
         have hf := Fin.lt_def.mp (f.1.2 hlt); have hp1 := hto_val f z1; have hp2 := hto_val f z2; omega⟩
    have htoP'_apply : ∀ f z, ((toP' f).1 z).val = (f.1.1 z.1).val - 1 := fun f z => by
      dsimp only [toP']
      rw [Equiv.ofBijective_apply]
    let fFun (g : LinExt P') (z : P) : Fin (Fintype.card P) :=
      if h : z = u then ⟨0, by omega⟩ else ⟨(g.1 ⟨z, h⟩).val + 1, by have := (g.1 ⟨z, h⟩).isLt; omega⟩
    have fInj (g : LinExt P') : Function.Injective (fFun g) := fun z1 z2 h => by
      have hv := congrArg Fin.val h; dsimp only [fFun] at hv
      by_cases h1 : z1 = u <;> by_cases h2 : z2 = u
      · rw [h1, h2]
      · simp [h1, h2] at hv
      · simp [h1, h2] at hv
      · simp only [h1, h2, ↓reduceDIte] at hv
        exact congrArg Subtype.val (g.1.injective (Fin.ext (Nat.succ.inj hv)))
    have fBij (g : LinExt P') : Function.Bijective (fFun g) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨fInj g, by rw [Fintype.card_fin]⟩
    let ofP' (g : LinExt P') : { f : LinExt P // rank f u = 1 } :=
      ⟨⟨Equiv.ofBijective (fFun g) (fBij g),
        fun z1 z2 hlt => by
          rw [Fin.lt_def, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
          by_cases h1 : z1 = u
          · have h2 : z2 ≠ u := fun h => by rw [h1, h] at hlt; exact lt_irrefl _ hlt
            simp only [fFun, h1, h2, ↓reduceDIte]; exact Nat.succ_pos _
          · by_cases h2 : z2 = u
            · rw [h2] at hlt; exact (hu_min z1 hlt).elim
            · simp only [fFun, h1, h2, ↓reduceDIte]
              exact Nat.succ_lt_succ (Fin.lt_def.mp (g.2 (show (⟨z1, h1⟩ : P') < ⟨z2, h2⟩ from hlt)))⟩,
       by unfold rank; dsimp only; rw [Equiv.ofBijective_apply]; simp [fFun]⟩
    have hofP'_apply : ∀ g z, ((ofP' g).1.1 z).val = (fFun g z).val := fun g z => by
      dsimp only [ofP']
      rw [Equiv.ofBijective_apply]
    let eDel : { f : LinExt P // rank f u = 1 } ≃ LinExt P' :=
      { toFun := toP', invFun := ofP'
        left_inv := fun f => by
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro z; apply Fin.ext
          rw [hofP'_apply]
          by_cases hz : z = u
          · subst hz; simp only [fFun, ↓reduceDIte]
            have := f.2; unfold rank at this; omega
          · simp only [fFun, hz, ↓reduceDIte]
            rw [htoP'_apply]
            have hp : 0 < (f.1.1 z).val := hto_val f ⟨z, hz⟩
            exact Nat.sub_add_cancel hp
        right_inv := fun g => by
          apply Subtype.ext; apply Equiv.ext; intro z; apply Fin.ext
          rw [htoP'_apply, hofP'_apply]
          simp [fFun, z.2] }
    have hcard_u1 : (Finset.univ.filter fun f : LinExt P => rank f u = 1).card = linExtCard P' := by
      rw [← Fintype.card_subtype]; exact Fintype.card_congr eDel
    have hcard_xv_le : (Finset.univ.filter fun f : LinExt P => f.1 x < f.1 v).card ≤
        (Finset.univ.filter fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1).card := by
      have hsub_u1 : ∀ f : LinExt P, f.1 x < f.1 v → rank f u = 1 := by
        intro f hfxv
        have hfuv : f.1 u < f.1 v := lt_trans (f.2 hux) hfxv
        let m := f.1.symm ⟨0, Fintype.card_pos_iff.mpr ⟨u⟩⟩
        have hm_min : ∀ w : P, ¬ w < m := fun w hw => by
          have := Fin.lt_def.mp (f.2 hw); simp only [m, Equiv.apply_symm_apply] at this; omega
        rcases hsole m hm_min with hmu | hmv
        · unfold rank; rw [← hmu]; simp [m]
        · exfalso
          have hfm : (f.1 v).val = 0 := by rw [← hmv]; simp [m]
          have := Fin.lt_def.mp hfuv; omega
      refine Finset.card_le_card_of_injOn
        (fun f => if h : rank f u = 1 then toP' ⟨f, h⟩ else Classical.choice (linExt_nonempty P')) ?_ ?_
      · intro f hf
        have hfxv : f.1 x < f.1 v := (Finset.mem_filter.mp hf).2
        have hu1 := hsub_u1 f hfxv
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, hu1, ↓reduceDIte]
        intro hrv1
        have hlt_g : (toP' ⟨f, hu1⟩).1 ⟨x, hxu⟩ < (toP' ⟨f, hu1⟩).1 ⟨v, hvu'⟩ := by
          rw [Fin.lt_def, htoP'_apply, htoP'_apply]; dsimp only
          have h1 := Fin.lt_def.mp hfxv
          have hpos : 0 < (f.1 x).val := by
            have := Fin.lt_def.mp (f.2 hux); omega
          omega
        have hrv0 : ((toP' ⟨f, hu1⟩).1 ⟨v, hvu'⟩).val = 0 := by unfold rank at hrv1; omega
        have := Fin.lt_def.mp hlt_g; omega
      · intro f1 hf1 f2 hf2 heq
        have hu1 := hsub_u1 f1 (Finset.mem_filter.mp hf1).2
        have hu2 := hsub_u1 f2 (Finset.mem_filter.mp hf2).2
        simp only [hu1, hu2, ↓reduceDIte] at heq
        exact congrArg Subtype.val (eDel.injective heq)
    exact ⟨hcard_u1, hcard_xv_le⟩
  obtain ⟨hcard_u1, hcard_xv_le⟩ := hcounts
  -- Convert counts to probabilities using `lem_deletion_min`!
  have hdel := lem_deletion_min hu_min hvu'
  have hprob_u1_le : prob P (fun f : LinExt P => rank f u = 1) ≤ qCut :=
    le_trans (prob_rank_one_le_probLt huv) hq
  have hsum_min : prob P (fun f : LinExt P => rank f u = 1) +
      prob P (fun f : LinExt P => rank f v = 1) = 1 := by
    rw [prob_eq_expect, prob_eq_expect, ← expect_add]
    have hpt : (fun f : LinExt P => (if rank f u = 1 then (1 : ℝ) else 0) +
        (if rank f v = 1 then (1 : ℝ) else 0)) = fun _ => 1 := by
      funext f
      let m := f.1.symm ⟨0, Fintype.card_pos_iff.mpr ⟨u⟩⟩
      have hm_min : ∀ w : P, ¬ w < m := fun w hw => by
        have := Fin.lt_def.mp (f.2 hw); simp only [m, Equiv.apply_symm_apply] at this; omega
      rcases hsole m hm_min with hmu | hmv
      · have h1 : rank f u = 1 := by unfold rank; rw [← hmu]; simp [m]
        have h2 : rank f v ≠ 1 := fun h => huv ((rank_eq_rank_iff f u v).mp (h1.trans h.symm))
        simp [h1, h2]
      · have h2 : rank f v = 1 := by unfold rank; rw [← hmv]; simp [m]
        have h1 : rank f u ≠ 1 := fun h => huv ((rank_eq_rank_iff f u v).mp (h.trans h2.symm))
        simp [h1, h2]
    rw [hpt, expect_const]
  have hprob_v1_P' : 1 - qCut ≤ prob P' (fun g : LinExt P' => rank g ⟨v, hvu'⟩ = 1) := by
    linarith only [hdel, hprob_u1_le, hsum_min]
  have hprob_ne1_P' : prob P' (fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1) ≤ qCut := by
    have hadd : prob P' (fun g : LinExt P' => rank g ⟨v, hvu'⟩ = 1) +
        prob P' (fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1) = 1 := by
      rw [prob_eq_expect, prob_eq_expect, ← expect_add]
      have hpt : (fun g : LinExt P' => (if rank g ⟨v, hvu'⟩ = 1 then (1 : ℝ) else 0) +
          (if rank g ⟨v, hvu'⟩ ≠ 1 then (1 : ℝ) else 0)) = fun _ => 1 := by
        funext g; by_cases h : rank g ⟨v, hvu'⟩ = 1 <;> simp [h]
      rw [hpt, expect_const]
    linarith only [hprob_v1_P', hadd]
  have hprob_xv_eq : probLt P x v ≤
      prob P (fun f : LinExt P => rank f u = 1) * prob P' (fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1) := by
    unfold probLt
    rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, hcard_u1]
    have hEP : (0 : ℝ) < (linExtCard P : ℝ) := linExtCard_pos_real P
    have hEP' : (0 : ℝ) < (linExtCard P' : ℝ) := linExtCard_pos_real P'
    have hmul : ((linExtCard P' : ℝ) / (linExtCard P : ℝ)) *
        (((Finset.univ.filter fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1).card : ℝ) / (linExtCard P' : ℝ)) =
        ((Finset.univ.filter fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1).card : ℝ) / (linExtCard P : ℝ) := by
      field_simp [hEP.ne', hEP'.ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_xv_le) hEP.le
  have hnn : 0 ≤ prob P' (fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1) := prob_nonneg _
  have hq_nn : (0 : ℝ) ≤ qCut := by unfold qCut; norm_num
  exact le_trans hprob_xv_eq (by
    calc prob P (fun f : LinExt P => rank f u = 1) * prob P' (fun g : LinExt P' => rank g ⟨v, hvu'⟩ ≠ 1)
        ≤ qCut * qCut := mul_le_mul hprob_u1_le hprob_ne1_P' hnn hq_nn
      _ = qCut ^ 2 := (sq qCut).symm)

/-- Helper to construct `PrefixMatches σ p hpa` from `IsLinExt σ.symm` and the predecessor mask values. -/
private lemma prefixMatches_of_predMasks {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ}
    (hpa : p.length ≤ Fintype.card P) (_hlin : IsLinExt σ.symm)
    (hvalid : ∀ i : ℕ, i < p.length → ∀ k : ℕ, hasBit (getNat p i) k = true → k < i)
    (hmasks : ∀ j : Fin p.length,
      predMask σ hpa (namedElem σ hpa j) = getNat p j.val) :
    PrefixMatches σ p hpa := by
  refine ⟨hvalid, fun i j => ?_⟩
  rw [← hmasks j, hasBit_predMask]
  exact ⟨fun h => ⟨i.isLt, h⟩, fun ⟨_, h⟩ => h⟩

/-- Helper: when `∀ i < a, predMask (σ i) = getNat p i` and `IsLinExt σ.symm`, any element `x = σ j`
    with `j < a` has `predMask x < 2 ^ j` and `hasBit (predMask x) i ↔ namedElem i < x`. -/
private lemma predMask_lt_two_pow_self {σ : Fin (Fintype.card P) ≃ P} {a : ℕ}
    (hpa : a ≤ Fintype.card P) (hlin : IsLinExt σ.symm) (j : Fin a) :
    ∀ k : ℕ, hasBit (predMask σ hpa (namedElem σ hpa j)) k = true → k < j.val := by
  intro k hk
  obtain ⟨hka, hlt⟩ := (hasBit_predMask σ hpa _ k).mp hk
  have := Fin.lt_def.mp (hlin hlt)
  simpa [namedElem] using this

/-- Helper: downward closure of `predMask` under `u < v`. -/
private lemma predMask_closed {σ : Fin (Fintype.card P) ≃ P} {a : ℕ}
    (hpa : a ≤ Fintype.card P) {x : P} {i j : Fin a}
    (hij : namedElem σ hpa i < namedElem σ hpa j)
    (hjx : hasBit (predMask σ hpa x) j.val = true) :
    hasBit (predMask σ hpa x) i.val = true := by
  obtain ⟨_, hlt⟩ := (hasBit_predMask σ hpa x j.val).mp hjx
  exact (hasBit_predMask σ hpa x i.val).mpr ⟨i.isLt, lt_trans hij hlt⟩

/-- Helper: `r = -1` restriction holds vacuously for every poset. -/
private lemma restr_neg_one {σ : Fin (Fintype.card P) ≃ P} {a : ℕ} (hpa : a ≤ Fintype.card P) :
    ∀ u : P, a ≤ (σ.symm u).val → (∀ v : P, a ≤ (σ.symm v).val → ¬ (v < u)) →
      (-1 : ℤ) < (predMask σ hpa u : ℤ) := fun _ _ _ => by omega

/-- Helper: `r = 0` restriction holds whenever `σ 0, σ 1` are the sole minima of `P` (with `2 ≤ a`). -/
private lemma restr_zero_of_sole_minima {σ : Fin (Fintype.card P) ≃ P} {a : ℕ}
    (h2a : 2 ≤ a) (hpa : a ≤ Fintype.card P)
    (hsole : ∀ z : P, (∀ w : P, ¬ w < z) → z = σ ⟨0, by omega⟩ ∨ z = σ ⟨1, by omega⟩) :
    ∀ u : P, a ≤ (σ.symm u).val → (∀ v : P, a ≤ (σ.symm v).val → ¬ (v < u)) →
      (0 : ℤ) < (predMask σ hpa u : ℤ) := by
  intro u hua hmin_ext
  have hnotmin : ¬ ∀ w : P, ¬ w < u := by
    intro hm
    rcases hsole u hm with rfl | rfl
    · simp at hua; omega
    · simp at hua; omega
  push Not at hnotmin
  obtain ⟨w, hwu⟩ := hnotmin
  have hwa : (σ.symm w).val < a := by
    by_contra hge; push Not at hge
    exact hmin_ext w hge hwu
  have hbit : hasBit (predMask σ hpa u) (σ.symm w).val = true := by
    rw [hasBit_predMask]
    refine ⟨hwa, ?_⟩
    unfold namedElem; simpa using hwu
  have hne0 : predMask σ hpa u ≠ 0 := fun h => by rw [h, hasBit_zero] at hbit; simp at hbit
  omega

/-- Helper: `h_{i + d} ≥ h_i + d * 789/1000` by iterating `prop_gap_spacing`. -/
private lemma expRank_add_ge_spacing {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut) :
    ∀ (i d : ℕ) (hid : i + d < Fintype.card P),
      expRank P (σ ⟨i, by omega⟩) + (d : ℝ) * (789 / 1000 : ℝ) ≤ expRank P (σ ⟨i + d, hid⟩) := by
  intro i d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hid
    have h1 := ih (by omega)
    have h2 : (789 / 1000 : ℝ) ≤ expRank P (σ ⟨i + d + 1, by omega⟩) - expRank P (σ ⟨i + d, by omega⟩) :=
      prop_gap_spacing hord hnb (i := i + d) (by omega)
    have h3 : expRank P (σ ⟨i + (d + 1), hid⟩) = expRank P (σ ⟨i + d + 1, by omega⟩) :=
      congrArg (fun k => expRank P (σ k)) (Fin.ext (by dsimp only; omega))
    rw [h3]; push_cast at h1 ⊢; linarith

/-- Helper: if `x` is minimal in `P`, then `¬ (y < x)` and `h_x ≥ 1`. -/
private lemma expPredRank_eq_of_unique_pred {x u : P} (huniq : ∀ z : P, z < x ↔ z = u) :
    expPredRank P x = expRank P u := by
  classical
  unfold expPredRank expRank
  congr 1; funext f
  have hpr : predRank f x = rank f u := by
    unfold predRank predSet
    have hset : Finset.univ.filter (fun z : P => z < x) = {u} := by
      ext z; simp [huniq]
    rw [hset]
    simp
  rw [hpr]

/-- Helper: bitmask uniqueness on `< 2^k` via explicit bit checks. -/
private lemma mask_eq_of_bits_lt4 {m : ℕ} (hm : m < 16)
    {b0 b1 b2 b3 : Bool}
    (h0 : hasBit m 0 = b0) (h1 : hasBit m 1 = b1)
    (h2 : hasBit m 2 = b2) (h3 : hasBit m 3 = b3) :
    m = (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) := by
  interval_cases m <;> (simp only [← h0, ← h1, ← h2, ← h3]; decide)

private lemma mask_eq_of_bits_lt5 {m : ℕ} (hm : m < 32)
    {b0 b1 b2 b3 b4 : Bool}
    (h0 : hasBit m 0 = b0) (h1 : hasBit m 1 = b1)
    (h2 : hasBit m 2 = b2) (h3 : hasBit m 3 = b3) (h4 : hasBit m 4 = b4) :
    m = (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) := by
  interval_cases m <;> (simp only [← h0, ← h1, ← h2, ← h3, ← h4]; decide)

end Helpers

private lemma prefix_cert_x_len6 {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} {z : List ℕ} {tree : OrderTree}
    (h6lt : 6 < Fintype.card P) (hlen : p.length = 6)
    (hpm : PrefixMatches σ p (le_of_lt (by omega : p.length < Fintype.card P)))
    (hr : ∀ u : P, 6 ≤ (σ.symm u).val →
      (∀ v : P, 6 ≤ (σ.symm v).val → ¬ (v < u)) →
      (0 : ℤ) < (predMask σ (le_of_lt h6lt) u : ℤ))
    (hcert : checkRowCert p .x 0 z tree = true) : False :=
  prefix_cert_x hord hnb (by omega) hpm
    (fun u hu hmin => by have := hr u (by omega) (fun v hv => hmin v (by omega)); simpa [hlen] using this)
    hcert

private lemma hm5_eq3_false {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    (h6lt : 6 < Fintype.card P) {m6 : ℕ} (hm6_lt : m6 < 32) (hm6_ne0 : m6 ≠ 0)
    (hpm6 : PrefixMatches σ [0, 0, 1, 1, 3, m6] (le_of_lt h6lt))
    (hr0_6 : ∀ u : P, 6 ≤ (σ.symm u).val →
      (∀ v : P, 6 ≤ (σ.symm v).val → ¬ (v < u)) →
      (0 : ℤ) < (predMask σ (le_of_lt h6lt) u : ℤ))
    (hm6_c3 : hasBit m6 2 = true → hasBit m6 0 = true)
    (hm6_c4 : hasBit m6 3 = true → hasBit m6 0 = true)
    (hc5_0 : hasBit m6 4 = true → hasBit m6 0 = true)
    (hc5_1 : hasBit m6 4 = true → hasBit m6 1 = true) : False := by
  have hx : ∀ {p : List ℕ} {z : List ℕ} {tree : OrderTree},
      p = [0, 0, 1, 1, 3, m6] → checkRowCert p .x 0 z tree = true → False := by
    intro p z tree heq hcert; subst heq
    exact prefix_cert_x_len6 hord hnb h6lt rfl hpm6 hr0_6 hcert
  interval_cases m6
  · exact hm6_ne0 rfl
  · exact hx rfl row24_cert_ok
  · exact hx rfl row25_cert_ok
  · exact hx rfl row26_cert_ok
  · have := hm6_c3 rfl; simp [hasBit] at this
  · exact hx rfl row27_cert_ok
  · have := hm6_c3 rfl; simp [hasBit] at this
  · exact hx rfl row28_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row29_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row30_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row31_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row32_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_1 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row33_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_1 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row34_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_1 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row35_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_1 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row36_cert_ok

private lemma hm5_eq5_false {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    (h6lt : 6 < Fintype.card P) {m6 : ℕ} (hm6_lt : m6 < 32) (hm6_ne0 : m6 ≠ 0)
    (hpm6 : PrefixMatches σ [0, 0, 1, 1, 5, m6] (le_of_lt h6lt))
    (hr0_6 : ∀ u : P, 6 ≤ (σ.symm u).val →
      (∀ v : P, 6 ≤ (σ.symm v).val → ¬ (v < u)) →
      (0 : ℤ) < (predMask σ (le_of_lt h6lt) u : ℤ))
    (hm6_c3 : hasBit m6 2 = true → hasBit m6 0 = true)
    (hm6_c4 : hasBit m6 3 = true → hasBit m6 0 = true)
    (hc5_0 : hasBit m6 4 = true → hasBit m6 0 = true)
    (hc5_2 : hasBit m6 4 = true → hasBit m6 2 = true) : False := by
  have hx : ∀ {p : List ℕ} {z : List ℕ} {tree : OrderTree},
      p = [0, 0, 1, 1, 5, m6] → checkRowCert p .x 0 z tree = true → False := by
    intro p z tree heq hcert; subst heq
    exact prefix_cert_x_len6 hord hnb h6lt rfl hpm6 hr0_6 hcert
  interval_cases m6
  · exact hm6_ne0 rfl
  · exact hx rfl row37_cert_ok
  · exact hx rfl row38_cert_ok
  · exact hx rfl row39_cert_ok
  · have := hm6_c3 rfl; simp [hasBit] at this
  · exact hx rfl row40_cert_ok
  · have := hm6_c3 rfl; simp [hasBit] at this
  · exact hx rfl row41_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row42_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row43_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row44_cert_ok
  · have := hm6_c4 rfl; simp [hasBit] at this
  · exact hx rfl row45_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_2 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_2 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row46_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row47_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_2 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · have := hc5_2 rfl; simp [hasBit] at this
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row48_cert_ok
  · have := hc5_0 rfl; simp [hasBit] at this
  · exact hx rfl row49_cert_ok

private lemma hm5_eq7_m6_eq7 {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    (h6lt : 6 < Fintype.card P) {m6 : ℕ} (hm6_lt : m6 < 32) (hm6_ne0 : m6 ≠ 0)
    (hpm6 : PrefixMatches σ [0, 0, 1, 1, 7, m6] (le_of_lt h6lt))
    (hr0_6 : ∀ u : P, 6 ≤ (σ.symm u).val →
      (∀ v : P, 6 ≤ (σ.symm v).val → ¬ (v < u)) →
      (0 : ℤ) < (predMask σ (le_of_lt h6lt) u : ℤ))
    (hm6_c3 : hasBit m6 2 = true → hasBit m6 0 = true)
    (hm6_c4 : hasBit m6 3 = true → hasBit m6 0 = true)
    (hc5_0 : hasBit m6 4 = true → hasBit m6 0 = true)
    (hc5_1 : hasBit m6 4 = true → hasBit m6 1 = true)
    (hc5_2 : hasBit m6 4 = true → hasBit m6 2 = true) : m6 = 7 := by
  have hx : ∀ {p : List ℕ} {z : List ℕ} {tree : OrderTree},
      p = [0, 0, 1, 1, 7, m6] → checkRowCert p .x 0 z tree = true → False := by
    intro p z tree heq hcert; subst heq
    exact prefix_cert_x_len6 hord hnb h6lt rfl hpm6 hr0_6 hcert
  interval_cases m6
  · exact absurd rfl hm6_ne0
  · exact (hx rfl row50_cert_ok).elim
  · exact (hx rfl row51_cert_ok).elim
  · exact (hx rfl row52_cert_ok).elim
  · exfalso; have := hm6_c3 rfl; simp [hasBit] at this
  · exact (hx rfl row53_cert_ok).elim
  · exfalso; have := hm6_c3 rfl; simp [hasBit] at this
  · rfl
  · exfalso; have := hm6_c4 rfl; simp [hasBit] at this
  · exact (hx rfl row54_cert_ok).elim
  · exfalso; have := hm6_c4 rfl; simp [hasBit] at this
  · exact (hx rfl row55_cert_ok).elim
  · exfalso; have := hm6_c4 rfl; simp [hasBit] at this
  · exact (hx rfl row56_cert_ok).elim
  · exfalso; have := hm6_c4 rfl; simp [hasBit] at this
  · exact (hx rfl row57_cert_ok).elim
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exfalso; have := hc5_1 rfl; simp [hasBit] at this
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exfalso; have := hc5_2 rfl; simp [hasBit] at this
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exfalso; have := hc5_1 rfl; simp [hasBit] at this
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exact (hx rfl row58_cert_ok).elim
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exfalso; have := hc5_1 rfl; simp [hasBit] at this
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exfalso; have := hc5_2 rfl; simp [hasBit] at this
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exfalso; have := hc5_1 rfl; simp [hasBit] at this
  · exfalso; have := hc5_0 rfl; simp [hasBit] at this
  · exact (hx rfl row59_cert_ok).elim

/-! ## Proof of Theorem 1 on Reduced + 10-Padded Poset -/

set_option maxHeartbeats 800000 in
private lemma thm_main_reduced {P : Type*} [Fintype P] [PartialOrder P]
    (hn : 12 ≤ Fintype.card P)
    (hno : ∀ m : P, ¬ ∀ x : P, m ≤ x)
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut) : False := by
  classical
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin : IsLinExt σ.symm := isLinExt_symm_of_le_third hord hnb3
  have hsm : StrictMono (fun i => expRank P (σ i)) := expRank_strictMono_of_le_third hord hnb3
  -- Convenience shorthand for first 6 elements:
  let x1 := σ ⟨0, by omega⟩
  let x2 := σ ⟨1, by omega⟩
  let x3 := σ ⟨2, by omega⟩
  let x4 := σ ⟨3, by omega⟩
  let x5 := σ ⟨4, by omega⟩
  let x6 := σ ⟨5, by omega⟩
  have hmin1 : ∀ u : P, ¬ u < x1 := fun u hu => by
    have := Fin.lt_def.mp (hlin hu); simp [x1] at this
  have h1_lt_2_or_min2 : x1 < x2 ∨ ∀ u : P, ¬ u < x2 := by
    by_cases h12 : x1 < x2
    · exact Or.inl h12
    · right; intro u hu
      have hlt := Fin.lt_def.mp (hlin hu); simp only [x2, Equiv.symm_apply_apply] at hlt
      have hu0 : (σ.symm u).val = 0 := by omega
      have hux1 : u = x1 := σ.symm.injective (Fin.ext (by simp [x1, hu0]))
      exact h12 (hux1 ▸ hu)
  -- `h_2 ≥ 2`, and if `x2` is minimal then `¬ (x2 < x3)`!
  have hh2_ge2 : (2 : ℝ) ≤ expRank P x2 := by
    rcases h1_lt_2_or_min2 with h12 | hmin2
    · have h2h1 := expRank_ge_two_mul_of_min_lt hmin1 h12
      have hh1 := expRank_ge_one x1
      linarith
    · have hcon := consec_probLt_and_strict_of_le_third hord hnb3 (show 0 + 1 < Fintype.card P by omega)
      have ha2 : firstSlotProb P x2 ≤ qCut := by
        rw [firstSlotProb_minimal hmin2]
        exact le_trans (prob_rank_one_le_probLt (fun h => by
          have := congrArg Fin.val (σ.injective h); simp at this))
          (le_trans hcon.1 hnb)
      have hge := expRank_ge_of_min_firstSlot_le hmin2 ha2
      unfold qCut at hge; linarith
  have hnot_2_lt_3_of_min2 : (∀ u : P, ¬ u < x2) → ¬ x2 < x3 := fun hmin2 h23 => by
    have hcon := consec_probLt_and_strict_of_le_third hord hnb3 (show 0 + 1 < Fintype.card P by omega)
    have ha2 : firstSlotProb P x2 ≤ qCut := by
      rw [firstSlotProb_minimal hmin2]
      exact le_trans (prob_rank_one_le_probLt (fun h => by
        have := congrArg Fin.val (σ.injective h); simp at this))
        (le_trans hcon.1 hnb)
    have hge := expRank_ge_of_min_firstSlot_le hmin2 ha2
    have hh3 := expRank_ge_two_mul_of_min_lt hmin2 h23
    have hdisp3 := prop_disp_lt_975 hord hnb ⟨2, by omega⟩
    rw [abs_lt] at hdisp3
    unfold qCut at hge; dsimp only [x3] at hh3; norm_num at hdisp3; linarith
  -- `predMask` helper for `a = 4`:
  have h4lt : 4 < Fintype.card P := by omega
  have h5lt : 5 < Fintype.card P := by omega
  have h6lt : 6 < Fintype.card P := by omega
  -- Helper: check `PrefixMatches` for `a = 4` given `p1 = 0, p2, p3, p4`:
  have mkPM4 : ∀ (m2 m3 m4 : ℕ),
      (m2 < 2) → (m3 < 4) → (m4 < 8) →
      predMask σ (le_of_lt h4lt) x2 = m2 →
      predMask σ (le_of_lt h4lt) x3 = m3 →
      predMask σ (le_of_lt h4lt) x4 = m4 →
      PrefixMatches σ [0, m2, m3, m4] (le_of_lt h4lt) := by
    intro m2 m3 m4 hm2 hm3 hm4 e2 e3 e4
    refine prefixMatches_of_predMasks (p := [0, m2, m3, m4]) (le_of_lt h4lt) hlin ?_ ?_
    · intro i hi k hk
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp [getNat, hasBit_zero] at hk
      · change hasBit m2 k = true at hk
        by_contra hge; push Not at hge
        have : m2 < 2 ^ k := calc m2 < 2 := hm2
          _ = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
        rw [hasBit_of_lt_two_pow this] at hk; simp at hk
      · change hasBit m3 k = true at hk
        by_contra hge; push Not at hge
        have : m3 < 2 ^ k := calc m3 < 4 := hm3
          _ = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
        rw [hasBit_of_lt_two_pow this] at hk; simp at hk
      · change hasBit m4 k = true at hk
        by_contra hge; push Not at hge
        have : m4 < 2 ^ k := calc m4 < 8 := hm4
          _ = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
        rw [hasBit_of_lt_two_pow this] at hk; simp at hk
    · intro j
      fin_cases j
      · change predMask σ (le_of_lt h4lt) x1 = 0
        apply Nat.eq_of_testBit_eq; intro k
        rw [← hasBit_eq_testBit, Nat.zero_testBit]
        cases hb : hasBit (predMask σ (le_of_lt h4lt) x1) k
        · rfl
        · exfalso; obtain ⟨_, hlt⟩ := (hasBit_predMask σ (le_of_lt h4lt) x1 k).mp hb
          exact hmin1 _ hlt
      · exact e2
      · exact e3
      · exact e4
  -- =========================================================================
  -- STEP 1: Prove NO minimal element `σ j` exists for `j ≥ 2` (1-based `k ≥ 3`)!
  -- =========================================================================
  have hno_min_ge2 : ∀ j : Fin (Fintype.card P), 2 ≤ j.val → ¬ (∀ u : P, ¬ u < σ j) := by
    by_contra hex_min
    push Not at hex_min
    -- Choose LEAST minimal `k_idx ≥ 2`!
    let S_min := Finset.univ.filter fun j : Fin (Fintype.card P) => 2 ≤ j.val ∧ ∀ u : P, ¬ u < σ j
    have hS_ne : S_min.Nonempty := by
      obtain ⟨j, hj, hmj⟩ := hex_min
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hmj⟩⟩
    let kFin := S_min.min' hS_ne
    have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S_min hS_ne)
    have hk_ge2 : 2 ≤ kFin.val := hk_mem.2.1
    have hk_min : ∀ u : P, ¬ u < σ kFin := hk_mem.2.2
    have hk_least : ∀ j : Fin (Fintype.card P), 2 ≤ j.val → j.val < kFin.val → ∃ u : P, u < σ j := by
      intro j hj2 hjk
      by_contra hnot; push Not at hnot
      have hj_in : j ∈ S_min := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hnot⟩
      have hle := Fin.le_def.mp (Finset.min'_le S_min j hj_in)
      omega
    -- Wait: `kFin.val < Fintype.card P - 10` because the top 10 elements are NOT minimal?
    -- Wait: we only need `kFin.val + 1 < Fintype.card P` for `lem_delayed_next`!
    -- Even better: `nextExpRank` handles BOTH `kFin.val + 1 < n` AND `kFin.val + 1 = n` (ceiling `n + 1`)!
    -- Wait: if `kFin.val + 1 = n`, `n + 1 = k + 1 < k + 1.975`, wait, for `k + 1 = n`, `nextExpRank = n + 1 = k + 1`!
    -- Good catch! We have `h_k < k + 0.975`, AND `k + 1` is `n + 1` which is ONLY `k + 1` (`< k + 1.975`), so contradiction STILL holds!
    -- Check: `nextExpRank P σ kFin ≤ (kFin.val + 2 : ℝ) + 975/1000` ALWAYS!
    have hnext_upper : ∀ j : Fin (Fintype.card P),
        nextExpRank P σ j < ((j.val + 2 : ℕ) : ℝ) + 975 / 1000 := fun j => by
      unfold nextExpRank
      by_cases hj : j.val + 1 < Fintype.card P
      · rw [dite_eq_left_of_eq_true (eq_true hj)]
        have hd := prop_disp_lt_975 hord hnb ⟨j.val + 1, hj⟩
        rw [abs_lt] at hd
        have hcast : (((⟨j.val + 1, hj⟩ : Fin (Fintype.card P)).val + 1 : ℕ) : ℝ) = ((j.val + 2 : ℕ) : ℝ) := by
          simp; ring
        linarith
      · rw [dite_eq_right_of_eq_false (eq_false hj)]
        have heq : j.val + 1 = Fintype.card P := by have := j.isLt; omega
        have hcast : ((Fintype.card P : ℝ) + 1) = ((j.val + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show Fintype.card P + 1 = j.val + 2 by omega)
        linarith
    -- Compute `m2 = predMask x2` (`∈ {0, 1}`):
    have hm2_lt : predMask σ (le_of_lt h4lt) x2 < 2 := by
      have hlt2 : ∀ k, hasBit (predMask σ (le_of_lt h4lt) x2) k = true → k < 1 :=
        predMask_lt_two_pow_self (le_of_lt h4lt) hlin ⟨1, by omega⟩
      have hle : predMask σ (le_of_lt h4lt) x2 < 2 ^ 1 := by
        by_contra hge; push Not at hge
        have : ∃ k ≥ 1, hasBit (predMask σ (le_of_lt h4lt) x2) k = true := by
          by_contra hall; push Not at hall
          have hlt := predMask_lt σ (le_of_lt h4lt) x2
          have hm_le : predMask σ (le_of_lt h4lt) x2 ≤ 1 := by
            have hsub : submask 4 (predMask σ (le_of_lt h4lt) x2) 1 = true := by
              rw [submask_iff]; intro k hk hbk
              have hk0 : k = 0 := by have := hlt2 k hbk; omega
              subst hk0; rfl
            exact le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1)
          omega
        obtain ⟨k, hk1, hbk⟩ := this
        have := hlt2 k hbk; omega
      omega
    have hm3_lt : predMask σ (le_of_lt h4lt) x3 < 4 := by
      have hlt3 := predMask_lt_two_pow_self (le_of_lt h4lt) hlin ⟨2, by omega⟩
      have hsub : submask 4 (predMask σ (le_of_lt h4lt) x3) 3 = true := by
        rw [submask_iff]; intro k _ hbk
        have := hlt3 k hbk; interval_cases k <;> rfl
      have hle := le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1)
      omega
    have hm4_lt : predMask σ (le_of_lt h4lt) x4 < 8 := by
      have hlt4 := predMask_lt_two_pow_self (le_of_lt h4lt) hlin ⟨3, by omega⟩
      have hsub : submask 4 (predMask σ (le_of_lt h4lt) x4) 7 = true := by
        rw [submask_iff]; intro k _ hbk
        have := hlt4 k hbk; interval_cases k <;> rfl
      have hle := le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1)
      omega
    -- Case split on `kFin.val = 2` (1-based `k = 3`), `kFin.val = 3` (`k = 4`), or `kFin.val ≥ 4` (`k ≥ 5`):
    by_cases hk2 : kFin.val = 2
    · -- `k = 3`: `x3` is minimal!
      have hmin3 : ∀ u : P, ¬ u < x3 := by
        have hx3 : x3 = σ kFin := congrArg σ (Fin.ext hk2.symm)
        rw [hx3]; exact hk_min
      have hm3_0 : predMask σ (le_of_lt h4lt) x3 = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [← hasBit_eq_testBit, Nat.zero_testBit]
        cases hb : hasBit (predMask σ (le_of_lt h4lt) x3) k
        · rfl
        · exfalso; exact hmin3 _ ((hasBit_predMask _ _ _ k).mp hb).2
      -- `2 h_3 ≥ 2(1 + 2 * 0.789) = 5.156 > 4.975`, forbidding `x3 < x4`!
      have hnot34 : ¬ x3 < x4 := fun h34 => by
        have hs := expRank_add_ge_spacing hord hnb 0 2 (by omega)
        have hh1 := expRank_ge_one x1
        have hh4 := expRank_ge_two_mul_of_min_lt hmin3 h34
        have hd4 := prop_disp_lt_975 hord hnb ⟨3, by omega⟩
        rw [abs_lt] at hd4
        dsimp only [x1, x3, x4] at *; norm_num at *; linarith
      have hm4_lt4 : predMask σ (le_of_lt h4lt) x4 < 4 := by
        have hsub : submask 4 (predMask σ (le_of_lt h4lt) x4) 3 = true := by
          rw [submask_iff]; intro k _ hbk
          have hlt := predMask_lt_two_pow_self (le_of_lt h4lt) hlin ⟨3, by omega⟩ k hbk
          have hne2 : k ≠ 2 := fun h => by
            subst h; exact hnot34 ((hasBit_predMask σ (le_of_lt h4lt) x4 2).mp hbk).2
          interval_cases k <;> first | rfl | omega
        have := le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1)
        omega
      set m2 := predMask σ (le_of_lt h4lt) x2
      set m4 := predMask σ (le_of_lt h4lt) x4
      have hpm4 := mkPM4 m2 0 m4 hm2_lt (by omega) hm4_lt rfl hm3_0 rfl
      have hr := restr_neg_one (σ := σ) (le_of_lt h4lt)
      interval_cases hm2_val : m2
      · interval_cases hm4_val : m4
        · exact prefix_cert_x hord hnb (p := row1P) h4lt hpm4 hr row1_cert_ok
        · exact prefix_cert_x hord hnb (p := row2P) h4lt hpm4 hr row2_cert_ok
        · exact prefix_cert_x hord hnb (p := row3P) h4lt hpm4 hr row3_cert_ok
        · exact prefix_cert_x hord hnb (p := row4P) h4lt hpm4 hr row4_cert_ok
      · -- `m2 = 1`: `x1 < x2`, so `x2 < x4 → x1 < x4`, forbidding `m4 = 2`!
        have h12 : x1 < x2 := by
          have hb : hasBit (predMask σ (le_of_lt h4lt) x2) 0 = true := by rw [show predMask σ (le_of_lt h4lt) x2 = 1 from hm2_val]; rfl
          exact ((hasBit_predMask σ (le_of_lt h4lt) x2 0).mp hb).2
        interval_cases hm4_val : m4
        · exact prefix_cert_x hord hnb (p := row5P) h4lt hpm4 hr row5_cert_ok
        · exact prefix_cert_x hord hnb (p := row6P) h4lt hpm4 hr row6_cert_ok
        · exfalso
          have hb1 : hasBit (predMask σ (le_of_lt h4lt) x4) 1 = true := by rw [show predMask σ (le_of_lt h4lt) x4 = 2 from hm4_val]; rfl
          have hb0 := predMask_closed (le_of_lt h4lt) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) h12 hb1
          simp [show predMask σ (le_of_lt h4lt) x4 = 2 from hm4_val, hasBit] at hb0
        · exact prefix_cert_x hord hnb (p := row7P) h4lt hpm4 hr row7_cert_ok
    · -- `kFin.val ≥ 3`: `x3` is NOT minimal!
      have hk_ge3 : 3 ≤ kFin.val := by omega
      have hnotmin3 : ∃ u : P, u < x3 := hk_least ⟨2, by omega⟩ le_rfl (by dsimp only; omega)
      have hm3_ne0 : predMask σ (le_of_lt h4lt) x3 ≠ 0 := by
        obtain ⟨u, hu3⟩ := hnotmin3
        have hu_lt : (σ.symm u).val < 2 := by
          have := Fin.lt_def.mp (hlin hu3); simpa [x3] using this
        have hbit : hasBit (predMask σ (le_of_lt h4lt) x3) (σ.symm u).val = true := by
          rw [hasBit_predMask]; refine ⟨by omega, ?_⟩; unfold namedElem; simpa using hu3
        intro h0; rw [h0, hasBit_zero] at hbit; simp at hbit
      -- Determine `(m2, m3) ∈ {(0, 1), (1, 1), (1, 3)}`:
      set m2 := predMask σ (le_of_lt h4lt) x2
      set m3 := predMask σ (le_of_lt h4lt) x3
      set m4 := predMask σ (le_of_lt h4lt) x4
      have hm23_cases : (m2 = 0 ∧ m3 = 1) ∨ (m2 = 1 ∧ m3 = 1) ∨ (m2 = 1 ∧ m3 = 3) := by
        interval_cases hm2_v : m2
        · -- `m2 = 0`: `x2` is minimal, so `¬ x2 < x3`, forcing `m3 = 1`!
          have hmin2 : ∀ u : P, ¬ u < x2 := by
            intro u hu
            have hlt : (σ.symm u).val < 1 := by have := Fin.lt_def.mp (hlin hu); simpa [x2] using this
            have hb : hasBit (predMask σ (le_of_lt h4lt) x2) (σ.symm u).val = true := by
              rw [hasBit_predMask]; refine ⟨by omega, ?_⟩; unfold namedElem; simpa using hu
            rw [show predMask σ (le_of_lt h4lt) x2 = 0 from hm2_v, hasBit_zero] at hb; simp at hb
          have hnot23 := hnot_2_lt_3_of_min2 hmin2
          interval_cases hm3_v : m3
          · exact absurd rfl hm3_ne0
          · left; exact ⟨rfl, rfl⟩
          · exfalso
            have hb : hasBit (predMask σ (le_of_lt h4lt) x3) 1 = true := by rw [show predMask σ (le_of_lt h4lt) x3 = 2 from hm3_v]; rfl
            exact hnot23 ((hasBit_predMask σ (le_of_lt h4lt) x3 1).mp hb).2
          · exfalso
            have hb : hasBit (predMask σ (le_of_lt h4lt) x3) 1 = true := by rw [show predMask σ (le_of_lt h4lt) x3 = 3 from hm3_v]; rfl
            exact hnot23 ((hasBit_predMask σ (le_of_lt h4lt) x3 1).mp hb).2
        · -- `m2 = 1`: `x1 < x2`, so `m3 ≠ 2`!
          have h12 : x1 < x2 := by
            have hb : hasBit (predMask σ (le_of_lt h4lt) x2) 0 = true := by rw [show predMask σ (le_of_lt h4lt) x2 = 1 from hm2_v]; rfl
            exact ((hasBit_predMask σ (le_of_lt h4lt) x2 0).mp hb).2
          interval_cases hm3_v : m3
          · exact absurd rfl hm3_ne0
          · right; left; exact ⟨rfl, rfl⟩
          · exfalso
            have hb1 : hasBit (predMask σ (le_of_lt h4lt) x3) 1 = true := by rw [show predMask σ (le_of_lt h4lt) x3 = 2 from hm3_v]; rfl
            have hb0 := predMask_closed (le_of_lt h4lt) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) h12 hb1
            simp [show predMask σ (le_of_lt h4lt) x3 = 2 from hm3_v, hasBit] at hb0
          · right; right; exact ⟨rfl, rfl⟩
      have hpm4 := mkPM4 m2 m3 m4 hm2_lt hm3_lt hm4_lt rfl rfl rfl
      have hr := restr_neg_one (σ := σ) (le_of_lt h4lt)
      by_cases hk3 : kFin.val = 3
      · -- `k = 4`: `x4` is minimal (`m4 = 0`), ruled out by rows 8, 9, 10!
        have hmin4 : ∀ u : P, ¬ u < x4 := by
          have hx4 : x4 = σ kFin := congrArg σ (Fin.ext hk3.symm)
          rw [hx4]; exact hk_min
        have hm4_0 : m4 = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [← hasBit_eq_testBit, Nat.zero_testBit]
          cases hb : hasBit (predMask σ (le_of_lt h4lt) x4) k
          · rfl
          · exfalso; exact hmin4 _ ((hasBit_predMask _ _ _ k).mp hb).2
        rcases hm23_cases with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact prefix_cert_x hord hnb (p := row8P) h4lt (by simpa [h2, h3, hm4_0, row8P] using hpm4) hr row8_cert_ok
        · exact prefix_cert_x hord hnb (p := row9P) h4lt (by simpa [h2, h3, hm4_0, row9P] using hpm4) hr row9_cert_ok
        · exact prefix_cert_x hord hnb (p := row10P) h4lt (by simpa [h2, h3, hm4_0, row10P] using hpm4) hr row10_cert_ok
      · -- `kFin.val ≥ 4` (1-based `k ≥ 5`): prove `h_4 > 3.900`, then `lem_delayed_min_nonmin` + `lem_delayed_next`!
        have hk_ge4 : 4 ≤ kFin.val := by omega
        have hnotmin4 : ∃ u : P, u < x4 := hk_least ⟨3, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hm4_ne0 : m4 ≠ 0 := by
          obtain ⟨u, hu4⟩ := hnotmin4
          have hu_lt : (σ.symm u).val < 3 := by have := Fin.lt_def.mp (hlin hu4); simpa [x4] using this
          have hbit : hasBit m4 (σ.symm u).val = true := by
            rw [hasBit_predMask]; refine ⟨by omega, ?_⟩; unfold namedElem; simpa using hu4
          intro h0; rw [h0, hasBit_zero] at hbit; simp at hbit
        have hh4_gt : (3900 / 1000 : ℝ) < expRank P x4 := by
          by_cases h34 : x3 < x4
          · rcases hm23_cases with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨h2, h3⟩
            · -- `m3 = 1`: `x3` has unique predecessor `x1`!
              have huniq3 : ∀ z : P, z < x3 ↔ z = x1 := fun z => by
                constructor
                · intro hz
                  have hz_lt : (σ.symm z).val < 2 := by have := Fin.lt_def.mp (hlin hz); simpa [x3] using this
                  have hb : hasBit m3 (σ.symm z).val = true := by
                    rw [hasBit_predMask]; refine ⟨by omega, ?_⟩; unfold namedElem; simpa using hz
                  rw [h3] at hb
                  have hz0 : (σ.symm z).val = 0 := by
                    have hlt : (σ.symm z).val < 2 := hz_lt
                    interval_cases hv : (σ.symm z).val
                    · rfl
                    · simp [hasBit] at hb
                  exact σ.symm.injective (Fin.ext (by simp [x1, hz0]))
                · rintro rfl
                  have hb : hasBit m3 0 = true := by rw [h3]; rfl
                  exact ((hasBit_predMask σ (le_of_lt h4lt) x3 0).mp hb).2
              have hM3 : expPredRank P x3 = expRank P x1 := expPredRank_eq_of_unique_pred huniq3
              have hw3 : waitTime P x3 = expRank P x3 - expRank P x1 := by
                rw [waitTime_eq_expRank_sub_expPredRank, hM3]
              have hgap34 : waitTime P x3 ≤ expRank P x4 - expRank P x3 :=
                le_trans (le_max_left _ _) (expRank_sub_ge_max_wait h34)
              have hg12 := prop_gap_spacing hord hnb (show 0 + 1 < Fintype.card P by omega)
              have hg23 := prop_gap_spacing hord hnb (show 1 + 1 < Fintype.card P by omega)
              dsimp only [x1, x2, x3, x4] at *; linarith
            · -- `m3 = 1` again!
              have huniq3 : ∀ z : P, z < x3 ↔ z = x1 := fun z => by
                constructor
                · intro hz
                  have hz_lt : (σ.symm z).val < 2 := by have := Fin.lt_def.mp (hlin hz); simpa [x3] using this
                  have hb : hasBit m3 (σ.symm z).val = true := by
                    rw [hasBit_predMask]; refine ⟨by omega, ?_⟩; unfold namedElem; simpa using hz
                  rw [h3] at hb
                  have hz0 : (σ.symm z).val = 0 := by
                    have hlt : (σ.symm z).val < 2 := hz_lt
                    interval_cases hv : (σ.symm z).val
                    · rfl
                    · simp [hasBit] at hb
                  exact σ.symm.injective (Fin.ext (by simp [x1, hz0]))
                · rintro rfl
                  have hb : hasBit m3 0 = true := by rw [h3]; rfl
                  exact ((hasBit_predMask σ (le_of_lt h4lt) x3 0).mp hb).2
              have hM3 : expPredRank P x3 = expRank P x1 := expPredRank_eq_of_unique_pred huniq3
              have hw3 : waitTime P x3 = expRank P x3 - expRank P x1 := by
                rw [waitTime_eq_expRank_sub_expPredRank, hM3]
              have hgap34 : waitTime P x3 ≤ expRank P x4 - expRank P x3 :=
                le_trans (le_max_left _ _) (expRank_sub_ge_max_wait h34)
              have hg12 := prop_gap_spacing hord hnb (show 0 + 1 < Fintype.card P by omega)
              have hg23 := prop_gap_spacing hord hnb (show 1 + 1 < Fintype.card P by omega)
              dsimp only [x1, x2, x3, x4] at *; linarith
            · -- `m2 = 1, m3 = 3`: `x1 < x2 < x3 < x4`, so `h_4 ≥ 4 > 3.900`!
              have h12 : x1 < x2 := ((hasBit_predMask σ (le_of_lt h4lt) x2 0).mp (by rw [show predMask σ (le_of_lt h4lt) x2 = 1 from h2]; rfl)).2
              have h23 : x2 < x3 := ((hasBit_predMask σ (le_of_lt h4lt) x3 1).mp (by rw [show predMask σ (le_of_lt h4lt) x3 = 3 from h3]; rfl)).2
              have d1 := le_trans (waitTime_ge_one x1) (le_trans (le_max_left _ _) (expRank_sub_ge_max_wait h12))
              have d2 := le_trans (waitTime_ge_one x2) (le_trans (le_max_left _ _) (expRank_sub_ge_max_wait h23))
              have d3 := le_trans (waitTime_ge_one x3) (le_trans (le_max_left _ _) (expRank_sub_ge_max_wait h34))
              have hh1 := expRank_ge_one x1
              linarith
          · -- `¬ x3 < x4`, so `m4 ∈ {1, 2, 3}` → rows 11–17 (`mode = .m`)!
            have hm4_lt4 : m4 < 4 := by
              have hsub : submask 4 m4 3 = true := by
                rw [submask_iff]; intro k _ hbk
                have hlt := predMask_lt_two_pow_self (le_of_lt h4lt) hlin ⟨3, by omega⟩ k hbk
                have hne2 : k ≠ 2 := fun h => by
                  subst h; exact h34 ((hasBit_predMask σ (le_of_lt h4lt) x4 2).mp hbk).2
                interval_cases k <;> first | rfl | omega
              have := le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1)
              omega
            rcases hm23_cases with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
            · interval_cases hm4_v : m4
              · exact absurd rfl hm4_ne0
              · exact prefix_cert_m hord hnb rfl (p := row11P) h4lt (by simpa [h2, h3, hm4_v, row11P] using hpm4) hr row11_cert_ok
              · exact prefix_cert_m hord hnb rfl (p := row12P) h4lt (by simpa [h2, h3, hm4_v, row12P] using hpm4) hr row12_cert_ok
              · exact prefix_cert_m hord hnb rfl (p := row13P) h4lt (by simpa [h2, h3, hm4_v, row13P] using hpm4) hr row13_cert_ok
            · have h12 : x1 < x2 := ((hasBit_predMask σ (le_of_lt h4lt) x2 0).mp (by rw [show predMask σ (le_of_lt h4lt) x2 = 1 from h2]; rfl)).2
              interval_cases hm4_v : m4
              · exact absurd rfl hm4_ne0
              · exact prefix_cert_m hord hnb rfl (p := row14P) h4lt (by simpa [h2, h3, hm4_v, row14P] using hpm4) hr row14_cert_ok
              · exfalso
                have hb1 : hasBit m4 1 = true := by rw [hm4_v]; rfl
                have hb0 := predMask_closed (le_of_lt h4lt) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) h12 hb1
                simp [show predMask σ (le_of_lt h4lt) x4 = 2 from hm4_v, hasBit] at hb0
              · exact prefix_cert_m hord hnb rfl (p := row15P) h4lt (by simpa [h2, h3, hm4_v, row15P] using hpm4) hr row15_cert_ok
            · have h12 : x1 < x2 := ((hasBit_predMask σ (le_of_lt h4lt) x2 0).mp (by rw [show predMask σ (le_of_lt h4lt) x2 = 1 from h2]; rfl)).2
              interval_cases hm4_v : m4
              · exact absurd rfl hm4_ne0
              · exact prefix_cert_m hord hnb rfl (p := row16P) h4lt (by simpa [h2, h3, hm4_v, row16P] using hpm4) hr row16_cert_ok
              · exfalso
                have hb1 : hasBit m4 1 = true := by rw [hm4_v]; rfl
                have hb0 := predMask_closed (le_of_lt h4lt) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) h12 hb1
                simp [show predMask σ (le_of_lt h4lt) x4 = 2 from hm4_v, hasBit] at hb0
              · exact prefix_cert_m hord hnb rfl (p := row17P) h4lt (by simpa [h2, h3, hm4_v, row17P] using hpm4) hr row17_cert_ok
        -- Now apply `lem_delayed_min_nonmin` + `lem_delayed_next` to `(σ (kFin - 1), σ kFin)`!
        let prevFin : Fin (Fintype.card P) := ⟨kFin.val - 1, by omega⟩
        have hprev_nonmin : ∃ u : P, u < σ prevFin := hk_least prevFin (by dsimp [prevFin]; omega) (by dsimp [prevFin]; omega)
        have hincomp1 : ¬ σ prevFin ≤ σ kFin := fun h => by
          rcases lt_or_eq_of_le h with hlt | heq
          · exact hk_min _ hlt
          · have := congrArg Fin.val (σ.injective heq); dsimp [prevFin] at this; omega
        have hincomp2 : ¬ σ kFin ≤ σ prevFin := fun h => by
          rcases lt_or_eq_of_le h with hlt | heq
          · have := Fin.lt_def.mp (hlin hlt); simp [prevFin] at this; omega
          · have := congrArg Fin.val (σ.injective heq); dsimp [prevFin] at this; omega
        have hcon := consec_probLt_and_strict_of_le_third hord hnb3 (show prevFin.val + 1 < Fintype.card P by dsimp [prevFin]; omega)
        have hpk : probLt P (σ kFin) (σ prevFin) ≤ qCut := by
          have hk_eq : (⟨prevFin.val + 1, by dsimp [prevFin]; omega⟩ : Fin (Fintype.card P)) = kFin := by
            ext; dsimp [prevFin]; omega
          rw [← hk_eq]; exact le_trans hcon.1 hnb
        have hdel := lem_delayed_min_nonmin hincomp1 hincomp2 hk_min hprev_nonmin hpk
        have hnext := lem_delayed_next hord hnb kFin
        rw [expPredRank_eq_zero_of_isMin hk_min, mul_zero, sub_zero] at hnext
        have hsp := expRank_add_ge_spacing hord hnb 3 (kFin.val - 4) (by omega)
        have hsp_eq : (⟨3 + (kFin.val - 4), by omega⟩ : Fin (Fintype.card P)) = prevFin := by
          ext; dsimp [prevFin]; omega
        rw [hsp_eq] at hsp
        have hup := hnext_upper kFin
        have hcast_k : ((kFin.val + 2 : ℕ) : ℝ) = ((kFin.val - 4 : ℕ) : ℝ) + 6 := by
          have : kFin.val + 2 = (kFin.val - 4) + 6 := by omega
          exact_mod_cast this
        have hnn_d : (0 : ℝ) ≤ ((kFin.val - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [hcast_k] at hup
        dsimp only [x4] at hh4_gt
        linarith
  -- =========================================================================
  -- Consequences of Step 1: `x1, x2` are the SOLE minima, `p_3 = 1`, `h_1 < 1.452`,
  -- and `x2 < u ⇒ Pr(u ◁ x1) < 97/1000`!
  -- =========================================================================
  have hsole : ∀ z : P, (∀ w : P, ¬ w < z) → z = x1 ∨ z = x2 := by
    intro z hz
    by_cases hlt2 : (σ.symm z).val < 2
    · interval_cases hv : (σ.symm z).val
      · left; exact σ.symm.injective (Fin.ext (by simp [x1, hv]))
      · right; exact σ.symm.injective (Fin.ext (by simp [x2, hv]))
    · exact (hno_min_ge2 (σ.symm z) (by omega) (by simpa using hz)).elim
  have hmin2 : ∀ u : P, ¬ u < x2 := by
    rcases h1_lt_2_or_min2 with h12 | hmin2
    · exfalso
      -- If `x1 < x2`, then `x1` is the UNIQUE minimum of `P` (`∀ z, x1 ≤ z`), contradicting `hno`!
      apply hno x1
      intro z
      -- Take any minimal element `m ≤ z`!
      have hex_m : ∃ m : P, m ≤ z ∧ ∀ w : P, ¬ w < m := by
        let S := Finset.univ.filter fun m : P => m ≤ z
        have hSne : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        obtain ⟨m, hmS, hmin_m⟩ := Finset.exists_minimal hSne
        refine ⟨m, (Finset.mem_filter.mp hmS).2, fun w hw => ?_⟩
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (le_of_lt hw) (Finset.mem_filter.mp hmS).2⟩
        exact ne_of_lt hw (le_antisymm (le_of_lt hw) (hmin_m hwS (le_of_lt hw)))
      obtain ⟨m, hmz, hm_min⟩ := hex_m
      rcases hsole m hm_min with rfl | rfl
      · exact hmz
      · exact le_trans (le_of_lt h12) hmz
    · exact hmin2
  have hnot_2_lt_3 : ¬ x2 < x3 := hnot_2_lt_3_of_min2 hmin2
  have h1_lt_3 : x1 < x3 := by
    have hnotmin3 := hno_min_ge2 ⟨2, by omega⟩ le_rfl
    push Not at hnotmin3
    obtain ⟨u, hu3⟩ := hnotmin3
    have hlt : (σ.symm u).val < 2 := by have := Fin.lt_def.mp (hlin hu3); simpa [x3] using this
    interval_cases hv : (σ.symm u).val
    · have : u = x1 := σ.symm.injective (Fin.ext (by simp [x1, hv])); rwa [← this]
    · have : u = x2 := σ.symm.injective (Fin.ext (by simp [x2, hv])); exact (hnot_2_lt_3 (this ▸ hu3)).elim
  have hx1_ne_x2 : x1 ≠ x2 := fun h => by
    have := congrArg Fin.val (σ.injective h); simp at this
  have hprob21 : probLt P x2 x1 ≤ qCut :=
    le_trans (consec_probLt_and_strict_of_le_third hord hnb3 (show 0 + 1 < Fintype.card P by omega)).1 hnb
  have hh1_lt : expRank P x1 < 1452 / 1000 := by
    have hsum1 : firstSlotProb P x1 + firstSlotProb P x2 = 1 := by
      rw [firstSlotProb_minimal hmin1, firstSlotProb_minimal hmin2,
        prob_eq_expect, prob_eq_expect, ← expect_add]
      have hpt : (fun f : LinExt P => (if rank f x1 = 1 then (1 : ℝ) else 0) +
          (if rank f x2 = 1 then (1 : ℝ) else 0)) = fun _ => 1 := by
        funext f
        let m := f.1.symm ⟨0, Fintype.card_pos_iff.mpr ⟨x1⟩⟩
        have hm_min : ∀ w : P, ¬ w < m := fun w hw => by
          have := Fin.lt_def.mp (f.2 hw); simp only [m, Equiv.apply_symm_apply] at this; omega
        rcases hsole m hm_min with h1 | h2
        · have hr1 : rank f x1 = 1 := by unfold rank; rw [← h1]; simp [m]
          have hr2 : rank f x2 ≠ 1 := fun h => hx1_ne_x2 ((rank_eq_rank_iff f x1 x2).mp (hr1.trans h.symm))
          simp [hr1, hr2]
        · have hr2 : rank f x2 = 1 := by unfold rank; rw [← h2]; simp [m]
          have hr1 : rank f x1 ≠ 1 := fun h => hx1_ne_x2 ((rank_eq_rank_iff f x1 x2).mp (h.trans hr2.symm))
          simp [hr1, hr2]
      rw [hpt, expect_const]
    have ha2_le : firstSlotProb P x2 ≤ qCut := by
      rw [firstSlotProb_minimal hmin2]
      exact le_trans (prob_rank_one_le_probLt hx1_ne_x2.symm) hprob21
    have ha1_ge : (689 / 1000 : ℝ) ≤ firstSlotProb P x1 := by unfold qCut at ha2_le; linarith
    have hay := lem_ay_wy_le_one x1
    rw [waitTime_minimal hmin1] at hay
    have hh1_pos : (0 : ℝ) < expRank P x1 := lt_of_lt_of_le zero_lt_one (expRank_ge_one x1)
    have hmul : (689 / 1000 : ℝ) * expRank P x1 ≤ firstSlotProb P x1 * expRank P x1 :=
      mul_le_mul_of_nonneg_right ha1_ge hh1_pos.le
    linarith
  have hB_le_097 : ∀ u : P, x2 < u → probLt P u x1 ≤ 97 / 1000 := fun u hu => by
    have hsq := probLt_le_sq_of_sole_minima hmin2 hmin1 (fun z hz => (hsole z hz).symm)
      hx1_ne_x2.symm hu hprob21
    unfold qCut at hsq; norm_num at hsq; linarith
  -- Every nonminimal element lies above `x1` or `x2`, so `∀ u ≥ 2, x1 < u ∨ x2 < u`!
  have habove_1_or_2 : ∀ j : Fin (Fintype.card P), 2 ≤ j.val → x1 < σ j ∨ x2 < σ j := by
    intro j hj
    let S := Finset.univ.filter fun m : P => m ≤ σ j
    have hSne : S.Nonempty := ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    obtain ⟨m, hmS, hmin_m⟩ := Finset.exists_minimal hSne
    have hm_min : ∀ w : P, ¬ w < m := fun w hw => by
      have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (le_of_lt hw) (Finset.mem_filter.mp hmS).2⟩
      exact ne_of_lt hw (le_antisymm (le_of_lt hw) (hmin_m hwS (le_of_lt hw)))
    rcases hsole m hm_min with rfl | rfl
    · left; refine lt_of_le_of_ne (Finset.mem_filter.mp hmS).2 ?_
      intro h; have := congrArg Fin.val (σ.injective h); simp at this; omega
    · right; refine lt_of_le_of_ne (Finset.mem_filter.mp hmS).2 ?_
      intro h; have := congrArg Fin.val (σ.injective h); simp at this; omega
  -- Helper: for ANY `u = σ j` (`j ≥ 2`), `probLt P u x1 ≤ 97/1000` (if `x1 < u` then `0`; else `x2 < u`)!
  have hB_any_le_097 : ∀ j : Fin (Fintype.card P), 2 ≤ j.val → probLt P (σ j) x1 ≤ 97 / 1000 := fun j hj => by
    rcases habove_1_or_2 j hj with h1 | h2
    · have h0 : probLt P (σ j) x1 = 0 := by
        unfold probLt; rw [prob_eq_expect]
        have hz : (fun f : LinExt P => if f.1 (σ j) < f.1 x1 then (1 : ℝ) else 0) = fun _ => 0 := by
          funext f; simp [not_lt_of_gt (f.2 h1)]
        rw [hz, expect_const]
      rw [h0]; norm_num
    · exact hB_le_097 (σ j) h2
  -- Helper: `nextExpRank` upper bound for any `j`:
  have hnext_upper : ∀ j : Fin (Fintype.card P),
      nextExpRank P σ j < ((j.val + 2 : ℕ) : ℝ) + 975 / 1000 := fun j => by
    unfold nextExpRank
    by_cases hj : j.val + 1 < Fintype.card P
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      have hd := prop_disp_lt_975 hord hnb ⟨j.val + 1, hj⟩
      rw [abs_lt] at hd
      have hcast : (((⟨j.val + 1, hj⟩ : Fin (Fintype.card P)).val + 1 : ℕ) : ℝ) = ((j.val + 2 : ℕ) : ℝ) := by
        simp; ring
      linarith
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      have heq : j.val + 1 = Fintype.card P := by have := j.isLt; omega
      have hcast : ((Fintype.card P : ℝ) + 1) = ((j.val + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show Fintype.card P + 1 = j.val + 2 by omega)
      linarith
  -- =========================================================================
  -- STEP 2: Determine `p_4 = 1`, `p_5 = 7`, `p_6 = 7`!
  -- =========================================================================
  have hr0_4 := restr_zero_of_sole_minima (a := 4) (by omega) (le_of_lt h4lt) hsole
  have hr0_5 := restr_zero_of_sole_minima (a := 5) (by omega) (le_of_lt h5lt) hsole
  have hr0_6 := restr_zero_of_sole_minima (a := 6) (by omega) (le_of_lt h6lt) hsole
  have hm2_0 : predMask σ (le_of_lt h4lt) x2 = 0 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [← hasBit_eq_testBit, Nat.zero_testBit]
    cases hb : hasBit (predMask σ (le_of_lt h4lt) x2) k
    · rfl
    · exfalso; exact hmin2 _ ((hasBit_predMask _ _ _ k).mp hb).2
  have hm3_1 : predMask σ (le_of_lt h4lt) x3 = 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [← hasBit_eq_testBit, ← hasBit_eq_testBit]
    apply Bool.eq_iff_iff.mpr; rw [hasBit_predMask]
    constructor
    · rintro ⟨hk4, hlt⟩
      have hk2 : k < 2 := by have := Fin.lt_def.mp (hlin hlt); simpa [namedElem, x3] using this
      interval_cases k
      · rfl
      · exact (hnot_2_lt_3 hlt).elim
    · intro hb
      have hk0 : k = 0 := by
        by_contra hne; have : 1 < 2 ^ k := by
          have : 1 ≤ k := by omega
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) this
        rw [hasBit_of_lt_two_pow this] at hb; simp at hb
      subst hk0; exact ⟨by omega, h1_lt_3⟩
  have hm4_lt : predMask σ (le_of_lt h4lt) x4 < 8 := by
    have hlt4 := predMask_lt_two_pow_self (le_of_lt h4lt) hlin ⟨3, by omega⟩
    have hsub : submask 4 (predMask σ (le_of_lt h4lt) x4) 7 = true := by
      rw [submask_iff]; intro k _ hbk
      have := hlt4 k hbk; interval_cases k <;> rfl
    have := le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1); omega
  have hm4_ne0 : predMask σ (le_of_lt h4lt) x4 ≠ 0 := by
    rcases habove_1_or_2 ⟨3, by omega⟩ (by dsimp only; omega) with h1 | h2
    · intro h0; have hb : hasBit (predMask σ (le_of_lt h4lt) x4) 0 = true :=
        (hasBit_predMask _ _ _ 0).mpr ⟨by omega, h1⟩
      rw [h0, hasBit_zero] at hb; simp at hb
    · intro h0; have hb : hasBit (predMask σ (le_of_lt h4lt) x4) 1 = true :=
        (hasBit_predMask _ _ _ 1).mpr ⟨by omega, h2⟩
      rw [h0, hasBit_zero] at hb; simp at hb
  set m4 := predMask σ (le_of_lt h4lt) x4
  have hpm4 := mkPM4 0 1 m4 (by omega) (by omega) hm4_lt hm2_0 hm3_1 rfl
  -- Prove `m4 = 1` (ruling out `2, 3, 4, 5, 6, 7`):
  have hm4_1 : m4 = 1 := by
    -- Helper ruling out `m4 ∈ {3, 7}` (where `h_4 > 4.515` and `x1 < x4` and `x2 < x4`):
    have hrule_37 : (4515 / 1000 : ℝ) < expRank P x4 → x1 < x4 → x2 < x4 → False := by
      intro hh4_gt h14 h24
      -- Step 2a: some `j ≥ 4` (1-based `k ≥ 5`) has sole strict predecessor `x1`!
      have hex_code1 : ∃ j : Fin (Fintype.card P), 4 ≤ j.val ∧ ∀ u : P, u < σ j ↔ u = x1 := by
        by_contra hno_c1; push Not at hno_c1
        -- Partition `LinExt P` by `(f.symm 0, f.symm 1)`:
        -- `E1 = {f | f.1 x2 < f.1 x1}` (prob ≤ qCut)
        -- `E2 = {f | rank f x1 = 1 ∧ rank f x2 = 2}` (swap `x1, x2` → prob ≤ Pr(x2 ◁ x1) ≤ qCut)
        -- `E3 = {f | f.1 x3 < f.1 x2}` (prob ≤ qCut)
        have hcov : ∀ f : LinExt P,
            f.1 x2 < f.1 x1 ∨ (rank f x1 = 1 ∧ rank f x2 = 2) ∨ f.1 x3 < f.1 x2 := by
          intro f
          by_cases h21 : f.1 x2 < f.1 x1
          · exact Or.inl h21
          · have h12 : f.1 x1 < f.1 x2 := lt_of_le_of_ne (not_lt.mp h21)
              (fun h => hx1_ne_x2 (f.1.injective h))
            -- `f.symm 0` must be `x1`!
            let m0 := f.1.symm ⟨0, by omega⟩
            have hm0_min : ∀ w : P, ¬ w < m0 := fun w hw => by
              have := Fin.lt_def.mp (f.2 hw); simp only [m0, Equiv.apply_symm_apply] at this; omega
            have hm0_x1 : m0 = x1 := by
              rcases hsole m0 hm0_min with h | h
              · exact h
              · exfalso; have h20 : (f.1 x2).val = 0 := by rw [← h]; simp [m0]
                have := Fin.lt_def.mp h12; omega
            have hr1 : rank f x1 = 1 := by unfold rank; rw [← hm0_x1]; simp [m0]
            -- Now look at `m1 = f.symm 1`: every strict predecessor of `m1` must be `m0 = x1`!
            let m1 := f.1.symm ⟨1, by omega⟩
            have hm1_pred : ∀ w : P, w < m1 → w = x1 := fun w hw => by
              have hlt := Fin.lt_def.mp (f.2 hw); simp only [m1, Equiv.apply_symm_apply] at hlt
              have hw0 : (f.1 w).val = 0 := by omega
              rw [← hm0_x1]; exact f.1.injective (Fin.ext (by simp [m0, hw0]))
            have hm1_ne1 : m1 ≠ x1 := fun h => by
              have := congrArg (fun u => (f.1 u).val) h
              simp only [m1, Equiv.apply_symm_apply] at this
              unfold rank at hr1; omega
            by_cases hm1_x2 : m1 = x2
            · right; left; refine ⟨hr1, ?_⟩
              unfold rank; rw [← hm1_x2]; simp [m1]
            · by_cases hm1_x3 : m1 = x3
              · right; right
                rw [← rank_lt_rank_iff]
                have hr3 : rank f x3 = 2 := by unfold rank; rw [← hm1_x3]; simp [m1]
                have hr2_ne1 : rank f x2 ≠ 1 := fun h => hx1_ne_x2 ((rank_eq_rank_iff f x1 x2).mp (hr1.trans h.symm))
                have hr2_ne2 : rank f x2 ≠ 2 := fun h => hm1_x2 (hm1_x3.trans ((rank_eq_rank_iff f x3 x2).mp (hr3.trans h.symm)))
                have hr2_pos := rank_pos f x2
                omega
              · exfalso
                -- `m1` cannot be `x4` (since `x2 < x4`), so `(σ.symm m1).val ≥ 4` and has sole pred `x1`!
                have hm1_ne4 : m1 ≠ x4 := fun h => hx1_ne_x2.symm (hm1_pred x2 (h ▸ h24))
                have hm1_ge4 : 4 ≤ (σ.symm m1).val := by
                  by_contra hlt; push Not at hlt
                  interval_cases hv : (σ.symm m1).val
                  · exact hm1_ne1 (σ.symm.injective (Fin.ext (by simp [x1, hv])))
                  · exact hm1_x2 (σ.symm.injective (Fin.ext (by simp [x2, hv])))
                  · exact hm1_x3 (σ.symm.injective (Fin.ext (by simp [x3, hv])))
                  · exact hm1_ne4 (σ.symm.injective (Fin.ext (by simp [x4, hv])))
                have hm1_nonmin := hno_min_ge2 (σ.symm m1) (by omega)
                push Not at hm1_nonmin
                obtain ⟨w0, hw0⟩ := hm1_nonmin
                simp only [Equiv.apply_symm_apply] at hw0
                have h1_lt_m1 : x1 < m1 := (hm1_pred w0 hw0) ▸ hw0
                obtain ⟨u, hu⟩ := hno_c1 (σ.symm m1) hm1_ge4
                simp only [Equiv.apply_symm_apply] at hu
                rcases hu with ⟨hum, hne⟩ | ⟨hnot, heq⟩
                · exact hne (hm1_pred u hum)
                · exact hnot (heq.symm ▸ h1_lt_m1)
        -- Bound `Pr(rank x1 = 1 ∧ rank x2 = 2) ≤ Pr(x2 ◁ x1)` by swapping `x1, x2`!
        have hp_12 : prob P (fun f : LinExt P => rank f x1 = 1 ∧ rank f x2 = 2) ≤ probLt P x2 x1 := by
          unfold probLt; rw [prob_eq_card_div, prob_eq_card_div]
          refine div_le_div_of_nonneg_right ?_ (linExtCard_pos_real P).le
          exact_mod_cast (Finset.card_le_card_of_injOn (fun f : LinExt P =>
            if h : rank f x1 = 1 ∧ rank f x2 = 2 then
              (⟨(Equiv.swap x1 x2).trans f.1, fun u v huv => by
                -- `x1, x2` are minimal and adjacent at ranks `1, 2`!
                have hr1 := h.1; have hr2 := h.2
                have hf1 : (f.1 x1).val = 0 := by unfold rank at hr1; omega
                have hf2 : (f.1 x2).val = 1 := by unfold rank at hr2; omega
                by_cases hu1 : u = x1
                · subst hu1
                  have hv1 : v ≠ x1 := ne_of_gt huv
                  have hv2 : v ≠ x2 := fun hv => hmin2 x1 (hv ▸ huv)
                  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv1 hv2, Fin.lt_def, hf2]
                  have hfv_ne0 : (f.1 v).val ≠ 0 := fun h0 => hv1 (f.1.injective (Fin.ext (by omega)))
                  have hfv_ne1 : (f.1 v).val ≠ 1 := fun h1 => hv2 (f.1.injective (Fin.ext (by omega)))
                  omega
                · by_cases hu2 : u = x2
                  · subst hu2
                    have hv1 : v ≠ x1 := fun hv => hmin1 x2 (hv ▸ huv)
                    have hv2 : v ≠ x2 := ne_of_gt huv
                    simp only [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv1 hv2, Fin.lt_def, hf1]
                    have hfv_ne0 : (f.1 v).val ≠ 0 := fun h0 => hv1 (f.1.injective (Fin.ext (by omega)))
                    omega
                  · have hv1 : v ≠ x1 := fun hv => hmin1 u (hv ▸ huv)
                    have hv2 : v ≠ x2 := fun hv => hmin2 u (hv ▸ huv)
                    simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hu1 hu2, Equiv.swap_apply_of_ne_of_ne hv1 hv2]
                    exact f.2 huv⟩ : LinExt P)
            else f)
            (fun f hf => by
              have h := (Finset.mem_filter.mp hf).2
              simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, h, ↓reduceDIte]
              simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
              rw [← rank_lt_rank_iff, h.1, h.2]; omega)
            (fun f1 hf1 f2 hf2 heq => by
              have h1 := (Finset.mem_filter.mp hf1).2
              have h2 := (Finset.mem_filter.mp hf2).2
              simp only [h1, h2, and_self, ↓reduceDIte] at heq
              apply Subtype.ext; apply Equiv.ext; intro z
              have hz := congrArg (fun g : LinExt P => g.1 (Equiv.swap x1 x2 z)) heq
              simpa [Equiv.trans_apply, Equiv.swap_apply_self] using hz))
        have hp32 : probLt P x3 x2 ≤ qCut :=
          le_trans (consec_probLt_and_strict_of_le_third hord hnb3 (show 1 + 1 < Fintype.card P by omega)).1 hnb
        have hsum_ge1 : 1 ≤ probLt P x2 x1 + prob P (fun f : LinExt P => rank f x1 = 1 ∧ rank f x2 = 2) + probLt P x3 x2 := by
          unfold probLt; rw [prob_eq_expect, prob_eq_expect, prob_eq_expect, ← expect_add, ← expect_add]
          conv_lhs => rw [← expect_const (P := P) 1]
          refine expect_mono fun f => ?_
          rcases hcov f with h1 | h2 | h3
          · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [h2, and_self, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [h3, ↓reduceIte]; split_ifs <;> norm_num
        unfold qCut at hprob21 hp32; linarith
      obtain ⟨j, hj4, hj_c1⟩ := hex_code1
      have hMj : expPredRank P (σ j) = expRank P x1 := expPredRank_eq_of_unique_pred hj_c1
      let prevJ : Fin (Fintype.card P) := ⟨j.val - 1, by omega⟩
      have hincomp1 : ¬ σ prevJ ≤ σ j := fun h => by
        rcases lt_or_eq_of_le h with hlt | heq
        · have heq1 := (hj_c1 _).mp hlt
          have := congrArg Fin.val (σ.injective heq1); dsimp [prevJ, x1] at this; omega
        · have := congrArg Fin.val (σ.injective heq); dsimp [prevJ] at this; omega
      have hincomp2 : ¬ σ j ≤ σ prevJ := fun h => by
        rcases lt_or_eq_of_le h with hlt | heq
        · have := Fin.lt_def.mp (hlin hlt); simp [prevJ] at this; omega
        · have := congrArg Fin.val (σ.injective heq); dsimp [prevJ] at this; omega
      have hcon := consec_probLt_and_strict_of_le_third hord hnb3 (show prevJ.val + 1 < Fintype.card P by dsimp [prevJ]; omega)
      have hpj : probLt P (σ j) (σ prevJ) ≤ qCut := by
        have hjeq : (⟨prevJ.val + 1, by dsimp [prevJ]; omega⟩ : Fin (Fintype.card P)) = j := by
          ext; dsimp [prevJ]; omega
        rw [← hjeq]; exact le_trans hcon.1 hnb
      have hB_eq : prob P (fun f : LinExt P => rank f (σ prevJ) < predRank f (σ j)) = probLt P (σ prevJ) x1 := by
        unfold probLt; rw [prob_eq_expect, prob_eq_expect]
        congr 1; funext f
        have hpr : predRank f (σ j) = rank f x1 := by
          unfold predRank predSet
          have hset : Finset.univ.filter (fun z : P => z < σ j) = {x1} := by ext z; simp [hj_c1]
          rw [hset]; simp
        simp only [hpr, rank_lt_rank_iff]
      have hnext := lem_delayed_next hord hnb j
      rw [hMj] at hnext
      have hup := hnext_upper j
      by_cases hj_eq4 : j.val = 4
      · -- `k = 5`: `prevJ = 3`, `σ prevJ = x4 > x1`, so `B = 0`!
        have hprev_x4 : σ prevJ = x4 := congrArg σ (Fin.ext (by dsimp [prevJ]; omega))
        have hB0 : prob P (fun f : LinExt P => rank f (σ prevJ) < predRank f (σ j)) = 0 := by
          rw [hB_eq, hprev_x4]; unfold probLt; rw [prob_eq_expect]
          have hz : (fun f : LinExt P => if f.1 x4 < f.1 x1 then (1 : ℝ) else 0) = fun _ => 0 := by
            funext f; simp [not_lt_of_gt (f.2 h14)]
          rw [hz, expect_const]
        have hdel := lem_delayed_B_zero hincomp1 hincomp2 hpj (by rw [hMj, hprev_x4]; dsimp only [x1, x4] at hh1_lt hh4_gt ⊢; linarith) hB0
        rw [hMj, hprev_x4] at hdel
        have hcast : ((j.val + 2 : ℕ) : ℝ) = 6 := by exact_mod_cast (show j.val + 2 = 6 by omega)
        rw [hcast] at hup
        linarith
      · -- `k ≥ 6` (`j.val ≥ 5`): `B ≤ 0.097`!
        have hj_ge5 : 5 ≤ j.val := by omega
        have hB97 : prob P (fun f : LinExt P => rank f (σ prevJ) < predRank f (σ j)) ≤ 97 / 1000 := by
          rw [hB_eq]; exact hB_any_le_097 prevJ (by dsimp [prevJ]; omega)
        have hsp := expRank_add_ge_spacing hord hnb 3 (j.val - 4) (by omega)
        have hsp_eq : (⟨3 + (j.val - 4), by omega⟩ : Fin (Fintype.card P)) = prevJ := by
          ext; dsimp [prevJ]; omega
        rw [hsp_eq] at hsp
        have hH0_nn : 0 ≤ expRank P (σ prevJ) - expPredRank P (σ j) := by
          rw [hMj]
          have h1 : (1 : ℝ) ≤ ((j.val - 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j.val - 4 by omega)
          dsimp only [x4] at hh4_gt; linarith
        have hH0_ge2 : (2 : ℝ) ≤ expRank P (σ prevJ) - expPredRank P (σ j) := by
          rw [hMj]
          have h1 : (1 : ℝ) ≤ ((j.val - 4 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
          dsimp only [x1, x4] at hh1_lt hh4_gt hsp ⊢
          linarith
        have hdel := lem_delayed_B_097 hincomp1 hincomp2 hpj hH0_ge2 hB97
        rw [hMj] at hdel
        have hcast : ((j.val + 2 : ℕ) : ℝ) = ((j.val - 5 : ℕ) : ℝ) + 7 := by
          have : j.val + 2 = (j.val - 5) + 7 := by omega
          exact_mod_cast this
        have hcast2 : ((j.val - 4 : ℕ) : ℝ) = ((j.val - 5 : ℕ) : ℝ) + 1 := by
          have : j.val - 4 = (j.val - 5) + 1 := by omega
          exact_mod_cast this
        have hnn_d : (0 : ℝ) ≤ ((j.val - 5 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [hcast] at hup; rw [hcast2] at hsp
        dsimp only [x4] at hh4_gt
        linarith
    interval_cases hm4_v : m4
    · exact absurd rfl hm4_ne0
    · rfl
    · exact (prefix_cert_x hord hnb (p := row18P) h4lt hpm4 hr0_4 row18_cert_ok).elim
    · exfalso
      have hh4 := prefix_cert_h4 hord hnb rfl (p := row19P) h4lt (by simpa [hm4_v, row19P] using hpm4) hr0_4 row19_cert_ok
      have h14 : x1 < x4 := ((hasBit_predMask σ (le_of_lt h4lt) x4 0).mp (by rw [show predMask σ (le_of_lt h4lt) x4 = 3 from hm4_v]; rfl)).2
      have h24 : x2 < x4 := ((hasBit_predMask σ (le_of_lt h4lt) x4 1).mp (by rw [show predMask σ (le_of_lt h4lt) x4 = 3 from hm4_v]; rfl)).2
      exact hrule_37 hh4 h14 h24
    · exfalso
      have hb2 : hasBit m4 2 = true := by rw [hm4_v]; rfl
      have hb0 := predMask_closed (le_of_lt h4lt) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) h1_lt_3 hb2
      simp [show predMask σ (le_of_lt h4lt) x4 = 4 from hm4_v, hasBit] at hb0
    · exact (prefix_cert_x hord hnb (p := row20P) h4lt hpm4 hr0_4 row20_cert_ok).elim
    · exfalso
      have hb2 : hasBit m4 2 = true := by rw [hm4_v]; rfl
      have hb0 := predMask_closed (le_of_lt h4lt) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) h1_lt_3 hb2
      simp [show predMask σ (le_of_lt h4lt) x4 = 6 from hm4_v, hasBit] at hb0
    · exfalso
      have hh4 := prefix_cert_h4 hord hnb rfl (p := row21P) h4lt (by simpa [hm4_v, row21P] using hpm4) hr0_4 row21_cert_ok
      have h14 : x1 < x4 := ((hasBit_predMask σ (le_of_lt h4lt) x4 0).mp (by rw [show predMask σ (le_of_lt h4lt) x4 = 7 from hm4_v]; rfl)).2
      have h24 : x2 < x4 := ((hasBit_predMask σ (le_of_lt h4lt) x4 1).mp (by rw [show predMask σ (le_of_lt h4lt) x4 = 7 from hm4_v]; rfl)).2
      exact hrule_37 hh4 h14 h24
  -- From `m4 = 1`: `x1 < x4` is the UNIQUE predecessor of `x4`, and Row 11 gives `h_4 > 3.900`,
  -- forbidding `x4 < x5`!
  have hh4_gt39 : (3900 / 1000 : ℝ) < expRank P x4 :=
    prefix_cert_m hord hnb rfl (p := row11P) h4lt (by simpa [hm4_1, row11P] using hpm4) (restr_neg_one (le_of_lt h4lt)) row11_cert_ok
  have huniq4 : ∀ z : P, z < x4 ↔ z = x1 := fun z => by
    constructor
    · intro hz
      have hz_lt : (σ.symm z).val < 3 := by have := Fin.lt_def.mp (hlin hz); simpa [x4] using this
      have hb : hasBit m4 (σ.symm z).val = true := by
        rw [hasBit_predMask]; refine ⟨by omega, ?_⟩; unfold namedElem; simpa using hz
      rw [hm4_1] at hb
      have hz0 : (σ.symm z).val = 0 := by
        interval_cases hv : (σ.symm z).val
        · rfl
        · simp [hasBit] at hb
        · simp [hasBit] at hb
      exact σ.symm.injective (Fin.ext (by simp [x1, hz0]))
    · rintro rfl
      exact ((hasBit_predMask σ (le_of_lt h4lt) x4 0).mp (by rw [show predMask σ (le_of_lt h4lt) x4 = 1 from hm4_1]; rfl)).2
  have h1_lt_4 : x1 < x4 := (huniq4 x1).mpr rfl
  have hnot_4_lt_5 : ¬ x4 < x5 := fun h45 => by
    have hM4 : expPredRank P x4 = expRank P x1 := expPredRank_eq_of_unique_pred huniq4
    have hw4 : waitTime P x4 = expRank P x4 - expRank P x1 := by
      rw [waitTime_eq_expRank_sub_expPredRank, hM4]
    have hgap45 : waitTime P x4 ≤ expRank P x5 - expRank P x4 :=
      le_trans (le_max_left _ _) (expRank_sub_ge_max_wait h45)
    have hd5 := prop_disp_lt_975 hord hnb ⟨4, by omega⟩
    rw [abs_lt] at hd5
    dsimp only [x1, x4, x5] at *; norm_num at *; linarith
  -- Helper: `predMask` consistency across `a = 4, 5, 6` for elements `x1, x2, x3, x4`:
  have hpm_lift : ∀ {a b : ℕ} (ha : a ≤ Fintype.card P) (hb : b ≤ Fintype.card P) (hab : a ≤ b)
      (j : Fin a), predMask σ hb (namedElem σ ha j) = predMask σ ha (namedElem σ ha j) := by
    intro a b ha hb hab j
    apply Nat.eq_of_testBit_eq; intro k
    rw [← hasBit_eq_testBit, ← hasBit_eq_testBit]
    apply Bool.eq_iff_iff.mpr; rw [hasBit_predMask, hasBit_predMask]
    constructor
    · rintro ⟨hkb, hlt⟩
      have hkj : k < j.val := by have := Fin.lt_def.mp (hlin hlt); simpa [namedElem] using this
      exact ⟨lt_trans hkj j.isLt, hlt⟩
    · rintro ⟨hka, hlt⟩; exact ⟨lt_of_lt_of_le hka hab, hlt⟩
  -- Determine `m5 = predMask σ (le_of_lt h5lt) x5`:
  set m5 := predMask σ (le_of_lt h5lt) x5
  have hm5_lt8 : m5 < 8 := by
    have hsub : submask 5 m5 7 = true := by
      rw [submask_iff]; intro k _ hbk
      have hlt := predMask_lt_two_pow_self (le_of_lt h5lt) hlin ⟨4, by omega⟩ k hbk
      have hne3 : k ≠ 3 := fun h => by
        subst h; exact hnot_4_lt_5 ((hasBit_predMask σ (le_of_lt h5lt) x5 3).mp hbk).2
      interval_cases k <;> first | rfl | omega
    have := le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1); omega
  have hm5_ne0 : m5 ≠ 0 := by
    rcases habove_1_or_2 ⟨4, by omega⟩ (by dsimp only; omega) with h1 | h2
    · intro h0; have hb : hasBit m5 0 = true := (hasBit_predMask _ _ _ 0).mpr ⟨by omega, h1⟩
      rw [h0, hasBit_zero] at hb; simp at hb
    · intro h0; have hb : hasBit m5 1 = true := (hasBit_predMask _ _ _ 1).mpr ⟨by omega, h2⟩
      rw [h0, hasBit_zero] at hb; simp at hb
  -- `PrefixMatches` for `a = 5`:
  have hpm5 : PrefixMatches σ [0, 0, 1, 1, m5] (le_of_lt h5lt) := by
    refine prefixMatches_of_predMasks (p := [0, 0, 1, 1, m5]) (le_of_lt h5lt) hlin ?_ ?_
    · intro i hi k hk
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp [getNat, hasBit_zero] at hk
      · simp [getNat, hasBit_zero] at hk
      · change hasBit 1 k = true at hk
        by_contra hge; push Not at hge
        have : 1 < 2 ^ k := by
          calc 1 < 2 ^ 2 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
        rw [hasBit_of_lt_two_pow this] at hk; simp at hk
      · change hasBit 1 k = true at hk
        by_contra hge; push Not at hge
        have : 1 < 2 ^ k := by
          calc 1 < 2 ^ 3 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
        rw [hasBit_of_lt_two_pow this] at hk; simp at hk
      · change hasBit m5 k = true at hk
        exact predMask_lt_two_pow_self (le_of_lt h5lt) hlin ⟨4, by omega⟩ k hk
    · intro j
      fin_cases j
      · change predMask σ (le_of_lt h5lt) x1 = 0
        rw [show x1 = namedElem σ (le_of_lt h4lt) ⟨0, by omega⟩ from rfl, hpm_lift _ _ (by omega)]
        apply Nat.eq_of_testBit_eq; intro k; rw [← hasBit_eq_testBit, Nat.zero_testBit]
        cases hb : hasBit (predMask σ (le_of_lt h4lt) (namedElem σ (le_of_lt h4lt) ⟨0, by omega⟩)) k
        · rfl
        · exfalso; exact hmin1 _ ((hasBit_predMask _ _ _ k).mp hb).2
      · change predMask σ (le_of_lt h5lt) x2 = 0
        rw [show x2 = namedElem σ (le_of_lt h4lt) ⟨1, by omega⟩ from rfl, hpm_lift _ _ (by omega)]
        exact hm2_0
      · change predMask σ (le_of_lt h5lt) x3 = 1
        rw [show x3 = namedElem σ (le_of_lt h4lt) ⟨2, by omega⟩ from rfl, hpm_lift _ _ (by omega)]
        exact hm3_1
      · change predMask σ (le_of_lt h5lt) x4 = 1
        rw [show x4 = namedElem σ (le_of_lt h4lt) ⟨3, by omega⟩ from rfl, hpm_lift _ _ (by omega)]
        exact hm4_1
      · rfl
  -- Determine `m6 = predMask σ (le_of_lt h6lt) x6`:
  set m6 := predMask σ (le_of_lt h6lt) x6
  have hm6_lt : m6 < 32 := by
    have hlt6 := predMask_lt_two_pow_self (le_of_lt h6lt) hlin ⟨5, by omega⟩
    have hsub : submask 6 m6 31 = true := by
      rw [submask_iff]; intro k _ hbk
      have := hlt6 k hbk; interval_cases k <;> rfl
    have := le_of_submask hsub (fun k hk => ((hasBit_predMask _ _ _ k).mp hk).1); omega
  have hm6_ne0 : m6 ≠ 0 := by
    rcases habove_1_or_2 ⟨5, by omega⟩ (by dsimp only; omega) with h1 | h2
    · intro h0; have hb : hasBit m6 0 = true := (hasBit_predMask _ _ _ 0).mpr ⟨by omega, h1⟩
      rw [h0, hasBit_zero] at hb; simp at hb
    · intro h0; have hb : hasBit m6 1 = true := (hasBit_predMask _ _ _ 1).mpr ⟨by omega, h2⟩
      rw [h0, hasBit_zero] at hb; simp at hb
  have hpm6 : PrefixMatches σ [0, 0, 1, 1, m5, m6] (le_of_lt h6lt) := by
    refine prefixMatches_of_predMasks (p := [0, 0, 1, 1, m5, m6]) (le_of_lt h6lt) hlin ?_ ?_
    · intro i hi k hk
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp [getNat, hasBit_zero] at hk
      · simp [getNat, hasBit_zero] at hk
      · change hasBit 1 k = true at hk
        by_contra hge; push Not at hge
        rw [hasBit_of_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hge))] at hk; simp at hk
      · change hasBit 1 k = true at hk
        by_contra hge; push Not at hge
        rw [hasBit_of_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) hge))] at hk; simp at hk
      · change hasBit m5 k = true at hk
        exact predMask_lt_two_pow_self (le_of_lt h5lt) hlin ⟨4, by omega⟩ k hk
      · change hasBit m6 k = true at hk
        exact predMask_lt_two_pow_self (le_of_lt h6lt) hlin ⟨5, by omega⟩ k hk
    · intro j
      fin_cases j
      · change predMask σ (le_of_lt h6lt) x1 = 0
        rw [show x1 = namedElem σ (le_of_lt h4lt) ⟨0, by omega⟩ from rfl, hpm_lift _ _ (by omega)]
        apply Nat.eq_of_testBit_eq; intro k; rw [← hasBit_eq_testBit, Nat.zero_testBit]
        cases hb : hasBit (predMask σ (le_of_lt h4lt) (namedElem σ (le_of_lt h4lt) ⟨0, by omega⟩)) k
        · rfl
        · exfalso; exact hmin1 _ ((hasBit_predMask _ _ _ k).mp hb).2
      · change predMask σ (le_of_lt h6lt) x2 = 0
        rw [show x2 = namedElem σ (le_of_lt h4lt) ⟨1, by omega⟩ from rfl, hpm_lift _ _ (by omega)]; exact hm2_0
      · change predMask σ (le_of_lt h6lt) x3 = 1
        rw [show x3 = namedElem σ (le_of_lt h4lt) ⟨2, by omega⟩ from rfl, hpm_lift _ _ (by omega)]; exact hm3_1
      · change predMask σ (le_of_lt h6lt) x4 = 1
        rw [show x4 = namedElem σ (le_of_lt h4lt) ⟨3, by omega⟩ from rfl, hpm_lift _ _ (by omega)]; exact hm4_1
      · change predMask σ (le_of_lt h6lt) x5 = m5
        rw [show x5 = namedElem σ (le_of_lt h5lt) ⟨4, by omega⟩ from rfl, hpm_lift _ _ (by omega)]; rfl
      · rfl
  -- Downward-closure helpers for `m6` under `x1 < x3`, `x1 < x4`, and `m5 < x5`:
  have hm6_c3 : hasBit m6 2 = true → hasBit m6 0 = true :=
    predMask_closed (le_of_lt h6lt) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) h1_lt_3
  have hm6_c4 : hasBit m6 3 = true → hasBit m6 0 = true :=
    predMask_closed (le_of_lt h6lt) (i := ⟨0, by omega⟩) (j := ⟨3, by omega⟩) h1_lt_4
  -- Exhaust `m5 ∈ {1..7}` and `m6 ∈ {1..31}` to prove `m5 = 7 ∧ m6 = 7`!
  have hm56_eq : m5 = 7 ∧ m6 = 7 := by
    interval_cases hm5_v : m5
    · exact absurd rfl hm5_ne0
    · exact (prefix_cert_x hord hnb (p := row22P) h5lt hpm5 hr0_5 row22_cert_ok).elim
    · exact (prefix_cert_x hord hnb (p := row23P) h5lt hpm5 hr0_5 row23_cert_ok).elim
    · exfalso
      have h15 : x1 < x5 := ((hasBit_predMask σ (le_of_lt h5lt) x5 0).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 3 from hm5_v]; rfl)).2
      have h25 : x2 < x5 := ((hasBit_predMask σ (le_of_lt h5lt) x5 1).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 3 from hm5_v]; rfl)).2
      exact hm5_eq3_false hord hnb h6lt hm6_lt hm6_ne0 hpm6 hr0_6 hm6_c3 hm6_c4
        (predMask_closed (le_of_lt h6lt) (i := ⟨0, by omega⟩) (j := ⟨4, by omega⟩) h15)
        (predMask_closed (le_of_lt h6lt) (i := ⟨1, by omega⟩) (j := ⟨4, by omega⟩) h25)
    · exfalso
      have hb2 : hasBit m5 2 = true := by rw [hm5_v]; rfl
      have hb0 := predMask_closed (le_of_lt h5lt) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) h1_lt_3 hb2
      simp [show predMask σ (le_of_lt h5lt) x5 = 4 from hm5_v, hasBit] at hb0
    · exfalso
      have h15 : x1 < x5 := ((hasBit_predMask σ (le_of_lt h5lt) x5 0).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 5 from hm5_v]; rfl)).2
      have h35 : x3 < x5 := ((hasBit_predMask σ (le_of_lt h5lt) x5 2).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 5 from hm5_v]; rfl)).2
      exact hm5_eq5_false hord hnb h6lt hm6_lt hm6_ne0 hpm6 hr0_6 hm6_c3 hm6_c4
        (predMask_closed (le_of_lt h6lt) (i := ⟨0, by omega⟩) (j := ⟨4, by omega⟩) h15)
        (predMask_closed (le_of_lt h6lt) (i := ⟨2, by omega⟩) (j := ⟨4, by omega⟩) h35)
    · exfalso
      have hb2 : hasBit m5 2 = true := by rw [hm5_v]; rfl
      have hb0 := predMask_closed (le_of_lt h5lt) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) h1_lt_3 hb2
      simp [show predMask σ (le_of_lt h5lt) x5 = 6 from hm5_v, hasBit] at hb0
    · have h15 : x1 < x5 := ((hasBit_predMask σ (le_of_lt h5lt) x5 0).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 7 from hm5_v]; rfl)).2
      have h25 : x2 < x5 := ((hasBit_predMask σ (le_of_lt h5lt) x5 1).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 7 from hm5_v]; rfl)).2
      have h35 : x3 < x5 := ((hasBit_predMask σ (le_of_lt h5lt) x5 2).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 7 from hm5_v]; rfl)).2
      exact ⟨rfl, hm5_eq7_m6_eq7 hord hnb h6lt hm6_lt hm6_ne0 hpm6 hr0_6 hm6_c3 hm6_c4
        (predMask_closed (le_of_lt h6lt) (i := ⟨0, by omega⟩) (j := ⟨4, by omega⟩) h15)
        (predMask_closed (le_of_lt h6lt) (i := ⟨1, by omega⟩) (j := ⟨4, by omega⟩) h25)
        (predMask_closed (le_of_lt h6lt) (i := ⟨2, by omega⟩) (j := ⟨4, by omega⟩) h35)⟩
  -- =========================================================================
  -- STEP 3: Eliminate `(0, 0, 1, 1, 7, 7)` using Rows 60, 61, 62, 63!
  -- =========================================================================
  have hpm6_77 : PrefixMatches σ [0, 0, 1, 1, 7, 7] (le_of_lt h6lt) := by
    simpa [hm56_eq.1, hm56_eq.2] using hpm6
  -- Row 60: `h_6 > 6.300`!
  have hh6_gt : (6300 / 1000 : ℝ) < expRank P x6 :=
    prefix_cert_h6 hord hnb rfl (p := row60P) h6lt hpm6_77 hr0_6 row60_cert_ok
  -- Exclude any exterior element `j ≥ 6` (1-based `k ≥ 7`) with sole strict predecessor `x1`!
  have hno_code1_ge6 : ∀ j : Fin (Fintype.card P), 6 ≤ j.val → ¬ (∀ u : P, u < σ j ↔ u = x1) := by
    intro j hj6 hj_c1
    have hMj : expPredRank P (σ j) = expRank P x1 := expPredRank_eq_of_unique_pred hj_c1
    let prevJ : Fin (Fintype.card P) := ⟨j.val - 1, by omega⟩
    have hincomp1 : ¬ σ prevJ ≤ σ j := fun h => by
      rcases lt_or_eq_of_le h with hlt | heq
      · have heq1 := (hj_c1 _).mp hlt
        have := congrArg Fin.val (σ.injective heq1); dsimp [prevJ, x1] at this; omega
      · have := congrArg Fin.val (σ.injective heq); dsimp [prevJ] at this; omega
    have hincomp2 : ¬ σ j ≤ σ prevJ := fun h => by
      rcases lt_or_eq_of_le h with hlt | heq
      · have := Fin.lt_def.mp (hlin hlt); simp [prevJ] at this; omega
      · have := congrArg Fin.val (σ.injective heq); dsimp [prevJ] at this; omega
    have hcon := consec_probLt_and_strict_of_le_third hord hnb3 (show prevJ.val + 1 < Fintype.card P by dsimp [prevJ]; omega)
    have hpj : probLt P (σ j) (σ prevJ) ≤ qCut := by
      have hjeq : (⟨prevJ.val + 1, by dsimp [prevJ]; omega⟩ : Fin (Fintype.card P)) = j := by
        ext; dsimp [prevJ]; omega
      rw [← hjeq]; exact le_trans hcon.1 hnb
    have hB97 : prob P (fun f : LinExt P => rank f (σ prevJ) < predRank f (σ j)) ≤ 97 / 1000 := by
      have hB_eq : prob P (fun f : LinExt P => rank f (σ prevJ) < predRank f (σ j)) = probLt P (σ prevJ) x1 := by
        unfold probLt; rw [prob_eq_expect, prob_eq_expect]
        congr 1; funext f
        have hpr : predRank f (σ j) = rank f x1 := by
          unfold predRank predSet
          have hset : Finset.univ.filter (fun z : P => z < σ j) = {x1} := by ext z; simp [hj_c1]
          rw [hset]; simp
        simp only [hpr, rank_lt_rank_iff]
      rw [hB_eq]; exact hB_any_le_097 prevJ (by dsimp [prevJ]; omega)
    have hsp := expRank_add_ge_spacing hord hnb 5 (j.val - 6) (by omega)
    have hsp_eq : (⟨5 + (j.val - 6), by omega⟩ : Fin (Fintype.card P)) = prevJ := by
      ext; dsimp [prevJ]; omega
    rw [hsp_eq] at hsp
    have hH0_nn : 0 ≤ expRank P (σ prevJ) - expPredRank P (σ j) := by
      rw [hMj]
      have hnn : (0 : ℝ) ≤ ((j.val - 6 : ℕ) : ℝ) := Nat.cast_nonneg _
      dsimp only [x6] at hh6_gt; linarith
    have hdel := lem_delayed_B_097 hincomp1 hincomp2 hpj (by rw [hMj]; have hnn : (0 : ℝ) ≤ ((j.val - 6 : ℕ) : ℝ) := Nat.cast_nonneg _; dsimp only [x1, x6] at hh1_lt hh6_gt ⊢; linarith) hB97
    have hnext := lem_delayed_next hord hnb j
    rw [hMj] at hdel hnext
    have hup := hnext_upper j
    have hcast : ((j.val + 2 : ℕ) : ℝ) = ((j.val - 6 : ℕ) : ℝ) + 8 := by
      have : j.val + 2 = (j.val - 6) + 8 := by omega
      exact_mod_cast this
    have hnn_d : (0 : ℝ) ≤ ((j.val - 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hcast] at hup
    dsimp only [x6] at hh6_gt
    linarith
  -- Hence restriction `r = 1` holds!
  have hr1_6 : ∀ u : P, 6 ≤ (σ.symm u).val →
      (∀ v : P, 6 ≤ (σ.symm v).val → ¬ (v < u)) → (1 : ℤ) < (predMask σ (le_of_lt h6lt) u : ℤ) := by
    intro u hu6 hmin_ext
    have hgt0 := hr0_6 u hu6 hmin_ext
    by_contra hle1; push Not at hle1
    have hm_eq1 : predMask σ (le_of_lt h6lt) u = 1 := by omega
    -- Since `u` is minimal in `Exterior`, every strict predecessor `w < u` lies in `A`, hence `w = x1`!
    apply hno_code1_ge6 (σ.symm u) hu6
    intro w; simp only [Equiv.apply_symm_apply]
    constructor
    · intro hwu
      have hw6 : (σ.symm w).val < 6 := by
        by_contra hge; push Not at hge; exact hmin_ext w hge hwu
      have hb : hasBit (predMask σ (le_of_lt h6lt) u) (σ.symm w).val = true := by
        rw [hasBit_predMask]; refine ⟨hw6, ?_⟩; unfold namedElem; simpa using hwu
      rw [hm_eq1] at hb
      have hw0 : (σ.symm w).val = 0 := by
        by_contra hne
        have : 1 < 2 ^ (σ.symm w).val := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (σ.symm w).val := Nat.pow_le_pow_right (by omega) (by omega)
        rw [hasBit_of_lt_two_pow this] at hb; simp at hb
      exact σ.symm.injective (Fin.ext (by simp [x1, hw0]))
    · rintro rfl
      exact ((hasBit_predMask σ (le_of_lt h6lt) u 0).mp (by rw [hm_eq1]; rfl)).2
  -- Row 61: `Pr(rank f x2 > 3) < 150 / 1000`!
  have hprob_r2_gt3 : prob P (fun f : LinExt P => 3 < rank f x2) < 150 / 1000 :=
    (prefix_cert_b hord hnb rfl (p := row61P) h6lt hpm6_77 hr1_6 row61_cert_ok).2
  -- Row 62: delayed-gap linear combination `> 8.980`!
  have hrow62 := prefix_cert_d hord hnb rfl (p := row62P) h6lt hpm6_77 hr1_6 row62_cert_ok
  -- Row 63: some exterior element `j ≥ 6` has all its predecessors in `{x1, x2}` (and contains `x2`)!
  have hex_c23 : ∃ j : Fin (Fintype.card P), 6 ≤ j.val ∧ x2 < σ j ∧ ∀ u : P, u < σ j → u = x1 ∨ u = x2 := by
    by_contra hno23; push Not at hno23
    have hr3_6 : ∀ u : P, 6 ≤ (σ.symm u).val →
        (∀ v : P, 6 ≤ (σ.symm v).val → ¬ (v < u)) → (3 : ℤ) < (predMask σ (le_of_lt h6lt) u : ℤ) := by
      intro u hu6 hmin_ext
      have hgt1 := hr1_6 u hu6 hmin_ext
      by_contra hle3; push Not at hle3
      have hm23 : predMask σ (le_of_lt h6lt) u = 2 ∨ predMask σ (le_of_lt h6lt) u = 3 := by omega
      have h2u : x2 < u := by
        have hb : hasBit (predMask σ (le_of_lt h6lt) u) 1 = true := by
          rcases hm23 with h | h <;> (rw [h]; rfl)
        exact ((hasBit_predMask σ (le_of_lt h6lt) u 1).mp hb).2
      obtain ⟨w, hwu, hwn1, hwn2⟩ := hno23 (σ.symm u) hu6 (by simpa using h2u)
      simp only [Equiv.apply_symm_apply] at hwu
      have hw6 : (σ.symm w).val < 6 := by
        by_contra hge; push Not at hge; exact hmin_ext w hge hwu
      have hb : hasBit (predMask σ (le_of_lt h6lt) u) (σ.symm w).val = true := by
        rw [hasBit_predMask]; refine ⟨hw6, ?_⟩; unfold namedElem; simpa using hwu
      have hw_ge2 : 2 ≤ (σ.symm w).val := by
        by_contra hlt; push Not at hlt
        interval_cases hv : (σ.symm w).val
        · exact hwn1 (σ.symm.injective (Fin.ext (by simp [x1, hv])))
        · exact hwn2 (σ.symm.injective (Fin.ext (by simp [x2, hv])))
      have hlt_pow : predMask σ (le_of_lt h6lt) u < 2 ^ (σ.symm w).val := by
        have h4 : 4 ≤ 2 ^ (σ.symm w).val := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hw_ge2)
        rcases hm23 with h | h <;> omega
      rw [hasBit_of_lt_two_pow hlt_pow] at hb; simp at hb
    exact prefix_cert_x hord hnb (p := row63P) h6lt hpm6_77 hr3_6 row63_cert_ok
  -- Pick the LEAST `kFin ≥ 6` satisfying `x2 < σ kFin ∧ ∀ u < σ kFin, u = x1 ∨ u = x2`!
  let S23 := Finset.univ.filter fun j : Fin (Fintype.card P) =>
    6 ≤ j.val ∧ x2 < σ j ∧ ∀ u : P, u < σ j → u = x1 ∨ u = x2
  have hS23_ne : S23.Nonempty := by
    obtain ⟨j, hj6, h2j, hsub⟩ := hex_c23
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj6, h2j, hsub⟩⟩
  let kFin := S23.min' hS23_ne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S23 hS23_ne)
  have hk_ge6 : 6 ≤ kFin.val := hk_mem.2.1
  have h2_lt_k : x2 < σ kFin := hk_mem.2.2.1
  have hk_preds : ∀ u : P, u < σ kFin → u = x1 ∨ u = x2 := hk_mem.2.2.2
  -- Every label `j ∈ {2, ..., kFin.val - 1}` (1-based `3 .. k - 1`) lies above `x1`!
  have hall_above_x1 : ∀ (j : Fin (Fintype.card P)), 2 ≤ j.val → j.val < kFin.val → x1 < σ j := by
    intro j
    induction hj_val : j.val using Nat.strong_induction_on generalizing j with
    | ind n ih =>
      intro hn2 hnk
      subst hj_val
      by_cases hlt6 : j.val < 6
      · interval_cases hv : j.val
        · have : σ j = x3 := congrArg σ (Fin.ext hv); rw [this]; exact h1_lt_3
        · have : σ j = x4 := congrArg σ (Fin.ext hv); rw [this]; exact h1_lt_4
        · have : σ j = x5 := congrArg σ (Fin.ext hv); rw [this]
          exact ((hasBit_predMask σ (le_of_lt h5lt) x5 0).mp (by rw [show predMask σ (le_of_lt h5lt) x5 = 7 from hm56_eq.1]; rfl)).2
        · have : σ j = x6 := congrArg σ (Fin.ext hv); rw [this]
          exact ((hasBit_predMask σ (le_of_lt h6lt) x6 0).mp (by rw [show predMask σ (le_of_lt h6lt) x6 = 7 from hm56_eq.2]; rfl)).2
      · by_contra hnot1
        -- Every strict predecessor `u < σ j` cannot lie above `x1`, so `u = x2`, making `j ∈ S23`!
        have hj_preds : ∀ u : P, u < σ j → u = x1 ∨ u = x2 := by
          intro u huj
          have hu_lt : (σ.symm u).val < j.val := by have := Fin.lt_def.mp (hlin huj); simpa using this
          by_cases hu2 : (σ.symm u).val < 2
          · interval_cases hv : (σ.symm u).val
            · left; exact σ.symm.injective (Fin.ext (by simp [x1, hv]))
            · right; exact σ.symm.injective (Fin.ext (by simp [x2, hv]))
          · exfalso
            have h1u := ih (σ.symm u).val hu_lt (σ.symm u) rfl (by omega) (by omega)
            simp only [Equiv.apply_symm_apply] at h1u
            exact hnot1 (lt_trans h1u huj)
        have h2j : x2 < σ j := by
          rcases habove_1_or_2 j hn2 with h1 | h2
          · exact (hnot1 h1).elim
          · exact h2
        have hj_in : j ∈ S23 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2j, hj_preds⟩
        have hle := Fin.le_def.mp (Finset.min'_le S23 j hj_in)
        omega
  -- Now bound `M_k ≤ T_0 = h_1 + h_2 - 1` and `B = Pr(rank f (σ prevK) < predRank f (σ kFin)) ≤ 150/1000`!
  let prevK : Fin (Fintype.card P) := ⟨kFin.val - 1, by omega⟩
  have h1_lt_prev : x1 < σ prevK := hall_above_x1 prevK (by dsimp [prevK]; omega) (by dsimp [prevK]; omega)
  have hMk_le_T0 : expPredRank P (σ kFin) ≤ expRank P x1 + expRank P x2 - 1 := by
    unfold expPredRank expRank
    rw [← expect_add, ← expect_const (P := P) 1, ← expect_sub]
    refine expect_mono fun f => ?_
    -- `predRank f (σ kFin) ≤ max (rank f x1) (rank f x2) = rank f x1 + rank f x2 - 1`!
    have hmin_eq1 : min (rank f x1) (rank f x2) = 1 := by
      let m := f.1.symm ⟨0, by omega⟩
      have hm_min : ∀ w : P, ¬ w < m := fun w hw => by
        have := Fin.lt_def.mp (f.2 hw); simp only [m, Equiv.apply_symm_apply] at this; omega
      have hp1 := rank_pos f x1; have hp2 := rank_pos f x2
      rcases hsole m hm_min with h1 | h2
      · have hr1 : rank f x1 = 1 := by unfold rank; rw [← h1]; simp [m]
        rw [hr1]; omega
      · have hr2 : rank f x2 = 1 := by unfold rank; rw [← h2]; simp [m]
        rw [hr2]; omega
    have hpr_le : predRank f (σ kFin) ≤ max (rank f x1) (rank f x2) := by
      unfold predRank predSet
      split_ifs with hne
      · refine Finset.sup'_le _ _ fun u hu => ?_
        rcases hk_preds u (Finset.mem_filter.mp hu).2 with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact Nat.zero_le _
    have hnat : max (rank f x1) (rank f x2) + 1 = rank f x1 + rank f x2 := by omega
    have hcast : (predRank f (σ kFin) : ℝ) + 1 ≤ (rank f x1 : ℝ) + (rank f x2 : ℝ) := by
      exact_mod_cast (show predRank f (σ kFin) + 1 ≤ rank f x1 + rank f x2 by omega)
    linarith
  have hB150 : prob P (fun f : LinExt P => rank f (σ prevK) < predRank f (σ kFin)) ≤ 150 / 1000 := by
    by_cases h2p : x2 < σ prevK
    · -- Both `x1 < σ prevK` and `x2 < σ prevK`, so `predRank f (σ kFin) ≤ max(r1, r2) < rank f (σ prevK)`, hence `B = 0`!
      have h0 : prob P (fun f : LinExt P => rank f (σ prevK) < predRank f (σ kFin)) = 0 := by
        rw [prob_eq_expect]
        have hz : (fun f : LinExt P => if rank f (σ prevK) < predRank f (σ kFin) then (1 : ℝ) else 0) = fun _ => 0 := by
          funext f
          have hpr_lt : predRank f (σ kFin) < rank f (σ prevK) := by
            unfold predRank predSet
            split_ifs with hne
            · refine (Finset.sup'_lt_iff hne).mpr fun u hu => ?_
              rcases hk_preds u (Finset.mem_filter.mp hu).2 with rfl | rfl
              · exact rank_strictMono f h1_lt_prev
              · exact rank_strictMono f h2p
            · exact rank_pos f _
          simp [not_lt_of_gt hpr_lt]
        rw [hz, expect_const]
      rw [h0]; norm_num
    · -- `¬ x2 < σ prevK`: then `prevK.val ≥ 6` (since `x2 < x6`), and `σ prevK` cannot have code `1` (`hno_code1_ge6`),
      -- so `σ prevK` has some predecessor `v ∉ {x1, x2}` (hence `x1 < v < σ prevK`), forcing `3 ≤ rank f (σ prevK)`!
      have hprev_ge6 : 6 ≤ prevK.val := by
        by_contra hlt; push Not at hlt
        have heq5 : prevK.val = 5 := by dsimp [prevK] at *; omega
        have hx6_eq : σ prevK = x6 := congrArg σ (Fin.ext heq5)
        rw [hx6_eq] at h2p
        exact h2p ((hasBit_predMask σ (le_of_lt h6lt) x6 1).mp
          (by rw [show predMask σ (le_of_lt h6lt) x6 = 7 from hm56_eq.2]; rfl)).2
      have hex_v : ∃ v : P, v < σ prevK ∧ v ≠ x1 := by
        by_contra hall; push Not at hall
        apply hno_code1_ge6 prevK hprev_ge6
        intro u
        exact ⟨fun hu => hall u hu, fun h => h ▸ h1_lt_prev⟩
      obtain ⟨v, hv_lt, hv_ne1⟩ := hex_v
      have hv_ne2 : v ≠ x2 := fun h => h2p (h ▸ hv_lt)
      have hv_ge2 : 2 ≤ (σ.symm v).val := by
        by_contra hlt; push Not at hlt
        interval_cases hv : (σ.symm v).val
        · exact hv_ne1 (σ.symm.injective (Fin.ext (by simp [x1, hv])))
        · exact hv_ne2 (σ.symm.injective (Fin.ext (by simp [x2, hv])))
      have hv_lt_k : (σ.symm v).val < kFin.val := by
        have := Fin.lt_def.mp (hlin hv_lt); rw [Equiv.symm_apply_apply] at this; dsimp [prevK] at this; omega
      have h1_lt_v : x1 < v := by
        have := hall_above_x1 (σ.symm v) hv_ge2 hv_lt_k; simpa using this
      have hle_p : prob P (fun f : LinExt P => rank f (σ prevK) < predRank f (σ kFin)) ≤
          prob P (fun f : LinExt P => 3 < rank f x2) := by
        rw [prob_eq_expect, prob_eq_expect]
        refine expect_mono fun f => ?_
        by_cases hlt : rank f (σ prevK) < predRank f (σ kFin)
        · have hr3 : 3 ≤ rank f (σ prevK) := by
            have h1 := rank_pos f x1
            have h2 := rank_strictMono f h1_lt_v
            have h3 := rank_strictMono f hv_lt
            omega
          have hpr_le : predRank f (σ kFin) ≤ max (rank f x1) (rank f x2) := by
            unfold predRank predSet
            split_ifs with hne
            · refine Finset.sup'_le _ _ fun u hu => ?_
              rcases hk_preds u (Finset.mem_filter.mp hu).2 with rfl | rfl
              · exact le_max_left _ _
              · exact le_max_right _ _
            · exact Nat.zero_le _
          have hr1_lt : rank f x1 < rank f (σ prevK) := rank_strictMono f h1_lt_prev
          have hr2_gt3 : 3 < rank f x2 := by omega
          simp [hlt, hr2_gt3]
        · split_ifs <;> norm_num
      exact le_of_lt (lt_of_le_of_lt hle_p hprob_r2_gt3)
  -- Final contradiction from `lem_delayed_B_150` + `lem_delayed_next` + Row 62!
  have hincomp1 : ¬ σ prevK ≤ σ kFin := fun h => by
    rcases lt_or_eq_of_le h with hlt | heq
    · rcases hk_preds _ hlt with h1 | h2
      · have := congrArg Fin.val (σ.injective h1); dsimp [prevK, x1] at this; omega
      · have := congrArg Fin.val (σ.injective h2); dsimp [prevK, x2] at this; omega
    · have := congrArg Fin.val (σ.injective heq); dsimp [prevK] at this; omega
  have hincomp2 : ¬ σ kFin ≤ σ prevK := fun h => by
    rcases lt_or_eq_of_le h with hlt | heq
    · have := Fin.lt_def.mp (hlin hlt); simp [prevK] at this; omega
    · have := congrArg Fin.val (σ.injective heq); dsimp [prevK] at this; omega
  have hcon := consec_probLt_and_strict_of_le_third hord hnb3 (show prevK.val + 1 < Fintype.card P by dsimp [prevK]; omega)
  have hpk : probLt P (σ kFin) (σ prevK) ≤ qCut := by
    have hkeq : (⟨prevK.val + 1, by dsimp [prevK]; omega⟩ : Fin (Fintype.card P)) = kFin := by
      ext; dsimp [prevK]; omega
    rw [← hkeq]; exact le_trans hcon.1 hnb
  have hsp := expRank_add_ge_spacing hord hnb 5 (kFin.val - 6) (by omega)
  have hsp_eq : (⟨5 + (kFin.val - 6), by omega⟩ : Fin (Fintype.card P)) = prevK := by
    ext; dsimp [prevK]; omega
  rw [hsp_eq] at hsp
  have hd2 := prop_disp_lt_975 hord hnb ⟨1, by omega⟩
  rw [abs_lt] at hd2
  have hH0_nn : 0 ≤ expRank P (σ prevK) - expPredRank P (σ kFin) := by
    have hnn : (0 : ℝ) ≤ ((kFin.val - 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [x1, x2, x6] at hh1_lt hh6_gt hMk_le_T0 ⊢
    norm_num at hd2; linarith
  have hdel := lem_delayed_B_150 hincomp1 hincomp2 hpk (by have hnn : (0 : ℝ) ≤ ((kFin.val - 6 : ℕ) : ℝ) := Nat.cast_nonneg _; dsimp only [x1, x2, x6] at hh1_lt hh6_gt hMk_le_T0 ⊢; norm_num at hd2; linarith) hB150
  have hnext := lem_delayed_next hord hnb kFin
  have hup := hnext_upper kFin
  have hcast : ((kFin.val + 2 : ℕ) : ℝ) = ((kFin.val - 6 : ℕ) : ℝ) + 8 := by
    have : kFin.val + 2 = (kFin.val - 6) + 8 := by omega
    exact_mod_cast this
  have hnn_d : (0 : ℝ) ≤ ((kFin.val - 6 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hcast] at hup
  dsimp only [x1, x2, x6] at hrow62 hMk_le_T0 hh6_gt ⊢
  linarith

/-- **Theorem 1 (`thm_neighbor_gt_311`)**:
    Every finite nonchain poset `P` and every expected-rank nondecreasing ordering `σ` satisfy
    `neighborBalance P σ > 311 / 1000`. -/
theorem thm_neighbor_gt_311 {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) :
    (311 / 1000 : ℝ) < neighborBalance P σ := by
  by_contra hle
  push Not at hle
  have hnb : neighborBalance P σ ≤ qCut := hle
  obtain ⟨Q, hFQ, hPQ, τ, _, hncQ, hnoQ, hordQ, hnbQ⟩ :=
    reduce_no_unique_min (Fintype.card P) P rfl hnc σ hord
  obtain ⟨R, hFR, hPR, σR, hnR, _, hnoR, hordR, hnbR⟩ :=
    pad_top_chain10 hncQ hnoQ hordQ (by rw [hnbQ]; exact hnb)
  exact thm_main_reduced hnR hnoR hordR (by rw [hnbR, hnbQ]; exact hnb)

end PosetNeighbors0311
