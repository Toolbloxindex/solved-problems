module

public import DAdderioDyck.ModularLaw

/-!
# Constructive Sharpness Counterexamples (Section 5)

This module proves, completely constructively and via kernel-checked proofs only, that BOTH
hypotheses in our main theorems are sharp:

1. **Example 5.1 (`clawGraph` on `Fin 4`)**: `K_{1,3} = ([4], {(0,1), (0,2), (0,3)})` is a
   naturally labelled interval graph (`claw_isInterval`) that is NOT a Dyck graph (`claw_not_dyck`).
   We compute explicitly:
   - `NPoly clawGraph comp31 = 3 + 6 * Polynomial.X` (`claw_NPoly_31`),
   - `NPoly clawGraph comp13 = 3 * Polynomial.X + 6 * Polynomial.X ^ 2` (`claw_NPoly_13`),
   and deduce `claw_sharpness`: Conjecture 11.3 fails on `clawGraph` even though Conjectures 11.4
   and 11.1 hold on `clawGraph`.

2. **Example 5.2 (`nonCoCompGraph` on `Fin 3`)**: `G = ([3], {(0, 2)})` is NOT a co-comparability
   graph (`nonCoCompGraph_not_cocomp`). We compute explicitly:
   - `[M_{(3)}] ω χ_G[X; q] = 1 + q` (`nonCoComp_lhs_coeff`),
   - `[M_{(3)}] ∑_{α ⊨ 3} (N_{G, α}(q) / z_α) Ψ_α = 1 + (4/3) q` (`nonCoComp_rhs_coeff`),
   refuting Conjecture 11.1 (`nonCoComp_refutes_conj_11_1`), and similarly at the explicit forest
   `S = ∅` we obtain `[M_{(3)}] ω R_{G, ∅} = 1 ≠ 4/3`, refuting Conjecture 11.4
   (`nonCoComp_refutes_conj_11_4`).
-/

@[expose] public section

namespace DAdderioDyck

/-! ## Helper: Length-1 Segments Are Always Admissible -/

lemma isAdmissibleSeg_singleton {n : ℕ} (G : LabelledGraph n) (x : Fin n) :
    IsAdmissibleSeg G [x] :=
  ⟨fun _ hi => by simp at hi, fun _ hr hlt => by simp at hlt; omega⟩

/-! ## Example 5.1: The Claw Graph `K_{1,3} ∈ IG_4 \ DG_4` -/

/-- The labelled claw graph `K_{1,3}` on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def clawGraph : LabelledGraph 4 where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

instance clawGraph.decidableRel : DecidableRel clawGraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

lemma claw_isInterval : IsIntervalGraph clawGraph := by
  intro i k j hik hkj hij
  rcases hij with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl ⟨rfl, ne_of_gt hik⟩
  · exact absurd (lt_of_lt_of_le hik hkj) (not_lt_of_ge (Fin.zero_le _))

lemma claw_not_dyck : ¬ IsDyckGraph clawGraph := by
  intro h
  have h1 := (isDyckGraph_iff_between clawGraph).mp h (0 : Fin 4) 1 3
    (by decide) (by decide) (Or.inl ⟨rfl, by decide⟩)
  rcases h1.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact absurd h2 (by decide)

/-- The composition `(3, 1)` of `4`. -/
def comp31 : Composition 4 where
  parts := [3, 1]
  pos a ha := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega
  sum_eq := rfl

/-- The composition `(1, 3)` of `4`. -/
def comp13 : Composition 4 where
  parts := [1, 3]
  pos a ha := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega
  sum_eq := rfl

lemma comp13_lambdaOf : comp13.lambdaOf = comp31 := by
  apply Composition.ext
  have hperm : comp13.lambdaOf.parts.Perm comp31.parts :=
    (comp13.lambdaOf_perm).trans (by
      show ([1, 3] : List ℕ).Perm [3, 1]
      exact List.Perm.swap 3 1 [])
  have hsorted : comp31.parts.Pairwise (· ≥ ·) := by
    show ([3, 1] : List ℕ).Pairwise (· ≥ ·)
    decide
  exact List.Perm.eq_of_pairwise' comp13.lambdaOf_sorted hsorted hperm

lemma claw_ltP (u v : Fin 4) : ltP clawGraph u v ↔ 0 < u ∧ u < v := by
  unfold ltP clawGraph
  dsimp only
  constructor
  · rintro ⟨huv, hnadj⟩
    refine ⟨?_, huv⟩
    by_contra hle
    have hu0 : u = 0 := Fin.ext (by have : ¬ 0 < u.val := hle; omega)
    exact hnadj (Or.inl ⟨hu0, ne_of_gt (hu0 ▸ huv)⟩)
  · rintro ⟨hu0, huv⟩
    refine ⟨huv, ?_⟩
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · rw [h1] at hu0; exact lt_irrefl _ hu0
    · rw [h1] at huv; exact absurd (lt_trans hu0 huv) (lt_irrefl _)

lemma claw_invTilde (σ : Equiv.Perm (Fin 4)) : invTilde clawGraph σ = (σ.symm 0).val := by
  unfold invTilde invSetTilde
  trans (Finset.range (σ.symm 0).val).card
  · refine Finset.card_bij (fun p _ => (σ.symm p.2).val) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, mem_edgeSet] at hp
      have hu0 : u = 0 := by
        rcases hp.1.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd hp.1.1 (not_lt_of_ge (Fin.zero_le _))
      subst hu0
      exact Finset.mem_range.mpr hp.2
    · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
      simp only [Finset.mem_filter, mem_edgeSet] at h1 h2
      have hu1 : u1 = 0 := by
        rcases h1.1.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd h1.1.1 (not_lt_of_ge (Fin.zero_le _))
      have hu2 : u2 = 0 := by
        rcases h2.1.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd h2.1.1 (not_lt_of_ge (Fin.zero_le _))
      exact Prod.ext (hu1.trans hu2.symm) (σ.symm.injective (Fin.ext heq))
    · intro k hk
      have hlt : k < (σ.symm 0).val := Finset.mem_range.mp hk
      have hk4 : k < 4 := lt_trans hlt (σ.symm 0).isLt
      let v : Fin 4 := σ ⟨k, hk4⟩
      have hv0 : v ≠ 0 := by
        intro h0
        have h1 : (⟨k, hk4⟩ : Fin 4) = σ.symm 0 := by rw [← h0]; simp [v]
        have := congrArg Fin.val h1; dsimp only at this; omega
      refine ⟨(0, v), ?_, by simp [v]⟩
      simp only [Finset.mem_filter, mem_edgeSet]
      refine ⟨⟨Fin.pos_of_ne_zero hv0, Or.inl ⟨rfl, hv0⟩⟩, ?_⟩
      simp only [v, Equiv.symm_apply_apply]
      exact hlt
  · exact Finset.card_range _

lemma claw_isAdmissibleSeg3 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsAdmissibleSeg clawGraph [a, b, c] ↔ (a = 0 ∧ b < c) ∨ b = 0 := by
  constructor
  · intro ⟨hnd, hnm⟩
    have h0 : ¬ ltP clawGraph b a := by simpa using hnd 0 (by simp)
    have h1 : ¬ ltP clawGraph c b := by simpa using hnd 1 (by simp)
    have hr1 : ¬ ltP clawGraph a b := by
      intro hab_p
      exact hnm 1 (by decide) (by simp) (fun s hs => by
        have hs0 : s = 0 := by omega
        subst hs0; simpa using hab_p)
    by_cases hb0 : b = 0
    · exact Or.inr hb0
    · left
      have ha0 : a = 0 := by
        by_contra ha_ne
        have ha_pos : (0 : Fin 4) < a := Fin.pos_of_ne_zero ha_ne
        have hb_pos : (0 : Fin 4) < b := Fin.pos_of_ne_zero hb0
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hr1 ((claw_ltP a b).mpr ⟨ha_pos, hlt⟩)
        · exact h0 ((claw_ltP b a).mpr ⟨hb_pos, hgt⟩)
      refine ⟨ha0, ?_⟩
      have hc0 : c ≠ 0 := fun h => hac (ha0.trans h.symm)
      have hc_pos : (0 : Fin 4) < c := Fin.pos_of_ne_zero hc0
      rcases lt_or_gt_of_ne hbc with hlt | hgt
      · exact hlt
      · exact absurd ((claw_ltP c b).mpr ⟨hc_pos, hgt⟩) h1
  · rintro (⟨rfl, hbc_lt⟩ | rfl)
    · refine ⟨fun i hi => ?_, fun r hr hlt hall => ?_⟩
      · simp only [List.length_cons, List.length_nil] at hi
        have hi' : i < 2 := by omega
        interval_cases i
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, claw_ltP]
          rintro ⟨_, hlt⟩; exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, claw_ltP]
          rintro ⟨_, hlt⟩; exact lt_asymm hbc_lt hlt
      · simp only [List.length_cons, List.length_nil] at hlt
        have h0 := hall 0 hr
        simp only [List.getElem_cons_zero, claw_ltP] at h0
        exact lt_irrefl _ h0.1
    · refine ⟨fun i hi => ?_, fun r hr hlt hall => ?_⟩
      · simp only [List.length_cons, List.length_nil] at hi
        have hi' : i < 2 := by omega
        interval_cases i
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, claw_ltP]
          rintro ⟨h0, _⟩; exact lt_irrefl _ h0
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, claw_ltP]
          rintro ⟨_, hlt⟩; exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
      · simp only [List.length_cons, List.length_nil] at hlt
        have hr' : r < 3 := by omega
        interval_cases r
        · have h0 := hall 0 (by decide)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, claw_ltP] at h0
          exact absurd h0.2 (not_lt_of_ge (Fin.zero_le _))
        · have h1 := hall 1 (by decide)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, claw_ltP] at h1
          exact lt_irrefl _ h1.1

lemma card_perm4_at (p : Fin 4) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ p = 0)).card = 6 := by
  trans (Finset.univ : Finset (Equiv.Perm (Fin 3))).card
  · symm
    refine Finset.card_bij (fun τ _ => consPerm 0 τ * Equiv.swap 0 p) ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
        Equiv.swap_apply_right, consPerm_zero]
    · intro τ1 _ τ2 _ heq
      have h1 : consPermEquiv 3 (0, τ1) = consPermEquiv 3 (0, τ2) := mul_right_cancel heq
      exact congrArg Prod.snd ((consPermEquiv 3).injective h1)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      let σ' : Equiv.Perm (Fin 4) := σ * Equiv.swap 0 p
      obtain ⟨⟨k, τ⟩, hkt⟩ := (consPermEquiv 3).surjective σ'
      have hk : k = 0 := by
        have h0 := Equiv.congr_fun hkt 0
        simpa [consPermEquiv, consPerm_zero, σ', hσ] using h0
      subst hk
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      change consPerm 0 τ * Equiv.swap 0 p = σ
      rw [show consPerm 0 τ = σ' from hkt]
      dsimp only [σ']
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · rw [Finset.card_univ, Fintype.card_perm]
    decide

lemma card_perm4_lt {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ p = 0 ∧ σ q < σ r)).card = 3 := by
  trans (Finset.univ.filter (fun x : Fin 4 => x ≠ 0)).card
  · refine Finset.card_bij (fun σ _ => σ s) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro h0
      exact hps (σ.injective (hσ.1.trans h0.symm))
    · intro σ1 h1 σ2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hne_s0 : σ1 s ≠ 0 := fun h => hps (σ1.injective (h1.1.trans h.symm))
      have hne_s1 : σ1 q ≠ σ1 s := fun h => hqs (σ1.injective h)
      have hne_s2 : σ1 r ≠ σ1 s := fun h => hrs (σ1.injective h)
      have hne_01 : σ1 q ≠ 0 := fun h => hpq (σ1.injective (h1.1.trans h.symm))
      have hne_02 : σ1 r ≠ 0 := fun h => hpr (σ1.injective (h1.1.trans h.symm))
      have hne_s3 : σ2 q ≠ σ1 s := fun h => hqs (σ2.injective (h.trans heq))
      have hne_s4 : σ2 r ≠ σ1 s := fun h => hrs (σ2.injective (h.trans heq))
      have hne_03 : σ2 q ≠ 0 := fun h => hpq (σ2.injective (h2.1.trans h.symm))
      have hne_04 : σ2 r ≠ 0 := fun h => hpr (σ2.injective (h2.1.trans h.symm))
      have hs0v : (σ1 s).val ≠ 0 := fun h => hne_s0 (Fin.ext h)
      have hqv : (σ1 q).val = (σ2 q).val := by
        have := (σ1 q).isLt; have := (σ1 r).isLt; have := (σ2 q).isLt; have := (σ2 r).isLt
        have := (σ1 s).isLt
        have hlt1 : (σ1 q).val < (σ1 r).val := h1.2
        have hlt2 : (σ2 q).val < (σ2 r).val := h2.2
        have h1v : (σ1 q).val ≠ (σ1 s).val := fun h => hne_s1 (Fin.ext h)
        have h2v : (σ1 r).val ≠ (σ1 s).val := fun h => hne_s2 (Fin.ext h)
        have h3v : (σ1 q).val ≠ 0 := fun h => hne_01 (Fin.ext h)
        have h4v : (σ1 r).val ≠ 0 := fun h => hne_02 (Fin.ext h)
        have h5v : (σ2 q).val ≠ (σ1 s).val := fun h => hne_s3 (Fin.ext h)
        have h6v : (σ2 r).val ≠ (σ1 s).val := fun h => hne_s4 (Fin.ext h)
        have h7v : (σ2 q).val ≠ 0 := fun h => hne_03 (Fin.ext h)
        have h8v : (σ2 r).val ≠ 0 := fun h => hne_04 (Fin.ext h)
        omega
      have hrv : (σ1 r).val = (σ2 r).val := by
        have := (σ1 q).isLt; have := (σ1 r).isLt; have := (σ2 q).isLt; have := (σ2 r).isLt
        have := (σ1 s).isLt
        have hlt1 : (σ1 q).val < (σ1 r).val := h1.2
        have hlt2 : (σ2 q).val < (σ2 r).val := h2.2
        have h1v : (σ1 q).val ≠ (σ1 s).val := fun h => hne_s1 (Fin.ext h)
        have h2v : (σ1 r).val ≠ (σ1 s).val := fun h => hne_s2 (Fin.ext h)
        have h3v : (σ1 q).val ≠ 0 := fun h => hne_01 (Fin.ext h)
        have h4v : (σ1 r).val ≠ 0 := fun h => hne_02 (Fin.ext h)
        have h5v : (σ2 q).val ≠ (σ1 s).val := fun h => hne_s3 (Fin.ext h)
        have h6v : (σ2 r).val ≠ (σ1 s).val := fun h => hne_s4 (Fin.ext h)
        have h7v : (σ2 q).val ≠ 0 := fun h => hne_03 (Fin.ext h)
        have h8v : (σ2 r).val ≠ 0 := fun h => hne_04 (Fin.ext h)
        omega
      ext x
      have hx_all : x = p ∨ x = q ∨ x = r ∨ x = s := by
        have := x.isLt; have := p.isLt; have := q.isLt; have := r.isLt; have := s.isLt
        have : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        have : p.val ≠ r.val := fun h => hpr (Fin.ext h)
        have : p.val ≠ s.val := fun h => hps (Fin.ext h)
        have : q.val ≠ r.val := fun h => hqr (Fin.ext h)
        have : q.val ≠ s.val := fun h => hqs (Fin.ext h)
        have : r.val ≠ s.val := fun h => hrs (Fin.ext h)
        by_cases hxp : x = p
        · exact Or.inl hxp
        · by_cases hxq : x = q
          · exact Or.inr (Or.inl hxq)
          · by_cases hxr : x = r
            · exact Or.inr (Or.inr (Or.inl hxr))
            · right; right; right
              have : x.val ≠ p.val := fun h => hxp (Fin.ext h)
              have : x.val ≠ q.val := fun h => hxq (Fin.ext h)
              have : x.val ≠ r.val := fun h => hxr (Fin.ext h)
              exact Fin.ext (by omega)
      rcases hx_all with rfl | rfl | rfl | rfl
      · rw [h1.1, h2.1]
      · exact hqv
      · exact hrv
      · exact congrArg Fin.val heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let a : Fin 4 := if x = 1 then 2 else 1
      let b : Fin 4 := if x = 3 then 2 else 3
      have ha0 : a ≠ 0 := by dsimp only [a]; split_ifs <;> decide
      have hb0 : b ≠ 0 := by dsimp only [b]; split_ifs <;> decide
      have hax : a ≠ x := by
        dsimp only [a]
        by_cases h1 : x = 1
        · subst h1; decide
        · rw [ite_eq_right h1]; exact Ne.symm h1
      have hbx : b ≠ x := by
        dsimp only [b]
        by_cases h3 : x = 3
        · subst h3; decide
        · rw [ite_eq_right h3]; exact Ne.symm h3
      have hab : a < b := by
        dsimp only [a, b]
        fin_cases x
        · exact absurd rfl hx
        · decide
        · decide
        · decide
      let toF : Fin 4 → Fin 4 := fun y =>
        if y = p then 0 else if y = q then a else if y = r then b else x
      have hinj : Function.Injective toF := by
        intro y1 y2 hy
        have hval : ∀ y : Fin 4, y = p ∨ y = q ∨ y = r ∨ y = s := fun y => by
          have := y.isLt; have := p.isLt; have := q.isLt; have := r.isLt; have := s.isLt
          have : p.val ≠ q.val := fun h => hpq (Fin.ext h)
          have : p.val ≠ r.val := fun h => hpr (Fin.ext h)
          have : p.val ≠ s.val := fun h => hps (Fin.ext h)
          have : q.val ≠ r.val := fun h => hqr (Fin.ext h)
          have : q.val ≠ s.val := fun h => hqs (Fin.ext h)
          have : r.val ≠ s.val := fun h => hrs (Fin.ext h)
          by_cases h1 : y = p
          · exact Or.inl h1
          · by_cases h2 : y = q
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : y = r
              · exact Or.inr (Or.inr (Or.inl h3))
              · right; right; right
                have : y.val ≠ p.val := fun h => h1 (Fin.ext h)
                have : y.val ≠ q.val := fun h => h2 (Fin.ext h)
                have : y.val ≠ r.val := fun h => h3 (Fin.ext h)
                exact Fin.ext (by omega)
        rcases hval y1 with rfl | rfl | rfl | rfl <;> rcases hval y2 with rfl | rfl | rfl | rfl
        all_goals
          simp only [toF, ite_true, hpq.symm, hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs.symm,
            ite_false] at hy
          first
          | rfl
          | exact absurd hy.symm ha0
          | exact absurd hy.symm hb0
          | exact absurd hy.symm hx
          | exact absurd hy ha0
          | exact absurd hy hb0
          | exact absurd hy hx
          | exact absurd hy (ne_of_lt hab)
          | exact absurd hy.symm (ne_of_lt hab)
          | exact absurd hy hax
          | exact absurd hy.symm hax
          | exact absurd hy hbx
          | exact absurd hy.symm hbx
      let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj)
      refine ⟨σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hp_eq : σ p = 0 := by simp [σ, toF]
        have hq_eq : σ q = a := by simp [σ, toF, hpq.symm]
        have hr_eq : σ r = b := by simp [σ, toF, hpr.symm, hqr.symm]
        exact ⟨hp_eq, by rw [hq_eq, hr_eq]; exact hab⟩
      · simp [σ, toF, hps.symm, hqs.symm, hrs.symm]
  · decide

/-- Exact evaluation on the claw graph: `N_{K_{1,3}, (3,1)}(q) = 3 + 6q`. -/
theorem claw_NPoly_31 : NPoly clawGraph comp31 = 3 + 6 * Polynomial.X := by
  unfold NPoly
  have hmem : ∀ σ : Equiv.Perm (Fin 4),
      σ ∈ NSet clawGraph comp31 ↔ (σ 0 = 0 ∧ σ 1 < σ 2) ∨ σ 1 = 0 := by
    intro σ
    rw [mem_NSet_iff]
    have h0 : segOfPerm comp31 σ ⟨0, by decide⟩ = [σ 0, σ 1, σ 2] := rfl
    have h1 : segOfPerm comp31 σ ⟨1, by decide⟩ = [σ 3] := rfl
    constructor
    · intro h
      have hadm := h ⟨0, by decide⟩
      rw [h0, claw_isAdmissibleSeg3 (fun heq => by have := σ.injective heq; exact absurd this (by decide))
        (fun heq => by have := σ.injective heq; exact absurd this (by decide))
        (fun heq => by have := σ.injective heq; exact absurd this (by decide))] at hadm
      exact hadm
    · intro h t
      fin_cases t
      · rw [h0, claw_isAdmissibleSeg3 (fun heq => by have := σ.injective heq; exact absurd this (by decide))
          (fun heq => by have := σ.injective heq; exact absurd this (by decide))
          (fun heq => by have := σ.injective heq; exact absurd this (by decide))]
        exact h
      · rw [h1]; exact isAdmissibleSeg_singleton clawGraph _
  let A := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 = 0 ∧ σ 1 < σ 2)
  let B := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 1 = 0)
  have hunion : NSet clawGraph comp31 = A ∪ B := by
    ext σ; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro σ hA hB
    have h0 := (Finset.mem_filter.mp hA).2.1
    have h1 := (Finset.mem_filter.mp hB).2
    exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  rw [hunion, Finset.sum_union hdisj]
  have hA_sum : ∑ σ ∈ A, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = 3 := by
    have hconst : ∀ σ ∈ A, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = 1 := by
      intro σ hσ
      have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2.1
      have hs0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr h0.symm
      rw [claw_invTilde, hs0]; simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : A.card = 3 :=
      card_perm4_lt (p := 0) (q := 1) (r := 2) (s := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hcard]; simp
  have hB_sum : ∑ σ ∈ B, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = 6 * Polynomial.X := by
    have hconst : ∀ σ ∈ B, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = Polynomial.X := by
      intro σ hσ
      have h1 : σ 1 = 0 := (Finset.mem_filter.mp hσ).2
      have hs0 : σ.symm 0 = 1 := by rw [← h1]; simp
      rw [claw_invTilde, hs0]; simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_perm4_at 1]
    simp
  rw [hA_sum, hB_sum]

/-- Exact evaluation on the claw graph: `N_{K_{1,3}, (1,3)}(q) = 3q + 6q^2`. -/
theorem claw_NPoly_13 : NPoly clawGraph comp13 = 3 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
  unfold NPoly
  have hmem : ∀ σ : Equiv.Perm (Fin 4),
      σ ∈ NSet clawGraph comp13 ↔ (σ 1 = 0 ∧ σ 2 < σ 3) ∨ σ 2 = 0 := by
    intro σ
    rw [mem_NSet_iff]
    have h0 : segOfPerm comp13 σ ⟨0, by decide⟩ = [σ 0] := rfl
    have h1 : segOfPerm comp13 σ ⟨1, by decide⟩ = [σ 1, σ 2, σ 3] := rfl
    constructor
    · intro h
      have hadm := h ⟨1, by decide⟩
      rw [h1, claw_isAdmissibleSeg3 (fun heq => by have := σ.injective heq; exact absurd this (by decide))
        (fun heq => by have := σ.injective heq; exact absurd this (by decide))
        (fun heq => by have := σ.injective heq; exact absurd this (by decide))] at hadm
      exact hadm
    · intro h t
      fin_cases t
      · rw [h0]; exact isAdmissibleSeg_singleton clawGraph _
      · rw [h1, claw_isAdmissibleSeg3 (fun heq => by have := σ.injective heq; exact absurd this (by decide))
          (fun heq => by have := σ.injective heq; exact absurd this (by decide))
          (fun heq => by have := σ.injective heq; exact absurd this (by decide))]
        exact h
  let A := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 1 = 0 ∧ σ 2 < σ 3)
  let B := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 2 = 0)
  have hunion : NSet clawGraph comp13 = A ∪ B := by
    ext σ; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro σ hA hB
    have h1 := (Finset.mem_filter.mp hA).2.1
    have h2 := (Finset.mem_filter.mp hB).2
    exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
  rw [hunion, Finset.sum_union hdisj]
  have hA_sum : ∑ σ ∈ A, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = 3 * Polynomial.X := by
    have hconst : ∀ σ ∈ A, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = Polynomial.X := by
      intro σ hσ
      have h1 : σ 1 = 0 := (Finset.mem_filter.mp hσ).2.1
      have hs0 : σ.symm 0 = 1 := by rw [← h1]; simp
      rw [claw_invTilde, hs0]; simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : A.card = 3 :=
      card_perm4_lt (p := 1) (q := 2) (r := 3) (s := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hcard]; simp
  have hB_sum : ∑ σ ∈ B, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = 6 * Polynomial.X ^ 2 := by
    have hconst : ∀ σ ∈ B, (Polynomial.X : Polynomial ℤ) ^ (invTilde clawGraph σ) = Polynomial.X ^ 2 := by
      intro σ hσ
      have h2 : σ 2 = 0 := (Finset.mem_filter.mp hσ).2
      have hs0 : σ.symm 0 = 2 := by rw [← h2]; simp
      rw [claw_invTilde, hs0]; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_perm4_at 2]
    simp
  rw [hA_sum, hB_sum]

/-- **Example 5.1 (Sharpness of the Dyck hypothesis in Conjecture 11.3)**:
`K_{1,3}` is a naturally labelled interval graph that is not a Dyck graph, and
`N_{K_{1,3}, (1,3)}(q) ≠ N_{K_{1,3}, (3,1)}(q)`. -/
theorem claw_sharpness :
    IsIntervalGraph clawGraph ∧ ¬ IsDyckGraph clawGraph ∧
      NPoly clawGraph comp13 ≠ NPoly clawGraph comp13.lambdaOf := by
  refine ⟨claw_isInterval, claw_not_dyck, ?_⟩
  rw [comp13_lambdaOf, claw_NPoly_13, claw_NPoly_31]
  intro heq
  have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) heq
  simp [Polynomial.coeff_X] at h0

/-! ## Example 5.2: Non-Co-Comparability Graph `([3], {(0, 2)})` -/

/-- The unique non-co-comparability labelled graph on `Fin 3`, with sole edge `(0, 2)`. -/
def nonCoCompGraph : LabelledGraph 3 where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> exact absurd h2 (by decide)⟩

instance nonCoCompGraph.decidableRel : DecidableRel nonCoCompGraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

lemma nonCoCompGraph_not_cocomp : ¬ IsCoComp nonCoCompGraph := by
  intro h
  exact h 0 1 2 (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)

lemma edgeSet_nonCoComp : edgeSet nonCoCompGraph = {(0, 2)} := by
  ext ⟨u, v⟩
  simp only [mem_edgeSet, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases u <;> fin_cases v <;> decide

/-- The four compositions of `3`. -/
def comp3 : Composition 3 where
  parts := [3]
  pos a ha := by simp at ha; omega
  sum_eq := rfl

def comp21 : Composition 3 where
  parts := [2, 1]
  pos a ha := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega
  sum_eq := rfl

def comp12 : Composition 3 where
  parts := [1, 2]
  pos a ha := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega
  sum_eq := rfl

def comp111 : Composition 3 where
  parts := [1, 1, 1]
  pos a ha := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> omega
  sum_eq := rfl

lemma comp3_cset : comp3.cset = ∅ := by
  ext i
  simp only [Composition.mem_cset_iff, Finset.notMem_empty]
  fin_cases i <;> decide

lemma comp21_cset : comp21.cset = {1} := by
  ext i
  simp only [Composition.mem_cset_iff, Finset.mem_singleton]
  fin_cases i <;> decide

lemma comp12_cset : comp12.cset = {0} := by
  ext i
  simp only [Composition.mem_cset_iff, Finset.mem_singleton]
  fin_cases i <;> decide

lemma comp111_cset : comp111.cset = {0, 1} := by
  ext i
  simp only [Composition.mem_cset_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases i <;> decide

lemma univ_comp3 : (Finset.univ : Finset (Composition 3)) = {comp3, comp21, comp12, comp111} := by
  ext α
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 2) ∈ α.cset
  · by_cases h1 : (1 : Fin 2) ∈ α.cset
    · right; right; right
      apply Composition.cset_injective
      rw [comp111_cset]; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left
      apply Composition.cset_injective
      rw [comp12_cset]; ext i; fin_cases i <;> simp [h0, h1]
  · by_cases h1 : (1 : Fin 2) ∈ α.cset
    · right; left
      apply Composition.cset_injective
      rw [comp21_cset]; ext i; fin_cases i <;> simp [h0, h1]
    · left
      apply Composition.cset_injective
      rw [comp3_cset]; ext i; fin_cases i <;> simp [h0, h1]

lemma omegaQSym_congr (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}
    {F1 F2 : MvPowerSeries ℕ R}
    (h : ∀ β : Composition n,
      MvPowerSeries.coeff (canonMonomial β) F1 = MvPowerSeries.coeff (canonMonomial β) F2) :
    omegaQSym R n F1 = omegaQSym R n F2 := by
  unfold omegaQSym
  exact Finset.sum_congr rfl fun β _ => by rw [h β]

lemma coInvSetColor_nonCoComp (κ : Fin 3 → ℕ) :
    coInvSetColor nonCoCompGraph κ = if κ 0 < κ 2 then {(0, 2)} else ∅ := by
  unfold coInvSetColor
  rw [edgeSet_nonCoComp]
  split_ifs with hlt
  · ext p; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
    · exact fun hp => hp.1
    · rintro rfl; exact ⟨rfl, hlt⟩
  · ext p; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h⟩; exact hlt h

lemma coInvCountColor_nonCoComp (κ : Fin 3 → ℕ) :
    coInvCountColor nonCoCompGraph κ = if κ 0 < κ 2 then 1 else 0 := by
  unfold coInvCountColor
  rw [coInvSetColor_nonCoComp]
  split_ifs <;> simp

lemma properColoring_nonCoComp_iff (κ : Fin 3 → ℕ) :
    ProperColoring nonCoCompGraph κ ↔ κ 0 ≠ κ 2 := by
  constructor
  · intro h; exact h 0 2 (Or.inl ⟨rfl, rfl⟩)
  · intro hne u v hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm

lemma canonMonomial_comp21_val :
    canonMonomial comp21 0 = 2 ∧ canonMonomial comp21 1 = 1 ∧
      (canonMonomial comp21).support = {0, 1} := by
  refine ⟨by rw [canonMonomial_apply]; simp [comp21],
    by rw [canonMonomial_apply]; simp [comp21], ?_⟩
  rw [canonMonomial_support]
  ext x; simp [comp21]; omega

lemma canonMonomial_comp12_val :
    canonMonomial comp12 0 = 1 ∧ canonMonomial comp12 1 = 2 ∧
      (canonMonomial comp12).support = {0, 1} := by
  refine ⟨by rw [canonMonomial_apply]; simp [comp12],
    by rw [canonMonomial_apply]; simp [comp12], ?_⟩
  rw [canonMonomial_support]
  ext x; simp [comp12]; omega

lemma filter_comp3_empty :
    (coloringsWithContent 3 (canonMonomial comp3)).filter
      (fun f => ProperColoring nonCoCompGraph (liftColor f)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hp : liftColor f 0 ≠ liftColor f 2 :=
    (properColoring_nonCoComp_iff _).mp (Finset.mem_filter.mp hf).2
  have hsup : (canonMonomial comp3).support = Finset.range 1 := by
    rw [canonMonomial_support]; rfl
  have h0 : (f 0).val = 0 := by
    have hm : (f 0).val ∈ Finset.range 1 := hsup ▸ (f 0).2
    rw [Finset.mem_range] at hm; omega
  have h2 : (f 2).val = 0 := by
    have hm : (f 2).val ∈ Finset.range 1 := hsup ▸ (f 2).2
    rw [Finset.mem_range] at hm; omega
  exact hp (h0.trans h2.symm)

lemma coloringContent_fin3 (κ : Fin 3 → ℕ) (c : ℕ) :
    coloringContent κ c =
      (if κ 0 = c then 1 else 0) + (if κ 1 = c then 1 else 0) + (if κ 2 = c then 1 else 0) := by
  unfold coloringContent
  rw [Finsupp.finsetSum_apply]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Finsupp.single_apply, add_assoc]

lemma filter_comp21_eq :
    let e := canonMonomial comp21
    have h0 : (0 : ℕ) ∈ e.support := by rw [canonMonomial_comp21_val.2.2]; simp
    have h1 : (1 : ℕ) ∈ e.support := by rw [canonMonomial_comp21_val.2.2]; simp
    let f001 : Fin 3 → e.support := fun i => if i = 2 then ⟨1, h1⟩ else ⟨0, h0⟩
    let f100 : Fin 3 → e.support := fun i => if i = 0 then ⟨1, h1⟩ else ⟨0, h0⟩
    (coloringsWithContent 3 e).filter (fun f => ProperColoring nonCoCompGraph (liftColor f)) =
      {f001, f100} := by
  intro e h0 h1 f001 f100
  have hval_lt : ∀ (f : Fin 3 → e.support) (i : Fin 3), (f i).val = 0 ∨ (f i).val = 1 := by
    intro f i
    have hm : (f i).val ∈ ({0, 1} : Finset ℕ) := canonMonomial_comp21_val.2.2 ▸ (f i).2
    simpa using hm
  ext f
  simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and,
    properColoring_nonCoComp_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hcont, hne⟩
    have hc1 : (if (f 0).val = 1 then 1 else 0) + (if (f 1).val = 1 then 1 else 0) +
        (if (f 2).val = 1 then 1 else 0) = 1 := by
      have := congrArg (fun g : ℕ →₀ ℕ => g 1) hcont
      rw [coloringContent_fin3] at this
      exact this.trans canonMonomial_comp21_val.2.1
    rcases hval_lt f 0 with hf0 | hf0 <;> rcases hval_lt f 2 with hf2 | hf2
    · exact absurd (hf0.trans hf2.symm) hne
    · left
      have hf1 : (f 1).val = 0 := by
        rcases hval_lt f 1 with h | h
        · exact h
        · simp [hf0, h, hf2] at hc1
      funext i; apply Subtype.ext; fin_cases i <;> simp [f001, hf0, hf1, hf2]
    · right
      have hf1 : (f 1).val = 0 := by
        rcases hval_lt f 1 with h | h
        · exact h
        · simp [hf0, h, hf2] at hc1
      funext i; apply Subtype.ext; fin_cases i <;> simp [f100, hf0, hf1, hf2]
    · exact absurd (hf0.trans hf2.symm) hne
  · rintro (rfl | rfl)
    · refine ⟨?_, by simp [liftColor, f001]⟩
      ext c
      rw [coloringContent_fin3, canonMonomial_apply]
      simp only [liftColor, f001, comp21]
      rcases c with _ | _ | c'
      · decide
      · decide
      · simp
    · refine ⟨?_, by simp [liftColor, f100]⟩
      ext c
      rw [coloringContent_fin3, canonMonomial_apply]
      simp only [liftColor, f100, comp21]
      rcases c with _ | _ | c'
      · decide
      · decide
      · simp

lemma filter_comp12_eq :
    let e := canonMonomial comp12
    have h0 : (0 : ℕ) ∈ e.support := by rw [canonMonomial_comp12_val.2.2]; simp
    have h1 : (1 : ℕ) ∈ e.support := by rw [canonMonomial_comp12_val.2.2]; simp
    let f011 : Fin 3 → e.support := fun i => if i = 0 then ⟨0, h0⟩ else ⟨1, h1⟩
    let f110 : Fin 3 → e.support := fun i => if i = 2 then ⟨0, h0⟩ else ⟨1, h1⟩
    (coloringsWithContent 3 e).filter (fun f => ProperColoring nonCoCompGraph (liftColor f)) =
      {f011, f110} := by
  intro e h0 h1 f011 f110
  have hval_lt : ∀ (f : Fin 3 → e.support) (i : Fin 3), (f i).val = 0 ∨ (f i).val = 1 := by
    intro f i
    have hm : (f i).val ∈ ({0, 1} : Finset ℕ) := canonMonomial_comp12_val.2.2 ▸ (f i).2
    simpa using hm
  ext f
  simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and,
    properColoring_nonCoComp_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hcont, hne⟩
    have hc0 : (if (f 0).val = 0 then 1 else 0) + (if (f 1).val = 0 then 1 else 0) +
        (if (f 2).val = 0 then 1 else 0) = 1 := by
      have := congrArg (fun g : ℕ →₀ ℕ => g 0) hcont
      rw [coloringContent_fin3] at this
      exact this.trans canonMonomial_comp12_val.1
    rcases hval_lt f 0 with hf0 | hf0 <;> rcases hval_lt f 2 with hf2 | hf2
    · exact absurd (hf0.trans hf2.symm) hne
    · left
      have hf1 : (f 1).val = 1 := by
        rcases hval_lt f 1 with h | h
        · simp [hf0, h, hf2] at hc0
        · exact h
      funext i; apply Subtype.ext; fin_cases i <;> simp [f011, hf0, hf1, hf2]
    · right
      have hf1 : (f 1).val = 1 := by
        rcases hval_lt f 1 with h | h
        · simp [hf0, h, hf2] at hc0
        · exact h
      funext i; apply Subtype.ext; fin_cases i <;> simp [f110, hf0, hf1, hf2]
    · exact absurd (hf0.trans hf2.symm) hne
  · rintro (rfl | rfl)
    · refine ⟨?_, by simp [liftColor, f011]⟩
      ext c
      rw [coloringContent_fin3, canonMonomial_apply]
      simp only [liftColor, f011, comp12]
      rcases c with _ | _ | c'
      · decide
      · decide
      · simp
    · refine ⟨?_, by simp [liftColor, f110]⟩
      ext c
      rw [coloringContent_fin3, canonMonomial_apply]
      simp only [liftColor, f110, comp12]
      rcases c with _ | _ | c'
      · decide
      · decide
      · simp

lemma card_perm3_lt02 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2)).card = 3 := by
  let A := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2)
  let B := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 < σ 0)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro σ hA hB
    exact lt_asymm (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hunion : A ∪ B = Finset.univ := by
    ext σ; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (fun h => absurd (σ.injective h) (by decide))
  have hcard_AB : A.card = B.card := by
    refine Finset.card_bij (fun σ _ => σ * Equiv.swap 0 2) ?_ ?_ ?_
    · intro σ hσ; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hσ ⊢; exact hσ
    · intro σ1 _ σ2 _ heq; exact mul_right_cancel heq
    · intro τ hτ
      refine ⟨τ * Equiv.swap 0 2, ?_, by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hτ ⊢; exact hτ
  have htot : A.card + B.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_perm]
    decide
  change A.card = 3
  omega

lemma card_perm3_inv_one :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ.symm 2 < σ.symm 0)).card = 3 := by
  trans (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2)).card
  swap
  · exact card_perm3_lt02
  refine Finset.card_bij (fun σ _ => σ.symm * Equiv.swap 0 2) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hσ ⊢
    exact hσ
  · intro σ1 _ σ2 _ heq
    exact Equiv.symm_bijective.injective (mul_right_cancel heq)
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨(τ * Equiv.swap 0 2).symm, ?_, by simp [mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_symm, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hτ

lemma nonCoComp_chiG_coeffs :
    MvPowerSeries.coeff (canonMonomial comp3) (chiG nonCoCompGraph) = 0 ∧
    MvPowerSeries.coeff (canonMonomial comp21) (chiG nonCoCompGraph) = 1 + Polynomial.X ∧
    MvPowerSeries.coeff (canonMonomial comp12) (chiG nonCoCompGraph) = 1 + Polynomial.X ∧
    MvPowerSeries.coeff (canonMonomial comp111) (chiG nonCoCompGraph) = 3 + 3 * Polynomial.X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_chiG, filter_comp3_empty, Finset.sum_empty]
  · rw [coeff_chiG, filter_comp21_eq]
    have hne : (fun i : Fin 3 => if i = 2 then (⟨1, by rw [canonMonomial_comp21_val.2.2]; simp⟩ : (canonMonomial comp21).support)
        else ⟨0, by rw [canonMonomial_comp21_val.2.2]; simp⟩) ≠
      (fun i : Fin 3 => if i = 0 then ⟨1, by rw [canonMonomial_comp21_val.2.2]; simp⟩
        else ⟨0, by rw [canonMonomial_comp21_val.2.2]; simp⟩) := by
      intro h; have := congrArg Subtype.val (congrFun h 0); simp at this
    rw [Finset.sum_pair hne]
    simp only [coInvCountColor_nonCoComp, liftColor, ite_true]
    rw [ite_eq_right (by decide : (0 : Fin 3) ≠ 2), ite_eq_right (by decide : (2 : Fin 3) ≠ 0)]
    rw [ite_eq_left (by decide : (0 : ℕ) < 1), ite_eq_right (by decide : ¬ (1 : ℕ) < 0),
      pow_one, pow_zero, add_comm]
  · rw [coeff_chiG, filter_comp12_eq]
    have hne : (fun i : Fin 3 => if i = 0 then (⟨0, by rw [canonMonomial_comp12_val.2.2]; simp⟩ : (canonMonomial comp12).support)
        else ⟨1, by rw [canonMonomial_comp12_val.2.2]; simp⟩) ≠
      (fun i : Fin 3 => if i = 2 then ⟨0, by rw [canonMonomial_comp12_val.2.2]; simp⟩
        else ⟨1, by rw [canonMonomial_comp12_val.2.2]; simp⟩) := by
      intro h; have := congrArg Subtype.val (congrFun h 0); simp at this
    rw [Finset.sum_pair hne]
    simp only [coInvCountColor_nonCoComp, liftColor, ite_true]
    rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (0 : Fin 3) ≠ 2)]
    rw [ite_eq_left (by decide : (0 : ℕ) < 1), ite_eq_right (by decide : ¬ (1 : ℕ) < 0),
      pow_one, pow_zero, add_comm]
  · rw [coeff_chiG]
    have hbij :
        ∑ f ∈ (coloringsWithContent 3 (canonMonomial comp111)).filter
            (fun f => ProperColoring nonCoCompGraph (liftColor f)),
          (Polynomial.X : Polynomial ℚ) ^ (coInvCountColor nonCoCompGraph (liftColor f)) =
        ∑ σ : Equiv.Perm (Fin 3),
          (Polynomial.X : Polynomial ℚ) ^ (if σ 0 < σ 2 then 1 else 0) := by
      symm
      refine Finset.sum_bij
        (fun σ _ => fun i : Fin 3 =>
          (⟨(σ i).val, by rw [canonMonomial_support]; exact Finset.mem_range.mpr (σ i).isLt⟩ :
            (canonMonomial comp111).support))
        ?_ ?_ ?_ ?_
      · intro σ _
        simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and,
          properColoring_nonCoComp_iff]
        refine ⟨?_, fun h => absurd (σ.injective (Fin.ext h)) (by decide)⟩
        ext c
        rw [coloringContent_apply, canonMonomial_apply]
        by_cases hc : c < 3
        · rw [dite_eq_left (show c < comp111.parts.length from hc)]
          have hfilt : Finset.univ.filter (fun i : Fin 3 => (σ i).val = c) = {σ.symm ⟨c, hc⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h; apply σ.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
            · rintro rfl; simp
          change (Finset.univ.filter (fun i : Fin 3 => (σ i).val = c)).card = comp111.parts[c]
          rw [hfilt, Finset.card_singleton]
          interval_cases c <;> rfl
        · rw [dite_eq_right (show ¬ c < comp111.parts.length from hc),
            Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hhi : (σ i).val = c := (Finset.mem_filter.mp hi).2
          have := (σ i).isLt; omega
      · intro σ1 _ σ2 _ heq
        ext i; exact congrArg Subtype.val (congrFun heq i)
      · intro f hf
        simp only [coloringsWithContent, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hlt3 : ∀ i : Fin 3, (f i).val < 3 := fun i => by
          have hm : (f i).val ∈ Finset.range 3 := (canonMonomial_support comp111) ▸ (f i).2
          exact Finset.mem_range.mp hm
        let toF : Fin 3 → Fin 3 := fun i => ⟨(f i).val, hlt3 i⟩
        have hinj : Function.Injective toF := by
          intro i j hij
          by_contra hne
          have hval : (f i).val = (f j).val := congrArg Fin.val hij
          have hc : (Finset.univ.filter (fun k : Fin 3 => (f k).val = (f i).val)).card = 1 := by
            have h1 := congrArg (fun g : ℕ →₀ ℕ => g (f i).val) hf.1
            rw [coloringContent_apply, canonMonomial_apply,
              dite_eq_left (show (f i).val < comp111.parts.length from hlt3 i)] at h1
            have hget_111 : ∀ (m : ℕ) (hm : m < comp111.parts.length), comp111.parts[m] = 1 := by
              intro m hm
              have hm3 : m < 3 := hm
              interval_cases m <;> rfl
            exact h1.trans (hget_111 (f i).val (hlt3 i))
          have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun k : Fin 3 => (f k).val = (f i).val) := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hk with rfl | rfl
            · rfl
            · exact hval.symm
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at hle; omega
        refine ⟨Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, ?_⟩
        funext i; apply Subtype.ext; rfl
      · intro σ _
        rw [coInvCountColor_nonCoComp]
        rfl
    rw [hbij]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin 3))))
      (p := fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2)
      (f := fun σ : Equiv.Perm (Fin 3) => (Polynomial.X : Polynomial ℚ) ^ (if σ 0 < σ 2 then 1 else 0))
    rw [← hsplit]
    have hsum1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2),
        (Polynomial.X : Polynomial ℚ) ^ (if σ 0 < σ 2 then 1 else 0) = 3 * Polynomial.X := by
      have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2),
          (Polynomial.X : Polynomial ℚ) ^ (if σ 0 < σ 2 then 1 else 0) = Polynomial.X := fun σ hσ => by
        rw [ite_eq_left (Finset.mem_filter.mp hσ).2, pow_one]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_perm3_lt02]; simp
    have hsum2 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ σ 0 < σ 2),
        (Polynomial.X : Polynomial ℚ) ^ (if σ 0 < σ 2 then 1 else 0) = 3 := by
      have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ σ 0 < σ 2),
          (Polynomial.X : Polynomial ℚ) ^ (if σ 0 < σ 2 then 1 else 0) = 1 := fun σ hσ => by
        rw [ite_eq_right (Finset.mem_filter.mp hσ).2, pow_zero]
      have hcard2 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ σ 0 < σ 2)).card = 3 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin 3))))
          (p := fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2)
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
          rw [Finset.card_univ, Fintype.card_perm]; decide
        rw [card_perm3_lt02, huniv] at htot; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcard2]; simp
    rw [hsum1, hsum2, add_comm]

/-- Exact LHS coefficient in Example 5.2: `[M_{(3)}] ω χ_G[X; q] = 1 + q`. -/
theorem nonCoComp_lhs_coeff :
    MvPowerSeries.coeff (canonMonomial comp3) (omegaQSym (Polynomial ℚ) 3 (chiG nonCoCompGraph)) =
      1 + Polynomial.X := by
  let Lsum : MvPowerSeries ℕ (Polynomial ℚ) :=
    ((1 : Polynomial ℚ) + Polynomial.X) •
      (L_basis (Polynomial ℚ) 3 {1} + L_basis (Polynomial ℚ) 3 {0} + L_basis (Polynomial ℚ) 3 {0, 1})
  have hcongr : omegaQSym (Polynomial ℚ) 3 (chiG nonCoCompGraph) = omegaQSym (Polynomial ℚ) 3 Lsum := by
    apply omegaQSym_congr
    intro β
    have hmem : β ∈ ({comp3, comp21, comp12, comp111} : Finset (Composition 3)) := by
      rw [← univ_comp3]; exact Finset.mem_univ β
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [nonCoComp_chiG_coeffs.1]
      simp [Lsum, coeff_canonMonomial_L_basis, comp3_cset]
    · rw [nonCoComp_chiG_coeffs.2.1]
      simp [Lsum, coeff_canonMonomial_L_basis, comp21_cset]
    · rw [nonCoComp_chiG_coeffs.2.2.1]
      simp only [Lsum, LinearMap.map_smul, map_add, coeff_canonMonomial_L_basis, comp12_cset, smul_eq_mul]
      have h1 : ¬ ({1} : Finset (Fin 2)) ⊆ {0} := by decide
      have h2 : ({0} : Finset (Fin 2)) ⊆ {0} := Finset.Subset.refl _
      have h3 : ¬ ({0, 1} : Finset (Fin 2)) ⊆ {0} := by decide
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; ring
    · rw [nonCoComp_chiG_coeffs.2.2.2]
      simp only [Lsum, LinearMap.map_smul, map_add, coeff_canonMonomial_L_basis, comp111_cset, smul_eq_mul]
      have h1 : ({1} : Finset (Fin 2)) ⊆ {0, 1} := by decide
      have h2 : ({0} : Finset (Fin 2)) ⊆ {0, 1} := by decide
      have h3 : ({0, 1} : Finset (Fin 2)) ⊆ {0, 1} := Finset.Subset.refl _
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; ring
  rw [hcongr]
  simp only [Lsum, omegaQSym_smul, omegaQSym_add, omegaQSym_L_basis (Polynomial ℚ) (by decide : 0 < 3),
    LinearMap.map_smul, map_add, coeff_canonMonomial_L_basis, comp3_cset, smul_eq_mul]
  have ho1 : omegaSet 3 ({1} : Finset (Fin 2)) = {1} := by
    ext i; simp only [mem_omegaSet_iff, Finset.mem_singleton]; fin_cases i <;> decide
  have ho0 : omegaSet 3 ({0} : Finset (Fin 2)) = {0} := by
    ext i; simp only [mem_omegaSet_iff, Finset.mem_singleton]; fin_cases i <;> decide
  have ho01 : omegaSet 3 ({0, 1} : Finset (Fin 2)) = ∅ := by
    ext i; simp only [mem_omegaSet_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty]; fin_cases i <;> decide
  rw [ho1, ho0, ho01]
  have hn1 : ¬ ({1} : Finset (Fin 2)) ⊆ ∅ := by decide
  have hn0 : ¬ ({0} : Finset (Fin 2)) ⊆ ∅ := by decide
  rw [ite_eq_right hn1, ite_eq_right hn0, ite_eq_left (Finset.Subset.refl ∅)]
  ring

/-! ### Exact `NPolyQ` Values on `nonCoCompGraph` -/

lemma nonCoComp_ltP (u v : Fin 3) : ltP nonCoCompGraph u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  unfold ltP nonCoCompGraph
  fin_cases u <;> fin_cases v <;> decide

lemma nonCoComp_invTilde (σ : Equiv.Perm (Fin 3)) :
    invTilde nonCoCompGraph σ = if σ.symm 2 < σ.symm 0 then 1 else 0 := by
  unfold invTilde invSetTilde
  rw [edgeSet_nonCoComp]
  split_ifs with hlt
  · have hfilt : ({(0, 2)} : Finset (Fin 3 × Fin 3)).filter (fun p => σ.symm p.2 < σ.symm p.1) = {(0, 2)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hlt⟩⟩
    rw [hfilt, Finset.card_singleton]
  · have hfilt : ({(0, 2)} : Finset (Fin 3 × Fin 3)).filter (fun p => σ.symm p.2 < σ.symm p.1) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact hlt h
    rw [hfilt, Finset.card_empty]

lemma nonCoComp_isAdmissibleSeg2 {a b : Fin 3} (hab : a ≠ b) :
    IsAdmissibleSeg nonCoCompGraph [a, b] ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  constructor
  · intro ⟨hnd, hnm⟩
    have h0 : ¬ ltP nonCoCompGraph b a := by simpa using hnd 0 (by simp)
    have h1 : ¬ ltP nonCoCompGraph a b := by
      intro hlt; exact hnm 1 (by decide) (by simp) (fun s hs => by
        have hs0 : s = 0 := by omega
        subst hs0; simpa using hlt)
    rw [nonCoComp_ltP] at h0 h1
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨fun i hi => ?_, fun r hr hlt hall => ?_⟩
      · simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0; simp [nonCoComp_ltP]
      · simp only [List.length_cons, List.length_nil] at hlt
        have hr1 : r = 1 := by omega
        subst hr1; have h0 := hall 0 (by decide); simp [nonCoComp_ltP] at h0
    · refine ⟨fun i hi => ?_, fun r hr hlt hall => ?_⟩
      · simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0; simp [nonCoComp_ltP]
      · simp only [List.length_cons, List.length_nil] at hlt
        have hr1 : r = 1 := by omega
        subst hr1; have h0 := hall 0 (by decide); simp [nonCoComp_ltP] at h0

/-- The permutation `[0, 2, 1]` of `Fin 3`. -/
def perm021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The permutation `[2, 0, 1]` of `Fin 3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
def perm201 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2

/-- The permutation `[1, 0, 2]` of `Fin 3`. -/
def perm102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The permutation `[1, 2, 0]` of `Fin 3` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def perm120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

lemma perm3_eq_of_vals {σ τ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) : σ = τ := by
  apply Equiv.ext
  intro x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

lemma nonCoComp_NSet_comp3 : NSet nonCoCompGraph comp3 = {perm201} := by
  ext σ
  simp only [mem_NSet_iff, Finset.mem_singleton]
  have hseg : segOfPerm comp3 σ ⟨0, by decide⟩ = [σ 0, σ 1, σ 2] := rfl
  constructor
  · intro h
    have hadm := h ⟨0, by decide⟩
    rw [hseg] at hadm
    have h0 : ¬ ltP nonCoCompGraph (σ 1) (σ 0) := by simpa using hadm.1 0 (by simp)
    have h1 : ¬ ltP nonCoCompGraph (σ 2) (σ 1) := by simpa using hadm.1 1 (by simp)
    have hr1 : ¬ ltP nonCoCompGraph (σ 0) (σ 1) := by
      intro hlt; exact hadm.2 1 (by decide) (by simp) (fun s hs => by
        have hs0 : s = 0 := by omega
        subst hs0; simpa using hlt)
    rw [nonCoComp_ltP] at h0 h1 hr1
    have hne01 : σ 0 ≠ σ 1 := fun heq => absurd (σ.injective heq) (by decide)
    have hne02 : σ 0 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
    have hne12 : σ 1 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
    have hvals : σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 := by
      generalize ha : σ 0 = a at h0 hr1 hne01 hne02 ⊢
      generalize hb : σ 1 = b at h0 h1 hr1 hne01 hne12 ⊢
      generalize hc : σ 2 = c at h1 hne02 hne12 ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    exact perm3_eq_of_vals (hvals.1.trans (by decide))
      (hvals.2.1.trans (by decide)) (hvals.2.2.trans (by decide))
  · rintro rfl t
    fin_cases t
    rw [hseg]
    have h0 : perm201 0 = 2 := by decide
    have h1 : perm201 1 = 0 := by decide
    have h2 : perm201 2 = 1 := by decide
    rw [h0, h1, h2]
    refine ⟨fun i hi => ?_, fun r hr hlt hall => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      have hi' : i < 2 := by omega
      interval_cases i <;> simp [nonCoComp_ltP]
    · simp only [List.length_cons, List.length_nil] at hlt
      have hr' : r < 3 := by omega
      interval_cases r
      · have := hall 0 (by decide); simp [nonCoComp_ltP] at this
      · have := hall 0 (by decide); simp [nonCoComp_ltP] at this

lemma nonCoComp_NSet_comp21 : NSet nonCoCompGraph comp21 = {perm021, perm201} := by
  ext σ
  simp only [mem_NSet_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0 : segOfPerm comp21 σ ⟨0, by decide⟩ = [σ 0, σ 1] := rfl
  have h1 : segOfPerm comp21 σ ⟨1, by decide⟩ = [σ 2] := rfl
  constructor
  · intro h
    have hadm := h ⟨0, by decide⟩
    rw [h0, nonCoComp_isAdmissibleSeg2 (fun heq => absurd (σ.injective heq) (by decide))] at hadm
    have hne02 : σ 0 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
    have hne12 : σ 1 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
    rcases hadm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have hc : σ 2 = 1 := by
        rw [ha] at hne02; rw [hb] at hne12
        generalize σ 2 = c at hne02 hne12 ⊢; fin_cases c <;> simp_all
      exact perm3_eq_of_vals (ha.trans (by decide)) (hb.trans (by decide)) (hc.trans (by decide))
    · right
      have hc : σ 2 = 1 := by
        rw [ha] at hne02; rw [hb] at hne12
        generalize σ 2 = c at hne02 hne12 ⊢; fin_cases c <;> simp_all
      exact perm3_eq_of_vals (ha.trans (by decide)) (hb.trans (by decide)) (hc.trans (by decide))
  · rintro (rfl | rfl) t
    · fin_cases t
      · rw [h0, nonCoComp_isAdmissibleSeg2 (by decide)]; left; decide
      · rw [h1]; exact isAdmissibleSeg_singleton nonCoCompGraph _
    · fin_cases t
      · rw [h0, nonCoComp_isAdmissibleSeg2 (by decide)]; right; decide
      · rw [h1]; exact isAdmissibleSeg_singleton nonCoCompGraph _

lemma nonCoComp_NSet_comp12 : NSet nonCoCompGraph comp12 = {perm102, perm120} := by
  ext σ
  simp only [mem_NSet_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0 : segOfPerm comp12 σ ⟨0, by decide⟩ = [σ 0] := rfl
  have h1 : segOfPerm comp12 σ ⟨1, by decide⟩ = [σ 1, σ 2] := rfl
  constructor
  · intro h
    have hadm := h ⟨1, by decide⟩
    rw [h1, nonCoComp_isAdmissibleSeg2 (fun heq => absurd (σ.injective heq) (by decide))] at hadm
    have hne01 : σ 0 ≠ σ 1 := fun heq => absurd (σ.injective heq) (by decide)
    have hne02 : σ 0 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
    rcases hadm with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · left
      have ha : σ 0 = 1 := by
        rw [hb] at hne01; rw [hc] at hne02
        generalize σ 0 = a at hne01 hne02 ⊢; fin_cases a <;> simp_all
      exact perm3_eq_of_vals (ha.trans (by decide)) (hb.trans (by decide)) (hc.trans (by decide))
    · right
      have ha : σ 0 = 1 := by
        rw [hb] at hne01; rw [hc] at hne02
        generalize σ 0 = a at hne01 hne02 ⊢; fin_cases a <;> simp_all
      exact perm3_eq_of_vals (ha.trans (by decide)) (hb.trans (by decide)) (hc.trans (by decide))
  · rintro (rfl | rfl) t
    · fin_cases t
      · rw [h0]; exact isAdmissibleSeg_singleton nonCoCompGraph _
      · rw [h1, nonCoComp_isAdmissibleSeg2 (by decide)]; left; decide
    · fin_cases t
      · rw [h0]; exact isAdmissibleSeg_singleton nonCoCompGraph _
      · rw [h1, nonCoComp_isAdmissibleSeg2 (by decide)]; right; decide

lemma nonCoComp_NSet_comp111 : NSet nonCoCompGraph comp111 = Finset.univ := by
  ext σ
  simp only [mem_NSet_iff, Finset.mem_univ, iff_true]
  intro t
  fin_cases t
  · exact isAdmissibleSeg_singleton nonCoCompGraph (σ 0)
  · exact isAdmissibleSeg_singleton nonCoCompGraph (σ 1)
  · exact isAdmissibleSeg_singleton nonCoCompGraph (σ 2)

lemma nonCoComp_NPolyQ_vals :
    NPolyQ nonCoCompGraph comp3 = Polynomial.X ∧
    NPolyQ nonCoCompGraph comp21 = 1 + Polynomial.X ∧
    NPolyQ nonCoCompGraph comp12 = 1 + Polynomial.X ∧
    NPolyQ nonCoCompGraph comp111 = 3 + 3 * Polynomial.X := by
  have hi_201 : invTilde nonCoCompGraph perm201 = 1 := by
    rw [nonCoComp_invTilde]
    have h0 : perm201.symm 0 = 1 := by decide
    have h2 : perm201.symm 2 = 0 := by decide
    rw [h0, h2]; decide
  have hi_021 : invTilde nonCoCompGraph perm021 = 0 := by
    rw [nonCoComp_invTilde]
    have h0 : perm021.symm 0 = 0 := by decide
    have h2 : perm021.symm 2 = 1 := by decide
    rw [h0, h2]; decide
  have hi_102 : invTilde nonCoCompGraph perm102 = 0 := by
    rw [nonCoComp_invTilde]
    have h0 : perm102.symm 0 = 1 := by decide
    have h2 : perm102.symm 2 = 2 := by decide
    rw [h0, h2]; decide
  have hi_120 : invTilde nonCoCompGraph perm120 = 1 := by
    rw [nonCoComp_invTilde]
    have h0 : perm120.symm 0 = 2 := by decide
    have h2 : perm120.symm 2 = 1 := by decide
    rw [h0, h2]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold NPolyQ; rw [nonCoComp_NSet_comp3, Finset.sum_singleton, hi_201, pow_one]
  · unfold NPolyQ
    have hne : perm021 ≠ perm201 := by intro h; have := Equiv.congr_fun h 0; exact absurd this (by decide)
    rw [nonCoComp_NSet_comp21, Finset.sum_pair hne, hi_021, hi_201, pow_zero, pow_one]
  · unfold NPolyQ
    have hne : perm102 ≠ perm120 := by intro h; have := Equiv.congr_fun h 1; exact absurd this (by decide)
    rw [nonCoComp_NSet_comp12, Finset.sum_pair hne, hi_102, hi_120, pow_zero, pow_one]
  · unfold NPolyQ
    rw [nonCoComp_NSet_comp111]
    simp_rw [nonCoComp_invTilde]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin 3))))
      (p := fun σ : Equiv.Perm (Fin 3) => σ.symm 2 < σ.symm 0)
      (f := fun σ : Equiv.Perm (Fin 3) => (Polynomial.X : Polynomial ℚ) ^ (if σ.symm 2 < σ.symm 0 then 1 else 0))
    rw [← hsplit]
    have hsum1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ.symm 2 < σ.symm 0),
        (Polynomial.X : Polynomial ℚ) ^ (if σ.symm 2 < σ.symm 0 then 1 else 0) = 3 * Polynomial.X := by
      have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ.symm 2 < σ.symm 0),
          (Polynomial.X : Polynomial ℚ) ^ (if σ.symm 2 < σ.symm 0 then 1 else 0) = Polynomial.X := fun σ hσ => by
        rw [ite_eq_left (Finset.mem_filter.mp hσ).2, pow_one]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_perm3_inv_one]; simp
    have hsum2 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ σ.symm 2 < σ.symm 0),
        (Polynomial.X : Polynomial ℚ) ^ (if σ.symm 2 < σ.symm 0 then 1 else 0) = 3 := by
      have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ σ.symm 2 < σ.symm 0),
          (Polynomial.X : Polynomial ℚ) ^ (if σ.symm 2 < σ.symm 0 then 1 else 0) = 1 := fun σ hσ => by
        rw [ite_eq_right (Finset.mem_filter.mp hσ).2, pow_zero]
      have hcard2 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ σ.symm 2 < σ.symm 0)).card = 3 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin 3))))
          (p := fun σ : Equiv.Perm (Fin 3) => σ.symm 2 < σ.symm 0)
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
          rw [Finset.card_univ, Fintype.card_perm]; decide
        rw [card_perm3_inv_one, huniv] at htot; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcard2]; simp
    rw [hsum1, hsum2, add_comm]

lemma piCoarsen_comp3 (α : Composition 3) : piCoarsen α comp3 = piList α.parts := by
  unfold piCoarsen
  have h1 : (Finset.univ : Finset (Fin comp3.parts.length)) = {⟨0, by decide⟩} := by
    ext t; fin_cases t; simp
  rw [h1, Finset.prod_singleton]
  congr 1
  have hsub := subCompParts_eq_slice α comp3 ⟨0, by decide⟩ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    (by simp [Composition.blockStart])
    (by rw [α.blockStart_length]; rfl)
  rw [hsub]
  simp

/-- Exact RHS coefficient in Example 5.2:
`[M_{(3)}] ∑_{α ⊨ 3} (N_{G, α}(q) / z_α) Ψ_α = 1 + (4 / 3) q`. -/
theorem nonCoComp_rhs_coeff :
    MvPowerSeries.coeff (canonMonomial comp3)
      (∑ α : Composition 3,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ nonCoCompGraph α) •
          Psi_basis (Polynomial ℚ) α) =
      1 + Polynomial.C (4 / 3 : ℚ) * Polynomial.X := by
  rw [map_sum]
  have hterm : ∀ α : Composition 3,
      MvPowerSeries.coeff (canonMonomial comp3)
        ((algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ nonCoCompGraph α) •
          Psi_basis (Polynomial ℚ) α) =
      Polynomial.C (1 / (piList α.parts : ℚ)) * NPolyQ nonCoCompGraph α := by
    intro α
    rw [LinearMap.map_smul, coeff_canonMonomial_Psi_basis, comp3_cset,
      ite_eq_left (Finset.empty_subset _), piCoarsen_comp3, smul_eq_mul]
    have hz : (α.zComp : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt α.zComp_pos)
    have hmul : algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) *
        algebraMap ℚ (Polynomial ℚ) ((α.zComp : ℚ) / (piList α.parts : ℚ)) =
        Polynomial.C (1 / (piList α.parts : ℚ)) := by
      rw [← map_mul]
      change Polynomial.C _ = Polynomial.C _
      congr 1; field_simp [hz]
    calc (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ nonCoCompGraph α) *
          algebraMap ℚ (Polynomial ℚ) ((α.zComp : ℚ) / (piList α.parts : ℚ))
        = (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) *
            algebraMap ℚ (Polynomial ℚ) ((α.zComp : ℚ) / (piList α.parts : ℚ))) *
            NPolyQ nonCoCompGraph α := by ring
      _ = Polynomial.C (1 / (piList α.parts : ℚ)) * NPolyQ nonCoCompGraph α := by rw [hmul]
  simp_rw [hterm]
  rw [univ_comp3]
  have h12 : comp3 ≠ comp21 := fun h => by have := congrArg Composition.parts h; exact absurd this (by decide)
  have h13 : comp3 ≠ comp12 := fun h => by have := congrArg Composition.parts h; exact absurd this (by decide)
  have h14 : comp3 ≠ comp111 := fun h => by have := congrArg Composition.parts h; exact absurd this (by decide)
  have h23 : comp21 ≠ comp12 := fun h => by have := congrArg Composition.parts h; exact absurd this (by decide)
  have h24 : comp21 ≠ comp111 := fun h => by have := congrArg Composition.parts h; exact absurd this (by decide)
  have h34 : comp12 ≠ comp111 := fun h => by have := congrArg Composition.parts h; exact absurd this (by decide)
  rw [Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_pair h34]
  rw [nonCoComp_NPolyQ_vals.1, nonCoComp_NPolyQ_vals.2.1,
      nonCoComp_NPolyQ_vals.2.2.1, nonCoComp_NPolyQ_vals.2.2.2]
  have hp1 : piList comp3.parts = 3 := by decide
  have hp2 : piList comp21.parts = 6 := by decide
  have hp3 : piList comp12.parts = 3 := by decide
  have hp4 : piList comp111.parts = 6 := by decide
  rw [hp1, hp2, hp3, hp4]
  simp only [Nat.cast_ofNat]
  have h3C : (3 : Polynomial ℚ) = Polynomial.C 3 := (map_ofNat Polynomial.C 3).symm
  have h1C : (1 : Polynomial ℚ) = Polynomial.C 1 := (map_one Polynomial.C).symm
  rw [h3C]
  calc Polynomial.C (1 / 3 : ℚ) * Polynomial.X +
        (Polynomial.C (1 / 6 : ℚ) * (1 + Polynomial.X) +
          (Polynomial.C (1 / 3 : ℚ) * (1 + Polynomial.X) +
            Polynomial.C (1 / 6 : ℚ) * (Polynomial.C 3 + Polynomial.C 3 * Polynomial.X)))
      = (Polynomial.C (1 / 6 : ℚ) + Polynomial.C (1 / 3 : ℚ) + Polynomial.C (1 / 6 : ℚ) * Polynomial.C 3) +
        (Polynomial.C (1 / 3 : ℚ) + Polynomial.C (1 / 6 : ℚ) + Polynomial.C (1 / 3 : ℚ) +
          Polynomial.C (1 / 6 : ℚ) * Polynomial.C 3) * Polynomial.X := by ring
    _ = Polynomial.C (1 / 6 + 1 / 3 + 1 / 6 * 3 : ℚ) +
        Polynomial.C (1 / 3 + 1 / 6 + 1 / 3 + 1 / 6 * 3 : ℚ) * Polynomial.X := by
        simp only [← Polynomial.C_mul, ← Polynomial.C_add]
    _ = 1 + Polynomial.C (4 / 3 : ℚ) * Polynomial.X := by
        rw [show (1 / 6 + 1 / 3 + 1 / 6 * 3 : ℚ) = 1 by norm_num,
            show (1 / 3 + 1 / 6 + 1 / 3 + 1 / 6 * 3 : ℚ) = 4 / 3 by norm_num, ← h1C]

/-- **Example 5.2 (Sharpness of co-comparability in Conjecture 11.1)**:
`G = ([3], {(0, 2)})` is not a co-comparability graph and fails the formula of Conjecture 11.1. -/
theorem nonCoComp_refutes_conj_11_1 :
    ¬ IsCoComp nonCoCompGraph ∧
      omegaQSym (Polynomial ℚ) 3 (chiG nonCoCompGraph) ≠
        ∑ α : Composition 3,
          (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ nonCoCompGraph α) •
            Psi_basis (Polynomial ℚ) α := by
  refine ⟨nonCoCompGraph_not_cocomp, fun heq => ?_⟩
  have hc := congrArg (MvPowerSeries.coeff (canonMonomial comp3)) heq
  rw [nonCoComp_lhs_coeff, nonCoComp_rhs_coeff] at hc
  have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hc
  simp [Polynomial.coeff_X] at h1
  norm_num at h1

/-- **Example 5.2 (Sharpness of co-comparability in Conjecture 11.4)**:
at the explicit forest `S = ∅ ⊆ edgeSet nonCoCompGraph`, `[M_{(3)}] ω R_{G, ∅} = 1 ≠ 4 / 3`,
refuting the formula of Conjecture 11.4 on `nonCoCompGraph`. -/
theorem nonCoComp_refutes_conj_11_4 :
    ¬ IsCoComp nonCoCompGraph ∧
      ∃ S : Finset (Fin 3 × Fin 3), S ⊆ edgeSet nonCoCompGraph ∧
        omegaQSym ℚ 3 (R_G_S nonCoCompGraph S) ≠
          ∑ α : Composition 3,
            ((((NSet nonCoCompGraph α).filter
              (fun σ => coInvSetColor nonCoCompGraph (permColor σ.symm) = S)).card : ℚ) /
                (α.zComp : ℚ)) •
              Psi_basis ℚ α := by
  refine ⟨nonCoCompGraph_not_cocomp, ∅, Finset.empty_subset _, fun heq => ?_⟩
  have hR_coeff : ∀ β : Composition 3,
      MvPowerSeries.coeff (canonMonomial β) (R_G_S nonCoCompGraph ∅) =
        (MvPowerSeries.coeff (canonMonomial β) (chiG nonCoCompGraph)).coeff 1 := by
    intro β
    rw [coeff_R_G_S_over, coeff_chiG, Polynomial.finsetSum_coeff]
    have hterm : ∀ f ∈ (coloringsWithContent 3 (canonMonomial β)).filter
        (fun f => ProperColoring nonCoCompGraph (liftColor f)),
        ((Polynomial.X : Polynomial ℚ) ^ coInvCountColor nonCoCompGraph (liftColor f)).coeff 1 =
        if coInvSetColor nonCoCompGraph (liftColor f) = edgeSet nonCoCompGraph \ ∅ then (1 : ℚ) else 0 := by
      intro f _
      rw [Finset.sdiff_empty, edgeSet_nonCoComp, coInvCountColor_nonCoComp, coInvSetColor_nonCoComp]
      by_cases hlt : liftColor f 0 < liftColor f 2
      · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left rfl, pow_one]; simp
      · have hne : (∅ : Finset (Fin 3 × Fin 3)) ≠ {(0, 2)} := by decide
        rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hne, pow_zero, Polynomial.coeff_one]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_filter]
  have hlhs : MvPowerSeries.coeff (canonMonomial comp3) (omegaQSym ℚ 3 (R_G_S nonCoCompGraph ∅)) = 1 := by
    let LsumQ : MvPowerSeries ℕ ℚ :=
      L_basis ℚ 3 {1} + L_basis ℚ 3 {0} + L_basis ℚ 3 {0, 1}
    have hcongr : omegaQSym ℚ 3 (R_G_S nonCoCompGraph ∅) = omegaQSym ℚ 3 LsumQ := by
      apply omegaQSym_congr
      intro β
      rw [hR_coeff β]
      have hmem : β ∈ ({comp3, comp21, comp12, comp111} : Finset (Composition 3)) := by
        rw [← univ_comp3]; exact Finset.mem_univ β
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · rw [nonCoComp_chiG_coeffs.1]; simp [LsumQ, coeff_canonMonomial_L_basis, comp3_cset]
      · rw [nonCoComp_chiG_coeffs.2.1]
        simp only [LsumQ, map_add, coeff_canonMonomial_L_basis, comp21_cset, Polynomial.coeff_add,
          Polynomial.coeff_one, Polynomial.coeff_X]
        have h1 : ({1} : Finset (Fin 2)) ⊆ {1} := Finset.Subset.refl _
        have h2 : ¬ ({0} : Finset (Fin 2)) ⊆ {1} := by decide
        have h3 : ¬ ({0, 1} : Finset (Fin 2)) ⊆ {1} := by decide
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; norm_num
      · rw [nonCoComp_chiG_coeffs.2.2.1]
        simp only [LsumQ, map_add, coeff_canonMonomial_L_basis, comp12_cset, Polynomial.coeff_add,
          Polynomial.coeff_one, Polynomial.coeff_X]
        have h1 : ¬ ({1} : Finset (Fin 2)) ⊆ {0} := by decide
        have h2 : ({0} : Finset (Fin 2)) ⊆ {0} := Finset.Subset.refl _
        have h3 : ¬ ({0, 1} : Finset (Fin 2)) ⊆ {0} := by decide
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; norm_num
      · rw [nonCoComp_chiG_coeffs.2.2.2]
        simp only [LsumQ, map_add, coeff_canonMonomial_L_basis, comp111_cset]
        have h1 : ({1} : Finset (Fin 2)) ⊆ {0, 1} := by decide
        have h2 : ({0} : Finset (Fin 2)) ⊆ {0, 1} := by decide
        have h3 : ({0, 1} : Finset (Fin 2)) ⊆ {0, 1} := Finset.Subset.refl _
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
        simp [Polynomial.coeff_X]; norm_num
    rw [hcongr]
    simp only [LsumQ, omegaQSym_add, omegaQSym_L_basis ℚ (by decide : 0 < 3), map_add,
      coeff_canonMonomial_L_basis, comp3_cset]
    have ho1 : omegaSet 3 ({1} : Finset (Fin 2)) = {1} := by
      ext i; simp only [mem_omegaSet_iff, Finset.mem_singleton]; fin_cases i <;> decide
    have ho0 : omegaSet 3 ({0} : Finset (Fin 2)) = {0} := by
      ext i; simp only [mem_omegaSet_iff, Finset.mem_singleton]; fin_cases i <;> decide
    have ho01 : omegaSet 3 ({0, 1} : Finset (Fin 2)) = ∅ := by
      ext i; simp only [mem_omegaSet_iff, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]; fin_cases i <;> decide
    rw [ho1, ho0, ho01]
    have hn1 : ¬ ({1} : Finset (Fin 2)) ⊆ ∅ := by decide
    have hn0 : ¬ ({0} : Finset (Fin 2)) ⊆ ∅ := by decide
    rw [ite_eq_right hn1, ite_eq_right hn0, ite_eq_left (Finset.Subset.refl ∅)]
    norm_num
  have hcount : ∀ α : Composition 3,
      (((NSet nonCoCompGraph α).filter
        (fun σ => coInvSetColor nonCoCompGraph (permColor σ.symm) = ∅)).card : ℚ) =
      (NPolyQ nonCoCompGraph α).coeff 1 := by
    intro α
    unfold NPolyQ
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ σ ∈ NSet nonCoCompGraph α,
        ((Polynomial.X : Polynomial ℚ) ^ invTilde nonCoCompGraph σ).coeff 1 =
        if coInvSetColor nonCoCompGraph (permColor σ.symm) = ∅ then (1 : ℚ) else 0 := by
      intro σ _
      rw [nonCoComp_invTilde, coInvSetColor_nonCoComp]
      by_cases hlt : σ.symm 2 < σ.symm 0
      · have hnot : ¬ permColor σ.symm 0 < permColor σ.symm 2 := by
          change ¬ (σ.symm 0).val < (σ.symm 2).val
          have : (σ.symm 2).val < (σ.symm 0).val := hlt
          omega
        rw [ite_eq_left hlt, ite_eq_right hnot, ite_eq_left rfl, pow_one]; simp
      · have hne : σ.symm 0 ≠ σ.symm 2 := fun h => absurd (σ.symm.injective h) (by decide)
        have hgt : permColor σ.symm 0 < permColor σ.symm 2 := by
          change (σ.symm 0).val < (σ.symm 2).val
          have : ¬ (σ.symm 2).val < (σ.symm 0).val := hlt
          have : (σ.symm 0).val ≠ (σ.symm 2).val := fun h => hne (Fin.ext h)
          omega
        have hne_set : ({(0, 2)} : Finset (Fin 3 × Fin 3)) ≠ ∅ := by decide
        rw [ite_eq_right hlt, ite_eq_left hgt, ite_eq_right hne_set, pow_zero, Polynomial.coeff_one]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hrhs : MvPowerSeries.coeff (canonMonomial comp3)
      (∑ α : Composition 3,
        ((((NSet nonCoCompGraph α).filter
          (fun σ => coInvSetColor nonCoCompGraph (permColor σ.symm) = ∅)).card : ℚ) /
            (α.zComp : ℚ)) •
          Psi_basis ℚ α) = 4 / 3 := by
    have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) nonCoComp_rhs_coeff
    rw [map_sum] at h1 ⊢
    have hmatch : ∀ α : Composition 3,
        MvPowerSeries.coeff (canonMonomial comp3)
          (((((NSet nonCoCompGraph α).filter
            (fun σ => coInvSetColor nonCoCompGraph (permColor σ.symm) = ∅)).card : ℚ) /
              (α.zComp : ℚ)) • Psi_basis ℚ α) =
        (MvPowerSeries.coeff (canonMonomial comp3)
          ((algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ nonCoCompGraph α) •
            Psi_basis (Polynomial ℚ) α)).coeff 1 := by
      intro α
      rw [LinearMap.map_smul, LinearMap.map_smul, coeff_canonMonomial_Psi_basis,
        coeff_canonMonomial_Psi_basis, comp3_cset, ite_eq_left (Finset.empty_subset _),
        smul_eq_mul, smul_eq_mul, hcount α]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      change ((NPolyQ nonCoCompGraph α).coeff 1 / (α.zComp : ℚ)) * ((α.zComp : ℚ) / (piCoarsen α comp3 : ℚ)) =
        ((Polynomial.C (1 / (α.zComp : ℚ)) * NPolyQ nonCoCompGraph α) *
          Polynomial.C ((α.zComp : ℚ) / (piCoarsen α comp3 : ℚ))).coeff 1
      rw [mul_right_comm, ← Polynomial.C_mul, Polynomial.coeff_C_mul]
      ring
    rw [Finset.sum_congr rfl (fun α _ => hmatch α), ← Polynomial.finsetSum_coeff, h1]
    simp [Polynomial.coeff_one]
  have hc := congrArg (MvPowerSeries.coeff (canonMonomial comp3)) heq
  rw [hlhs, hrhs] at hc
  norm_num at hc

end DAdderioDyck
