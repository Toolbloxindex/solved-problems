module

public import PFRShear.Defs
public import Mathlib.Data.Rat.Floor

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chain-Power Lift, Ensemble Rule, Elementary Cyclic Cap, and One-Law / Two-Law Bounds

This module formalizes the chain-power lift `F^{[N]}` on `Fin N → G` and its
immediate consequences from Sections 3 and 6 of *Polarizing the Shear in
Bounded-Torsion PFR*:

- `AdmissiblePenalty.chainLift F N`: two-sided-admissible penalty on `Fin N → G`
  with `F^{[N]}(U_W) ≥ N m_0`, `F^{[N]}(∏ P_j) = ∑ F(P_j)`, and concavity
  `F^{[N]}(Z) + H(Z) ≤ ∑_j (F(Z_j) + H(Z_j))`.
- `ensemble_rule_of_diffCap`: independent-label ensemble rule
  `m_0 ≤ E_i F(P_i) + b E_{i,j} d(P_i, P_j)` via cyclic shifts on `G^N`.
- `IsDiffCap.to_cyclicCap`: any diagonal cap `b` yields the cyclic cap `(b, b)`.
- `one_law_of_diffCap` (`1 + b/2`), `two_law_of_pairCap` (`b_pair + 3`),
  and `IsDiffCap.to_pairCap_two` (in characteristic two, `IsDiffCap 2 b → IsPairCap 2 (b + 1)`).
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Conditional Penalty Transformation Helpers -/

section CondValHelpers

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Reindexing the conditioning label by an equivalence preserves `F.condVal`. -/
lemma AdmissiblePenalty.condVal_map_snd_equiv {β γ : Type*} [Fintype β] [Fintype γ]
    (F : AdmissiblePenalty G) (J : FinLaw (G × β)) (e : β ≃ γ) :
    F.condVal (J.map (fun xb => (xb.1, e xb.2))) = F.condVal J := by
  let eProd : G × β ≃ G × γ := Equiv.prodCongr (Equiv.refl G) e
  have hsnd : (J.map eProd).snd = J.snd.map e := by
    change (J.map eProd).map Prod.snd = (J.map Prod.snd).map e
    rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  unfold AdmissiblePenalty.condVal
  change ∑ c : γ, (J.map eProd).snd.p c * F.val ((J.map eProd).condSnd c) =
    ∑ b : β, J.snd.p b * F.val (J.condSnd b)
  refine Fintype.sum_equiv e.symm _ _ (fun c => ?_)
  have hpc : (J.map eProd).snd.p c = J.snd.p (e.symm c) := by
    rw [hsnd, FinLaw.map_p_of_equiv]
  rw [hpc]
  rcases eq_or_lt_of_le (J.snd.nonneg (e.symm c)) with h0 | hpos
  · simp [← h0]
  · congr 2
    have hpos' : 0 < (J.map eProd).snd.p c := by rwa [hpc]
    ext x
    rw [(J.map eProd).condSnd_p_of_pos hpos', J.condSnd_p_of_pos hpos, hpc,
      FinLaw.map_p_of_equiv]
    rfl

/-- Translating the first coordinate by a function of the conditioning label preserves `F.condVal`. -/
lemma AdmissiblePenalty.condVal_translate_cond {γ : Type*} [Fintype γ]
    (F : AdmissiblePenalty G) (J : FinLaw (G × γ)) (t : γ → G) :
    F.condVal (J.map (fun xc => (xc.1 + t xc.2, xc.2))) = F.condVal J := by
  let eProd : G × γ ≃ G × γ :=
    { toFun := fun xc => (xc.1 + t xc.2, xc.2)
      invFun := fun xc => (xc.1 - t xc.2, xc.2)
      left_inv := fun ⟨x, c⟩ => by simp
      right_inv := fun ⟨x, c⟩ => by simp }
  have hsnd : (J.map eProd).snd = J.snd := by
    change (J.map eProd).map Prod.snd = J.map Prod.snd
    rw [FinLaw.map_comp]; rfl
  unfold AdmissiblePenalty.condVal
  change ∑ c : γ, (J.map eProd).snd.p c * F.val ((J.map eProd).condSnd c) =
    ∑ c : γ, J.snd.p c * F.val (J.condSnd c)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [hsnd]
  rcases eq_or_lt_of_le (J.snd.nonneg c) with h0 | hpos
  · simp [← h0]
  · congr 1
    have hpos' : 0 < (J.map eProd).snd.p c := by rwa [hsnd]
    have htr : (J.map eProd).condSnd c = (J.condSnd c).translate (t c) := by
      ext x
      rw [(J.map eProd).condSnd_p_of_pos hpos', hsnd, FinLaw.translate_p,
        J.condSnd_p_of_pos hpos, FinLaw.map_p_of_equiv]
      rfl
    rw [htr, F.translate_inv]

/-- Conditioning on an independent variable leaves `F.condVal` unchanged. -/
lemma AdmissiblePenalty.condVal_prod {γ : Type*} [Fintype γ]
    (F : AdmissiblePenalty G) (X : FinLaw G) (C : FinLaw γ) :
    F.condVal (X.prod C) = F.val X := by
  unfold AdmissiblePenalty.condVal
  rw [FinLaw.prod_snd]
  have hterm : ∀ c : γ, C.p c * F.val ((X.prod C).condSnd c) = C.p c * F.val X := by
    intro c
    rcases eq_or_lt_of_le (C.nonneg c) with h0 | hpos
    · simp [← h0]
    · congr 2
      have hpos' : 0 < (X.prod C).snd.p c := by rwa [FinLaw.prod_snd]
      ext x
      rw [(X.prod C).condSnd_p_of_pos hpos', FinLaw.prod_snd]
      change (X.p x * C.p c) / C.p c = X.p x
      exact mul_div_cancel_right₀ (X.p x) (ne_of_gt hpos)
  rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.sum_mul, C.sum_eq_one, one_mul]

/-- If `F` is a `FinLaw` on `G × γ`, mapping the second coordinate through a deterministic
    function does not decrease `F.condVal` by more than `condMutInfo`... wait: here we record
    that `F.condVal` of `(X, (Y, C))` with `Y` determined by `C` equals `F.condVal` of `(X, C)`. -/
lemma AdmissiblePenalty.condVal_map_pair_det {β γ : Type*} [Fintype β] [Fintype γ]
    (F : AdmissiblePenalty G) (J : FinLaw (G × γ)) (f : γ → β) :
    F.condVal (J.map (fun xc => (xc.1, (f xc.2, xc.2)))) = F.condVal J := by
  classical
  set J' := J.map (fun xc => (xc.1, (f xc.2, xc.2)))
  have hsnd_p : ∀ (b : β) (c : γ), J'.snd.p (b, c) = if b = f c then J.snd.p c else 0 := by
    intro b c
    have hsnd_eq : J'.snd = J.map (fun xc => (f xc.2, xc.2)) := by
      unfold J' FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hsnd_eq, FinLaw.map_p]
    split_ifs with hbf
    · subst hbf
      rw [J.snd_p c]
      have hfilt : (Finset.univ.filter (fun xc : G × γ => (f xc.2, xc.2) = (f c, c))) =
          Finset.univ.image (fun x : G => (x, c)) := by
        ext ⟨x, c'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_image]
        exact ⟨fun h => ⟨x, rfl, h.2.symm⟩, fun ⟨x', hx, hc⟩ => ⟨by rw [← hc], hc.symm⟩⟩
      rw [hfilt, Finset.sum_image (fun x₁ _ x₂ _ h => (Prod.mk.inj h).1)]
    · refine Finset.sum_eq_zero (fun xc hxc => ?_)
      rw [Finset.mem_filter] at hxc
      have h2 := congrArg Prod.snd hxc.2
      have h1 := congrArg Prod.fst hxc.2
      dsimp only at h1 h2
      rw [h2] at h1
      exact absurd h1.symm hbf
  unfold AdmissiblePenalty.condVal
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hinner : ∑ b : β, J'.snd.p (b, c) * F.val (J'.condSnd (b, c)) =
      J'.snd.p (f c, c) * F.val (J'.condSnd (f c, c)) := by
    rw [Finset.sum_eq_single (f c)]
    · intro b _ hne; rw [hsnd_p b c]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner, hsnd_p (f c) c]
  simp only [↓reduceIte]
  rcases eq_or_lt_of_le (J.snd.nonneg c) with h0 | hpos
  · simp [← h0]
  · congr 2
    have hpos' : 0 < J'.snd.p (f c, c) := by rw [hsnd_p]; simp [hpos]
    ext x
    rw [J'.condSnd_p_of_pos hpos', J.condSnd_p_of_pos hpos, hsnd_p (f c) c]
    simp only [↓reduceIte]
    congr 1
    change (J.map (fun xc => (xc.1, (f xc.2, xc.2)))).p (x, (f c, c)) = J.p (x, c)
    rw [FinLaw.map_p]
    have hfilt : (Finset.univ.filter (fun xc : G × γ => (xc.1, (f xc.2, xc.2)) = (x, (f c, c)))) =
        {(x, c)} := by
      ext ⟨x', c'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        Finset.mem_singleton]
      exact ⟨fun ⟨hx, _, hc⟩ => ⟨hx, hc⟩, fun ⟨hx, hc⟩ => ⟨hx, by rw [hc], hc⟩⟩
    rw [hfilt, Finset.sum_singleton]

end CondValHelpers

/-! ## Prefix Chain Rules on `Fin N → G` -/

section ChainRulePi

/-- Restrict a tuple `w : Fin N → α` to its prefix of length `k ≤ N`. -/
def tuplePrefix {α : Type*} {N : ℕ} (k : ℕ) (hk : k ≤ N) (w : Fin N → α) : Fin k → α :=
  fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Equivalence splitting a prefix of length `k + 1` into coordinate `k` and prefix of length `k`. -/
def prefixSuccEquiv {α : Type*} (k : ℕ) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun := fun f => (f ⟨k, Nat.lt_succ_self k⟩, fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
  invFun := fun p i => if h : i.1 < k then p.2 ⟨i.1, h⟩ else p.1
  left_inv := fun f => by
    funext i
    by_cases h : i.1 < k
    · simp [h]
    · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by
        have hi := i.2; dsimp only at hi h ⊢; omega)
      simp [hik]
  right_inv := fun ⟨a, g⟩ => by
    ext
    · simp
    · simp

/-- Chain rule for Shannon entropy on `Fin N → α`:
    `H(Z) = ∑_{j : Fin N} H(Z_j | Z_{<j})`. -/
theorem shannonH_chain_pi {α : Type*} [Fintype α] {N : ℕ} (Z : FinLaw (Fin N → α)) :
    shannonH Z =
      ∑ j : Fin N, condH (Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))) := by
  -- Prove by induction on `k ≤ N` for the prefix of length `k`.
  suffices h : ∀ (k : ℕ) (hk : k ≤ N),
      shannonH (Z.map (tuplePrefix k hk)) =
        ∑ j : Fin k, condH (Z.map (fun w =>
          (w ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩,
           tuplePrefix j.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le j.2 hk)) w))) by
    have hN := h N (le_refl N)
    have hid : tuplePrefix N (le_refl N) = (id : (Fin N → α) → (Fin N → α)) := by
      funext w i; rfl
    rw [hid, FinLaw.map_id] at hN
    exact hN
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : shannonH (Z.map (tuplePrefix 0 hk)) = 0 := by
      have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
      have hle := shannonH_le_log_card (Z.map (tuplePrefix 0 hk))
      rw [hcard, Nat.cast_one, logb_two_one] at hle
      exact le_antisymm hle (shannonH_nonneg _)
    simpa using h0
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    let J := Z.map (fun w => (w ⟨k, hk⟩, tuplePrefix k hk' w))
    have hbij : shannonH (Z.map (tuplePrefix (k + 1) hk)) = shannonH J := by
      rw [← shannonH_map_equiv (Z.map (tuplePrefix (k + 1) hk)) (prefixSuccEquiv k)]
      rw [FinLaw.map_comp]
      rfl
    have hsnd : J.snd = Z.map (tuplePrefix k hk') := by
      change (Z.map _).map Prod.snd = _
      rw [FinLaw.map_comp]; rfl
    rw [hbij, chain_rule J, hsnd, ih hk', Fin.sum_univ_castSucc]
    rfl

/-- Chain rule for mutual information on `(Fin N → α) × γ`:
    `I(Z : C) = ∑_{j : Fin N} I(Z_j : C | Z_{<j})`. -/
theorem mutInfo_chain_pi {α γ : Type*} [Fintype α] [Fintype γ] {N : ℕ}
    (J : FinLaw ((Fin N → α) × γ)) :
    mutInfo J =
      ∑ j : Fin N, condMutInfo (J.map (fun wc =>
        ((wc.1 j, wc.2), tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1))) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ N),
      mutInfo (J.map (fun wc => (tuplePrefix k hk wc.1, wc.2))) =
        ∑ j : Fin k, condMutInfo (J.map (fun wc =>
          ((wc.1 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩, wc.2),
           tuplePrefix j.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le j.2 hk)) wc.1))) by
    have hN := h N (le_refl N)
    have hid : (fun wc : (Fin N → α) × γ => (tuplePrefix N (le_refl N) wc.1, wc.2)) = id := by
      funext ⟨w, c⟩; rfl
    rw [hid, FinLaw.map_id] at hN
    exact hN
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : mutInfo (J.map (fun wc => (tuplePrefix 0 hk wc.1, wc.2))) = 0 := by
      have hle := mutInfo_le_fst (J.map (fun wc => (tuplePrefix 0 hk wc.1, wc.2)))
      have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
      have hHle := shannonH_le_log_card (J.map (fun wc => (tuplePrefix 0 hk wc.1, wc.2))).fst
      rw [hcard, Nat.cast_one, logb_two_one] at hHle
      exact le_antisymm (hle.trans hHle) (mutInfo_nonneg _)
    simpa using h0
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    let P_k := J.map (fun wc => (tuplePrefix k hk' wc.1, wc.2))
    let P_s := J.map (fun wc => (tuplePrefix (k + 1) hk wc.1, wc.2))
    let T := J.map (fun wc => ((wc.1 ⟨k, hk⟩, wc.2), tuplePrefix k hk' wc.1))
    -- Express mutInfo P_s - mutInfo P_k = condMutInfo T directly via Shannon entropies.
    have hPfst : P_s.fst = J.fst.map (tuplePrefix (k + 1) hk) := by
      change (J.map _).map Prod.fst = (J.map Prod.fst).map _
      rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hPkfst : P_k.fst = J.fst.map (tuplePrefix k hk') := by
      change (J.map _).map Prod.fst = (J.map Prod.fst).map _
      rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hPsnd : P_s.snd = J.snd := by
      change (J.map _).map Prod.snd = J.map Prod.snd
      rw [FinLaw.map_comp]; rfl
    have hPksnd : P_k.snd = J.snd := by
      change (J.map _).map Prod.snd = J.map Prod.snd
      rw [FinLaw.map_comp]; rfl
    have hH_Ps_fst : shannonH P_s.fst = shannonH (T.map (fun t => (t.1.1, t.2))) := by
      rw [hPfst]
      have h1 := shannonH_map_equiv (J.fst.map (tuplePrefix (k + 1) hk)) (prefixSuccEquiv k)
      rw [← h1, FinLaw.map_comp]
      change shannonH ((J.map Prod.fst).map _) = shannonH ((J.map _).map _)
      rw [FinLaw.map_comp, FinLaw.map_comp]
      rfl
    have hH_Ps : shannonH P_s = shannonH T := by
      let e : (Fin (k + 1) → α) × γ ≃ (α × γ) × (Fin k → α) :=
        (Equiv.prodCongr (prefixSuccEquiv k) (Equiv.refl γ)).trans
          { toFun := fun p => ((p.1.1, p.2), p.1.2)
            invFun := fun q => ((q.1.1, q.2), q.1.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← shannonH_map_equiv P_s e]
      unfold P_s T
      rw [FinLaw.map_comp]
      rfl
    have hH_Pk : shannonH P_k = shannonH (T.map (fun t => (t.1.2, t.2))) := by
      let e : (Fin k → α) × γ ≃ γ × (Fin k → α) := Equiv.prodComm _ _
      rw [← shannonH_map_equiv P_k e]
      unfold P_k T
      rw [FinLaw.map_comp, FinLaw.map_comp]
      rfl
    have hH_Pkfst : shannonH P_k.fst = shannonH (T.map Prod.snd) := by
      rw [hPkfst]
      change shannonH ((J.map Prod.fst).map _) = shannonH ((J.map _).map Prod.snd)
      rw [FinLaw.map_comp, FinLaw.map_comp]
      rfl
    have hstep : mutInfo P_s - mutInfo P_k = condMutInfo T := by
      unfold mutInfo condMutInfo
      rw [hPsnd, hPksnd, hH_Ps_fst, hH_Ps, hH_Pk, hH_Pkfst]
      ring
    rw [Fin.sum_univ_castSucc]
    change mutInfo P_s = (∑ j : Fin k, condMutInfo (J.map (fun wc =>
        ((wc.1 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩, wc.2),
         tuplePrefix j.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le j.2 hk')) wc.1)))) + condMutInfo T
    rw [← ih hk']
    linarith

end ChainRulePi

/-! ## Chain-Power Lift `AdmissiblePenalty.chainLift` -/

section ChainLift

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Chain-power lift `F^{[N]}(Z) = ∑_{j : Fin N} F(Z_j | Z_{<j})` on `Fin N → G`. -/
noncomputable def AdmissiblePenalty.chainLift (F : AdmissiblePenalty G) (N : ℕ) :
    AdmissiblePenalty (Fin N → G) where
  val := fun Z =>
    ∑ j : Fin N, F.condVal (Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)))
  translate_inv := fun Z a => by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hcomp : (Z.translate a).map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)) =
        ((Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))).map
          (fun p => (p.1 + a j, p.2))).map
          (fun p => (p.1, fun i : Fin j.1 => p.2 i + a ⟨i.1, Nat.lt_trans i.2 j.2⟩)) := by
      unfold FinLaw.translate
      rw [FinLaw.map_comp, FinLaw.map_comp, FinLaw.map_comp]
      rfl
    rw [hcomp]
    let eShift : (Fin j.1 → G) ≃ (Fin j.1 → G) :=
      { toFun := fun g i => g i + a ⟨i.1, Nat.lt_trans i.2 j.2⟩
        invFun := fun g i => g i - a ⟨i.1, Nat.lt_trans i.2 j.2⟩
        left_inv := fun g => by funext i; simp
        right_inv := fun g => by funext i; simp }
    have h1 := F.condVal_map_snd_equiv
      ((Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))).map (fun p => (p.1 + a j, p.2)))
      eShift
    have h2 := F.condVal_translate_cond
      (Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))) (fun _ => a j)
    exact h1.trans h2
  admissible := by
    intro γ _ J
    -- Expand F^{[N]}(Z | C) - F^{[N]}(Z) as a sum over j : Fin N of F(Z_j | C, Z_{<j}) - F(Z_j | Z_{<j})
    have hcond_swap : ∀ j : Fin N,
        ∑ c : γ, J.snd.p c * F.condVal ((J.condSnd c).map (fun w =>
            (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))) =
        F.condVal (J.map (fun wc =>
            (wc.1 j, (wc.2, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1)))) := by
      intro j
      classical
      set Jj := J.map (fun wc => (wc.1 j, (wc.2, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1)))
      unfold AdmissiblePenalty.condVal
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun pref _ => ?_)
      set Jc := (J.condSnd c).map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))
      have hp_eq : Jj.snd.p (c, pref) = J.snd.p c * Jc.snd.p pref := by
        have h1 : Jj.snd = J.map (fun wc => (wc.2, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1)) := by
          unfold Jj FinLaw.snd; rw [FinLaw.map_comp]; rfl
        have h2 : Jc.snd = (J.condSnd c).map (tuplePrefix j.1 (Nat.le_of_lt j.2)) := by
          unfold Jc FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [h1, h2, FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
        have hfilt1 : (Finset.univ.filter (fun wc : (Fin N → G) × γ =>
              (wc.2, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1) = (c, pref))) =
            (Finset.univ.filter (fun w : Fin N → G =>
              tuplePrefix j.1 (Nat.le_of_lt j.2) w = pref)).image (fun w => (w, c)) := by
          ext ⟨w, c'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Finset.mem_image]
          exact ⟨fun ⟨hc, hp⟩ => ⟨w, hp, rfl, hc.symm⟩, fun ⟨w', hp, hw', hc⟩ => by
            subst hw'; subst hc; exact ⟨rfl, hp⟩⟩
        rw [hfilt1, Finset.sum_image (fun w₁ _ w₂ _ h => (Prod.mk.inj h).1)]
        refine Finset.sum_congr rfl (fun w _ => (J.snd_mul_condSnd_p w c).symm)
      rw [hp_eq, mul_assoc]
      rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
      · simp [← hc0]
      · rcases eq_or_lt_of_le (Jc.snd.nonneg pref) with hp0 | hppos
        · simp [← hp0]
        · congr 2
          have hpos' : 0 < Jj.snd.p (c, pref) := by rw [hp_eq]; exact mul_pos hcpos hppos
          have hceq : Jc.condSnd pref = Jj.condSnd (c, pref) := by
            ext x
            rw [Jj.condSnd_p_of_pos hpos', Jc.condSnd_p_of_pos hppos, hp_eq]
            have hnum : Jj.p (x, (c, pref)) = J.snd.p c * Jc.p (x, pref) := by
              unfold Jj Jc
              rw [FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
              have hfilt2 : (Finset.univ.filter (fun wc : (Fin N → G) × γ =>
                    (wc.1 j, (wc.2, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1)) = (x, (c, pref)))) =
                  (Finset.univ.filter (fun w : Fin N → G =>
                    (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w) = (x, pref))).image (fun w => (w, c)) := by
                ext ⟨w, c'⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
                  Finset.mem_image]
                exact ⟨fun ⟨hx, hc, hp⟩ => ⟨w, ⟨hx, hp⟩, rfl, hc.symm⟩,
                  fun ⟨w', ⟨hx, hp⟩, hw', hc⟩ => by subst hw'; subst hc; exact ⟨hx, rfl, hp⟩⟩
              rw [hfilt2, Finset.sum_image (fun w₁ _ w₂ _ h => (Prod.mk.inj h).1)]
              refine Finset.sum_congr rfl (fun w _ => (J.snd_mul_condSnd_p w c).symm)
            rw [hnum, mul_div_mul_left _ _ (ne_of_gt hcpos)]
          exact congrArg F.val hceq
    have hlhs : ∑ c : γ, J.snd.p c *
          (∑ j : Fin N, F.condVal ((J.condSnd c).map (fun w =>
            (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)))) -
        ∑ j : Fin N, F.condVal (J.fst.map (fun w =>
            (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))) =
        ∑ j : Fin N,
          (F.condVal (J.map (fun wc => (wc.1 j, (wc.2, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1)))) -
           F.condVal (J.map (fun wc => (wc.1 j, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1)))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hcond_swap j]
      congr 2
      change (J.map Prod.fst).map _ = J.map _
      rw [FinLaw.map_comp]; rfl
    change |∑ c : γ, J.snd.p c *
        (∑ j : Fin N, F.condVal ((J.condSnd c).map (fun w =>
          (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)))) -
      ∑ j : Fin N, F.condVal (J.fst.map (fun w =>
          (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)))| ≤ mutInfo J
    rw [hlhs, mutInfo_chain_pi J]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    let Tj := J.map (fun wc => ((wc.1 j, wc.2), tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1))
    have hadm := F.admissible_cond Tj
    have h1 : Tj.map (fun t => (t.1.1, (t.1.2, t.2))) =
        J.map (fun wc => (wc.1 j, (wc.2, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1))) := by
      unfold Tj; rw [FinLaw.map_comp]; rfl
    have h2 : Tj.map (fun t => (t.1.1, t.2)) =
        J.map (fun wc => (wc.1 j, tuplePrefix j.1 (Nat.le_of_lt j.2) wc.1)) := by
      unfold Tj; rw [FinLaw.map_comp]; rfl
    rwa [h1, h2] at hadm

/-- Concavity of `F + H` on `Fin N → G`:
    `F^{[N]}(Z) + H(Z) ≤ ∑_{j : Fin N} (F(Z_j) + H(Z_j))`. -/
theorem AdmissiblePenalty.chainLift_val_add_shannonH_le (F : AdmissiblePenalty G) (N : ℕ)
    (Z : FinLaw (Fin N → G)) :
    (F.chainLift N).val Z + shannonH Z ≤
      ∑ j : Fin N, (F.val (Z.map (fun w => w j)) + shannonH (Z.map (fun w => w j))) := by
  change (∑ j : Fin N, F.condVal (Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)))) +
      shannonH Z ≤ _
  rw [shannonH_chain_pi Z, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have h := F.condVal_add_condH_le (Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)))
  have hfst : (Z.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))).fst =
      Z.map (fun w => w j) := by
    change (Z.map _).map Prod.fst = _; rw [FinLaw.map_comp]; rfl
  rwa [hfst] at h

/-- On an independent product law `FinLaw.pi P`, `F^{[N]}(∏ P_j) = ∑_j F(P_j)`. -/
theorem AdmissiblePenalty.chainLift_pi (F : AdmissiblePenalty G) {N : ℕ}
    (P : Fin N → FinLaw G) :
    (F.chainLift N).val (FinLaw.pi P) = ∑ j : Fin N, F.val (P j) := by
  classical
  change ∑ j : Fin N, F.condVal ((FinLaw.pi P).map
      (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))) = ∑ j : Fin N, F.val (P j)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let P_pref : FinLaw (Fin j.1 → G) :=
    FinLaw.pi (fun i : Fin j.1 => P ⟨i.1, Nat.lt_trans i.2 j.2⟩)
  have hlaw : (FinLaw.pi P).map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)) =
      (P j).prod P_pref := by
    ext ⟨x, pref⟩
    rw [FinLaw.map_p]
    change ∑ w ∈ Finset.univ.filter (fun w : Fin N → G =>
        (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w) = (x, pref)), (∏ i : Fin N, (P i).p (w i)) =
      (P j).p x * ∏ i : Fin j.1, (P ⟨i.1, Nat.lt_trans i.2 j.2⟩).p (pref i)
    -- Split coordinates into {i | i.1 < j.1}, {j}, and {i | j.1 < i.1}
    let tailIdx : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => j.1 < i.1)
    let extend : (tailIdx → G) → (Fin N → G) := fun t i =>
      if hlt : i.1 < j.1 then pref ⟨i.1, hlt⟩
      else if heq : i.1 = j.1 then x
      else t ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
    have hfilt_eq : Finset.univ.filter (fun w : Fin N → G =>
          (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w) = (x, pref)) =
        (Finset.univ : Finset (tailIdx → G)).image extend := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
      constructor
      · rintro ⟨hwj, hwpref⟩
        refine ⟨fun i => w i.1, ?_⟩
        funext i
        dsimp only [extend]
        split_ifs with hlt heq
        · have := congrFun hwpref ⟨i.1, hlt⟩
          exact this.symm
        · have hij : i = j := Fin.ext heq
          rw [hij, hwj]
        · rfl
      · rintro ⟨t, rfl⟩
        refine ⟨?_, ?_⟩
        · dsimp only [extend]
          simp
        · funext i
          change extend t ⟨i.1, Nat.lt_trans i.2 j.2⟩ = pref i
          dsimp only [extend]
          simp [i.2]
    have hinj : Function.Injective extend := by
      intro t₁ t₂ heq
      funext ⟨i, hi⟩
      have hgt : j.1 < i.1 := (Finset.mem_filter.mp hi).2
      have hval := congrFun heq i
      dsimp only [extend] at hval
      have h1 : ¬i.1 < j.1 := by omega
      have h2 : ¬i.1 = j.1 := by omega
      simp only [h1, h2, ↓reduceDIte] at hval
      exact hval
    rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hprod_split : ∀ t : tailIdx → G,
        (∏ i : Fin N, (P i).p (extend t i)) =
        ((P j).p x * ∏ i : Fin j.1, (P ⟨i.1, Nat.lt_trans i.2 j.2⟩).p (pref i)) *
          ∏ i : tailIdx, (P i.1).p (t i) := by
      intro t
      let headIdx : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < j.1)
      have hpart : (Finset.univ : Finset (Fin N)) = insert j (headIdx ∪ tailIdx) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, headIdx, tailIdx,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (Or.inr hgt)
      have hj_not : j ∉ headIdx ∪ tailIdx := by
        simp [headIdx, tailIdx]
      have hdisj : Disjoint headIdx tailIdx := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        omega
      rw [hpart, Finset.prod_insert hj_not, Finset.prod_union hdisj]
      have hj_val : extend t j = x := by simp [extend]
      have hhead : ∏ i ∈ headIdx, (P i).p (extend t i) =
          ∏ i : Fin j.1, (P ⟨i.1, Nat.lt_trans i.2 j.2⟩).p (pref i) := by
        refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro i _; exact ⟨⟨i.1, Nat.lt_trans i.2 j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro i hi
          have hlt : i.1 < j.1 := (Finset.mem_filter.mp hi).2
          have hex : extend t i = pref ⟨i.1, hlt⟩ := by dsimp only [extend]; simp only [hlt, ↓reduceDIte]
          rw [hex]
      have htail : ∏ i ∈ tailIdx, (P i).p (extend t i) = ∏ i : tailIdx, (P i.1).p (t i) := by
        rw [← Finset.prod_attach tailIdx]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hgt : j.1 < i.1.1 := (Finset.mem_filter.mp i.2).2
        have h1 : ¬i.1.1 < j.1 := by omega
        have h2 : ¬i.1.1 = j.1 := by omega
        have hex : extend t i.1 = t i := by dsimp only [extend]; simp only [h1, h2, ↓reduceDIte]
        rw [hex]
      rw [hj_val, hhead, htail, mul_assoc]
    simp_rw [hprod_split, ← Finset.mul_sum]
    have hsum1 : ∑ t : tailIdx → G, ∏ i : tailIdx, (P i.1).p (t i) = 1 := by
      have h := Fintype.prod_sum (fun i : tailIdx => fun x : G => (P i.1).p x)
      rw [← h]
      exact Finset.prod_eq_one (fun i _ => (P i.1).sum_eq_one)
    rw [hsum1, mul_one]
  rw [hlaw, F.condVal_prod]

/-- Subgroup minimum of the chain-power lift satisfies `m_0(F^{[N]}) ≥ N m_0(F)`. -/
theorem penMinSubgroup_chainLift_ge (F : AdmissiblePenalty G) (N : ℕ) :
    (N : ℝ) * penMinSubgroup F ≤ penMinSubgroup (F.chainLift N) := by
  classical
  refine le_penMinSubgroup (fun W => ?_)
  set U := FinLaw.uniformSubgroup W
  change (N : ℝ) * penMinSubgroup F ≤
    ∑ j : Fin N, F.condVal (U.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w)))
  have hNsum : (N : ℝ) * penMinSubgroup F = ∑ _j : Fin N, penMinSubgroup F := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hNsum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  set Jj := U.map (fun w => (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w))
  -- Define the fiber subgroup H_j = {x : G | ∃ w ∈ W, w j = x ∧ ∀ i < j, w i = 0}
  let Hj : AddSubgroup G :=
    { carrier := {x : G | ∃ w ∈ W, w j = x ∧ tuplePrefix j.1 (Nat.le_of_lt j.2) w = 0}
      zero_mem' := ⟨0, W.zero_mem, rfl, rfl⟩
      add_mem' := by
        rintro x y ⟨wx, hwx, rfl, hpx⟩ ⟨wy, hwy, rfl, hpy⟩
        refine ⟨wx + wy, W.add_mem hwx hwy, rfl, ?_⟩
        funext i
        have h1 := congrFun hpx i
        have h2 := congrFun hpy i
        change wx ⟨i.1, _⟩ + wy ⟨i.1, _⟩ = 0
        change wx ⟨i.1, _⟩ = 0 at h1
        change wy ⟨i.1, _⟩ = 0 at h2
        rw [h1, h2, add_zero]
      neg_mem' := by
        rintro x ⟨wx, hwx, rfl, hpx⟩
        refine ⟨-wx, W.neg_mem hwx, rfl, ?_⟩
        funext i
        have h1 := congrFun hpx i
        change -wx ⟨i.1, _⟩ = 0
        change wx ⟨i.1, _⟩ = 0 at h1
        rw [h1, neg_zero] }
  -- Every positive-probability prefix yields a conditional law equal to a translate of U_{Hj}.
  unfold AdmissiblePenalty.condVal
  have h1 : penMinSubgroup F = ∑ pref : Fin j.1 → G, Jj.snd.p pref * penMinSubgroup F := by
    rw [← Finset.sum_mul, Jj.snd.sum_eq_one, one_mul]
  rw [h1]
  refine Finset.sum_le_sum (fun pref _ => ?_)
  rcases eq_or_lt_of_le (Jj.snd.nonneg pref) with hp0 | hppos
  · simp [← hp0]
  · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hppos)
    -- There exists w₀ ∈ W with tuplePrefix w₀ = pref
    have hex : ∃ w₀ ∈ W, tuplePrefix j.1 (Nat.le_of_lt j.2) w₀ = pref := by
      have hsnd_eq : Jj.snd = U.map (tuplePrefix j.1 (Nat.le_of_lt j.2)) := by
        unfold Jj FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd_eq, FinLaw.map_p] at hppos
      obtain ⟨w₀, hw₀_mem, hw₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hppos)
      rw [Finset.mem_filter] at hw₀_mem
      have hw₀W : w₀ ∈ W := by
        by_contra hnot
        have h0 : U.p w₀ = 0 := by
          change (FinLaw.uniform (subgroupFinset W) _).p w₀ = 0
          rw [FinLaw.uniform_p]
          have hnm : w₀ ∉ subgroupFinset W := fun h => hnot ((mem_subgroupFinset W w₀).mp h)
          simp [hnm]
        exact hw₀_pos h0
      exact ⟨w₀, hw₀W, hw₀_mem.2⟩
    obtain ⟨w₀, hw₀W, hw₀pref⟩ := hex
    -- Count fibers: for any x ∈ w₀ j + Hj, the number of w ∈ W with (w j, pref w) = (x, pref)
    -- is equal to the number of w ∈ W with (w j, pref w) = (0, 0) (by subtracting w₀ and a witness).
    let K0 : Finset (Fin N → G) :=
      (subgroupFinset W).filter (fun w => w j = 0 ∧ tuplePrefix j.1 (Nat.le_of_lt j.2) w = 0)
    have hK0_ne : K0.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨(mem_subgroupFinset W 0).mpr W.zero_mem, rfl, rfl⟩⟩
    have hK0_pos : (0 : ℝ) < (K0.card : ℝ) := Nat.cast_pos.mpr hK0_ne.card_pos
    have hW_pos : (0 : ℝ) < ((subgroupFinset W).card : ℝ) :=
      Nat.cast_pos.mpr (subgroupFinset_nonempty W).card_pos
    have hfiber_card : ∀ x : G,
        ((subgroupFinset W).filter (fun w =>
          w j = x ∧ tuplePrefix j.1 (Nat.le_of_lt j.2) w = pref)).card =
        if x - w₀ j ∈ Hj then K0.card else 0 := by
      intro x
      split_ifs with hx
      · rcases hx with ⟨wx, hwxW, hwxj, hwxpref⟩
        let w1 := w₀ + wx
        have hw1W : w1 ∈ W := W.add_mem hw₀W hwxW
        have hw1j : w1 j = x := by
          change w₀ j + wx j = x; rw [hwxj]; abel
        have hw1pref : tuplePrefix j.1 (Nat.le_of_lt j.2) w1 = pref := by
          funext i
          have h1 := congrFun hw₀pref i
          have h2 := congrFun hwxpref i
          change w₀ ⟨i.1, _⟩ + wx ⟨i.1, _⟩ = pref i
          change w₀ ⟨i.1, _⟩ = pref i at h1
          change wx ⟨i.1, _⟩ = 0 at h2
          rw [h1, h2, add_zero]
        refine Finset.card_bij (fun w _ => w - w1) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨(mem_subgroupFinset W _).mpr
            (W.sub_mem ((mem_subgroupFinset W w).mp hw.1) hw1W), ?_, ?_⟩
          · change w j - w1 j = 0; rw [hw.2.1, hw1j, sub_self]
          · funext i
            have h1 := congrFun hw.2.2 i
            have h2 := congrFun hw1pref i
            change w ⟨i.1, _⟩ - w1 ⟨i.1, _⟩ = 0
            change w ⟨i.1, _⟩ = pref i at h1
            change w1 ⟨i.1, _⟩ = pref i at h2
            rw [h1, h2, sub_self]
        · intro w₁ _ w₂ _ heq; exact sub_left_inj.mp heq
        · intro k hk
          rw [Finset.mem_filter] at hk
          refine ⟨k + w1, ?_, add_sub_cancel_right k w1⟩
          rw [Finset.mem_filter]
          refine ⟨(mem_subgroupFinset W _).mpr
            (W.add_mem ((mem_subgroupFinset W k).mp hk.1) hw1W), ?_, ?_⟩
          · change k j + w1 j = x; rw [hk.2.1, hw1j, zero_add]
          · funext i
            have h1 := congrFun hk.2.2 i
            have h2 := congrFun hw1pref i
            change k ⟨i.1, _⟩ + w1 ⟨i.1, _⟩ = pref i
            change k ⟨i.1, _⟩ = 0 at h1
            change w1 ⟨i.1, _⟩ = pref i at h2
            rw [h1, h2, zero_add]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw ⟨hwj, hwpref⟩
        apply hx
        refine ⟨w - w₀, W.sub_mem ((mem_subgroupFinset W w).mp hw) hw₀W, ?_, ?_⟩
        · change w j - w₀ j = x - w₀ j; rw [hwj]
        · funext i
          have h1 := congrFun hwpref i
          have h2 := congrFun hw₀pref i
          change w ⟨i.1, _⟩ - w₀ ⟨i.1, _⟩ = 0
          change w ⟨i.1, _⟩ = pref i at h1
          change w₀ ⟨i.1, _⟩ = pref i at h2
          rw [h1, h2, sub_self]
    have hJj_p : ∀ x : G, Jj.p (x, pref) =
        if x - w₀ j ∈ Hj then (K0.card : ℝ) / ((subgroupFinset W).card : ℝ) else 0 := by
      intro x
      unfold Jj
      rw [FinLaw.map_p]
      have hterm : ∀ w : Fin N → G, U.p w =
          if w ∈ subgroupFinset W then ((subgroupFinset W).card : ℝ)⁻¹ else 0 :=
        fun w => FinLaw.uniform_p (subgroupFinset W) (subgroupFinset_nonempty W) w
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_filter]
      have hfeq : Finset.univ.filter (fun w : Fin N → G =>
            (w j, tuplePrefix j.1 (Nat.le_of_lt j.2) w) = (x, pref) ∧ w ∈ subgroupFinset W) =
          (subgroupFinset W).filter (fun w =>
            w j = x ∧ tuplePrefix j.1 (Nat.le_of_lt j.2) w = pref) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
      rw [hfeq, Finset.sum_const, nsmul_eq_mul, hfiber_card x]
      split_ifs <;> ring
    have hsnd_val : Jj.snd.p pref =
        ((subgroupFinset Hj).card : ℝ) * ((K0.card : ℝ) / ((subgroupFinset W).card : ℝ)) := by
      rw [Jj.snd_p pref]
      simp_rw [hJj_p]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_coset : (Finset.univ.filter (fun x : G => x - w₀ j ∈ Hj)).card =
          (subgroupFinset Hj).card := by
        refine Finset.card_bij (fun x _ => x - w₀ j) ?_ ?_ ?_
        · intro x hx
          exact (mem_subgroupFinset Hj _).mpr (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ heq; exact sub_left_inj.mp heq
        · intro h hh
          refine ⟨h + w₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right h (w₀ j)⟩
          rw [add_sub_cancel_right]
          exact (mem_subgroupFinset Hj h).mp hh
      exact_mod_cast hcard_coset
    have hcond_eq : Jj.condSnd pref = (FinLaw.uniformSubgroup Hj).translate (w₀ j) := by
      ext x
      rw [Jj.condSnd_p_of_pos hppos, FinLaw.translate_p]
      change Jj.p (x, pref) / Jj.snd.p pref =
        (FinLaw.uniform (subgroupFinset Hj) (subgroupFinset_nonempty Hj)).p (x - w₀ j)
      rw [FinLaw.uniform_p, hJj_p x, hsnd_val]
      have hmem_iff : x - w₀ j ∈ subgroupFinset Hj ↔ x - w₀ j ∈ Hj := mem_subgroupFinset Hj _
      have hHj_pos : (0 : ℝ) < ((subgroupFinset Hj).card : ℝ) :=
        Nat.cast_pos.mpr (subgroupFinset_nonempty Hj).card_pos
      have hratio_pos : (0 : ℝ) < (K0.card : ℝ) / ((subgroupFinset W).card : ℝ) :=
        div_pos hK0_pos hW_pos
      by_cases hx : x - w₀ j ∈ Hj
      · have hx' : x - w₀ j ∈ subgroupFinset Hj := hmem_iff.mpr hx
        simp only [hx, hx', ↓reduceIte]
        rw [div_mul_eq_div_div, div_right_comm, div_self (ne_of_gt hratio_pos), one_div]
      · have hx' : x - w₀ j ∉ subgroupFinset Hj := fun h => hx (hmem_iff.mp h)
        simp only [hx, hx', ↓reduceIte, zero_div]
    rw [hcond_eq, F.translate_inv]
    exact penMinSubgroup_le F Hj

end ChainLift

/-! ## Independent-Label Ensemble Rule via Cyclic Shifts -/

section EnsembleRule

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Rational-weight version of the independent-label ensemble rule:
    for any tuple `P : Fin N → FinLaw G` (`N ≥ 1`), averaging over cyclic shifts
    on `G^N` gives `m_0 ≤ (1/N) ∑_i F(P_i) + b (1/N^2) ∑_{i,j} d(P_i, P_j) + (1 + 2b)(log_2 N)/N`. -/
lemma ensemble_rule_tuple {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsDiffCap m b)
    (ht : IsTorsion m G) (F : AdmissiblePenalty G)
    {N : ℕ} (hN : 1 ≤ N) (P : Fin N → FinLaw G) :
    penMinSubgroup F ≤
      ((∑ i : Fin N, F.val (P i)) / (N : ℝ)) +
      b * ((∑ i : Fin N, ∑ j : Fin N, ruzsaDiff (P i) (P j)) / ((N : ℝ) ^ 2)) +
      (1 + 2 * b) * Real.logb 2 (N : ℝ) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0 : 0 ≤ b := isDiffCap_nonneg hm hb
  -- Cyclic shift `shift s k = (k + s) mod N`
  let shift : Fin N → Fin N → Fin N := fun s k => ⟨(k.1 + s.1) % N, Nat.mod_lt _ (by omega)⟩
  have hshift_bij : ∀ s : Fin N, Function.Bijective (shift s) := by
    intro s
    refine (Fintype.bijective_iff_injective_and_card (shift s)).mpr ⟨?_, rfl⟩
    intro k₁ k₂ heq
    have hmod : (k₁.1 + s.1) % N = (k₂.1 + s.1) % N := congrArg Fin.val heq
    have hk₁ : k₁.1 < N := k₁.2
    have hk₂ : k₂.1 < N := k₂.2
    have hs : s.1 < N := s.2
    apply Fin.ext
    have h1 : (k₁.1 + s.1) % N = if k₁.1 + s.1 < N then k₁.1 + s.1 else k₁.1 + s.1 - N := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (k₂.1 + s.1) % N = if k₂.1 + s.1 < N then k₂.1 + s.1 else k₂.1 + s.1 - N := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hmod
    split_ifs at hmod <;> omega
  have hshift_sum : ∀ (f : Fin N → ℝ) (s : Fin N), ∑ k : Fin N, f (shift s k) = ∑ k : Fin N, f k := by
    intro f s
    exact Fintype.sum_equiv (Equiv.ofBijective (shift s) (hshift_bij s)) _ _ (fun _ => rfl)
  -- Uniform law on `Fin N`
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let S : FinLaw (Fin N) := FinLaw.uniform Finset.univ huniv_ne
  have hS_p : ∀ s : Fin N, S.p s = 1 / (N : ℝ) := by
    intro s
    change (FinLaw.uniform Finset.univ huniv_ne).p s = _
    rw [FinLaw.uniform_p]
    simp [one_div]
  have hHS : shannonH S = Real.logb 2 (N : ℝ) := by
    rw [shannonH_uniform Finset.univ huniv_ne, Finset.card_univ, Fintype.card_fin]
  -- Conditional product law `K s = FinLaw.pi (fun k => P (shift s k))` on `Fin N → G`
  let K : Fin N → FinLaw (Fin N → G) := fun s => FinLaw.pi (fun k => P (shift s k))
  let J : FinLaw ((Fin N → G) × Fin N) := (S.bind K).swap
  let U : FinLaw (Fin N → G) := J.fst
  have hJsnd : J.snd = S := by
    unfold J; rw [FinLaw.swap_snd, FinLaw.bind_fst]
  have hJcond : ∀ s : Fin N, J.condSnd s = K s := by
    intro s
    have hpos : 0 < J.snd.p s := by rw [hJsnd, hS_p]; exact div_pos one_pos hNpos
    ext w
    rw [J.condSnd_p_of_pos hpos, hJsnd]
    have hJp : J.p (w, s) = S.p s * (K s).p w := by
      unfold J; rw [FinLaw.swap_p]; rfl
    rw [hJp]
    exact mul_div_cancel_left₀ _ (by rw [hS_p]; exact ne_of_gt (div_pos one_pos hNpos))
  -- Apply `IsDiffCap m b` to `F.chainLift N` and `U` on `Fin N → G`
  have hFN := hb.apply (isTorsion_pi ht) (F.chainLift N) U
  have hm0 := penMinSubgroup_chainLift_ge F N
  -- Bound (F.chainLift N).val U ≤ ∑_i F(P i) + log_2 N
  have hFU : (F.chainLift N).val U ≤ (∑ i : Fin N, F.val (P i)) + Real.logb 2 (N : ℝ) := by
    have hadm := (F.chainLift N).admissible_any J
    have hI_le : mutInfo J ≤ Real.logb 2 (N : ℝ) := by
      have h1 := mutInfo_le_snd J
      rwa [hJsnd, hHS] at h1
    have hcond : (F.chainLift N).condVal J = ∑ i : Fin N, F.val (P i) := by
      unfold AdmissiblePenalty.condVal
      rw [hJsnd]
      have hterm : ∀ s : Fin N, S.p s * (F.chainLift N).val (J.condSnd s) =
          (1 / (N : ℝ)) * ∑ i : Fin N, F.val (P i) := by
        intro s
        rw [hS_p s, hJcond s, F.chainLift_pi, hshift_sum (fun i => F.val (P i)) s]
      rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hNpos]
    have hge := (abs_le.mp hadm).1
    change (F.chainLift N).condVal J - (F.chainLift N).val U ≥ -mutInfo J at hge
    linarith
  -- Lower bound H(U) ≥ ∑_i H(P i)
  have hHU : ∑ i : Fin N, shannonH (P i) ≤ shannonH U := by
    have h1 : condH J ≤ shannonH J.fst := by
      have := mutInfo_nonneg J
      unfold mutInfo at this; rw [chain_rule J] at this; linarith
    have hcondH : condH J = ∑ i : Fin N, shannonH (P i) := by
      unfold condH
      rw [hJsnd]
      have hterm : ∀ s : Fin N, S.p s * shannonH (J.condSnd s) =
          (1 / (N : ℝ)) * ∑ i : Fin N, shannonH (P i) := by
        intro s
        rw [hS_p s, hJcond s]
        change (1 / (N : ℝ)) * shannonH (FinLaw.pi (fun k => P (shift s k))) = _
        rw [shannonH_pi, hshift_sum (fun i => shannonH (P i)) s]
      rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hNpos]
    exact hcondH ▸ h1
  -- Upper bound H(U - U') ≤ 2 log_2 N + (1/N) ∑_{i,j} H(P i - P j)
  have hHUdiff : shannonH (U.convSub U) ≤
      2 * Real.logb 2 (N : ℝ) +
        (∑ i : Fin N, ∑ j : Fin N, shannonH ((P i).convSub (P j))) / (N : ℝ) := by
    -- Joint law of ((U - U'), (s, s')) from J × J
    let JJ : FinLaw (((Fin N → G) × Fin N) × ((Fin N → G) × Fin N)) := J.prod J
    let M : FinLaw ((Fin N → G) × (Fin N × Fin N)) :=
      JJ.map (fun p => (p.1.1 - p.2.1, (p.1.2, p.2.2)))
    have hMfst : M.fst = U.convSub U := by
      change (JJ.map _).map Prod.fst = (J.fst.prod J.fst).map (fun xy => xy.1 - xy.2)
      unfold JJ FinLaw.fst
      rw [FinLaw.map_comp, ← FinLaw.map_prod_map J J Prod.fst Prod.fst, FinLaw.map_comp]
      rfl
    have hMsnd : M.snd = S.prod S := by
      change (JJ.map _).map Prod.snd = S.prod S
      unfold JJ
      rw [FinLaw.map_comp]
      have h := FinLaw.map_prod_map J J Prod.snd Prod.snd
      change (J.prod J).map (fun p => (p.1.2, p.2.2)) = J.snd.prod J.snd at h
      rw [hJsnd] at h
      exact h
    have hMcond : ∀ s₁ s₂ : Fin N,
        M.condSnd (s₁, s₂) = FinLaw.pi (fun k => (P (shift s₁ k)).convSub (P (shift s₂ k))) := by
      intro s₁ s₂
      have hpos : 0 < M.snd.p (s₁, s₂) := by
        rw [hMsnd]; change 0 < S.p s₁ * S.p s₂
        rw [hS_p, hS_p]; positivity
      have hconv_eq : (K s₁).convSub (K s₂) =
          FinLaw.pi (fun k => (P (shift s₁ k)).convSub (P (shift s₂ k))) := by
        ext z
        rw [FinLaw.convSub_eq_convAdd_neg, FinLaw.convAdd_p]
        have hK2neg : ∀ y : Fin N → G, (K s₂).neg.p y = ∏ k : Fin N, (P (shift s₂ k)).neg.p (y k) := by
          intro y
          rw [FinLaw.neg_p]
          change ∏ k : Fin N, (P (shift s₂ k)).p ((-y) k) = _
          refine Finset.prod_congr rfl (fun k _ => (FinLaw.neg_p _ _).symm)
        simp_rw [hK2neg]
        have hsub_rhs : ∀ k : Fin N, ((P (shift s₁ k)).convSub (P (shift s₂ k))).p (z k) =
            ((P (shift s₁ k)).convAdd (P (shift s₂ k)).neg).p (z k) := fun k => by
          rw [FinLaw.convSub_eq_convAdd_neg]
        change ∑ y : Fin N → G, (∏ k : Fin N, (P (shift s₁ k)).p (z k - y k)) *
            (∏ k : Fin N, (P (shift s₂ k)).neg.p (y k)) =
          ∏ k : Fin N, ((P (shift s₁ k)).convSub (P (shift s₂ k))).p (z k)
        simp_rw [hsub_rhs, ← Finset.prod_mul_distrib, FinLaw.convAdd_p]
        exact (Fintype.prod_sum (fun k : Fin N => fun y : G =>
          (P (shift s₁ k)).p (z k - y) * (P (shift s₂ k)).neg.p y)).symm
      rw [← hconv_eq]
      ext z
      rw [M.condSnd_p_of_pos hpos, hMsnd]
      change M.p (z, (s₁, s₂)) / (S.p s₁ * S.p s₂) = ((K s₁).convSub (K s₂)).p z
      have hMp : M.p (z, (s₁, s₂)) = S.p s₁ * S.p s₂ * ((K s₁).convSub (K s₂)).p z := by
        unfold M FinLaw.convSub
        rw [FinLaw.map_p, FinLaw.map_p]
        have hfilt : Finset.univ.filter (fun p : ((Fin N → G) × Fin N) × ((Fin N → G) × Fin N) =>
              (p.1.1 - p.2.1, (p.1.2, p.2.2)) = (z, (s₁, s₂))) =
            (Finset.univ.filter (fun ww : (Fin N → G) × (Fin N → G) => ww.1 - ww.2 = z)).image
              (fun ww => ((ww.1, s₁), (ww.2, s₂))) := by
          ext ⟨⟨w₁, t₁⟩, ⟨w₂, t₂⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
          constructor
          · rintro ⟨hsub, rfl, rfl⟩
            exact ⟨(w₁, w₂), hsub, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          · rintro ⟨⟨a₁, a₂⟩, hsub, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
            exact ⟨hsub, rfl, rfl⟩
        rw [hfilt, Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ww _ => ?_)
          change J.p (ww.1, s₁) * J.p (ww.2, s₂) =
            S.p s₁ * S.p s₂ * ((K s₁).p ww.1 * (K s₂).p ww.2)
          have hJ1 : J.p (ww.1, s₁) = S.p s₁ * (K s₁).p ww.1 := by
            unfold J; rw [FinLaw.swap_p]; rfl
          have hJ2 : J.p (ww.2, s₂) = S.p s₂ * (K s₂).p ww.2 := by
            unfold J; rw [FinLaw.swap_p]; rfl
          rw [hJ1, hJ2]; ring
        · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1.1 heq.2.1
      rw [hMp]
      have hspos : S.p s₁ * S.p s₂ ≠ 0 := by rw [hS_p, hS_p]; positivity
      exact mul_div_cancel_left₀ _ hspos
    have hH_le : shannonH M.fst ≤ shannonH M := shannonH_fst_le M
    rw [hMfst, chain_rule M, hMsnd, shannonH_prod, hHS] at hH_le
    have hcondM : condH M = (∑ i : Fin N, ∑ j : Fin N, shannonH ((P i).convSub (P j))) / (N : ℝ) := by
      unfold condH
      rw [hMsnd, Fintype.sum_prod_type]
      have hterm : ∀ s₁ s₂ : Fin N, (S.prod S).p (s₁, s₂) * shannonH (M.condSnd (s₁, s₂)) =
          (1 / ((N : ℝ) ^ 2)) * ∑ k : Fin N, shannonH ((P (shift s₁ k)).convSub (P (shift s₂ k))) := by
        intro s₁ s₂
        rw [hMcond s₁ s₂, shannonH_pi]
        change (S.p s₁ * S.p s₂) * _ = _
        rw [hS_p, hS_p]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      -- Swap sum over k outside; for each fixed k, shift s₁ k and shift s₂ k each biject Fin N!
      have hswap : ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ k : Fin N,
            shannonH ((P (shift s₁ k)).convSub (P (shift s₂ k))) =
          (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, shannonH ((P i).convSub (P j)) := by
        have hstep1 : ∀ s₁ : Fin N, ∑ s₂ : Fin N, ∑ k : Fin N,
              shannonH ((P (shift s₁ k)).convSub (P (shift s₂ k))) =
            ∑ k : Fin N, ∑ s₂ : Fin N,
              shannonH ((P (shift s₁ k)).convSub (P (shift s₂ k))) :=
          fun _ => Finset.sum_comm
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        have hshift_comm : ∀ s k : Fin N, shift s k = shift k s := fun s k =>
          Fin.ext (by simp [shift, Nat.add_comm])
        have hinner : ∀ k : Fin N, ∑ s₁ : Fin N, ∑ s₂ : Fin N,
              shannonH ((P (shift s₁ k)).convSub (P (shift s₂ k))) =
            ∑ i : Fin N, ∑ j : Fin N, shannonH ((P i).convSub (P j)) := by
          intro k
          simp_rw [hshift_comm _ k]
          rw [hshift_sum (fun i => ∑ s₂ : Fin N, shannonH ((P i).convSub (P (shift k s₂)))) k]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact hshift_sum (fun j => shannonH ((P i).convSub (P j))) k
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hswap]
      field_simp [ne_of_gt hNpos]
    rw [hcondM] at hH_le
    linarith
  -- Combine into ruzsaDiff U U ≤ 2 log_2 N + (1/N) ∑_{i,j} ruzsaDiff (P i) (P j)
  have hd_le : ruzsaDiff U U ≤
      2 * Real.logb 2 (N : ℝ) +
        (∑ i : Fin N, ∑ j : Fin N, ruzsaDiff (P i) (P j)) / (N : ℝ) := by
    rw [ruzsaDiff_self]
    have hsum_ruzsa : ∑ i : Fin N, ∑ j : Fin N, ruzsaDiff (P i) (P j) =
        (∑ i : Fin N, ∑ j : Fin N, shannonH ((P i).convSub (P j))) -
        (N : ℝ) * ∑ i : Fin N, shannonH (P i) := by
      unfold ruzsaDiff
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      have havg : ∑ i : Fin N, ∑ j : Fin N, (shannonH (P i) + shannonH (P j)) / 2 =
          (N : ℝ) * ∑ i : Fin N, shannonH (P i) := by
        have h1 : ∀ i : Fin N, ∑ j : Fin N, (shannonH (P i) + shannonH (P j)) / 2 =
            ((N : ℝ) * shannonH (P i) + ∑ j : Fin N, shannonH (P j)) / 2 := by
          intro i
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        simp_rw [h1]
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      exact havg
    have hrew : (∑ i : Fin N, ∑ j : Fin N, shannonH ((P i).convSub (P j))) / (N : ℝ) -
        ∑ i : Fin N, shannonH (P i) =
        (∑ i : Fin N, ∑ j : Fin N, ruzsaDiff (P i) (P j)) / (N : ℝ) := by
      rw [hsum_ruzsa, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
    linarith
  -- Finish by dividing by N
  have hcomb : (N : ℝ) * penMinSubgroup F ≤
      (∑ i : Fin N, F.val (P i)) + Real.logb 2 (N : ℝ) +
      b * (2 * Real.logb 2 (N : ℝ) +
        (∑ i : Fin N, ∑ j : Fin N, ruzsaDiff (P i) (P j)) / (N : ℝ)) := by
    have hbm : b * ruzsaDiff U U ≤
        b * (2 * Real.logb 2 (N : ℝ) +
          (∑ i : Fin N, ∑ j : Fin N, ruzsaDiff (P i) (P j)) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hd_le hb0
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hNpos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hNpos)] at hdiv
  refine hdiv.trans (le_of_eq ?_)
  field_simp [ne_of_gt hNpos]
  ring

/-- Independent-label ensemble rule: for any `IsDiffCap m b`, finite weight distribution `W : FinLaw ι`,
    and family of laws `P : ι → FinLaw G`,
    `m_0 ≤ ∑_i W_i F(P_i) + b ∑_{i,j} W_i W_j d(P_i, P_j)`. -/
theorem ensemble_rule_of_diffCap {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsDiffCap m b)
    (ht : IsTorsion m G) (F : AdmissiblePenalty G)
    {ι : Type*} [Fintype ι] (W : FinLaw ι) (P : ι → FinLaw G) :
    penMinSubgroup F ≤
      (∑ i : ι, W.p i * F.val (P i)) +
      b * (∑ i : ι, ∑ j : ι, W.p i * W.p j * ruzsaDiff (P i) (P j)) := by
  classical
  have hb0 : 0 ≤ b := isDiffCap_nonneg hm hb
  -- First prove for rational weights (counts `c : ι → ℕ` with `∑ c i = M ≥ 1`) by taking `k * M` copies!
  have hrational : ∀ (c : ι → ℕ), 1 ≤ ∑ i : ι, c i →
      let M : ℝ := ((∑ i : ι, c i : ℕ) : ℝ)
      penMinSubgroup F ≤
        (∑ i : ι, ((c i : ℝ) / M) * F.val (P i)) +
        b * (∑ i : ι, ∑ j : ι, ((c i : ℝ) / M) * ((c j : ℝ) / M) * ruzsaDiff (P i) (P j)) := by
    intro c hM M
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    -- Build a list of length ∑ c i containing c i copies of each i
    let baseList : List ι := Finset.univ.toList.flatMap (fun i => List.replicate (c i) i)
    have hlen : baseList.length = ∑ i : ι, c i := by
      simp only [baseList, List.length_flatMap, List.length_replicate]
      exact Finset.sum_map_toList Finset.univ c
    have hcount : ∀ i : ι, baseList.count i = c i := by
      intro i
      simp only [baseList, List.count_flatMap]
      have hterm : ∀ x : ι, (List.replicate (c x) x).count i = if x = i then c i else 0 := by
        intro x
        rw [List.count_replicate]
        by_cases hxi : x = i
        · subst hxi; simp
        · simp [hxi]
      have hmap : List.map (List.count i ∘ fun x => List.replicate (c x) x) Finset.univ.toList =
          List.map (fun x => if x = i then c i else 0) Finset.univ.toList :=
        List.map_congr_left (fun x _ => hterm x)
      rw [hmap, Finset.sum_map_toList]
      simp
    -- For any k ≥ 1, take k repetitions (N = k * ∑ c i) and let k → ∞
    have hbound_k : ∀ k : ℕ, 1 ≤ k →
        penMinSubgroup F ≤
          (∑ i : ι, ((c i : ℝ) / M) * F.val (P i)) +
          b * (∑ i : ι, ∑ j : ι, ((c i : ℝ) / M) * ((c j : ℝ) / M) * ruzsaDiff (P i) (P j)) +
          (1 + 2 * b) * Real.logb 2 ((k * (∑ i : ι, c i) : ℕ) : ℝ) /
            ((k * (∑ i : ι, c i) : ℕ) : ℝ) := by
      intro k hk
      let N : ℕ := k * ∑ i : ι, c i
      have hN1 : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      let idxOf : Fin N → ι := fun t =>
        baseList.get ⟨t.1 % baseList.length, Nat.mod_lt _ (by rw [hlen]; omega)⟩
      have hcard_fiber : ∀ i : ι,
          ((Finset.univ : Finset (Fin N)).filter (fun t => idxOf t = i)).card = k * c i := by
        intro i
        let m0 := ∑ j : ι, c j
        have hm0pos : 0 < m0 := by omega
        -- Bijection Fin N ≃ Fin k × Fin m0 via div/mod
        let e : Fin N ≃ Fin k × Fin m0 :=
          { toFun := fun t => (⟨t.1 / m0, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact t.2)⟩,
                               ⟨t.1 % m0, Nat.mod_lt _ hm0pos⟩)
            invFun := fun p => ⟨p.1.1 * m0 + p.2.1, by
              have h1 : p.1.1 + 1 ≤ k := p.1.2
              have h2 : p.2.1 < m0 := p.2.2
              calc p.1.1 * m0 + p.2.1 < p.1.1 * m0 + m0 := by omega
                _ = (p.1.1 + 1) * m0 := by ring
                _ ≤ k * m0 := Nat.mul_le_mul_right m0 h1⟩
            left_inv := fun t => Fin.ext (by
              have := Nat.div_add_mod t.1 m0; rw [mul_comm] at this; exact this)
            right_inv := fun ⟨a, r⟩ => by
              ext
              · dsimp only
                rw [mul_comm a.1 m0, Nat.mul_add_div hm0pos, Nat.div_eq_of_lt r.2, add_zero]
              · dsimp only
                rw [mul_comm a.1 m0, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2] }
        let goodR : Finset (Fin m0) :=
          Finset.univ.filter (fun r => baseList.get ⟨r.1, by rw [hlen]; exact r.2⟩ = i)
        have hgood_card : goodR.card = c i := by
          rw [← hcount i, List.count_eq_countP]
          have h1 : ∀ (l : List ι),
              (Finset.univ.filter (fun r : Fin l.length => l.get r = i)).card = l.countP (· == i) := by
            intro l
            induction l with
            | nil => simp
            | cons a l ihl =>
              rw [List.countP_cons, ← ihl]
              simp only [List.length_cons]
              rw [Fin.card_filter_univ_succ]
              by_cases hai : a = i
              · subst hai; simp
              · simp [hai]
          rw [← h1 baseList]
          refine Finset.card_bij (fun r _ => ⟨r.1, by rw [hlen]; exact r.2⟩) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr ⊢
            exact ⟨Finset.mem_univ _, hr.2⟩
          · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro r hr
            rw [Finset.mem_filter] at hr
            exact ⟨⟨r.1, by dsimp only [m0]; rw [← hlen]; exact r.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩
        have hbij_filt : ((Finset.univ : Finset (Fin N)).filter (fun t => idxOf t = i)).card =
            ((Finset.univ : Finset (Fin k)) ×ˢ goodR).card := by
          refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_filter] at ht
            rw [Finset.mem_product]
            refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simpa [e, idxOf, m0, hlen] using ht.2
          · intro t₁ _ t₂ _ heq; exact e.injective heq
          · intro p hp
            rw [Finset.mem_product, Finset.mem_filter] at hp
            refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
            have hmod : (e.symm p).1 % m0 = p.2.1 := by
              have := congrArg (fun q => q.2.1) (e.apply_symm_apply p)
              exact this
            simpa [idxOf, hlen, m0, hmod] using hp.2.2
        rw [hbij_filt, Finset.card_product, Finset.card_univ, Fintype.card_fin, hgood_card]
      have h1sum : ∑ t : Fin N, F.val (P (idxOf t)) =
          (k : ℝ) * ∑ i : ι, (c i : ℝ) * F.val (P i) := by
        have hgrp := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
          (t := (Finset.univ : Finset ι)) (g := idxOf) (fun _ _ => Finset.mem_univ _)
          (fun t => F.val (P (idxOf t)))
        rw [← hgrp]
        have hinner : ∀ i : ι, ∑ t ∈ Finset.univ.filter (fun t : Fin N => idxOf t = i),
              F.val (P (idxOf t)) = (k : ℝ) * ((c i : ℝ) * F.val (P i)) := by
          intro i
          have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin N => idxOf t = i),
              F.val (P (idxOf t)) = F.val (P i) := fun t ht => by
            rw [(Finset.mem_filter.mp ht).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_fiber i, nsmul_eq_mul,
            Nat.cast_mul, mul_assoc]
        simp_rw [hinner, ← Finset.mul_sum]
      have h2sum : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ruzsaDiff (P (idxOf t₁)) (P (idxOf t₂)) =
          (k : ℝ) ^ 2 * ∑ i : ι, ∑ j : ι, (c i : ℝ) * (c j : ℝ) * ruzsaDiff (P i) (P j) := by
        have hinner : ∀ t₁ : Fin N, ∑ t₂ : Fin N, ruzsaDiff (P (idxOf t₁)) (P (idxOf t₂)) =
            (k : ℝ) * ∑ j : ι, (c j : ℝ) * ruzsaDiff (P (idxOf t₁)) (P j) := by
          intro t₁
          have hgrp := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
            (t := (Finset.univ : Finset ι)) (g := idxOf) (fun _ _ => Finset.mem_univ _)
            (fun t₂ => ruzsaDiff (P (idxOf t₁)) (P (idxOf t₂)))
          rw [← hgrp]
          have hc : ∀ j : ι, ∑ t₂ ∈ Finset.univ.filter (fun t => idxOf t = j),
                ruzsaDiff (P (idxOf t₁)) (P (idxOf t₂)) =
              (k : ℝ) * ((c j : ℝ) * ruzsaDiff (P (idxOf t₁)) (P j)) := by
            intro j
            rw [Finset.sum_congr rfl (fun t₂ ht₂ => by rw [(Finset.mem_filter.mp ht₂).2]),
              Finset.sum_const, hcard_fiber j, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
          simp_rw [hc, ← Finset.mul_sum]
        simp_rw [hinner, ← Finset.mul_sum]
        have hgrp1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
          (t := (Finset.univ : Finset ι)) (g := idxOf) (fun _ _ => Finset.mem_univ _)
          (fun t₁ => ∑ j : ι, (c j : ℝ) * ruzsaDiff (P (idxOf t₁)) (P j))
        rw [← hgrp1]
        have hc1 : ∀ i : ι, ∑ t₁ ∈ Finset.univ.filter (fun t => idxOf t = i),
              (∑ j : ι, (c j : ℝ) * ruzsaDiff (P (idxOf t₁)) (P j)) =
            (k : ℝ) * ∑ j : ι, (c i : ℝ) * (c j : ℝ) * ruzsaDiff (P i) (P j) := by
          intro i
          rw [Finset.sum_congr rfl (fun t₁ ht₁ => by rw [(Finset.mem_filter.mp ht₁).2]),
            Finset.sum_const, hcard_fiber i, nsmul_eq_mul, Nat.cast_mul, mul_assoc,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun j _ => by ring)
        simp_rw [hc1, ← Finset.mul_sum]
        ring
      have htup := ensemble_rule_tuple hm hb ht F hN1 (fun t => P (idxOf t))
      rw [h1sum, h2sum] at htup
      have hNcast : (N : ℝ) = (k : ℝ) * M := by
        simp only [N, M, Nat.cast_mul]
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm1 : (k : ℝ) * (∑ i : ι, (c i : ℝ) * F.val (P i)) / (N : ℝ) =
          ∑ i : ι, (c i : ℝ) / M * F.val (P i) := by
        rw [hNcast, mul_div_mul_left _ _ (ne_of_gt hkpos), Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hterm2 : (k : ℝ) ^ 2 * (∑ i : ι, ∑ j : ι, (c i : ℝ) * (c j : ℝ) * ruzsaDiff (P i) (P j)) /
            (N : ℝ) ^ 2 =
          ∑ i : ι, ∑ j : ι, (c i : ℝ) / M * ((c j : ℝ) / M) * ruzsaDiff (P i) (P j) := by
        rw [hNcast, mul_pow, mul_div_mul_left _ _ (ne_of_gt (sq_pos_of_pos hkpos)),
          Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rwa [hterm1, hterm2] at htup
    -- Let k → ∞ using log_2(N) / N ≤ (2 / log 2) / √N → 0
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    -- Elementary bound: log_2(x) ≤ 2 √x for all x ≥ 1 (since ln t ≤ t - 1 gives ln(√x) ≤ √x, so log_2 x ≤ 2 √x / ln 2 ≤ 4 √x)
    have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.logb 2 x ≤ 4 * Real.sqrt x := by
      intro x hx
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hln : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsx
      have hlnx : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
        calc Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [hsq]
          _ = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt x) := Real.log_pow (Real.sqrt x) 2
          _ = 2 * Real.log (Real.sqrt x) := by norm_num
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      rw [logb_two_eq, hlnx]
      have hnum : 2 * Real.log (Real.sqrt x) ≤ 2 * Real.sqrt x := by linarith
      calc 2 * Real.log (Real.sqrt x) / Real.log 2
          ≤ (2 * Real.sqrt x) / (1 / 2) := by
            refine div_le_div₀ (by positivity) hnum (by norm_num) hlog2_ge
        _ = 4 * Real.sqrt x := by ring
    -- Pick k large enough that (1 + 2b) * 4 / √k ≤ ε
    set C0 := (1 + 2 * b) * 4
    have hC0pos : 0 < C0 := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt ((C0 / ε) ^ 2 + 1)
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
    have hNge1 : (1 : ℝ) ≤ ((k * ∑ i : ι, c i : ℕ) : ℝ) := by
      have : 1 ≤ k * ∑ i : ι, c i := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hNge_k : (k : ℝ) ≤ ((k * ∑ i : ι, c i : ℕ) : ℝ) := by
      have : k ≤ k * ∑ i : ι, c i := Nat.le_mul_of_pos_right k (by omega)
      exact_mod_cast this
    have hNpos : (0 : ℝ) < ((k * ∑ i : ι, c i : ℕ) : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
    have herr : (1 + 2 * b) * Real.logb 2 ((k * ∑ i : ι, c i : ℕ) : ℝ) /
          ((k * ∑ i : ι, c i : ℕ) : ℝ) ≤ ε := by
      have h1 : Real.logb 2 ((k * ∑ i : ι, c i : ℕ) : ℝ) / ((k * ∑ i : ι, c i : ℕ) : ℝ) ≤
          4 / Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hNpos hsqrt_pos]
        have hsq : Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) *
            Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) = ((k * ∑ i : ι, c i : ℕ) : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hNpos)
        have hl := hlog_le _ hNge1
        nlinarith
      have h2 : (1 + 2 * b) * Real.logb 2 ((k * ∑ i : ι, c i : ℕ) : ℝ) /
            ((k * ∑ i : ι, c i : ℕ) : ℝ) ≤
          C0 / Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) := by
        rw [mul_div_assoc]
        have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + 2 * b)
        linarith [show (1 + 2 * b) * (4 / Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ)) =
          C0 / Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) by ring]
      have hsqrt_gt : C0 / ε < Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) := by
        rw [Real.lt_sqrt (by positivity)]
        linarith
      have h3 : C0 / Real.sqrt ((k * ∑ i : ι, c i : ℕ) : ℝ) ≤ ε := by
        rw [div_le_iff₀ hsqrt_pos]
        have := (div_lt_iff₀ hε).mp hsqrt_gt
        linarith
      exact h2.trans h3
    linarith [hbound_k k hk1]
  -- Now approximate arbitrary real weights `W.p i` by counts `c i = ⌊K * W.p i⌋` as `K → ∞`.
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hcard_pos : 0 < Fintype.card ι := W.card_pos
  have hcard_r : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard_pos
  -- Bound the Lipschitz constant of the RHS in the weights `q : ι → ℝ` on `[0, 1]`
  set MF : ℝ := ∑ i : ι, |F.val (P i)|
  set MD : ℝ := ∑ i : ι, ∑ j : ι, ruzsaDiff (P i) (P j)
  have hMF0 : 0 ≤ MF := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hMD0 : 0 ≤ MD := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ruzsaDiff_nonneg _ _))
  set Lconst : ℝ := MF + 2 * b * MD + 1
  have hLpos : 0 < Lconst := by positivity
  -- Choose K large enough that `2 * |ι| / K < ε / Lconst` and `K > 2 * |ι|`
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (Fintype.card ι : ℝ) * (Lconst / ε + 1))
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (by positivity) hK
  let c : ι → ℕ := fun i => Nat.floor ((K : ℝ) * W.p i)
  have hc_le : ∀ i : ι, (c i : ℝ) ≤ (K : ℝ) * W.p i := fun i =>
    Nat.floor_le (mul_nonneg (le_of_lt hKpos) (W.nonneg i))
  have hc_gt : ∀ i : ι, (K : ℝ) * W.p i - 1 < (c i : ℝ) := fun i => by
    have := Nat.lt_floor_add_one ((K : ℝ) * W.p i)
    linarith
  set Mnat : ℕ := ∑ i : ι, c i
  have hM_le : (Mnat : ℝ) ≤ (K : ℝ) := by
    calc (Mnat : ℝ) = ∑ i : ι, (c i : ℝ) := by simp [Mnat]
      _ ≤ ∑ i : ι, (K : ℝ) * W.p i := Finset.sum_le_sum (fun i _ => hc_le i)
      _ = (K : ℝ) * ∑ i : ι, W.p i := (Finset.mul_sum _ _ _).symm
      _ = (K : ℝ) := by rw [W.sum_eq_one, mul_one]
  have hM_gt : (K : ℝ) - (Fintype.card ι : ℝ) < (Mnat : ℝ) := by
    have h1 : ∑ i : ι, ((K : ℝ) * W.p i - 1) < ∑ i : ι, (c i : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨W.exists_pos.choose, Finset.mem_univ _⟩ (fun i _ => hc_gt i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, W.sum_eq_one, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    simpa [Mnat] using h1
  have hM_ge_halfK : (K : ℝ) / 2 < (Mnat : ℝ) := by
    have h2 : (Fintype.card ι : ℝ) < (K : ℝ) / 2 := by
      have : 2 * (Fintype.card ι : ℝ) < (K : ℝ) := lt_of_le_of_lt (by
        have hle1 : (1 : ℝ) ≤ Lconst / ε + 1 := by linarith [div_pos hLpos hε]
        nlinarith) hK
      linarith
    linarith
  have hM1 : 1 ≤ Mnat := by
    have : (0 : ℝ) < (Mnat : ℝ) := by linarith
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hMpos : (0 : ℝ) < (Mnat : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ι → ℝ := fun i => (c i : ℝ) / (Mnat : ℝ)
  have hq0 : ∀ i : ι, 0 ≤ q i := fun i => div_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos)
  have hq1 : ∀ i : ι, q i ≤ 1 := fun i => by
    rw [div_le_one hMpos]
    have hle : c i ≤ Mnat := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast hle
  -- Bound |q i - W.p i| ≤ 2 * |ι| / K < ε / Lconst
  have hdiff : ∀ i : ι, |q i - W.p i| ≤ 2 * (Fintype.card ι : ℝ) / (K : ℝ) := by
    intro i
    have hWi1 : W.p i ≤ 1 := W.le_one i
    have hWi0 : 0 ≤ W.p i := W.nonneg i
    have hnum_le : (c i : ℝ) - (Mnat : ℝ) * W.p i ≤ (Fintype.card ι : ℝ) := by
      have h1 : (c i : ℝ) ≤ (K : ℝ) * W.p i := hc_le i
      have h2 : ((K : ℝ) - (Mnat : ℝ)) * W.p i ≤ (Fintype.card ι : ℝ) * 1 :=
        mul_le_mul (by linarith) hWi1 hWi0 (by positivity)
      linarith
    have hnum_ge : -(1 : ℝ) ≤ (c i : ℝ) - (Mnat : ℝ) * W.p i := by
      have h1 : (K : ℝ) * W.p i - 1 < (c i : ℝ) := hc_gt i
      have h2 : (Mnat : ℝ) * W.p i ≤ (K : ℝ) * W.p i := mul_le_mul_of_nonneg_right hM_le hWi0
      linarith
    have habs_num : |(c i : ℝ) - (Mnat : ℝ) * W.p i| ≤ (Fintype.card ι : ℝ) := by
      have hcard1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr hcard_pos
      rw [abs_le]; constructor <;> linarith
    have hqsub : q i - W.p i = ((c i : ℝ) - (Mnat : ℝ) * W.p i) / (Mnat : ℝ) := by
      dsimp only [q]; field_simp [ne_of_gt hMpos]
    rw [hqsub, abs_div, abs_of_pos hMpos]
    calc |(c i : ℝ) - (Mnat : ℝ) * W.p i| / (Mnat : ℝ)
        ≤ (Fintype.card ι : ℝ) / ((K : ℝ) / 2) :=
          div_le_div₀ (by positivity) habs_num (by positivity) (le_of_lt hM_ge_halfK)
      _ = 2 * (Fintype.card ι : ℝ) / (K : ℝ) := by ring
  set δ := 2 * (Fintype.card ι : ℝ) / (K : ℝ)
  have hδ_lt : δ < ε / Lconst := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ hKpos hLpos]
    have h1 : 2 * (Fintype.card ι : ℝ) * (Lconst / ε) < (K : ℝ) := by
      have : 2 * (Fintype.card ι : ℝ) * (Lconst / ε) <
          2 * (Fintype.card ι : ℝ) * (Lconst / ε + 1) := by nlinarith
      linarith
    have h2 := (div_lt_iff₀ hε).mp (by
      have : 2 * (Fintype.card ι : ℝ) * Lconst / ε = 2 * (Fintype.card ι : ℝ) * (Lconst / ε) := by ring
      rw [this]; exact h1)
    linarith
  have hterm1_err : ∑ i : ι, q i * F.val (P i) - ∑ i : ι, W.p i * F.val (P i) ≤ δ * MF := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : ι, (q i * F.val (P i) - W.p i * F.val (P i))
        ≤ ∑ i : ι, δ * |F.val (P i)| := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 : q i * F.val (P i) - W.p i * F.val (P i) = (q i - W.p i) * F.val (P i) := by ring
          rw [h1]
          calc (q i - W.p i) * F.val (P i)
              ≤ |(q i - W.p i) * F.val (P i)| := le_abs_self _
            _ = |q i - W.p i| * |F.val (P i)| := abs_mul _ _
            _ ≤ δ * |F.val (P i)| := mul_le_mul_of_nonneg_right (hdiff i) (abs_nonneg _)
      _ = δ * MF := (Finset.mul_sum _ _ _).symm
  have hterm2_err : ∑ i : ι, ∑ j : ι, q i * q j * ruzsaDiff (P i) (P j) -
      ∑ i : ι, ∑ j : ι, W.p i * W.p j * ruzsaDiff (P i) (P j) ≤ 2 * δ * MD := by
    simp_rw [← Finset.sum_sub_distrib]
    calc ∑ i : ι, ∑ j : ι, (q i * q j * ruzsaDiff (P i) (P j) - W.p i * W.p j * ruzsaDiff (P i) (P j))
        ≤ ∑ i : ι, ∑ j : ι, (2 * δ) * ruzsaDiff (P i) (P j) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          have h1 : q i * q j - W.p i * W.p j = (q i - W.p i) * q j + W.p i * (q j - W.p j) := by ring
          have h2 : q i * q j - W.p i * W.p j ≤ 2 * δ := by
            have ha : (q i - W.p i) * q j ≤ δ * 1 := by
              calc (q i - W.p i) * q j ≤ |q i - W.p i| * q j :=
                    mul_le_mul_of_nonneg_right (le_abs_self _) (hq0 j)
                _ ≤ δ * 1 := mul_le_mul (hdiff i) (hq1 j) (hq0 j) (by positivity)
            have hb' : W.p i * (q j - W.p j) ≤ 1 * δ := by
              calc W.p i * (q j - W.p j) ≤ W.p i * |q j - W.p j| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) (W.nonneg i)
                _ ≤ 1 * δ := mul_le_mul (W.le_one i) (hdiff j) (abs_nonneg _) zero_le_one
            linarith
          have hmul := mul_le_mul_of_nonneg_right h2 (ruzsaDiff_nonneg (P i) (P j))
          linarith
      _ = 2 * δ * MD := by
          simp_rw [← Finset.mul_sum]; rfl
  have hrat := hrational c hM1
  have hδL : δ * Lconst ≤ ε := by
    have := (lt_div_iff₀ hLpos).mp hδ_lt
    linarith
  have htot : δ * MF + b * (2 * δ * MD) ≤ δ * Lconst := by
    have hδ0 : 0 ≤ δ := by positivity
    nlinarith
  change penMinSubgroup F ≤ (∑ i : ι, q i * F.val (P i)) +
    b * (∑ i : ι, ∑ j : ι, q i * q j * ruzsaDiff (P i) (P j)) at hrat
  nlinarith

end EnsembleRule

/-! ## Elementary Cyclic Cap, One-Law, Two-Law, and Binary Pair Cap -/

section CapCorollaries

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Any diagonal difference cap `b` initializes the cyclic cap `(b, b)` for every `m ≥ 2`. -/
theorem IsDiffCap.to_cyclicCap {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsDiffCap m b) :
    IsCyclicCap m b b := by
  intro G _ _ ht ω _ Ω A B C hsum F
  have hb0 : 0 ≤ b := isDiffCap_nonneg hm hb
  -- Condition on C: for each c with P(C = c) > 0, apply IsDiffCap to A | (C = c).
  let JAC : FinLaw (G × G) := Ω.map (fun w => (A w, C w))
  have hcond_apply : penMinSubgroup F - F.condVal JAC ≤
      b * ∑ c : G, JAC.snd.p c * ruzsaDiff (JAC.condSnd c) (JAC.condSnd c) := by
    unfold AdmissiblePenalty.condVal
    have h1 : penMinSubgroup F - ∑ c : G, JAC.snd.p c * F.val (JAC.condSnd c) =
        ∑ c : G, JAC.snd.p c * (penMinSubgroup F - F.val (JAC.condSnd c)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, JAC.snd.sum_eq_one, one_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    have hstep := hb G ht F (JAC.condSnd c)
    have := mul_le_mul_of_nonneg_left hstep (JAC.snd.nonneg c)
    linarith
  -- Construct conditional coupling `(C, A₁, A₂)` where `A₁, A₂` are conditionally i.i.d. given `C`,
  -- with `B₁ = -C - A₁`, `B₂ = -C - A₂`, sharing `D = A₁ - A₂ = B₂ - B₁`.
  let Ω₂ : FinLaw (G × G × G) := JAC.swap.condCouple
  let C_v : G × G × G → G := fun t => t.1
  let A₁ : G × G × G → G := fun t => t.2.1
  let A₂ : G × G × G → G := fun t => t.2.2
  let B₁ : G × G × G → G := fun t => -t.1 - t.2.1
  let B₂ : G × G × G → G := fun t => -t.1 - t.2.2
  let D_v : G × G × G → G := fun t => t.2.1 - t.2.2
  -- Common-function submodularity on `(A₁, A₂)` and `(B₁, B₂)` sharing `D_v`:
  have hsubmod := common_function_submod Ω₂
    (fun t => (A₁ t, A₂ t)) (fun t => (B₁ t, B₂ t)) D_v
    (fun p => p.1 - p.2) (fun p => p.2 - p.1)
    (fun _ => rfl) (fun t => by simp only [B₁, B₂, D_v]; abel)
  -- H((A₁, A₂), (B₁, B₂)) = H(C, A₁, A₂) = H(C) + 2 H(A | C)
  have hH_all : shannonH (Ω₂.map (fun t => ((A₁ t, A₂ t), (B₁ t, B₂ t)))) =
      shannonH JAC.snd + 2 * condH JAC := by
    have hbij : shannonH (Ω₂.map (fun t => ((A₁ t, A₂ t), (B₁ t, B₂ t)))) = shannonH Ω₂ := by
      refine shannonH_map_eq_self_of_bij Ω₂ _ (fun p => (-p.1.1 - p.2.1, p.1.1, p.1.2)) (fun t => ?_)
      simp only [A₁, A₂, B₁]
      refine Prod.ext ?_ rfl
      abel_nf
    rw [hbij]
    -- Compute H(Ω₂) = H(C) + 2 H(A | C) via chain rule
    let M : FinLaw ((G × G) × G) := Ω₂.map (fun t => ((t.2.1, t.2.2), t.1))
    have hMbij : shannonH Ω₂ = shannonH M := by
      symm
      exact shannonH_map_eq_self_of_bij Ω₂ _ (fun p => (p.2, p.1.1, p.1.2)) (fun _ => rfl)
    have hMsnd : M.snd = JAC.snd := by
      have hMs : M.snd = Ω₂.map Prod.fst := by
        unfold M FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hMs]
      have h12 : Ω₂.map (fun t => (t.1, t.2.1)) = JAC.swap := FinLaw.condCouple_map_12 JAC.swap
      have hfst : Ω₂.map Prod.fst = JAC.swap.fst := by
        change Ω₂.map (Prod.fst ∘ fun t => (t.1, t.2.1)) = _
        rw [← FinLaw.map_comp, h12]; rfl
      rw [hfst, FinLaw.swap_fst]
    have hMcond : ∀ c : G, 0 < JAC.snd.p c → M.condSnd c = (JAC.condSnd c).prod (JAC.condSnd c) := by
      intro c hc
      have hpos : 0 < M.snd.p c := by rwa [hMsnd]
      ext ⟨a₁, a₂⟩
      rw [M.condSnd_p_of_pos hpos, hMsnd]
      have hMp : M.p ((a₁, a₂), c) = Ω₂.p (c, a₁, a₂) :=
        FinLaw.map_p_of_equiv Ω₂
          { toFun := fun t : G × G × G => ((t.2.1, t.2.2), t.1)
            invFun := fun q : (G × G) × G => (q.2, q.1.1, q.1.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } ((a₁, a₂), c)
      rw [hMp, FinLaw.condCouple_p]
      have hswap_fst : JAC.swap.fst.p c = JAC.snd.p c := by rw [FinLaw.swap_fst]
      have hswap_cond : JAC.swap.condFst c = JAC.condSnd c := by
        ext a
        have hpos' : 0 < JAC.swap.fst.p c := by rwa [hswap_fst]
        rw [JAC.swap.condFst_p_of_pos hpos', JAC.condSnd_p_of_pos hc, hswap_fst, FinLaw.swap_p]
      rw [hswap_fst, hswap_cond, mul_assoc]
      change (JAC.snd.p c * ((JAC.condSnd c).p a₁ * (JAC.condSnd c).p a₂)) / JAC.snd.p c =
        (JAC.condSnd c).p a₁ * (JAC.condSnd c).p a₂
      exact mul_div_cancel_left₀ _ (ne_of_gt hc)
    rw [hMbij, chain_rule M, hMsnd]
    congr 1
    unfold condH
    rw [hMsnd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases eq_or_lt_of_le (JAC.snd.nonneg c) with h0 | hpos
    · simp [← h0]
    · rw [hMcond c hpos, shannonH_prod]; ring
  -- Bound H(A₁, A₂) ≤ 2 H(A) and H(B₁, B₂) ≤ 2 H(B)
  have hA1_law : Ω₂.map A₁ = Ω.map A := by
    have h12 := FinLaw.condCouple_map_12 JAC.swap
    change Ω₂.map (Prod.snd ∘ fun t => (t.1, t.2.1)) = _
    rw [← FinLaw.map_comp, h12]
    change JAC.swap.snd = _
    rw [FinLaw.swap_snd]
    unfold JAC FinLaw.fst; rw [FinLaw.map_comp]; rfl
  have hA2_law : Ω₂.map A₂ = Ω.map A := by
    have h13 := FinLaw.condCouple_map_13 JAC.swap
    change Ω₂.map (Prod.snd ∘ fun t => (t.1, t.2.2)) = _
    rw [← FinLaw.map_comp, h13]
    change JAC.swap.snd = _
    rw [FinLaw.swap_snd]
    unfold JAC FinLaw.fst; rw [FinLaw.map_comp]; rfl
  have hB1_law : Ω₂.map B₁ = Ω.map B := by
    have h12 := FinLaw.condCouple_map_12 JAC.swap
    have hrew : Ω₂.map B₁ = (Ω₂.map (fun t => (t.1, t.2.1))).map (fun p => -p.1 - p.2) := by
      rw [FinLaw.map_comp]; rfl
    rw [hrew, h12]
    unfold JAC FinLaw.swap
    rw [FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext w
    have hw := hsum w
    -- A w + B w + C w = 0 => -C w - A w = B w
    have : -(C w) - A w = B w := by
      have h1 := congrArg (fun z => z - A w - C w) hw
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1.symm
    exact this
  have hB2_law : Ω₂.map B₂ = Ω.map B := by
    have h13 := FinLaw.condCouple_map_13 JAC.swap
    have hrew : Ω₂.map B₂ = (Ω₂.map (fun t => (t.1, t.2.2))).map (fun p => -p.1 - p.2) := by
      rw [FinLaw.map_comp]; rfl
    rw [hrew, h13]
    unfold JAC FinLaw.swap
    rw [FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext w
    have hw := hsum w
    have : -(C w) - A w = B w := by
      have h1 := congrArg (fun z => z - A w - C w) hw
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1.symm
    exact this
  have hH_A12 : shannonH (Ω₂.map (fun t => (A₁ t, A₂ t))) ≤ 2 * shannonH (Ω.map A) := by
    have h := shannonH_le_add_marginals (Ω₂.map (fun t => (A₁ t, A₂ t)))
    have hf : (Ω₂.map (fun t => (A₁ t, A₂ t))).fst = Ω₂.map A₁ := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hs : (Ω₂.map (fun t => (A₁ t, A₂ t))).snd = Ω₂.map A₂ := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hf, hs, hA1_law, hA2_law] at h; linarith
  have hH_B12 : shannonH (Ω₂.map (fun t => (B₁ t, B₂ t))) ≤ 2 * shannonH (Ω.map B) := by
    have h := shannonH_le_add_marginals (Ω₂.map (fun t => (B₁ t, B₂ t)))
    have hf : (Ω₂.map (fun t => (B₁ t, B₂ t))).fst = Ω₂.map B₁ := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hs : (Ω₂.map (fun t => (B₁ t, B₂ t))).snd = Ω₂.map B₂ := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hf, hs, hB1_law, hB2_law] at h; linarith
  -- Connect ∑_c p(c) ruzsaDiff (A|c, A|c) = H(D_v | C) - H(A | C) ≤ H(D_v) - H(A | C)
  have hsum_d : ∑ c : G, JAC.snd.p c * ruzsaDiff (JAC.condSnd c) (JAC.condSnd c) ≤
      shannonH (Ω₂.map D_v) - condH JAC := by
    let DC : FinLaw (G × G) := Ω₂.map (fun t => (D_v t, C_v t))
    have hDC_fst : DC.fst = Ω₂.map D_v := by
      unfold DC FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hDC_snd : DC.snd = JAC.snd := by
      unfold DC FinLaw.snd; rw [FinLaw.map_comp]
      have h12 := FinLaw.condCouple_map_12 JAC.swap
      have hfst : Ω₂.map Prod.fst = JAC.swap.fst := by
        change Ω₂.map (Prod.fst ∘ fun t => (t.1, t.2.1)) = _
        rw [← FinLaw.map_comp, h12]; rfl
      exact hfst.trans (FinLaw.swap_fst JAC)
    have hDC_cond : ∀ c : G, 0 < JAC.snd.p c → DC.condSnd c = (JAC.condSnd c).convSub (JAC.condSnd c) := by
      intro c hc
      have hpos : 0 < DC.snd.p c := by rwa [hDC_snd]
      ext z
      rw [DC.condSnd_p_of_pos hpos, hDC_snd]
      have hDCp : DC.p (z, c) = JAC.snd.p c * ((JAC.condSnd c).convSub (JAC.condSnd c)).p z := by
        classical
        unfold DC FinLaw.convSub
        rw [FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
        have hfilt : Finset.univ.filter (fun t : G × G × G => (t.2.1 - t.2.2, t.1) = (z, c)) =
            (Finset.univ.filter (fun p : G × G => p.1 - p.2 = z)).image (fun p => (c, p.1, p.2)) := by
          ext ⟨c', a₁, a₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
          constructor
          · rintro ⟨hsub, rfl⟩; exact ⟨(a₁, a₂), hsub, rfl, rfl, rfl⟩
          · rintro ⟨⟨x₁, x₂⟩, hsub, rfl, rfl, rfl⟩; exact ⟨hsub, rfl⟩
        rw [hfilt, Finset.sum_image]
        · refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [FinLaw.condCouple_p]
          have hsf : JAC.swap.fst.p c = JAC.snd.p c := by rw [FinLaw.swap_fst]
          have hsc : JAC.swap.condFst c = JAC.condSnd c := by
            ext a
            have hpos' : 0 < JAC.swap.fst.p c := by rwa [hsf]
            rw [JAC.swap.condFst_p_of_pos hpos', JAC.condSnd_p_of_pos hc, hsf, FinLaw.swap_p]
          rw [hsf, hsc, mul_assoc]; rfl
        · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.2.1 heq.2.2
      rw [hDCp, mul_div_cancel_left₀ _ (ne_of_gt hc)]
    have hcondDC : condH DC = ∑ c : G, JAC.snd.p c * shannonH ((JAC.condSnd c).convSub (JAC.condSnd c)) := by
      unfold condH
      rw [hDC_snd]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rcases eq_or_lt_of_le (JAC.snd.nonneg c) with h0 | hpos
      · simp [← h0]
      · rw [hDC_cond c hpos]
    have hle_fst : condH DC ≤ shannonH (Ω₂.map D_v) := by
      have := mutInfo_nonneg DC
      unfold mutInfo at this; rw [chain_rule DC, hDC_fst] at this; linarith
    have heq_diff : ∑ c : G, JAC.snd.p c * ruzsaDiff (JAC.condSnd c) (JAC.condSnd c) =
        condH DC - condH JAC := by
      simp_rw [ruzsaDiff_self, mul_sub, Finset.sum_sub_distrib, hcondDC]
      rfl
    linarith
  -- Now algebra on entropies of the triple A + B + C = 0!
  -- H(A, B) = H(A, C) = H(B, C) = H(C) + H(A | C)
  have hH_AB_eq : shannonH (Ω.map (fun w => (A w, B w))) = shannonH JAC := by
    refine shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, -p.1 - p.2)) (fun p => (p.1, -p.1 - p.2))
      (fun w => ?_) (fun w => ?_)
    · refine Prod.ext rfl ?_
      have hw : A w + (B w + C w) = 0 := by rw [← add_assoc]; exact hsum w
      have h1 : B w + C w = -A w := eq_neg_of_add_eq_zero_right hw
      exact (eq_sub_of_add_eq' h1).symm
    · refine Prod.ext rfl ?_
      have hw : A w + (C w + B w) = 0 := by rw [← add_assoc, add_right_comm]; exact hsum w
      have h1 : C w + B w = -A w := eq_neg_of_add_eq_zero_right hw
      exact (eq_sub_of_add_eq' h1).symm
  have hH_BC_eq : shannonH (Ω.map (fun w => (B w, C w))) = shannonH JAC := by
    refine shannonH_map_eq_of_bij Ω _ _ (fun p => (-p.1 - p.2, p.2)) (fun p => (-p.1 - p.2, p.2))
      (fun w => ?_) (fun w => ?_)
    · refine Prod.ext ?_ rfl
      have hw : B w + (C w + A w) = 0 := by rw [← add_assoc, add_comm (B w + C w), ← add_assoc]; exact hsum w
      have h1 : C w + A w = -B w := eq_neg_of_add_eq_zero_right hw
      exact (eq_sub_of_add_eq' h1).symm
    · refine Prod.ext ?_ rfl
      have hw : A w + (C w + B w) = 0 := by rw [← add_assoc, add_right_comm]; exact hsum w
      have h1 : C w + B w = -A w := eq_neg_of_add_eq_zero_right hw
      exact (eq_sub_of_add_eq' h1).symm
  have hI_AB : mutInfo (Ω.map (fun w => (A w, B w))) =
      shannonH (Ω.map A) + shannonH (Ω.map B) - shannonH JAC := by
    unfold mutInfo
    have hf : (Ω.map (fun w => (A w, B w))).fst = Ω.map A := by unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hs : (Ω.map (fun w => (A w, B w))).snd = Ω.map B := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hf, hs, hH_AB_eq]
  have hI_AC : mutInfo (Ω.map (fun w => (A w, C w))) =
      shannonH (Ω.map A) + shannonH JAC.snd - shannonH JAC := by
    unfold mutInfo
    have hf : (Ω.map (fun w => (A w, C w))).fst = Ω.map A := by unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    rw [hf]
  have hI_BC : mutInfo (Ω.map (fun w => (B w, C w))) =
      shannonH (Ω.map B) + shannonH JAC.snd - shannonH JAC := by
    unfold mutInfo
    have hf : (Ω.map (fun w => (B w, C w))).fst = Ω.map B := by unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hs : (Ω.map (fun w => (B w, C w))).snd = JAC.snd := by
      unfold JAC FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; congr 1
    rw [hf, hs, hH_BC_eq]
  have hchain : shannonH JAC = shannonH JAC.snd + condH JAC := chain_rule JAC
  -- From hsubmod: H(C) + 2 H(A|C) + H(D_v) ≤ 2 H(A) + 2 H(B),
  -- so H(D_v) - H(A|C) ≤ 2 H(A) + 2 H(B) - H(C) - 3 H(A|C)
  -- = (H(A) + H(B) - H(JAC)) + (H(A) + H(C) - H(JAC)) + (H(B) + H(C) - H(JAC))!
  have hD_bound : shannonH (Ω₂.map D_v) - condH JAC ≤
      mutInfo (Ω.map (fun w => (A w, B w))) +
      (mutInfo (Ω.map (fun w => (A w, C w))) + mutInfo (Ω.map (fun w => (B w, C w)))) := by
    rw [hI_AB, hI_AC, hI_BC]
    linarith
  have hfinal := mul_le_mul_of_nonneg_left (hsum_d.trans hD_bound) hb0
  linarith

/-- One-law entropic PFR bound: `IsDiffCap m b` implies there exists a subgroup `H ≤ G` with
    `d(X, U_H) ≤ (1 + b / 2) * d(X, X)` (equivalently `2 d(X, U_H) ≤ (b + 2) * d(X, X)`). -/
theorem one_law_of_diffCap {m : ℕ} {b : ℝ} (hb : IsDiffCap m b)
    (ht : IsTorsion m G) (X : FinLaw G) :
    ∃ H : AddSubgroup G,
      ruzsaDiff X (FinLaw.uniformSubgroup H) ≤ (1 + b / 2) * ruzsaDiff X X := by
  let F := AdmissiblePenalty.ruzsaOnePenalty X
  obtain ⟨H, hH⟩ := exists_penMinSubgroup F
  have hcap := hb.apply ht F X
  rw [← hH, AdmissiblePenalty.ruzsaOnePenalty_val, AdmissiblePenalty.ruzsaOnePenalty_val,
    ruzsaDiff_comm (FinLaw.uniformSubgroup H) X] at hcap
  exact ⟨H, by linarith⟩

/-- Two-law entropic PFR bound from a pair cap `IsPairCap m b`: there exists a subgroup `H ≤ G`
    with `d(X, U_H) + d(Y, U_H) ≤ (b + 3) * d(X, Y)`. -/
theorem two_law_of_pairCap {m : ℕ} {b : ℝ} (hb : IsPairCap m b)
    (ht : IsTorsion m G) (X Y : FinLaw G) :
    ∃ H : AddSubgroup G,
      ruzsaDiff X (FinLaw.uniformSubgroup H) + ruzsaDiff Y (FinLaw.uniformSubgroup H) ≤
        (b + 3) * ruzsaDiff X Y := by
  let F := AdmissiblePenalty.ruzsaPairPenalty X Y
  obtain ⟨H, hH⟩ := exists_penMinSubgroup F
  have hcap := hb.apply ht F X Y.neg
  rw [← ruzsaDiff_eq_ruzsaSum_neg, ← hH] at hcap
  have hFX : F.val X = ruzsaDiff X X + ruzsaDiff X Y := rfl
  have hFY : F.val Y.neg.neg = ruzsaDiff Y X + ruzsaDiff Y Y := by
    rw [FinLaw.neg_neg]; rfl
  have hFH : F.val (FinLaw.uniformSubgroup H) =
      ruzsaDiff X (FinLaw.uniformSubgroup H) + ruzsaDiff Y (FinLaw.uniformSubgroup H) := by
    change ruzsaDiff (FinLaw.uniformSubgroup H) X + ruzsaDiff (FinLaw.uniformSubgroup H) Y = _
    rw [ruzsaDiff_comm, ruzsaDiff_comm (FinLaw.uniformSubgroup H) Y]
  have h1 : penMinSubgroup F - F.val X ≤
      max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) := le_max_left _ _
  have h2 : penMinSubgroup F - F.val Y.neg.neg ≤
      max (penMinSubgroup F - F.val Y.neg) (penMinSubgroup F - F.val Y.neg.neg) := le_max_right _ _
  have hdx := ruzsaDiff_self_le_two_mul X Y
  have hdy : ruzsaDiff Y Y ≤ 2 * ruzsaDiff X Y := by
    rw [ruzsaDiff_comm X Y]; exact ruzsaDiff_self_le_two_mul Y X
  have hsym : ruzsaDiff Y X = ruzsaDiff X Y := ruzsaDiff_comm Y X
  rw [← hH] at h1 h2
  refine ⟨H, ?_⟩
  linarith

/-- In characteristic two (`2`-torsion), any diagonal cap `b` implies pair cap `b + 1`. -/
theorem IsDiffCap.to_pairCap_two {b : ℝ} (hb : IsDiffCap 2 b) : IsPairCap 2 (b + 1) := by
  intro G _ _ ht F X Y
  have hb0 : 0 ≤ b := isDiffCap_nonneg (by norm_num) hb
  have hneg_eq : ∀ x : G, -x = x := fun x => by
    have h2 : x + x = 0 := by simpa [two_nsmul] using ht x
    exact eq_neg_of_add_eq_zero_left h2 |>.symm
  have hlaw_neg : ∀ Z : FinLaw G, Z.neg = Z := fun Z => by
    ext x; rw [FinLaw.neg_p, hneg_eq]
  have hconvSub_eq : ∀ U V : FinLaw G, U.convSub V = U.convAdd V := fun U V => by
    rw [FinLaw.convSub_eq_convAdd_neg, hlaw_neg]
  have hruzsaDiff_eq : ∀ U V : FinLaw G, ruzsaDiff U V = ruzsaSum U V := fun U V => by
    rw [ruzsaDiff_eq_ruzsaSum_neg, hlaw_neg]
  -- Simplify max(g(X), g(-X)) = g(X) in 2-torsion
  rw [hlaw_neg X, hlaw_neg Y, max_self, max_self]
  -- Let P_+ = X + Y and J_- = (X, X + Y)
  let P_plus : FinLaw G := X.convAdd Y
  let J_minus : FinLaw (G × G) := (X.prod Y).map (fun xy => (xy.1, xy.1 + xy.2))
  have hJ_fst : J_minus.fst = X := by
    unfold J_minus FinLaw.fst
    rw [FinLaw.map_comp]
    exact FinLaw.prod_fst X Y
  have hJ_snd : J_minus.snd = P_plus := by
    unfold J_minus FinLaw.snd P_plus FinLaw.convAdd
    rw [FinLaw.map_comp]; rfl
  have hJ_H : shannonH J_minus = shannonH X + shannonH Y := by
    rw [← shannonH_prod X Y]
    exact shannonH_map_eq_self_of_bij (X.prod Y) _ (fun p => (p.1, p.2 - p.1))
      (fun ⟨x, y⟩ => by simp)
  -- Cost of P_plus: F(X + Y) - (F(X) + F(Y))/2 ≤ D(X, Y)
  have hcost_plus : F.val P_plus - (F.val X + F.val Y) / 2 ≤ ruzsaSum X Y := by
    have h1 := (abs_le.mp (F.admissible_convAdd X Y)).2
    have h2 := (abs_le.mp (F.admissible_convAdd Y X)).2
    rw [FinLaw.convAdd_comm Y X] at h2
    unfold ruzsaSum
    linarith
  -- Cost of J_minus: F(X | X + Y) - (F(X) + F(Y))/2 ≤ D(X, Y)
  have hcost_minus : F.condVal J_minus - (F.val X + F.val Y) / 2 ≤ ruzsaSum X Y := by
    have h1 := (abs_le.mp (F.admissible_any J_minus)).2
    rw [hJ_fst] at h1
    have hI1 : mutInfo J_minus = shannonH P_plus - shannonH Y := by
      unfold mutInfo; rw [hJ_fst, hJ_snd, hJ_H]; ring
    -- Also J_minus' = (Y, X + Y) has the same condVal as J_minus since Y = X + (X + Y) in 2-torsion!
    let J_y : FinLaw (G × G) := (X.prod Y).map (fun xy => (xy.2, xy.1 + xy.2))
    have hJy_eq : F.condVal J_y = F.condVal J_minus := by
      have hmap : J_y = J_minus.map (fun xs => (xs.1 + xs.2, xs.2)) := by
        unfold J_y J_minus; rw [FinLaw.map_comp]
        congr 1; funext ⟨x, y⟩
        refine Prod.ext ?_ rfl
        have hxx : x + x = 0 := by simpa [two_nsmul] using ht x
        calc y = 0 + y := (zero_add y).symm
          _ = (x + x) + y := by rw [hxx]
          _ = x + (x + y) := add_assoc x x y
      rw [hmap]
      exact F.condVal_translate_cond J_minus id
    have h2 := (abs_le.mp (F.admissible_any J_y)).2
    have hJy_fst : J_y.fst = Y := by
      unfold J_y FinLaw.fst; rw [FinLaw.map_comp]; exact FinLaw.prod_snd X Y
    have hJy_snd : J_y.snd = P_plus := by
      unfold J_y FinLaw.snd P_plus FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
    have hJy_H : shannonH J_y = shannonH X + shannonH Y := by
      rw [← shannonH_prod X Y]
      exact shannonH_map_eq_self_of_bij (X.prod Y) _ (fun p => (p.2 - p.1, p.1))
        (fun ⟨x, y⟩ => by simp)
    have hI2 : mutInfo J_y = shannonH P_plus - shannonH X := by
      unfold mutInfo; rw [hJy_fst, hJy_snd, hJy_H]; ring
    rw [hJy_eq, hJy_fst, hI2] at h2
    rw [hI1] at h1
    unfold ruzsaSum
    linarith
  -- Apply IsDiffCap 2 b to P_plus and ensemble_rule_of_diffCap to {J_minus.condSnd s} weighted by P_plus
  have hcap_plus : penMinSubgroup F - F.val P_plus ≤ b * ruzsaDiff P_plus P_plus :=
    hb G ht F P_plus
  have hcap_minus : penMinSubgroup F - F.condVal J_minus ≤
      b * ∑ s₁ : G, ∑ s₂ : G,
        P_plus.p s₁ * P_plus.p s₂ * ruzsaDiff (J_minus.condSnd s₁) (J_minus.condSnd s₂) := by
    have hens := ensemble_rule_of_diffCap (by norm_num) hb ht F P_plus (fun s => J_minus.condSnd s)
    unfold AdmissiblePenalty.condVal
    rw [hJ_snd]
    linarith
  -- Distance bound via common-function submodularity on (X, Y) and (Y', X') independent:
  -- S₁ = X + Y, S₂ = Y' + X', U = X + Y', V = Y + X', sharing S₁ + S₂ = U + V!
  have hdist_sum : ruzsaDiff P_plus P_plus +
      ∑ s₁ : G, ∑ s₂ : G,
        P_plus.p s₁ * P_plus.p s₂ * ruzsaDiff (J_minus.condSnd s₁) (J_minus.condSnd s₂) ≤
      2 * ruzsaSum X Y := by
    let Ω4 : FinLaw ((G × G) × (G × G)) := (X.prod Y).prod (Y.prod X)
    let S₁ : ((G × G) × (G × G)) → G := fun t => t.1.1 + t.1.2
    let S₂ : ((G × G) × (G × G)) → G := fun t => t.2.1 + t.2.2
    let Uv : ((G × G) × (G × G)) → G := fun t => t.1.1 + t.2.1
    let Vv : ((G × G) × (G × G)) → G := fun t => t.1.2 + t.2.2
    let Wv : ((G × G) × (G × G)) → G := fun t => S₁ t + S₂ t
    have hsub := common_function_submod Ω4
      (fun t => (S₁ t, S₂ t)) (fun t => (Uv t, Vv t)) Wv
      (fun p => p.1 + p.2) (fun p => p.1 + p.2)
      (fun _ => rfl) (fun t => by simp only [S₁, S₂, Uv, Vv, Wv]; abel)
    -- H(S₁, S₂) = 2 H(P_plus) and H(U, V) = 2 H(P_plus)
    have hS12 : Ω4.map (fun t => (S₁ t, S₂ t)) = P_plus.prod P_plus := by
      have h := FinLaw.map_prod_map (X.prod Y) (Y.prod X)
        (fun p : G × G => p.1 + p.2) (fun p : G × G => p.1 + p.2)
      have hYX : (Y.prod X).map (fun p : G × G => p.1 + p.2) = P_plus := by
        change Y.convAdd X = X.convAdd Y; exact FinLaw.convAdd_comm Y X
      rw [hYX] at h; exact h
    have hUV : shannonH (Ω4.map (fun t => (Uv t, Vv t))) = 2 * shannonH P_plus := by
      let e : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
        { toFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
          invFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have he_law : Ω4.map e = (X.prod Y).prod (Y.prod X) := by
        ext ⟨⟨x₁, y₁⟩, ⟨y₂, x₂⟩⟩
        rw [FinLaw.map_p_of_equiv]
        change (X.p x₁ * Y.p y₂) * (Y.p y₁ * X.p x₂) = (X.p x₁ * Y.p y₁) * (Y.p y₂ * X.p x₂)
        ring
      have hmap : Ω4.map (fun t => (Uv t, Vv t)) =
          (Ω4.map e).map (fun t => (t.1.1 + t.1.2, t.2.1 + t.2.2)) := by
        rw [FinLaw.map_comp]; rfl
      rw [hmap, he_law]
      have h := FinLaw.map_prod_map (X.prod Y) (Y.prod X)
        (fun p : G × G => p.1 + p.2) (fun p : G × G => p.1 + p.2)
      change ((X.prod Y).prod (Y.prod X)).map (fun t => (t.1.1 + t.1.2, t.2.1 + t.2.2)) =
        P_plus.prod ((Y.prod X).map (fun p : G × G => p.1 + p.2)) at h
      have hYX : (Y.prod X).map (fun p : G × G => p.1 + p.2) = P_plus := FinLaw.convAdd_comm Y X
      rw [h, hYX, shannonH_prod]; ring
    have hW_law : Ω4.map Wv = P_plus.convAdd P_plus := by
      have h : Ω4.map Wv = (Ω4.map (fun t => (S₁ t, S₂ t))).map (fun p => p.1 + p.2) := by
        rw [FinLaw.map_comp]; rfl
      rw [h, hS12]; rfl
    -- H((S₁, S₂), (U, V)) = H(S₁, S₂, U) = H(S₁, S₂) + H(U | S₁, S₂)
    let US : FinLaw (G × (G × G)) := Ω4.map (fun t => (Uv t, (S₁ t, S₂ t)))
    have hH_all : shannonH (Ω4.map (fun t => ((S₁ t, S₂ t), (Uv t, Vv t)))) =
        2 * shannonH P_plus + condH US := by
      have hbij : shannonH (Ω4.map (fun t => ((S₁ t, S₂ t), (Uv t, Vv t)))) = shannonH US := by
        refine shannonH_map_eq_of_bij Ω4 _ _
          (fun p => (p.2.1, p.1)) (fun q => (q.2, (q.1, q.2.1 + q.2.2 - q.1)))
          (fun _ => rfl) (fun t => ?_)
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only [S₁, S₂, Uv, Vv]; abel
      rw [hbij, chain_rule US]
      have hsnd : US.snd = P_plus.prod P_plus := by
        unfold US FinLaw.snd; rw [FinLaw.map_comp]; exact hS12
      rw [hsnd, shannonH_prod]; ring
    have hsub_clean : shannonH (P_plus.convAdd P_plus) + condH US ≤ 2 * shannonH P_plus := by
      rw [hH_all, hW_law, hS12, shannonH_prod, hUV] at hsub
      linarith
    -- Identify condH US with ∑_{s₁, s₂} P_plus(s₁) P_plus(s₂) H((X|s₁) + (X|s₂))
    -- Because given S₂ = Y' + X', Y' = X' + S₂ (in 2-torsion), so U = X + Y' = (X + X') + S₂!
    have hUS_cond : condH US = ∑ s₁ : G, ∑ s₂ : G,
        P_plus.p s₁ * P_plus.p s₂ * shannonH ((J_minus.condSnd s₁).convAdd (J_minus.condSnd s₂)) := by
      unfold condH
      have hsnd : US.snd = P_plus.prod P_plus := by
        unfold US FinLaw.snd; rw [FinLaw.map_comp]; exact hS12
      rw [hsnd, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
      change (P_plus.p s₁ * P_plus.p s₂) * shannonH (US.condSnd (s₁, s₂)) = _
      rcases eq_or_lt_of_le (P_plus.nonneg s₁) with h10 | h1pos
      · simp [← h10]
      · rcases eq_or_lt_of_le (P_plus.nonneg s₂) with h20 | h2pos
        · simp [← h20]
        · congr 1
          have hpos : 0 < US.snd.p (s₁, s₂) := by
            rw [hsnd]; exact mul_pos h1pos h2pos
          have hpos1 : 0 < J_minus.snd.p s₁ := by rwa [hJ_snd]
          have hpos2 : 0 < J_minus.snd.p s₂ := by rwa [hJ_snd]
          have htr : US.condSnd (s₁, s₂) =
              ((J_minus.condSnd s₁).convAdd (J_minus.condSnd s₂)).translate s₂ := by
            ext z
            rw [US.condSnd_p_of_pos hpos, hsnd, FinLaw.translate_p, FinLaw.convAdd_p]
            change US.p (z, (s₁, s₂)) / (P_plus.p s₁ * P_plus.p s₂) =
              ∑ x₂ : G, (J_minus.condSnd s₁).p (z - s₂ - x₂) * (J_minus.condSnd s₂).p x₂
            -- Evaluate J_minus.p (x, s) = X.p x * Y.p (s - x)
            have hJp : ∀ x s : G, J_minus.p (x, s) = X.p x * Y.p (s - x) := by
              intro x s
              let eJ : G × G ≃ G × G :=
                { toFun := fun p => (p.1, p.1 + p.2)
                  invFun := fun p => (p.1, p.2 - p.1)
                  left_inv := fun ⟨a, b⟩ => by simp
                  right_inv := fun ⟨a, b⟩ => by simp }
              exact FinLaw.map_p_of_equiv (X.prod Y) eJ (x, s)
            -- Evaluate US.p (z, (s₁, s₂)) = ∑ x₂, (X.p (z - s₂ - x₂) * Y.p (s₁ - (z - s₂ - x₂))) * (X.p x₂ * Y.p (s₂ - x₂))
            have hUSp : US.p (z, (s₁, s₂)) =
                ∑ x₂ : G, J_minus.p (z - s₂ - x₂, s₁) * J_minus.p (x₂, s₂) := by
              classical
              unfold US
              rw [FinLaw.map_p]
              have hfilt : Finset.univ.filter (fun t : (G × G) × (G × G) =>
                    (Uv t, (S₁ t, S₂ t)) = (z, (s₁, s₂))) =
                  Finset.univ.image (fun x₂ : G =>
                    ((z - s₂ - x₂, s₁ - (z - s₂ - x₂)), (s₂ - x₂, x₂))) := by
                ext ⟨⟨x₁, y₁⟩, ⟨y₂, x₂⟩⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
                  Finset.mem_image, Uv, S₁, S₂]
                constructor
                · rintro ⟨hz, hs1, hs2⟩
                  refine ⟨x₂, ?_, ?_, rfl⟩
                  · have hy2 : y₂ = s₂ - x₂ := eq_sub_of_add_eq hs2
                    have hx1 : x₁ = z - y₂ := eq_sub_of_add_eq hz
                    have hx1' : x₁ = z - s₂ - x₂ := by
                      calc x₁ = z - (s₂ - x₂) := by rw [hx1, hy2]
                        _ = z - s₂ + x₂ := sub_sub_eq_add_sub z s₂ x₂ |>.trans (by abel)
                        _ = z - s₂ + (-x₂) := by rw [hneg_eq x₂]
                        _ = z - s₂ - x₂ := (sub_eq_add_neg (z - s₂) x₂).symm
                    exact ⟨hx1'.symm, (eq_sub_of_add_eq' (hx1' ▸ hs1)).symm⟩
                  · exact (eq_sub_of_add_eq hs2).symm
                · rintro ⟨a, ⟨rfl, rfl⟩, rfl, rfl⟩
                  refine ⟨?_, by abel, by abel⟩
                  have h1 : z - s₂ - a + (s₂ - a) = z - (a + a) := by abel
                  have haa : a + a = 0 := by simpa [two_nsmul] using ht a
                  rw [h1, haa, sub_zero]
              rw [hfilt, Finset.sum_image (fun a _ b _ h => by
                simp only [Prod.mk.injEq] at h; exact h.2.2)]
              refine Finset.sum_congr rfl (fun x₂ _ => ?_)
              rw [hJp, hJp]
              change (X.p (z - s₂ - x₂) * Y.p (s₁ - (z - s₂ - x₂))) * (Y.p (s₂ - x₂) * X.p x₂) = _
              ring
            rw [hUSp, Finset.sum_div]
            refine Finset.sum_congr rfl (fun x₂ _ => ?_)
            rw [J_minus.condSnd_p_of_pos hpos1, J_minus.condSnd_p_of_pos hpos2, hJ_snd]
            ring
          rw [htr, shannonH_translate]
    -- Expand ruzsaDiff sum:
    have hcond_H : condH J_minus = shannonH X + shannonH Y - shannonH P_plus := by
      have := chain_rule J_minus
      rw [hJ_H, hJ_snd] at this; linarith
    have hsum_ruzsa : ∑ s₁ : G, ∑ s₂ : G,
          P_plus.p s₁ * P_plus.p s₂ * ruzsaDiff (J_minus.condSnd s₁) (J_minus.condSnd s₂) =
        condH US - condH J_minus := by
      simp_rw [hruzsaDiff_eq]
      unfold ruzsaSum
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← hUS_cond]
      congr 1
      have havg : ∑ s₁ : G, ∑ s₂ : G,
            P_plus.p s₁ * P_plus.p s₂ *
              ((shannonH (J_minus.condSnd s₁) + shannonH (J_minus.condSnd s₂)) / 2) =
          condH J_minus := by
        have hsplit : ∀ s₁ s₂ : G,
            P_plus.p s₁ * P_plus.p s₂ *
              ((shannonH (J_minus.condSnd s₁) + shannonH (J_minus.condSnd s₂)) / 2) =
            (1 / 2) * (P_plus.p s₂ * (P_plus.p s₁ * shannonH (J_minus.condSnd s₁))) +
            (1 / 2) * (P_plus.p s₁ * (P_plus.p s₂ * shannonH (J_minus.condSnd s₂))) := fun _ _ => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsum1 : ∑ s₁ : G, ∑ s₂ : G, P_plus.p s₂ * (P_plus.p s₁ * shannonH (J_minus.condSnd s₁)) =
            condH J_minus := by
          simp_rw [← Finset.sum_mul, P_plus.sum_eq_one, one_mul]
          unfold condH; rw [hJ_snd]
        have hsum2 : ∑ s₁ : G, P_plus.p s₁ * ∑ s₂ : G, P_plus.p s₂ * shannonH (J_minus.condSnd s₂) =
            condH J_minus := by
          rw [← Finset.sum_mul, P_plus.sum_eq_one, one_mul]
          unfold condH; rw [hJ_snd]
        rw [hsum1, hsum2]; ring
      exact havg
    rw [hsum_ruzsa, hruzsaDiff_eq, ruzsaSum_self, hcond_H]
    unfold ruzsaSum
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdist_sum hb0
  linarith

end CapCorollaries

end PFRShear
