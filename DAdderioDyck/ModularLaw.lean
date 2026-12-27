module

public import DAdderioDyck.MainQSymTheorems
public import DAdderioDyck.AbreuNigro

/-!
# Combinatorial Modular Law and Second Proof of Conjecture 11.3

This module formalizes Section 4 of the manuscript:
1. Proposition 4.1 (`type1_modular_orbit`, `type1_modular_law`): the general Type 1 modular law
   `(1 + q) N_{G_1, α}(q) = q N_{G_0, α}(q) + N_{G_2, α}(q)` for ANY labelled graphs
   `G_0, G_1, G_2` on `Fin n` satisfying the twin condition, proved orbit-by-orbit under left
   multiplication by `s_j = (j, j + 1)`.
2. Lemma 4.2 (`blockwise_decomp`, `flip_identity_dyck`): blockwise decomposition of `N_{G, α}(q)`
   over ordered vertex partitions and the flip identity `N_{G^flip, α}(q) = N_{G, α^r}(q)` for
   every Dyck graph `G` and composition `α`.
3. Theorem 4(b) (`hessenberg_type1_modular`, `hessenberg_type2_modular`): both Type 1 and Type 2
   Abreu-Nigro modular laws for `N_{G_h, α}(q)` on all Hessenberg functions `h`.
4. Proposition 4.3 (`clique_union_formula`): exact closed form
   `N_{K_{m_1} ⊔ ... ⊔ K_{m_r}, α}(q) = (∏ [m_c]_q!) * #{f : [k] → [r] | ∑_{f(t)=c} α_t = m_c}`.
5. Theorem 4 (`conj_11_3_dyck_proof2`): completely self-contained second proof of Conjecture 11.3
   via `abreu_nigro_uniqueness`, plus Remark 4.4 (`dyck_flip_invariance`).
-/

@[expose] public section

namespace DAdderioDyck

noncomputable section

/-! ## Proposition 4.1: General Type 1 Modular Law via Pairwise Twin Involution -/

/-- General Type 1 modular triple `(G0, G1, G2)` on `Fin n` at indices `i < j < j + 1 < n`
(Theorem 4(a) / Proposition 4.1):
- `j` and `j + 1` are adjacent in `G0` and have identical neighborhoods outside `{i, j, j + 1}`;
- `G0` has neither `{i, j}` nor `{i, j + 1}`; `G1` has `{i, j}` only; `G2` has both;
- `G0, G1, G2` agree on all other pairs. -/
def IsGeneralType1Triple {n : ℕ} (G0 G1 G2 : LabelledGraph n) (i j : Fin n) (hj : j.val + 1 < n) : Prop :=
  let j1 : Fin n := ⟨j.val + 1, hj⟩
  i < j ∧
  G0.Adj j j1 ∧
  (∀ v : Fin n, v ≠ i → v ≠ j → v ≠ j1 → (G0.Adj v j ↔ G0.Adj v j1)) ∧
  (¬ G0.Adj i j ∧ ¬ G0.Adj i j1) ∧
  (G1.Adj i j ∧ ¬ G1.Adj i j1) ∧
  (G2.Adj i j ∧ G2.Adj i j1) ∧
  (∀ u v : Fin n, ¬ ((u = i ∧ (v = j ∨ v = j1)) ∨ (v = i ∧ (u = j ∨ u = j1))) →
    (G0.Adj u v ↔ G1.Adj u v) ∧ (G0.Adj u v ↔ G2.Adj u v))

/-- Single-pair admissibility invariance: if `G` and `H` agree on all pairs except `{a, b}` (`a < b`),
and in word `w` the pair `(b, a)` is never adjacent and any occurrence of `b` at index `r > 0`
either has no preceding `a` or is blocked by some earlier element in both `G` and `H`, then
`IsAdmissibleSeg G w ↔ IsAdmissibleSeg H w`. -/
lemma isAdmissibleSeg_iff_of_single_pair {n : ℕ} {G H : LabelledGraph n}
    {a b : Fin n} (hab : a < b)
    (hagree : ∀ u v : Fin n, ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → (G.Adj u v ↔ H.Adj u v))
    {w : List (Fin n)}
    (hno_adj : ∀ k : ℕ, (hk : k + 1 < w.length) → ¬ (w[k] = b ∧ w[k + 1] = a))
    (hno_max : ∀ r : ℕ, 0 < r → (hr : r < w.length) → w[r] = b →
      (∀ s : ℕ, (hs : s < r) → w[s] ≠ a) ∨
      (∃ s : ℕ, ∃ hs : s < r, ¬ ltP G (w[s]'(by omega)) b ∧ ¬ ltP H (w[s]'(by omega)) b)) :
    IsAdmissibleSeg G w ↔ IsAdmissibleSeg H w := by
  have hltP_ne : ∀ u v : Fin n, ¬ (u = a ∧ v = b) → (ltP G u v ↔ ltP H u v) := by
    intro u v hne
    unfold ltP
    by_cases huv : u < v
    · have hnotba : ¬ (u = b ∧ v = a) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hab huv
      have ha : G.Adj u v ↔ H.Adj u v := hagree u v (fun h => h.elim hne hnotba)
      simp [huv, ha]
    · simp [huv]
  have hdes : ∀ k : ℕ, (hk : k + 1 < w.length) →
      (ltP G w[k + 1] w[k] ↔ ltP H w[k + 1] w[k]) := by
    intro k hk
    exact hltP_ne _ _ (fun h => hno_adj k hk ⟨h.2, h.1⟩)
  have hmax : ∀ r : ℕ, 0 < r → (hr : r < w.length) →
      ((∀ s : ℕ, (hs : s < r) → ltP G (w[s]'(by omega)) w[r]) ↔
       (∀ s : ℕ, (hs : s < r) → ltP H (w[s]'(by omega)) w[r])) := by
    intro r hr0 hr
    by_cases hrb : w[r] = b
    · rcases hno_max r hr0 hr hrb with hnoa | ⟨s0, hs0, hng, hnh⟩
      · constructor <;> intro hall s hs
        · exact (hltP_ne _ _ (fun h => hnoa s hs h.1)).mp (hall s hs)
        · exact (hltP_ne _ _ (fun h => hnoa s hs h.1)).mpr (hall s hs)
      · rw [hrb]
        exact ⟨fun h => absurd (h s0 hs0) hng, fun h => absurd (h s0 hs0) hnh⟩
    · constructor <;> intro hall s hs
      · exact (hltP_ne _ _ (fun h => hrb h.2)).mp (hall s hs)
      · exact (hltP_ne _ _ (fun h => hrb h.2)).mpr (hall s hs)
  unfold IsAdmissibleSeg
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => mt (hdes k hk).mpr (h1 k hk),
           fun r hr0 hr => mt (hmax r hr0 hr).mpr (h2 r hr0 hr)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => mt (hdes k hk).mp (h1 k hk),
           fun r hr0 hr => mt (hmax r hr0 hr).mp (h2 r hr0 hr)⟩

/-- Twin invariance of `NSet`: if `j` and `j + 1` are adjacent twins in `G`, then left
multiplication by `s_j = (j, j + 1)` preserves `NSet G α`. -/
lemma mem_NSet_twin_iff {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) {j : Fin n} (hj : j.val + 1 < n)
    (hadj : G.Adj j ⟨j.val + 1, hj⟩)
    (htwin : ∀ v : Fin n, v ≠ j → v ≠ ⟨j.val + 1, hj⟩ → (G.Adj v j ↔ G.Adj v ⟨j.val + 1, hj⟩))
    (σ : Equiv.Perm (Fin n)) :
    Equiv.swap j ⟨j.val + 1, hj⟩ * σ ∈ NSet G α ↔ σ ∈ NSet G α := by
  let j1 : Fin n := ⟨j.val + 1, hj⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap j j1
  have hadj_jj1 : G.Adj j j1 := hadj
  have hadj_j1j : G.Adj j1 j := G.symm.symm _ _ hadj
  have hltP_s : ∀ u v : Fin n, ltP G (s u) (s v) ↔ ltP G u v := by
    intro u v
    unfold ltP
    by_cases hu : u = j ∨ u = j1 <;> by_cases hv : v = j ∨ v = j1
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simp
      · simp [s, hadj_jj1, hadj_j1j]
      · simp [s, hadj_jj1, hadj_j1j]
      · simp
    · push Not at hv
      have hsv : s v = v := Equiv.swap_apply_of_ne_of_ne hv.1 hv.2
      have hlt_iff : j < v ↔ j1 < v := by
        simp only [Fin.lt_def, j1]
        have h1 : v.val ≠ j.val := fun h => hv.1 (Fin.ext h)
        have h2 : v.val ≠ j.val + 1 := fun h => hv.2 (Fin.ext h)
        omega
      have hadj_iff : G.Adj j v ↔ G.Adj j1 v := by
        rw [G.adj_comm j v, G.adj_comm j1 v]; exact htwin v hv.1 hv.2
      rcases hu with rfl | rfl
      · rw [hsv, Equiv.swap_apply_left, hlt_iff, hadj_iff]
      · rw [hsv, Equiv.swap_apply_right, hlt_iff, hadj_iff]
    · push Not at hu
      have hsu : s u = u := Equiv.swap_apply_of_ne_of_ne hu.1 hu.2
      have hlt_iff : u < j ↔ u < j1 := by
        simp only [Fin.lt_def, j1]
        have h1 : u.val ≠ j.val := fun h => hu.1 (Fin.ext h)
        have h2 : u.val ≠ j.val + 1 := fun h => hu.2 (Fin.ext h)
        omega
      have hadj_iff : G.Adj u j ↔ G.Adj u j1 := htwin u hu.1 hu.2
      rcases hv with rfl | rfl
      · rw [hsu, Equiv.swap_apply_left, hlt_iff, hadj_iff]
      · rw [hsu, Equiv.swap_apply_right, hlt_iff, hadj_iff]
    · push Not at hu hv
      rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
  simp only [mem_NSet_iff]
  apply forall_congr'
  intro t
  unfold IsAdmissibleSeg
  have hget : ∀ (k : ℕ) (hk : k < α.parts[t.val]),
      (segOfPerm α (Equiv.swap j ⟨j.val + 1, hj⟩ * σ) t)[k]'(by simp [hk]) =
        s ((segOfPerm α σ t)[k]'(by simp [hk])) := by
    intro k hk
    simp only [segOfPerm_getElem, Equiv.Perm.mul_apply]; rfl
  simp only [segOfPerm_length]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun r hr0 hr hall => ?_⟩
    · have := h1 k hk
      rwa [hget (k + 1) hk, hget k (by omega), hltP_s] at this
    · apply h2 r hr0 hr
      intro x hx
      rw [hget x (by omega), hget r hr, hltP_s]
      exact hall x hx
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun r hr0 hr hall => ?_⟩
    · rw [hget (k + 1) hk, hget k (by omega), hltP_s]
      exact h1 k hk
    · apply h2 r hr0 hr
      intro x hx
      have := hall x hx
      rwa [hget x (by omega), hget r hr, hltP_s] at this

/-- Two-element orbit polynomial `P_G(O; q)` for the orbit `{σ, s_j * σ}`. -/
def orbitPoly {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n)
    (j : Fin n) (hj : j.val + 1 < n) (σ : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  (if σ ∈ NSet G α then (Polynomial.X : Polynomial ℤ) ^ (invTilde G σ) else 0) +
  (if Equiv.swap j ⟨j.val + 1, hj⟩ * σ ∈ NSet G α then
    (Polynomial.X : Polynomial ℤ) ^ (invTilde G (Equiv.swap j ⟨j.val + 1, hj⟩ * σ))
  else 0)

lemma orbitPoly_swap {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n)
    (j : Fin n) (hj : j.val + 1 < n) (σ : Equiv.Perm (Fin n)) :
    orbitPoly G α j hj (Equiv.swap j ⟨j.val + 1, hj⟩ * σ) = orbitPoly G α j hj σ := by
  unfold orbitPoly
  have hsq : Equiv.swap j ⟨j.val + 1, hj⟩ * (Equiv.swap j ⟨j.val + 1, hj⟩ * σ) = σ := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [hsq, add_comm]

/-- Decomposition of `invTilde G τ` into pairs outside `{(i, j), (i, j + 1), (j, j + 1)}`
plus the three distinguished pairs. -/
lemma invTilde_split_three {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {i j : Fin n} (hj : j.val + 1 < n) (hij : i < j) (τ : Equiv.Perm (Fin n)) :
    let j1 : Fin n := ⟨j.val + 1, hj⟩
    invTilde G τ =
      ((invSetTilde G τ).filter (fun p => p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1))).card +
      (if (i, j) ∈ invSetTilde G τ then 1 else 0) +
      (if (i, j1) ∈ invSetTilde G τ then 1 else 0) +
      (if (j, j1) ∈ invSetTilde G τ then 1 else 0) := by
  intro j1
  set S := invSetTilde G τ
  have h12 : (i, j) ≠ (i, j1) := by
    intro h; have := congrArg (fun p : Fin n × Fin n => p.2.val) h; dsimp [j1] at this; omega
  have h13 : (i, j) ≠ (j, j1) := by
    intro h; have := congrArg Prod.fst h; exact ne_of_lt hij this
  have h23 : (i, j1) ≠ (j, j1) := by
    intro h; have := congrArg Prod.fst h; exact ne_of_lt hij this
  have hpart : S.card =
      (S.filter (fun p => p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1))).card +
      (S.filter (fun p => ¬ (p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1)))).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hthree :
      (S.filter (fun p => ¬ (p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1)))).card =
        (if (i, j) ∈ S then 1 else 0) + (if (i, j1) ∈ S then 1 else 0) + (if (j, j1) ∈ S then 1 else 0) := by
    let T : Finset (Fin n × Fin n) := {(i, j), (i, j1), (j, j1)}
    have hfilt : S.filter (fun p => ¬ (p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1))) =
        T.filter (fun p => p ∈ S) := by
      ext p; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hfilt, Finset.card_filter]
    have hnot1 : (i, j) ∉ ({(i, j1), (j, j1)} : Finset (Fin n × Fin n)) := by
      simp [h12, h13]
    have hnot2 : (i, j1) ∉ ({(j, j1)} : Finset (Fin n × Fin n)) := by
      simp [h23]
    change (∑ p ∈ insert (i, j) (insert (i, j1) {(j, j1)}), if p ∈ S then 1 else 0) = _
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    omega
  unfold invTilde
  change S.card = _
  omega

/-- Helper: outside `{(i, j), (i, j + 1), (j, j + 1)}`, left multiplication by `s_j = (j, j + 1)`
preserves the number of inversions across `G0, G1, G2`. -/
lemma restSet_card_swap {n : ℕ} {G0 G : LabelledGraph n}
    [DecidableRel G0.Adj] [DecidableRel G.Adj]
    {i j : Fin n} (hj : j.val + 1 < n) (hij : i < j)
    (h0_twin_all : ∀ v : Fin n, v ≠ j → v ≠ ⟨j.val + 1, hj⟩ → (G0.Adj v j ↔ G0.Adj v ⟨j.val + 1, hj⟩))
    (hGagree : ∀ u v : Fin n,
      ¬ ((u = i ∧ (v = j ∨ v = ⟨j.val + 1, hj⟩)) ∨ (v = i ∧ (u = j ∨ u = ⟨j.val + 1, hj⟩))) →
      (G0.Adj u v ↔ G.Adj u v))
    (σ : Equiv.Perm (Fin n)) :
    let j1 : Fin n := ⟨j.val + 1, hj⟩
    let s : Equiv.Perm (Fin n) := Equiv.swap j j1
    ((invSetTilde G (s * σ)).filter (fun p => p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1))).card =
    ((invSetTilde G0 σ).filter (fun p => p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1))).card := by
  intro j1 s
  have hj_lt_j1 : j < j1 := by show j.val < j.val + 1; omega
  have hi_lt_j1 : i < j1 := lt_trans hij hj_lt_j1
  have hσ'_symm : ∀ x : Fin n, (s * σ).symm x = σ.symm (s x) := by
    intro x; rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]; rfl
  have hs_adj : ∀ u v : Fin n, u < v → (u, v) ≠ (i, j) → (u, v) ≠ (i, j1) → (u, v) ≠ (j, j1) →
      s u < s v ∧ (s u, s v) ≠ (i, j) ∧ (s u, s v) ≠ (i, j1) ∧ (s u, s v) ≠ (j, j1) ∧
      (G0.Adj u v ↔ G.Adj (s u) (s v)) := by
    intro u v huv h1 h2 h3
    have hnot_both : ¬ ((u = j ∨ u = j1) ∧ (v = j ∨ v = j1)) := by
      rintro ⟨rfl | rfl, rfl | rfl⟩
      · exact lt_irrefl _ huv
      · exact h3 rfl
      · exact lt_asymm hj_lt_j1 huv
      · exact lt_irrefl _ huv
    have hsu_lt : s u < s v := by
      by_cases hu : u = j ∨ u = j1
      · have hv : v ≠ j ∧ v ≠ j1 :=
          ⟨fun h => hnot_both ⟨hu, Or.inl h⟩, fun h => hnot_both ⟨hu, Or.inr h⟩⟩
        rw [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
        rcases hu with hu_eq | hu_eq
        · rw [hu_eq, Equiv.swap_apply_left]; show j.val + 1 < v.val
          have : j.val < v.val := hu_eq ▸ huv; have : v.val ≠ j.val + 1 := fun h => hv.2 (Fin.ext h); omega
        · rw [hu_eq, Equiv.swap_apply_right]; show j.val < v.val
          have hv' : j1.val < v.val := hu_eq ▸ huv; dsimp [j1] at hv'; omega
      · push Not at hu
        rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2]
        by_cases hv : v = j ∨ v = j1
        · rcases hv with hv_eq | hv_eq
          · rw [hv_eq, Equiv.swap_apply_left]; show u.val < j.val + 1; have : u.val < j.val := hv_eq ▸ huv; omega
          · rw [hv_eq, Equiv.swap_apply_right]; show u.val < j.val
            have hu' : u.val < j1.val := hv_eq ▸ huv; dsimp [j1] at hu'
            have : u.val ≠ j.val := fun h => hu.1 (Fin.ext h); omega
        · push Not at hv; rw [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]; exact huv
    have hsi : s i = i := Equiv.swap_apply_of_ne_of_ne (ne_of_lt hij) (ne_of_lt hi_lt_j1)
    have hne1 : (s u, s v) ≠ (i, j) := by
      intro heq; simp only [Prod.mk.injEq] at heq
      have hu' : u = i := s.injective (heq.1.trans hsi.symm)
      have hv' : v = j1 := s.injective (heq.2.trans (Equiv.swap_apply_right j j1).symm)
      exact h2 (Prod.ext hu' hv')
    have hne2 : (s u, s v) ≠ (i, j1) := by
      intro heq; simp only [Prod.mk.injEq] at heq
      have hu' : u = i := s.injective (heq.1.trans hsi.symm)
      have hv' : v = j := s.injective (heq.2.trans (Equiv.swap_apply_left j j1).symm)
      exact h1 (Prod.ext hu' hv')
    have hne3 : (s u, s v) ≠ (j, j1) := by
      intro heq; simp only [Prod.mk.injEq] at heq
      have hu' : u = j1 := s.injective (heq.1.trans (Equiv.swap_apply_right j j1).symm)
      have hv' : v = j := s.injective (heq.2.trans (Equiv.swap_apply_left j j1).symm)
      rw [hu', hv'] at huv; exact lt_asymm hj_lt_j1 huv
    have hne_s : ¬ ((s u = i ∧ (s v = j ∨ s v = j1)) ∨ (s v = i ∧ (s u = j ∨ s u = j1))) := by
      rintro (⟨hsu_i, hsv_j | hsv_j1⟩ | ⟨hsv_i, hsu_j | hsu_j1⟩)
      · exact hne1 (Prod.ext hsu_i hsv_j)
      · exact hne2 (Prod.ext hsu_i hsv_j1)
      · rw [hsv_i, hsu_j] at hsu_lt; exact lt_asymm hij hsu_lt
      · rw [hsv_i, hsu_j1] at hsu_lt; exact lt_asymm hi_lt_j1 hsu_lt
    have hadj_eq : G0.Adj u v ↔ G0.Adj (s u) (s v) := by
      by_cases hu : u = j ∨ u = j1
      · have hv : v ≠ j ∧ v ≠ j1 :=
          ⟨fun h => hnot_both ⟨hu, Or.inl h⟩, fun h => hnot_both ⟨hu, Or.inr h⟩⟩
        rw [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
        rcases hu with hu_eq | hu_eq
        · rw [hu_eq, Equiv.swap_apply_left, G0.adj_comm j v, G0.adj_comm j1 v]; exact h0_twin_all v hv.1 hv.2
        · rw [hu_eq, Equiv.swap_apply_right, G0.adj_comm j1 v, G0.adj_comm j v]; exact (h0_twin_all v hv.1 hv.2).symm
      · push Not at hu
        rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2]
        by_cases hv : v = j ∨ v = j1
        · rcases hv with hv_eq | hv_eq
          · rw [hv_eq, Equiv.swap_apply_left]; exact h0_twin_all u hu.1 hu.2
          · rw [hv_eq, Equiv.swap_apply_right]; exact (h0_twin_all u hu.1 hu.2).symm
        · push Not at hv; rw [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
    exact ⟨hsu_lt, hne1, hne2, hne3, hadj_eq.trans (hGagree (s u) (s v) hne_s)⟩
  symm
  refine Finset.card_bij (fun p _ => (s p.1, s p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [invSetTilde, Finset.mem_filter, mem_edgeSet] at hp ⊢
    rcases hp with ⟨⟨⟨huv, hadj⟩, hinv⟩, h1, h2, h3⟩
    obtain ⟨hsu_lt, hne1, hne2, hne3, hadj_iff⟩ := hs_adj u v huv h1 h2 h3
    refine ⟨⟨⟨hsu_lt, hadj_iff.mp hadj⟩, ?_⟩, hne1, hne2, hne3⟩
    rw [hσ'_symm, hσ'_symm]; simp [s, hinv]
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (s.injective heq.1) (s.injective heq.2)
  · intro ⟨u, v⟩ hp
    simp only [invSetTilde, Finset.mem_filter, mem_edgeSet] at hp
    rcases hp with ⟨⟨⟨huv, hadj⟩, hinv⟩, h1, h2, h3⟩
    obtain ⟨hsu_lt, hne1, hne2, hne3, _⟩ := hs_adj u v huv h1 h2 h3
    refine ⟨(s u, s v), ?_, by simp [s]⟩
    simp only [invSetTilde, Finset.mem_filter, mem_edgeSet]
    have hadj0 : G0.Adj (s u) (s v) := by
      have hback := (hs_adj (s u) (s v) hsu_lt hne1 hne2 hne3).2.2.2.2
      simp only [s, Equiv.swap_apply_self] at hback
      exact hback.mpr hadj
    refine ⟨⟨⟨hsu_lt, hadj0⟩, ?_⟩, hne1, hne2, hne3⟩
    rw [hσ'_symm, hσ'_symm] at hinv; exact hinv

/-- **Proposition 4.1 (Orbit-level Type 1 modular law)**:
for every general Type 1 triple `(G0, G1, G2)` and every permutation `σ : Equiv.Perm (Fin n)`,
`(1 + q) P_{G1}(O; q) = q P_{G0}(O; q) + P_{G2}(O; q)` on the 2-element orbit `O = {σ, s_j * σ}`. -/
theorem type1_modular_orbit {n : ℕ} {G0 G1 G2 : LabelledGraph n}
    [DecidableRel G0.Adj] [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    {i j : Fin n} {hj : j.val + 1 < n}
    (ht : IsGeneralType1Triple G0 G1 G2 i j hj)
    (α : Composition n) (σ : Equiv.Perm (Fin n)) :
    (1 + Polynomial.X) * orbitPoly G1 α j hj σ =
      Polynomial.X * orbitPoly G0 α j hj σ + orbitPoly G2 α j hj σ := by
  let j1 : Fin n := ⟨j.val + 1, hj⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap j j1
  -- WLOG assume `σ.symm j < σ.symm j1` (otherwise replace `σ` by `s * σ`).
  suffices hmain : ∀ σ : Equiv.Perm (Fin n), σ.symm j < σ.symm j1 →
      (1 + Polynomial.X) * orbitPoly G1 α j hj σ =
        Polynomial.X * orbitPoly G0 α j hj σ + orbitPoly G2 α j hj σ by
    rcases lt_trichotomy (σ.symm j) (σ.symm j1) with hlt | heq | hgt
    · exact hmain σ hlt
    · exfalso; have := σ.symm.injective heq
      have := congrArg Fin.val this; dsimp [j1] at this; omega
    · rw [← orbitPoly_swap G1 α j hj σ, ← orbitPoly_swap G0 α j hj σ, ← orbitPoly_swap G2 α j hj σ]
      apply hmain (s * σ)
      have h1 : (s * σ).symm j = σ.symm j1 := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [s]
      have h2 : (s * σ).symm j1 = σ.symm j := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [s]
      rw [h1, h2]; exact hgt
  intro σ hpj_lt
  rcases ht with ⟨hij, h0jj1, h0twin, ⟨hn0ij, hn0ij1⟩, ⟨h1ij, hn1ij1⟩, ⟨h2ij, h2ij1⟩, hagree⟩
  have hj_lt_j1 : j < j1 := by show j.val < j.val + 1; omega
  have hi_lt_j1 : i < j1 := lt_trans hij hj_lt_j1
  have h0jj1' : G0.Adj j j1 := h0jj1
  have hn0ij1' : ¬ G0.Adj i j1 := hn0ij1
  have hn1ij1' : ¬ G1.Adj i j1 := hn1ij1
  have h2ij1' : G2.Adj i j1 := h2ij1
  have h1jj1 : G1.Adj j j1 := (hagree j j1 (by
    rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · exact ne_of_lt hij h1.symm
    · exact ne_of_lt hi_lt_j1 h2.symm)).1.mp h0jj1
  have h2jj1 : G2.Adj j j1 := (hagree j j1 (by
    rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · exact ne_of_lt hij h1.symm
    · exact ne_of_lt hi_lt_j1 h2.symm)).2.mp h0jj1
  -- Twin properties for `G0` and `G2`.
  have h0_twin_all : ∀ v : Fin n, v ≠ j → v ≠ j1 → (G0.Adj v j ↔ G0.Adj v j1) := by
    intro v hvj hvj1
    by_cases hvi : v = i
    · subst hvi; exact ⟨fun h => absurd h hn0ij, fun h => absurd h hn0ij1⟩
    · exact h0twin v hvi hvj hvj1
  have h2_twin_all : ∀ v : Fin n, v ≠ j → v ≠ j1 → (G2.Adj v j ↔ G2.Adj v j1) := by
    intro v hvj hvj1
    by_cases hvi : v = i
    · subst hvi; exact ⟨fun _ => h2ij1, fun _ => h2ij⟩
    · have h1 := (hagree v j (by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hvi h1
        · exact ne_of_lt hij h2.symm)).2
      have h2 := (hagree v j1 (by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hvi h1
        · exact ne_of_lt hi_lt_j1 h2.symm)).2
      rw [← h1, ← h2]; exact h0twin v hvi hvj hvj1
  -- Pairwise agreement between `G1` and `G0` (differ only on `{i, j}`) and `G1` and `G2` (differ only on `{i, j1}`).
  have hagree_10 : ∀ u v : Fin n, ¬ ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) → (G1.Adj u v ↔ G0.Adj u v) := by
    intro u v hne
    by_cases h1 : (u = i ∧ v = j1) ∨ (u = j1 ∧ v = i)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => absurd h hn1ij1, fun h => absurd h hn0ij1⟩
      · rw [G1.adj_comm, G0.adj_comm]; exact ⟨fun h => absurd h hn1ij1, fun h => absurd h hn0ij1⟩
    · refine (hagree u v ?_).1.symm
      rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact hne (Or.inl ⟨rfl, rfl⟩)
      · exact h1 (Or.inl ⟨rfl, rfl⟩)
      · exact hne (Or.inr ⟨rfl, rfl⟩)
      · exact h1 (Or.inr ⟨rfl, rfl⟩)
  have hagree_12 : ∀ u v : Fin n, ¬ ((u = i ∧ v = j1) ∨ (u = j1 ∧ v = i)) → (G1.Adj u v ↔ G2.Adj u v) := by
    intro u v hne
    by_cases h1 : (u = i ∧ v = j) ∨ (u = j ∧ v = i)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => h2ij, fun _ => h1ij⟩
      · rw [G1.adj_comm, G2.adj_comm]; exact ⟨fun _ => h2ij, fun _ => h1ij⟩
    · have ha := hagree u v (by
        rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
        · exact h1 (Or.inl ⟨rfl, rfl⟩)
        · exact hne (Or.inl ⟨rfl, rfl⟩)
        · exact h1 (Or.inr ⟨rfl, rfl⟩)
        · exact hne (Or.inr ⟨rfl, rfl⟩))
      exact ha.1.symm.trans ha.2
  -- Set `σ' = s * σ`, and note its inverse values at `i, j, j1`.
  set σ' : Equiv.Perm (Fin n) := s * σ
  have hσ'_symm : ∀ x : Fin n, σ'.symm x = σ.symm (s x) := by
    intro x; rw [show σ' = s * σ from rfl, Equiv.Perm.mul_def, Equiv.symm_trans_apply]; rfl
  have hσ'_i : σ'.symm i = σ.symm i := by
    rw [hσ'_symm, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hij) (ne_of_lt hi_lt_j1)]
  have hσ'_j : σ'.symm j = σ.symm j1 := by rw [hσ'_symm]; simp [s]
  have hσ'_j1 : σ'.symm j1 = σ.symm j := by rw [hσ'_symm]; simp [s]
  -- Twin invariance of admissibility in `G0` and `G2`.
  have hA_iff : σ' ∈ NSet G0 α ↔ σ ∈ NSet G0 α := mem_NSet_twin_iff G0 α hj h0jj1 h0_twin_all σ
  have hB_iff : σ' ∈ NSet G2 α ↔ σ ∈ NSet G2 α := mem_NSet_twin_iff G2 α hj h2jj1 h2_twin_all σ
  -- Common inversion count `C` outside `{(i, j), (i, j1), (j, j1)}`.
  let restSet (G : LabelledGraph n) [DecidableRel G.Adj] (τ : Equiv.Perm (Fin n)) :=
    (invSetTilde G τ).filter (fun p => p ≠ (i, j) ∧ p ≠ (i, j1) ∧ p ≠ (j, j1))
  set C := (restSet G0 σ).card
  have hrest_eq_1 : restSet G1 σ = restSet G0 σ := by
    ext ⟨u, v⟩
    simp only [restSet, invSetTilde, Finset.mem_filter, mem_edgeSet]
    constructor <;> rintro ⟨⟨⟨huv, hadj⟩, hinv⟩, h1, h2, h3⟩
    · refine ⟨⟨⟨huv, ?_⟩, hinv⟩, h1, h2, h3⟩
      have hne : ¬ ((u = i ∧ (v = j ∨ v = j1)) ∨ (v = i ∧ (u = j ∨ u = j1))) := by
        rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
        · exact h1 rfl
        · exact h2 rfl
        · exact lt_asymm hij huv
        · exact lt_asymm hi_lt_j1 huv
      exact (hagree u v hne).1.mpr hadj
    · refine ⟨⟨⟨huv, ?_⟩, hinv⟩, h1, h2, h3⟩
      have hne : ¬ ((u = i ∧ (v = j ∨ v = j1)) ∨ (v = i ∧ (u = j ∨ u = j1))) := by
        rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
        · exact h1 rfl
        · exact h2 rfl
        · exact lt_asymm hij huv
        · exact lt_asymm hi_lt_j1 huv
      exact (hagree u v hne).1.mp hadj
  have hrest_eq_2 : restSet G2 σ = restSet G0 σ := by
    ext ⟨u, v⟩
    simp only [restSet, invSetTilde, Finset.mem_filter, mem_edgeSet]
    constructor <;> rintro ⟨⟨⟨huv, hadj⟩, hinv⟩, h1, h2, h3⟩
    · refine ⟨⟨⟨huv, ?_⟩, hinv⟩, h1, h2, h3⟩
      have hne : ¬ ((u = i ∧ (v = j ∨ v = j1)) ∨ (v = i ∧ (u = j ∨ u = j1))) := by
        rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
        · exact h1 rfl
        · exact h2 rfl
        · exact lt_asymm hij huv
        · exact lt_asymm hi_lt_j1 huv
      exact (hagree u v hne).2.mpr hadj
    · refine ⟨⟨⟨huv, ?_⟩, hinv⟩, h1, h2, h3⟩
      have hne : ¬ ((u = i ∧ (v = j ∨ v = j1)) ∨ (v = i ∧ (u = j ∨ u = j1))) := by
        rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
        · exact h1 rfl
        · exact h2 rfl
        · exact lt_asymm hij huv
        · exact lt_asymm hi_lt_j1 huv
      exact (hagree u v hne).2.mp hadj
  have hC0 : (restSet G0 σ).card = C := rfl
  have hC1 : (restSet G1 σ).card = C := congrArg Finset.card hrest_eq_1
  have hC2 : (restSet G2 σ).card = C := congrArg Finset.card hrest_eq_2
  have hC0' : (restSet G0 σ').card = C := restSet_card_swap hj hij h0_twin_all (fun _ _ _ => Iff.rfl) σ
  have hC1' : (restSet G1 σ').card = C := restSet_card_swap hj hij h0_twin_all (fun u v h => (hagree u v h).1) σ
  have hC2' : (restSet G2 σ').card = C := restSet_card_swap hj hij h0_twin_all (fun u v h => (hagree u v h).2) σ
  -- Helper: evaluate `invTilde G τ` using `C` and the three pairs `(i, j), (i, j1), (j, j1)`.
  have hinv_eval : ∀ (G : LabelledGraph n) [DecidableRel G.Adj] (τ : Equiv.Perm (Fin n)),
      (restSet G τ).card = C →
      invTilde G τ = C +
        (if G.Adj i j ∧ τ.symm j < τ.symm i then 1 else 0) +
        (if G.Adj i j1 ∧ τ.symm j1 < τ.symm i then 1 else 0) +
        (if G.Adj j j1 ∧ τ.symm j1 < τ.symm j then 1 else 0) := by
    intro G _ τ hC
    have hsp := invTilde_split_three G hj hij τ
    change invTilde G τ = (restSet G τ).card +
      (if (i, j) ∈ invSetTilde G τ then 1 else 0) +
      (if (i, j1) ∈ invSetTilde G τ then 1 else 0) +
      (if (j, j1) ∈ invSetTilde G τ then 1 else 0) at hsp
    have h1 : (i, j) ∈ invSetTilde G τ ↔ G.Adj i j ∧ τ.symm j < τ.symm i := by
      simp [invSetTilde, hij]
    have h2 : (i, j1) ∈ invSetTilde G τ ↔ G.Adj i j1 ∧ τ.symm j1 < τ.symm i := by
      simp [invSetTilde, hi_lt_j1]
    have h3 : (j, j1) ∈ invSetTilde G τ ↔ G.Adj j j1 ∧ τ.symm j1 < τ.symm j := by
      simp [invSetTilde, hj_lt_j1]
    rw [hsp, hC]; simp only [h1, h2, h3]
  -- Helper: show `τ ∈ NSet G1 α ↔ τ ∈ NSet H α` when `G1, H` differ on `{a, b}` (`a < b`).
  have hNSet_single : ∀ (H : LabelledGraph n) [DecidableRel H.Adj] (τ : Equiv.Perm (Fin n)) (a b : Fin n),
      a < b →
      (∀ u v : Fin n, ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → (G1.Adj u v ↔ H.Adj u v)) →
      (∀ t : Fin α.parts.length,
        (∀ k : ℕ, (hk : k + 1 < α.parts[t.val]) →
          ¬ ((segOfPerm α τ t)[k]'(by simp; omega) = b ∧ (segOfPerm α τ t)[k + 1]'(by simp [hk]) = a)) ∧
        (∀ r : ℕ, 0 < r → (hr : r < α.parts[t.val]) → (segOfPerm α τ t)[r]'(by simp [hr]) = b →
          (∀ x : ℕ, (hx : x < r) → (segOfPerm α τ t)[x]'(by simp; omega) ≠ a) ∨
          (∃ x : ℕ, ∃ hx : x < r,
            ¬ ltP G1 ((segOfPerm α τ t)[x]'(by simp; omega)) b ∧
            ¬ ltP H ((segOfPerm α τ t)[x]'(by simp; omega)) b))) →
      (τ ∈ NSet G1 α ↔ τ ∈ NSet H α) := by
    intro H _ τ a b hab hagr hcond
    simp only [mem_NSet_iff]
    apply forall_congr'
    intro t
    refine isAdmissibleSeg_iff_of_single_pair hab hagr ?_ ?_
    · intro k hk; rw [segOfPerm_length] at hk; exact (hcond t).1 k hk
    · intro r hr0 hr hrb; rw [segOfPerm_length] at hr; exact (hcond t).2 r hr0 hr hrb
  -- Helper: position of an element inside a segment `segOfPerm α τ t`.
  have hseg_pos : ∀ (τ : Equiv.Perm (Fin n)) (t : Fin α.parts.length) (k : ℕ) (hk : k < α.parts[t.val]) (x : Fin n),
      (segOfPerm α τ t)[k]'(by simp [hk]) = x → (τ.symm x).val = α.blockStart t.val + k := by
    intro τ t k hk x hx
    rw [segOfPerm_getElem] at hx
    have h1 := congrArg τ.symm hx
    rw [Equiv.symm_apply_apply] at h1
    exact (congrArg Fin.val h1).symm
  -- Now split on the relative position of `p_i := σ.symm i` vs `p_j := σ.symm j < p_{j+1} := σ.symm j1`!
  have hpi_ne_pj : σ.symm i ≠ σ.symm j := fun h => ne_of_lt hij (σ.symm.injective h)
  have hpi_ne_pj1 : σ.symm i ≠ σ.symm j1 := fun h => ne_of_lt hi_lt_j1 (σ.symm.injective h)
  by_cases hcase1 : σ.symm i < σ.symm j
  · -- **Case 1**: `p_i < p_j < p_{j+1}`.
    have hpi_lt_pj1 : σ.symm i < σ.symm j1 := lt_trans hcase1 hpj_lt
    -- Inversion counts: `σ` has `C, C, C`; `σ'` has `C+1, C+1, C+1`.
    have hi0 : invTilde G0 σ = C := by
      rw [hinv_eval G0 σ hC0]; simp [hn0ij, hn0ij1', not_lt_of_gt hpj_lt]
    have hi1 : invTilde G1 σ = C := by
      rw [hinv_eval G1 σ hC1]; simp [hn1ij1', not_lt_of_gt hcase1, not_lt_of_gt hpj_lt]
    have hi2 : invTilde G2 σ = C := by
      rw [hinv_eval G2 σ hC2]; simp [not_lt_of_gt hcase1, not_lt_of_gt hpi_lt_pj1, not_lt_of_gt hpj_lt]
    have hi0' : invTilde G0 σ' = C + 1 := by
      rw [hinv_eval G0 σ' hC0']; simp [hn0ij, hn0ij1', h0jj1', hσ'_j, hσ'_j1, hpj_lt]
    have hi1' : invTilde G1 σ' = C + 1 := by
      rw [hinv_eval G1 σ' hC1']; simp [hn1ij1', h1jj1, hσ'_i, hσ'_j, hσ'_j1, hpj_lt, not_lt_of_gt hpi_lt_pj1]
    have hi2' : invTilde G2 σ' = C + 1 := by
      rw [hinv_eval G2 σ' hC2']; simp [h2jj1, hσ'_i, hσ'_j, hσ'_j1, hpj_lt, not_lt_of_gt hcase1, not_lt_of_gt hpi_lt_pj1]
    -- Admissibility: `[σ ∈ N_{G1}] = B`, `[σ' ∈ N_{G1}] = A`.
    have hN1 : σ ∈ NSet G1 α ↔ σ ∈ NSet G2 α := by
      refine hNSet_single G2 σ i j1 hi_lt_j1 hagree_12 (fun t => ⟨?_, ?_⟩)
      · intro k hk ⟨h1, h2⟩
        have p1 := hseg_pos σ t k (by omega) j1 h1
        have p2 := hseg_pos σ t (k + 1) hk i h2
        have : (σ.symm i).val < (σ.symm j1).val := hpi_lt_pj1; omega
      · intro r hr0 hr hrb
        by_cases hhas_i : ∃ x : ℕ, ∃ hx : x < r, (segOfPerm α σ t)[x]'(by simp; omega) = i
        · right
          rcases hhas_i with ⟨xi, hxi, hxi_eq⟩
          have p_i := hseg_pos σ t xi (by omega) i hxi_eq
          have p_j1 := hseg_pos σ t r hr j1 hrb
          have h1 : (σ.symm i).val < (σ.symm j).val := hcase1
          have h2 : (σ.symm j).val < (σ.symm j1).val := hpj_lt
          let xj : ℕ := (σ.symm j).val - α.blockStart t.val
          have hxj_lt : xj < r := by omega
          have hxj_eq : (segOfPerm α σ t)[xj]'(by simp; omega) = j := by
            rw [segOfPerm_getElem]
            have hfin : (⟨α.blockStart t.val + xj, by
              have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = σ.symm j :=
              Fin.ext (by dsimp only; omega)
            rw [hfin, Equiv.apply_symm_apply]
          refine ⟨xj, hxj_lt, ?_, ?_⟩
          · rw [hxj_eq]; simp [ltP, h1jj1]
          · rw [hxj_eq]; simp [ltP, h2jj1]
        · left; push Not at hhas_i; exact hhas_i
    have hN1' : σ' ∈ NSet G1 α ↔ σ ∈ NSet G0 α := by
      rw [← hA_iff]
      refine hNSet_single G0 σ' i j hij hagree_10 (fun t => ⟨?_, ?_⟩)
      · intro k hk ⟨h1, h2⟩
        have p1 := hseg_pos σ' t k (by omega) j h1
        have p2 := hseg_pos σ' t (k + 1) hk i h2
        rw [hσ'_j] at p1; rw [hσ'_i] at p2
        have : (σ.symm i).val < (σ.symm j1).val := hpi_lt_pj1; omega
      · intro r hr0 hr hrb
        by_cases hhas_i : ∃ x : ℕ, ∃ hx : x < r, (segOfPerm α σ' t)[x]'(by simp; omega) = i
        · right
          rcases hhas_i with ⟨xi, hxi, hxi_eq⟩
          have p_i := hseg_pos σ' t xi (by omega) i hxi_eq
          have p_j := hseg_pos σ' t r hr j hrb
          rw [hσ'_i] at p_i; rw [hσ'_j] at p_j
          have h1 : (σ.symm i).val < (σ.symm j).val := hcase1
          have h2 : (σ.symm j).val < (σ.symm j1).val := hpj_lt
          let xj1 : ℕ := (σ.symm j).val - α.blockStart t.val
          have hxj1_lt : xj1 < r := by omega
          have hxj1_eq : (segOfPerm α σ' t)[xj1]'(by simp; omega) = j1 := by
            rw [segOfPerm_getElem]
            have hfin : (⟨α.blockStart t.val + xj1, by
              have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = σ'.symm j1 :=
              Fin.ext (by rw [hσ'_j1]; dsimp only; omega)
            rw [hfin, Equiv.apply_symm_apply]
          refine ⟨xj1, hxj1_lt, ?_, ?_⟩
          · rw [hxj1_eq]; simp [ltP, not_lt_of_gt hj_lt_j1]
          · rw [hxj1_eq]; simp [ltP, not_lt_of_gt hj_lt_j1]
        · left; push Not at hhas_i; exact hhas_i
    unfold orbitPoly
    change (1 + Polynomial.X) *
        ((if σ ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ else 0) +
         (if σ' ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ' else 0)) =
      Polynomial.X *
        ((if σ ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ else 0) +
         (if σ' ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ' else 0)) +
      ((if σ ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ else 0) +
       (if σ' ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ' else 0))
    simp only [hi0, hi1, hi2, hi0', hi1', hi2', hN1, hN1', hA_iff, hB_iff]
    by_cases hA : σ ∈ NSet G0 α <;> by_cases hB : σ ∈ NSet G2 α <;> simp [hA, hB, pow_succ] <;> ring
  · have hpj_lt_pi : σ.symm j < σ.symm i := lt_of_le_of_ne (not_lt.mp hcase1) hpi_ne_pj.symm
    by_cases hcase2 : σ.symm i < σ.symm j1
    · -- **Case 2**: `p_j < p_i < p_{j+1}`.
      have hi0 : invTilde G0 σ = C := by
        rw [hinv_eval G0 σ hC0]; simp [hn0ij, hn0ij1', not_lt_of_gt hpj_lt]
      have hi1 : invTilde G1 σ = C + 1 := by
        rw [hinv_eval G1 σ hC1]; simp [h1ij, hn1ij1', hpj_lt_pi, not_lt_of_gt hpj_lt]
      have hi2 : invTilde G2 σ = C + 1 := by
        rw [hinv_eval G2 σ hC2]; simp [h2ij, hpj_lt_pi, not_lt_of_gt hcase2, not_lt_of_gt hpj_lt]
      have hi0' : invTilde G0 σ' = C + 1 := by
        rw [hinv_eval G0 σ' hC0']; simp [hn0ij, hn0ij1', h0jj1', hσ'_j, hσ'_j1, hpj_lt]
      have hi1' : invTilde G1 σ' = C + 1 := by
        rw [hinv_eval G1 σ' hC1']; simp [hn1ij1', h1jj1, hσ'_i, hσ'_j, hσ'_j1, hpj_lt, not_lt_of_gt hcase2]
      have hi2' : invTilde G2 σ' = C + 2 := by
        rw [hinv_eval G2 σ' hC2']; simp [h2ij1', h2jj1, hσ'_i, hσ'_j, hσ'_j1, hpj_lt, hpj_lt_pi, not_lt_of_gt hcase2]
      -- Split into Subcase 2a vs Subcase 2b depending on whether `i, j+1` share a block while `j` is earlier.
      by_cases h2b : ∃ t0 : Fin α.parts.length,
          α.blockStart t0.val ≤ (σ.symm i).val ∧ (σ.symm j1).val < α.blockEnd t0.val ∧
          (σ.symm j).val < α.blockStart t0.val
      · -- **Subcase 2b**: `j` in earlier block, `i` and `j+1` in same block `t0`.
        rcases h2b with ⟨t0, ht0_i, ht0_j1, ht0_j⟩
        have hN1 : σ ∈ NSet G1 α ↔ σ ∈ NSet G0 α := by
          refine hNSet_single G0 σ i j hij hagree_10 (fun t => ⟨?_, ?_⟩)
          · intro k hk ⟨h1, h2⟩
            have p_j := hseg_pos σ t k (by omega) j h1
            have p_i := hseg_pos σ t (k + 1) hk i h2
            have hbe := α.blockEnd_eq_add t.isLt
            by_cases htt : t.val < t0.val
            · have hmono : α.blockEnd t.val ≤ α.blockStart t0.val := α.blockStart_mono (Nat.succ_le_of_lt htt)
              omega
            · have hmono : α.blockStart t0.val ≤ α.blockStart t.val := α.blockStart_mono (by omega)
              omega
          · intro r hr0 hr hrb
            left; intro x hx hx_eq
            have p_i := hseg_pos σ t x (by omega) i hx_eq
            have p_j := hseg_pos σ t r hr j hrb
            have : (σ.symm j).val < (σ.symm i).val := hpj_lt_pi; omega
        have hN1' : σ' ∈ NSet G1 α ↔ σ ∈ NSet G2 α := by
          rw [← hB_iff]
          refine hNSet_single G2 σ' i j1 hi_lt_j1 hagree_12 (fun t => ⟨?_, ?_⟩)
          · intro k hk ⟨h1, h2⟩
            have p_j1 := hseg_pos σ' t k (by omega) j1 h1
            have p_i := hseg_pos σ' t (k + 1) hk i h2
            rw [hσ'_j1] at p_j1; rw [hσ'_i] at p_i
            have hbe := α.blockEnd_eq_add t.isLt
            by_cases htt : t.val < t0.val
            · have hmono : α.blockEnd t.val ≤ α.blockStart t0.val := α.blockStart_mono (Nat.succ_le_of_lt htt)
              omega
            · have hmono : α.blockStart t0.val ≤ α.blockStart t.val := α.blockStart_mono (by omega)
              omega
          · intro r hr0 hr hrb
            left; intro x hx hx_eq
            have p_i := hseg_pos σ' t x (by omega) i hx_eq
            have p_j1 := hseg_pos σ' t r hr j1 hrb
            rw [hσ'_i] at p_i; rw [hσ'_j1] at p_j1
            have : (σ.symm j).val < (σ.symm i).val := hpj_lt_pi; omega
        unfold orbitPoly
        change (1 + Polynomial.X) *
            ((if σ ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ else 0) +
             (if σ' ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ' else 0)) =
          Polynomial.X *
            ((if σ ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ else 0) +
             (if σ' ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ' else 0)) +
          ((if σ ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ else 0) +
           (if σ' ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ' else 0))
        simp only [hi0, hi1, hi2, hi0', hi1', hi2', hN1, hN1', hA_iff, hB_iff]
        by_cases hA : σ ∈ NSet G0 α <;> by_cases hB : σ ∈ NSet G2 α <;> simp [hA, hB, pow_succ] <;> ring
      · -- **Subcase 2a**: whenever `i` and `j+1` lie in the same block `t`, `j` also lies in `t`!
        push Not at h2b
        have hN1 : σ ∈ NSet G1 α ↔ σ ∈ NSet G2 α := by
          refine hNSet_single G2 σ i j1 hi_lt_j1 hagree_12 (fun t => ⟨?_, ?_⟩)
          · intro k hk ⟨h1, h2⟩
            have p1 := hseg_pos σ t k (by omega) j1 h1
            have p2 := hseg_pos σ t (k + 1) hk i h2
            have : (σ.symm i).val < (σ.symm j1).val := hcase2; omega
          · intro r hr0 hr hrb
            by_cases hhas_i : ∃ x : ℕ, ∃ hx : x < r, (segOfPerm α σ t)[x]'(by simp; omega) = i
            · right
              rcases hhas_i with ⟨xi, hxi, hxi_eq⟩
              have p_i := hseg_pos σ t xi (by omega) i hxi_eq
              have p_j1 := hseg_pos σ t r hr j1 hrb
              have hbe := α.blockEnd_eq_add t.isLt
              have hge_j : α.blockStart t.val ≤ (σ.symm j).val :=
                h2b t (by omega) (by omega)
              have hlt_j : (σ.symm j).val < (σ.symm j1).val := hpj_lt
              let xj : ℕ := (σ.symm j).val - α.blockStart t.val
              have hxj_lt : xj < r := by omega
              have hxj_eq : (segOfPerm α σ t)[xj]'(by simp; omega) = j := by
                rw [segOfPerm_getElem]
                have hfin : (⟨α.blockStart t.val + xj, by
                  have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = σ.symm j :=
                  Fin.ext (by dsimp only; omega)
                rw [hfin, Equiv.apply_symm_apply]
              refine ⟨xj, hxj_lt, ?_, ?_⟩
              · rw [hxj_eq]; simp [ltP, h1jj1]
              · rw [hxj_eq]; simp [ltP, h2jj1]
            · left; push Not at hhas_i; exact hhas_i
        have hN1' : σ' ∈ NSet G1 α ↔ σ ∈ NSet G0 α := by
          rw [← hA_iff]
          refine hNSet_single G0 σ' i j hij hagree_10 (fun t => ⟨?_, ?_⟩)
          · intro k hk ⟨h1, h2⟩
            have p1 := hseg_pos σ' t k (by omega) j h1
            have p2 := hseg_pos σ' t (k + 1) hk i h2
            rw [hσ'_j] at p1; rw [hσ'_i] at p2
            have : (σ.symm i).val < (σ.symm j1).val := hcase2; omega
          · intro r hr0 hr hrb
            by_cases hhas_i : ∃ x : ℕ, ∃ hx : x < r, (segOfPerm α σ' t)[x]'(by simp; omega) = i
            · right
              rcases hhas_i with ⟨xi, hxi, hxi_eq⟩
              have p_i := hseg_pos σ' t xi (by omega) i hxi_eq
              have p_j := hseg_pos σ' t r hr j hrb
              rw [hσ'_i] at p_i; rw [hσ'_j] at p_j
              have hbe := α.blockEnd_eq_add t.isLt
              have hge_j : α.blockStart t.val ≤ (σ.symm j).val :=
                h2b t (by omega) (by omega)
              have hlt_j : (σ.symm j).val < (σ.symm j1).val := hpj_lt
              let xj1 : ℕ := (σ.symm j).val - α.blockStart t.val
              have hxj1_lt : xj1 < r := by omega
              have hxj1_eq : (segOfPerm α σ' t)[xj1]'(by simp; omega) = j1 := by
                rw [segOfPerm_getElem]
                have hfin : (⟨α.blockStart t.val + xj1, by
                  have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = σ'.symm j1 :=
                  Fin.ext (by rw [hσ'_j1]; dsimp only; omega)
                rw [hfin, Equiv.apply_symm_apply]
              refine ⟨xj1, hxj1_lt, ?_, ?_⟩
              · rw [hxj1_eq]; simp [ltP, not_lt_of_gt hj_lt_j1]
              · rw [hxj1_eq]; simp [ltP, not_lt_of_gt hj_lt_j1]
            · left; push Not at hhas_i; exact hhas_i
        unfold orbitPoly
        change (1 + Polynomial.X) *
            ((if σ ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ else 0) +
             (if σ' ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ' else 0)) =
          Polynomial.X *
            ((if σ ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ else 0) +
             (if σ' ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ' else 0)) +
          ((if σ ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ else 0) +
           (if σ' ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ' else 0))
        simp only [hi0, hi1, hi2, hi0', hi1', hi2', hN1, hN1', hA_iff, hB_iff]
        by_cases hA : σ ∈ NSet G0 α <;> by_cases hB : σ ∈ NSet G2 α <;> simp [hA, hB, pow_succ] <;> ring
    · -- **Case 3**: `p_j < p_{j+1} < p_i`.
      have hpj1_lt_pi : σ.symm j1 < σ.symm i := lt_of_le_of_ne (not_lt.mp hcase2) hpi_ne_pj1.symm
      have hi0 : invTilde G0 σ = C := by
        rw [hinv_eval G0 σ hC0]; simp [hn0ij, hn0ij1', not_lt_of_gt hpj_lt]
      have hi1 : invTilde G1 σ = C + 1 := by
        rw [hinv_eval G1 σ hC1]; simp [h1ij, hn1ij1', hpj_lt_pi, not_lt_of_gt hpj_lt]
      have hi2 : invTilde G2 σ = C + 2 := by
        rw [hinv_eval G2 σ hC2]; simp [h2ij, h2ij1', hpj_lt_pi, hpj1_lt_pi, not_lt_of_gt hpj_lt]
      have hi0' : invTilde G0 σ' = C + 1 := by
        rw [hinv_eval G0 σ' hC0']; simp [hn0ij, hn0ij1', h0jj1', hσ'_j, hσ'_j1, hpj_lt]
      have hi1' : invTilde G1 σ' = C + 2 := by
        rw [hinv_eval G1 σ' hC1']; simp [h1ij, hn1ij1', h1jj1, hσ'_i, hσ'_j, hσ'_j1, hpj_lt, hpj1_lt_pi]
      have hi2' : invTilde G2 σ' = C + 3 := by
        rw [hinv_eval G2 σ' hC2']; simp [h2ij, h2ij1', h2jj1, hσ'_i, hσ'_j, hσ'_j1, hpj_lt, hpj_lt_pi, hpj1_lt_pi]
      have hN1 : σ ∈ NSet G1 α ↔ σ ∈ NSet G0 α := by
        refine hNSet_single G0 σ i j hij hagree_10 (fun t => ⟨?_, ?_⟩)
        · intro k hk ⟨h1, h2⟩
          have p_j := hseg_pos σ t k (by omega) j h1
          have p_i := hseg_pos σ t (k + 1) hk i h2
          have : (σ.symm j).val < (σ.symm j1).val := hpj_lt
          have : (σ.symm j1).val < (σ.symm i).val := hpj1_lt_pi; omega
        · intro r hr0 hr hrb
          left; intro x hx hx_eq
          have p_i := hseg_pos σ t x (by omega) i hx_eq
          have p_j := hseg_pos σ t r hr j hrb
          have : (σ.symm j).val < (σ.symm i).val := hpj_lt_pi; omega
      have hN1' : σ' ∈ NSet G1 α ↔ σ ∈ NSet G2 α := by
        rw [← hB_iff]
        refine hNSet_single G2 σ' i j1 hi_lt_j1 hagree_12 (fun t => ⟨?_, ?_⟩)
        · intro k hk ⟨h1, h2⟩
          have p_j1 := hseg_pos σ' t k (by omega) j1 h1
          have p_i := hseg_pos σ' t (k + 1) hk i h2
          rw [hσ'_j1] at p_j1; rw [hσ'_i] at p_i
          have : (σ.symm j).val < (σ.symm j1).val := hpj_lt
          have : (σ.symm j1).val < (σ.symm i).val := hpj1_lt_pi; omega
        · intro r hr0 hr hrb
          left; intro x hx hx_eq
          have p_i := hseg_pos σ' t x (by omega) i hx_eq
          have p_j1 := hseg_pos σ' t r hr j1 hrb
          rw [hσ'_i] at p_i; rw [hσ'_j1] at p_j1
          have : (σ.symm j).val < (σ.symm i).val := hpj_lt_pi; omega
      unfold orbitPoly
      change (1 + Polynomial.X) *
          ((if σ ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ else 0) +
           (if σ' ∈ NSet G1 α then Polynomial.X ^ invTilde G1 σ' else 0)) =
        Polynomial.X *
          ((if σ ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ else 0) +
           (if σ' ∈ NSet G0 α then Polynomial.X ^ invTilde G0 σ' else 0)) +
        ((if σ ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ else 0) +
         (if σ' ∈ NSet G2 α then Polynomial.X ^ invTilde G2 σ' else 0))
      simp only [hi0, hi1, hi2, hi0', hi1', hi2', hN1, hN1', hA_iff, hB_iff]
      by_cases hA : σ ∈ NSet G0 α <;> by_cases hB : σ ∈ NSet G2 α <;> simp [hA, hB, pow_succ] <;> ring

lemma NPoly_eq_sum_orbitPoly {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (j : Fin n) (hj : j.val + 1 < n) :
    NPoly G α =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.symm j < σ.symm ⟨j.val + 1, hj⟩),
        orbitPoly G α j hj σ := by
  let j1 : Fin n := ⟨j.val + 1, hj⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap j j1
  set H := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.symm j < σ.symm j1)
  set H' := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ σ.symm j < σ.symm j1)
  have hN : NPoly G α = ∑ σ : Equiv.Perm (Fin n),
      if σ ∈ NSet G α then (Polynomial.X : Polynomial ℤ) ^ invTilde G σ else 0 := by
    unfold NPoly; rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hN, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) => σ.symm j < σ.symm j1)]
  have hbij : ∑ σ ∈ H', (if σ ∈ NSet G α then (Polynomial.X : Polynomial ℤ) ^ invTilde G σ else 0) =
      ∑ σ ∈ H, (if s * σ ∈ NSet G α then (Polynomial.X : Polynomial ℤ) ^ invTilde G (s * σ) else 0) := by
    symm
    refine Finset.sum_bij (fun σ _ => s * σ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro σ hσ
      simp only [H, H', Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have h1 : (s * σ).symm j = σ.symm j1 := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [s]
      have h2 : (s * σ).symm j1 = σ.symm j := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [s]
      rw [h1, h2]; exact not_lt_of_gt hσ
    · intro σ1 _ σ2 _ heq; exact mul_left_cancel heq
    · intro σ hσ
      simp only [H', Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hne : σ.symm j ≠ σ.symm j1 := fun h => by
        have := congrArg Fin.val (σ.symm.injective h); dsimp [j1] at this; omega
      have hgt : σ.symm j1 < σ.symm j := lt_of_le_of_ne (not_lt.mp hσ) hne.symm
      refine ⟨s * σ, ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (s * σ).symm j = σ.symm j1 := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [s]
      have h2 : (s * σ).symm j1 = σ.symm j := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [s]
      rw [h1, h2]; exact hgt
  rw [hbij, ← Finset.sum_add_distrib]
  rfl

/-- **Theorem 4(a) / Proposition 4.1 (General Type 1 modular law)**:
for every general Type 1 triple `(G0, G1, G2)` on `Fin n` and every composition `α`,
`(1 + q) N_{G1, α}(q) = q N_{G0, α}(q) + N_{G2, α}(q)`. -/
theorem type1_modular_law {n : ℕ} {G0 G1 G2 : LabelledGraph n}
    [DecidableRel G0.Adj] [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    {i j : Fin n} {hj : j.val + 1 < n}
    (ht : IsGeneralType1Triple G0 G1 G2 i j hj)
    (α : Composition n) :
    (1 + Polynomial.X) * NPoly G1 α = Polynomial.X * NPoly G0 α + NPoly G2 α := by
  rw [NPoly_eq_sum_orbitPoly G1 α j hj, NPoly_eq_sum_orbitPoly G0 α j hj,
      NPoly_eq_sum_orbitPoly G2 α j hj, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  exact type1_modular_orbit ht α σ

/-! ## Lemma 4.2: Blockwise Decomposition and Flip Identity on Dyck Graphs -/

/-- The unique block index `t : Fin α.parts.length` containing position `p : Fin n`. -/
def blockOf {n : ℕ} (α : Composition n) (p : Fin n) : Fin α.parts.length :=
  Classical.choose (α.exists_unique_block p.isLt)

lemma blockOf_spec {n : ℕ} (α : Composition n) (p : Fin n) :
    α.blockStart (blockOf α p).val ≤ p.val ∧ p.val < α.blockEnd (blockOf α p).val :=
  (Classical.choose_spec (α.exists_unique_block p.isLt)).1

lemma blockOf_eq_iff {n : ℕ} (α : Composition n) (p : Fin n) (t : Fin α.parts.length) :
    blockOf α p = t ↔ α.blockStart t.val ≤ p.val ∧ p.val < α.blockEnd t.val := by
  constructor
  · rintro rfl; exact blockOf_spec α p
  · intro ht; exact ((Classical.choose_spec (α.exists_unique_block p.isLt)).2 t ht).symm

lemma blockOf_mono {n : ℕ} (α : Composition n) {p q : Fin n} (hpq : p ≤ q) :
    blockOf α p ≤ blockOf α q := by
  by_contra hlt
  have hgt : blockOf α q < blockOf α p := not_le.mp hlt
  have h1 := blockOf_spec α p
  have h2 := blockOf_spec α q
  have h3 : α.blockEnd (blockOf α q).val ≤ α.blockStart (blockOf α p).val :=
    α.blockStart_mono (Nat.succ_le_of_lt hgt)
  have : p.val ≤ q.val := hpq
  omega

/-- The set of vertex-to-block assignments `g : Fin n → Fin α.parts.length` whose fibers have
sizes `α.parts[t]`. -/
def validAssign {n : ℕ} (α : Composition n) : Finset (Fin n → Fin α.parts.length) :=
  Finset.univ.filter (fun g => ∀ t : Fin α.parts.length,
    (Finset.univ.filter (fun v : Fin n => g v = t)).card = α.parts[t.val])

/-- The `t`-th vertex block `{v : Fin n | g v = t}` of an assignment `g`. -/
def blockSet {n : ℕ} {α : Composition n} (g : Fin n → Fin α.parts.length) (t : Fin α.parts.length) :
    Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => g v = t)

lemma mem_validAssign_iff {n : ℕ} {α : Composition n} {g : Fin n → Fin α.parts.length} :
    g ∈ validAssign α ↔ ∀ t : Fin α.parts.length, (blockSet g t).card = α.parts[t.val] := by
  simp [validAssign, blockSet]

/-- Number of cross-block inversions `cross_G(S_1, ..., S_k)`: edges `(u, v) ∈ E(G)` with `u < v`
such that `v` lies in an earlier block than `u` (`g v < g u`). -/
def crossCount {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] {k : ℕ} (g : Fin n → Fin k) : ℕ :=
  ((edgeSet G).filter (fun p => g p.2 < g p.1)).card

lemma blockSet_card_assignOf {n : ℕ} (α : Composition n) (σ : Equiv.Perm (Fin n))
    (t : Fin α.parts.length) :
    (blockSet (fun v => blockOf α (σ.symm v)) t).card = α.parts[t.val] := by
  trans (Finset.univ : Finset (Fin α.parts[t.val])).card
  · symm
    refine Finset.card_bij
      (fun j _ => σ ⟨α.blockStart t.val + j.val, by
        have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩)
      ?_ ?_ ?_
    · intro j _
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      rw [blockOf_eq_iff]
      have := α.blockEnd_eq_add t.isLt
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · intro j1 _ j2 _ heq
      have h1 := congrArg Fin.val (σ.injective heq); dsimp only at h1; exact Fin.ext (by omega)
    · intro v hv
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hspec := (blockOf_eq_iff α (σ.symm v) t).mp hv
      have hbe := α.blockEnd_eq_add t.isLt
      refine ⟨⟨(σ.symm v).val - α.blockStart t.val, by omega⟩, Finset.mem_univ _, ?_⟩
      have hfin : (⟨α.blockStart t.val + ((σ.symm v).val - α.blockStart t.val), by
        have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = σ.symm v := Fin.ext (by dsimp only; omega)
      rw [hfin, Equiv.apply_symm_apply]
  · simp

/-- Combine a valid block assignment `g` and intra-block permutations `π_t` into a permutation of `Fin n`. -/
def gluePerm {n : ℕ} {α : Composition n} {g : Fin n → Fin α.parts.length}
    (hg : g ∈ validAssign α) (π : ∀ t : Fin α.parts.length, Equiv.Perm (Fin α.parts[t.val])) :
    Equiv.Perm (Fin n) :=
  let e (t : Fin α.parts.length) : Fin α.parts[t.val] ↪o Fin n :=
    (blockSet g t).orderEmbOfFin ((mem_validAssign_iff.mp hg) t)
  let eIso (t : Fin α.parts.length) : Fin α.parts[t.val] ≃o blockSet g t :=
    (blockSet g t).orderIsoOfFin ((mem_validAssign_iff.mp hg) t)
  { toFun := fun p =>
      let t := blockOf α p
      have hspec : α.blockStart t.val ≤ p.val ∧ p.val < α.blockEnd t.val := blockOf_spec α p
      have hbe := α.blockEnd_eq_add t.isLt
      e t (π t ⟨p.val - α.blockStart t.val, by omega⟩)
    invFun := fun v =>
      let t := g v
      have hv : v ∈ blockSet g t := by simp [blockSet, t]
      let j := (π t).symm ((eIso t).symm ⟨v, hv⟩)
      ⟨α.blockStart t.val + j.val, by
        have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩
    left_inv := fun p => by
      dsimp only
      set t := blockOf α p
      have hspec : α.blockStart t.val ≤ p.val ∧ p.val < α.blockEnd t.val := blockOf_spec α p
      have hbe := α.blockEnd_eq_add t.isLt
      set j : Fin α.parts[t.val] := ⟨p.val - α.blockStart t.val, by omega⟩
      have hmem : e t (π t j) ∈ blockSet g t := Finset.orderEmbOfFin_mem _ _ _
      have hgt : g (e t (π t j)) = t := (Finset.mem_filter.mp hmem).2
      ext
      dsimp only
      have hsub : ∀ (t' : Fin α.parts.length) (ht' : t' = t)
          (hmem' : e t (π t j) ∈ blockSet g t'),
          α.blockStart t'.val + ((π t').symm ((eIso t').symm ⟨e t (π t j), hmem'⟩)).val = p.val := by
        rintro _ rfl hmem'
        have heq : (⟨e t (π t j), hmem'⟩ : blockSet g t) = eIso t (π t j) := rfl
        rw [heq, OrderIso.symm_apply_apply, Equiv.symm_apply_apply]
        dsimp [j]; omega
      exact hsub (g (e t (π t j))) hgt _
    right_inv := fun v => by
      dsimp only
      set t := g v
      have hv : v ∈ blockSet g t := by simp [blockSet, t]
      set j := (π t).symm ((eIso t).symm ⟨v, hv⟩)
      set p : Fin n := ⟨α.blockStart t.val + j.val, by
        have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩
      have hbp : blockOf α p = t := by
        rw [blockOf_eq_iff]; have := α.blockEnd_eq_add t.isLt
        exact ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩
      have hsub : ∀ (t' : Fin α.parts.length) (ht' : t' = t)
          (hj' : p.val - α.blockStart t'.val < α.parts[t'.val]),
          e t' (π t' ⟨p.val - α.blockStart t'.val, hj'⟩) = v := by
        rintro _ rfl hj'
        have hfin : (⟨p.val - α.blockStart t.val, hj'⟩ : Fin α.parts[t.val]) = j :=
          Fin.ext (by dsimp [p]; omega)
        rw [hfin]
        dsimp [j]
        rw [Equiv.apply_symm_apply]
        exact congrArg Subtype.val ((eIso t).apply_symm_apply ⟨v, hv⟩)
      exact hsub (blockOf α p) hbp _ }

lemma gluePerm_seg {n : ℕ} {α : Composition n} {g : Fin n → Fin α.parts.length}
    (hg : g ∈ validAssign α) (π : ∀ t : Fin α.parts.length, Equiv.Perm (Fin α.parts[t.val]))
    (t : Fin α.parts.length) (k : ℕ) (hk : k < α.parts[t.val]) :
    (segOfPerm α (gluePerm hg π) t)[k]'(by simp [hk]) =
      (blockSet g t).orderEmbOfFin ((mem_validAssign_iff.mp hg) t) (π t ⟨k, hk⟩) := by
  rw [segOfPerm_getElem]
  dsimp only [gluePerm, Equiv.coe_fn_mk]
  set p : Fin n := ⟨α.blockStart t.val + k, by
    have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩
  have hbp : blockOf α p = t := by
    rw [blockOf_eq_iff]; have := α.blockEnd_eq_add t.isLt
    exact ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩
  have hsub : ∀ (t' : Fin α.parts.length) (ht' : t' = t) (hk' : p.val - α.blockStart t'.val < α.parts[t'.val]),
      (blockSet g t').orderEmbOfFin ((mem_validAssign_iff.mp hg) t') (π t' ⟨p.val - α.blockStart t'.val, hk'⟩) =
      (blockSet g t).orderEmbOfFin ((mem_validAssign_iff.mp hg) t) (π t ⟨k, hk⟩) := by
    rintro _ rfl hk'
    congr 2; exact Fin.ext (by dsimp [p]; omega)
  exact hsub (blockOf α p) hbp _

lemma gluePerm_blockOf_symm {n : ℕ} {α : Composition n} {g : Fin n → Fin α.parts.length}
    (hg : g ∈ validAssign α) (π : ∀ t : Fin α.parts.length, Equiv.Perm (Fin α.parts[t.val]))
    (v : Fin n) :
    blockOf α ((gluePerm hg π).symm v) = g v := by
  rw [blockOf_eq_iff]
  dsimp only [gluePerm, Equiv.coe_fn_symm_mk]
  have hbe := α.blockEnd_eq_add (g v).isLt
  have hj := ((π (g v)).symm (((blockSet g (g v)).orderIsoOfFin ((mem_validAssign_iff.mp hg) (g v))).symm
    ⟨v, by simp [blockSet]⟩)).isLt
  exact ⟨by omega, by omega⟩

lemma gluePerm_mem_NSet_iff {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {α : Composition n} {g : Fin n → Fin α.parts.length} (hg : g ∈ validAssign α)
    (π : ∀ t : Fin α.parts.length, Equiv.Perm (Fin α.parts[t.val])) :
    gluePerm hg π ∈ NSet G α ↔
      ∀ t : Fin α.parts.length,
        @Membership.mem (Equiv.Perm (Fin α.parts[t.val])) (Finset (Equiv.Perm (Fin α.parts[t.val])))
          (@SetLike.instMembership _ _ Finset.instSetLike)
          (NSet (inducedGraph G (blockSet g t) ((mem_validAssign_iff.mp hg) t))
            (Composition.single (α.pos α.parts[t.val] (List.getElem_mem t.isLt))))
          (π t) := by
  simp only [mem_NSet_iff]
  apply forall_congr'
  intro t
  set m := α.parts[t.val]
  have hm_pos : 0 < m := α.pos m (List.getElem_mem t.isLt)
  set H := inducedGraph G (blockSet g t) ((mem_validAssign_iff.mp hg) t)
  set e := (blockSet g t).orderEmbOfFin ((mem_validAssign_iff.mp hg) t)
  have hltP_iff : ∀ a b : Fin m, ltP H a b ↔ ltP G (e a) (e b) := by
    intro a b; simp [ltP, H, inducedGraph, e]
  have hsingle : (∀ u : Fin (Composition.single hm_pos).parts.length,
      IsAdmissibleSeg H (segOfPerm (Composition.single hm_pos) (π t) u)) ↔
      IsAdmissibleSeg H (segOfPerm (Composition.single hm_pos) (π t) ⟨0, by simp [Composition.single]⟩) := by
    constructor
    · intro h; exact h ⟨0, by simp [Composition.single]⟩
    · intro h u
      have hu0 : u = ⟨0, by simp [Composition.single]⟩ := by
        ext; have := u.isLt; simp [Composition.single] at this; omega
      rw [hu0]; exact h
  rw [hsingle]
  have hget1 : ∀ (k : ℕ) (hk : k < m),
      (segOfPerm α (gluePerm hg π) t)[k]'(by simp [m, hk]) = e (π t ⟨k, hk⟩) :=
    fun k hk => gluePerm_seg hg π t k hk
  have hget2 : ∀ (k : ℕ) (hk : k < m),
      (segOfPerm (Composition.single hm_pos) (π t) ⟨0, by simp [Composition.single]⟩)[k]'(by simp [Composition.single, hk]) =
        π t ⟨k, hk⟩ := by
    intro k hk; rw [segOfPerm_getElem]; congr 1; ext; simp [Composition.single, Composition.blockStart]
  have hlen1 : (segOfPerm α (gluePerm hg π) t).length = m := segOfPerm_length α _ t
  have hlen2 : (segOfPerm (Composition.single hm_pos) (π t) ⟨0, by simp [Composition.single]⟩).length = m := by
    simp [Composition.single]
  unfold IsAdmissibleSeg
  simp only [hlen1, hlen2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun r hr0 hr hall => ?_⟩
    · rw [hget2 (k + 1) hk, hget2 k (by omega), hltP_iff, ← hget1 (k + 1) hk, ← hget1 k (by omega)]
      exact h1 k hk
    · apply h2 r hr0 hr; intro x hx
      rw [hget1 x (by omega), hget1 r hr, ← hltP_iff, ← hget2 x (by omega), ← hget2 r hr]
      exact hall x hx
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun r hr0 hr hall => ?_⟩
    · rw [hget1 (k + 1) hk, hget1 k (by omega), ← hltP_iff, ← hget2 (k + 1) hk, ← hget2 k (by omega)]
      exact h1 k hk
    · apply h2 r hr0 hr; intro x hx
      rw [hget2 x (by omega), hget2 r hr, hltP_iff, ← hget1 x (by omega), ← hget1 r hr]
      exact hall x hx

lemma gluePerm_invTilde {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {α : Composition n} {g : Fin n → Fin α.parts.length} (hg : g ∈ validAssign α)
    (π : ∀ t : Fin α.parts.length, Equiv.Perm (Fin α.parts[t.val])) :
    invTilde G (gluePerm hg π) =
      crossCount G g +
      ∑ t : Fin α.parts.length,
        invTilde (inducedGraph G (blockSet g t) ((mem_validAssign_iff.mp hg) t)) (π t) := by
  set σ := gluePerm hg π
  have hlt_symm : ∀ u v : Fin n, g u < g v → σ.symm u < σ.symm v := by
    intro u v hguv
    have hbu : blockOf α (σ.symm u) = g u := gluePerm_blockOf_symm hg π u
    have hbv : blockOf α (σ.symm v) = g v := gluePerm_blockOf_symm hg π v
    have h1 := blockOf_spec α (σ.symm u)
    have h2 := blockOf_spec α (σ.symm v)
    rw [hbu] at h1; rw [hbv] at h2
    have h3 : α.blockEnd (g u).val ≤ α.blockStart (g v).val :=
      α.blockStart_mono (Nat.succ_le_of_lt hguv)
    show (σ.symm u).val < (σ.symm v).val; omega
  have hpart : invTilde G σ =
      ((invSetTilde G σ).filter (fun p => g p.1 ≠ g p.2)).card +
      ((invSetTilde G σ).filter (fun p => g p.1 = g p.2)).card := by
    unfold invTilde
    have h := (Finset.card_filter_add_card_filter_not (s := invSetTilde G σ) (p := fun p => g p.1 ≠ g p.2)).symm
    simpa [not_not] using h
  have hcross : ((invSetTilde G σ).filter (fun p => g p.1 ≠ g p.2)).card = crossCount G g := by
    unfold crossCount
    congr 1
    ext ⟨u, v⟩
    simp only [invSetTilde, Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, hinv⟩, hne⟩
      refine ⟨he, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (hlt_symm u v hlt) (not_lt_of_gt hinv)
      · exact hgt
    · rintro ⟨he, hgt⟩
      exact ⟨⟨he, hlt_symm v u hgt⟩, ne_of_gt hgt⟩
  have hintra : ((invSetTilde G σ).filter (fun p => g p.1 = g p.2)).card =
      ∑ t : Fin α.parts.length,
        invTilde (inducedGraph G (blockSet g t) ((mem_validAssign_iff.mp hg) t)) (π t) := by
    have hfib : ((invSetTilde G σ).filter (fun p => g p.1 = g p.2)).card =
        ∑ t : Fin α.parts.length, ((invSetTilde G σ).filter (fun p => g p.1 = t ∧ g p.2 = t)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h, heq⟩ => ⟨g u, h, rfl, heq.symm⟩, fun ⟨t, h, h1, h2⟩ => ⟨h, h1.trans h2.symm⟩⟩
      · intro t1 _ t2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro t _
    set e := (blockSet g t).orderEmbOfFin ((mem_validAssign_iff.mp hg) t)
    set H := inducedGraph G (blockSet g t) ((mem_validAssign_iff.mp hg) t)
    have hsymm_e : ∀ a : Fin α.parts[t.val],
        (σ.symm (e a)).val = α.blockStart t.val + ((π t).symm a).val := by
      intro a
      dsimp only [σ, gluePerm, Equiv.coe_fn_symm_mk]
      have hmem : e a ∈ blockSet g t := Finset.orderEmbOfFin_mem _ _ a
      have hgt : g (e a) = t := (Finset.mem_filter.mp hmem).2
      have hsub : ∀ (t' : Fin α.parts.length) (ht' : t' = t) (hmem' : e a ∈ blockSet g t'),
          α.blockStart t'.val + ((π t').symm (((blockSet g t').orderIsoOfFin ((mem_validAssign_iff.mp hg) t')).symm ⟨e a, hmem'⟩)).val =
          α.blockStart t.val + ((π t).symm a).val := by
        intro t' ht' hmem'
        subst ht'
        have heq : (⟨e a, hmem'⟩ : blockSet g t') = (blockSet g t').orderIsoOfFin ((mem_validAssign_iff.mp hg) t') a := rfl
        rw [heq, OrderIso.symm_apply_apply]
      exact hsub (g (e a)) hgt _
    unfold invTilde
    symm
    refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [invSetTilde, Finset.mem_filter, mem_edgeSet] at hab ⊢
      have hadj : G.Adj (e a) (e b) := hab.1.2
      have ha_mem : e a ∈ blockSet g t := Finset.orderEmbOfFin_mem _ _ a
      have hb_mem : e b ∈ blockSet g t := Finset.orderEmbOfFin_mem _ _ b
      refine ⟨⟨⟨e.strictMono hab.1.1, hadj⟩, ?_⟩,
        (Finset.mem_filter.mp ha_mem).2, (Finset.mem_filter.mp hb_mem).2⟩
      rw [Fin.lt_def, hsymm_e b, hsymm_e a]
      have : ((π t).symm b).val < ((π t).symm a).val := hab.2; omega
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (e.injective heq.1) (e.injective heq.2)
    · intro ⟨u, v⟩ huv
      simp only [invSetTilde, Finset.mem_filter, mem_edgeSet] at huv
      have hu_mem : u ∈ blockSet g t := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩
      have hv_mem : v ∈ blockSet g t := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩
      let eIso := (blockSet g t).orderIsoOfFin ((mem_validAssign_iff.mp hg) t)
      let a := eIso.symm ⟨u, hu_mem⟩
      let b := eIso.symm ⟨v, hv_mem⟩
      have hea : e a = u := congrArg Subtype.val (eIso.apply_symm_apply ⟨u, hu_mem⟩)
      have heb : e b = v := congrArg Subtype.val (eIso.apply_symm_apply ⟨v, hv_mem⟩)
      refine ⟨(a, b), ?_, Prod.ext hea heb⟩
      simp only [invSetTilde, Finset.mem_filter, mem_edgeSet]
      refine ⟨⟨e.lt_iff_lt.mp (by rw [hea, heb]; exact huv.1.1.1),
        by show G.Adj (e a) (e b); rw [hea, heb]; exact huv.1.1.2⟩, ?_⟩
      have hlt : (σ.symm (e b)).val < (σ.symm (e a)).val := by rw [hea, heb]; exact huv.1.2
      rw [hsymm_e b, hsymm_e a] at hlt
      show ((π t).symm b).val < ((π t).symm a).val; omega
  rw [hpart, hcross, hintra]

/-- **Lemma 4.2(a) (Blockwise decomposition, Eq. (4.4))**:
for any labelled graph `G` and any composition `α`,
`N_{G, α}(q) = ∑_{g ∈ validAssign α} q^{cross_G(g)} ∏_t N_{G|_{S_t}, (α_t)}(q)`. -/
theorem blockwise_decomp {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    NPoly G α =
      ∑ g : { g : Fin n → Fin α.parts.length // g ∈ validAssign α },
        (Polynomial.X : Polynomial ℤ) ^ (crossCount G g.1) *
          ∏ t : Fin α.parts.length,
            NPoly (inducedGraph G (blockSet g.1 t) ((mem_validAssign_iff.mp g.2) t))
              (Composition.single (α.pos α.parts[t.val] (List.getElem_mem t.isLt))) := by
  let SubN (g : { g : Fin n → Fin α.parts.length // g ∈ validAssign α })
      (t : Fin α.parts.length) :=
    ↥(NSet (inducedGraph G (blockSet g.1 t) ((mem_validAssign_iff.mp g.2) t))
      (Composition.single (α.pos α.parts[t.val] (List.getElem_mem t.isLt))))
  have hprod : ∀ g : { g : Fin n → Fin α.parts.length // g ∈ validAssign α },
      (Polynomial.X : Polynomial ℤ) ^ (crossCount G g.1) *
        ∏ t : Fin α.parts.length,
          NPoly (inducedGraph G (blockSet g.1 t) ((mem_validAssign_iff.mp g.2) t))
            (Composition.single (α.pos α.parts[t.val] (List.getElem_mem t.isLt))) =
      ∑ π : (∀ t : Fin α.parts.length, SubN g t),
        (Polynomial.X : Polynomial ℤ) ^ (invTilde G (gluePerm g.2 (fun t => (π t).1))) := by
    intro g
    have hfac : ∀ t : Fin α.parts.length,
        NPoly (inducedGraph G (blockSet g.1 t) ((mem_validAssign_iff.mp g.2) t))
          (Composition.single (α.pos α.parts[t.val] (List.getElem_mem t.isLt))) =
        ∑ ρ : SubN g t,
          (Polynomial.X : Polynomial ℤ) ^
            invTilde (inducedGraph G (blockSet g.1 t) ((mem_validAssign_iff.mp g.2) t)) ρ.1 := by
      intro t
      unfold NPoly
      exact (Finset.sum_coe_sort _ _).symm
    simp_rw [hfac]
    rw [Fintype.prod_sum (f := fun (t : Fin α.parts.length) (ρ : SubN g t) =>
      (Polynomial.X : Polynomial ℤ) ^
        invTilde (inducedGraph G (blockSet g.1 t) ((mem_validAssign_iff.mp g.2) t)) ρ.1),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [gluePerm_invTilde G g.2 (fun t => (π t).1), pow_add, Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  trans (∑ x : Σ g : { g : Fin n → Fin α.parts.length // g ∈ validAssign α },
      (∀ t : Fin α.parts.length, SubN g t),
      (Polynomial.X : Polynomial ℤ) ^ (invTilde G (gluePerm x.1.2 (fun t => (x.2 t).1))))
  swap
  · exact Fintype.sum_sigma _
  unfold NPoly
  symm
  refine Finset.sum_bij
    (fun x _ => gluePerm x.1.2 (fun t => (x.2 t).1))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨g, π⟩ _
    rw [gluePerm_mem_NSet_iff]
    exact fun t => (π t).2
  · intro ⟨⟨g1, hg1⟩, π1⟩ _ ⟨⟨g2, hg2⟩, π2⟩ _ heq
    have hg_eq : g1 = g2 := by
      funext v
      have h1 := gluePerm_blockOf_symm hg1 (fun t => (π1 t).1) v
      have h2 := gluePerm_blockOf_symm hg2 (fun t => (π2 t).1) v
      rw [← h1, heq, h2]
    subst hg_eq
    have hπ_eq : π1 = π2 := by
      funext t; apply Subtype.ext; ext j
      have hs1 := gluePerm_seg hg1 (fun t => (π1 t).1) t j.val j.isLt
      have hs2 := gluePerm_seg hg1 (fun t => (π2 t).1) t j.val j.isLt
      have hseg : segOfPerm α (gluePerm hg1 (fun t => (π1 t).1)) t =
          segOfPerm α (gluePerm hg1 (fun t => (π2 t).1)) t :=
        congrArg (fun σ => segOfPerm α σ t) heq
      have hget : (segOfPerm α (gluePerm hg1 (fun t => (π1 t).1)) t)[j.val]'(by rw [segOfPerm_length]; exact j.isLt) =
          (segOfPerm α (gluePerm hg1 (fun t => (π2 t).1)) t)[j.val]'(by rw [segOfPerm_length]; exact j.isLt) := by
        simp [hseg]
      exact congrArg Fin.val (((blockSet g1 t).orderEmbOfFin ((mem_validAssign_iff.mp hg1) t)).injective ((hs1.symm.trans hget).trans hs2))
    subst hπ_eq; rfl
  · intro σ hσ
    let g : Fin n → Fin α.parts.length := fun v => blockOf α (σ.symm v)
    have hg : g ∈ validAssign α := mem_validAssign_iff.mpr (blockSet_card_assignOf α σ)
    let eIso (t : Fin α.parts.length) := (blockSet g t).orderIsoOfFin ((mem_validAssign_iff.mp hg) t)
    let π0 (t : Fin α.parts.length) : Equiv.Perm (Fin α.parts[t.val]) :=
      { toFun := fun j =>
          let v := σ ⟨α.blockStart t.val + j.val, by
            have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩
          (eIso t).symm ⟨v, by
            simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, g, v, Equiv.symm_apply_apply]
            rw [blockOf_eq_iff]; have := α.blockEnd_eq_add t.isLt
            exact ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
        invFun := fun a =>
          let v := (eIso t a).1
          have hspec := (blockOf_eq_iff α (σ.symm v) t).mp (Finset.mem_filter.mp (eIso t a).2).2
          have hbe := α.blockEnd_eq_add t.isLt
          ⟨(σ.symm v).val - α.blockStart t.val, by omega⟩
        left_inv := fun j => by
          ext; dsimp only
          simp only [OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
          omega
        right_inv := fun a => by
          apply (eIso t).injective; apply Subtype.ext; dsimp only
          have hspec := (blockOf_eq_iff α (σ.symm (eIso t a).1) t).mp (Finset.mem_filter.mp (eIso t a).2).2
          simp only [OrderIso.apply_symm_apply]
          have hfin : (⟨α.blockStart t.val + ((σ.symm (eIso t a).1).val - α.blockStart t.val), by
            have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = σ.symm (eIso t a).1 :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, Equiv.apply_symm_apply] }
    have hglue : gluePerm hg π0 = σ := by
      ext p
      set t := blockOf α p
      have hspec : α.blockStart t.val ≤ p.val ∧ p.val < α.blockEnd t.val := blockOf_spec α p
      have hbe := α.blockEnd_eq_add t.isLt
      have h1 := gluePerm_seg hg π0 t (p.val - α.blockStart t.val) (by omega)
      rw [segOfPerm_getElem] at h1
      have hfin : (⟨α.blockStart t.val + (p.val - α.blockStart t.val), by
        have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = p := Fin.ext (by dsimp only; omega)
      rw [hfin] at h1
      have h2 : (blockSet g t).orderEmbOfFin ((mem_validAssign_iff.mp hg) t)
          (π0 t ⟨p.val - α.blockStart t.val, by omega⟩) = σ p := by
        change (eIso t (π0 t ⟨p.val - α.blockStart t.val, by omega⟩)).1 = σ p
        dsimp only [π0, Equiv.coe_fn_mk]
        simp only [OrderIso.apply_symm_apply, hfin]
      exact congrArg Fin.val (h1.trans h2)
    have hπ0_mem : ∀ t : Fin α.parts.length,
        π0 t ∈ NSet (inducedGraph G (blockSet g t) ((mem_validAssign_iff.mp hg) t))
          (Composition.single (α.pos _ (List.getElem_mem t.isLt))) :=
      (gluePerm_mem_NSet_iff G hg π0).mp (hglue.symm ▸ hσ)
    exact ⟨⟨⟨g, hg⟩, fun t => ⟨π0 t, hπ0_mem t⟩⟩, Finset.mem_univ _, hglue⟩

/-- **Lemma 4.2(b) (Flip identity on Dyck graphs, Eq. (4.6))**:
for every Dyck graph `G` and every composition `α`,
`N_{G^flip, α}(q) = N_{G, α^r}(q)`. -/
theorem flip_identity_dyck {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : Composition n) :
    NPoly (graphFlip G) α = NPoly G α.rev := by
  rw [blockwise_decomp (graphFlip G) α, blockwise_decomp G α.rev]
  have hlen : α.rev.parts.length = α.parts.length := List.length_reverse
  let revIdx : Fin α.parts.length ≃ Fin α.rev.parts.length :=
    Fin.revPerm.trans (finCongr hlen.symm)
  have hpart_rev : ∀ t : Fin α.parts.length, α.rev.parts[(revIdx t).val] = α.parts[t.val] := by
    intro t
    have hval : (revIdx t).val = α.parts.length - 1 - t.val := by
      simp only [revIdx, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
      omega
    simp only [Composition.rev_parts, List.getElem_reverse]
    congr 1
    have := t.isLt; omega
  -- Map `g ∈ validAssign α` to `g' ∈ validAssign α.rev` via `g' v = revIdx (g (Fin.rev v))`.
  let mapG (g : Fin n → Fin α.parts.length) : Fin n → Fin α.rev.parts.length :=
    fun v => revIdx (g (Fin.rev v))
  have hblock_mapG : ∀ (g : Fin n → Fin α.parts.length) (t : Fin α.parts.length),
      blockSet (mapG g) (revIdx t) = revFinset (blockSet g t) := by
    intro g t; ext v
    simp only [blockSet, mem_revFinset, Finset.mem_filter, Finset.mem_univ, true_and, mapG]
    exact ⟨fun h => revIdx.injective h, fun h => congrArg revIdx h⟩
  have hmapG_valid : ∀ {g : Fin n → Fin α.parts.length}, g ∈ validAssign α → mapG g ∈ validAssign α.rev := by
    intro g hg
    rw [mem_validAssign_iff] at hg ⊢
    intro t'
    set t := revIdx.symm t'
    have ht' : t' = revIdx t := (revIdx.apply_symm_apply t').symm
    rw [ht', hblock_mapG, revFinset_card, hg t, hpart_rev t]
  refine Finset.sum_bij
    (fun g _ => ⟨mapG g.1, hmapG_valid g.2⟩)
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro g1 _ g2 _ heq
    apply Subtype.ext; funext v
    have h1 := congrFun (congrArg Subtype.val heq) (Fin.rev v)
    simp only [mapG, Fin.rev_rev] at h1
    exact revIdx.injective h1
  · intro g' _
    let g : Fin n → Fin α.parts.length := fun v => revIdx.symm (g'.1 (Fin.rev v))
    have hg : g ∈ validAssign α := by
      rw [mem_validAssign_iff]
      intro t
      have hbs : blockSet g t = revFinset (blockSet g'.1 (revIdx t)) := by
        ext v; simp only [blockSet, mem_revFinset, Finset.mem_filter, Finset.mem_univ, true_and, g]
        exact ⟨fun h => by rw [← h, revIdx.apply_symm_apply], fun h => by rw [h, revIdx.symm_apply_apply]⟩
      rw [hbs, revFinset_card, (mem_validAssign_iff.mp g'.2) (revIdx t), hpart_rev t]
    refine ⟨⟨g, hg⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext; funext v; dsimp only [mapG, g]; rw [Fin.rev_rev, revIdx.apply_symm_apply]
  · intro ⟨g, hg⟩ _
    congr 1
    · -- `crossCount (graphFlip G) g = crossCount G (mapG g)`
      congr 1
      unfold crossCount
      refine Finset.card_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ huv
        simp only [Finset.mem_filter, mem_edgeSet] at huv ⊢
        refine ⟨⟨Fin.rev_lt_rev.mpr huv.1.1, G.symm.symm _ _ huv.1.2⟩, ?_⟩
        simp only [mapG, Fin.rev_rev, revIdx, Equiv.trans_apply, Fin.revPerm_apply,
          finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_rev]
        have : (g v).val < (g u).val := huv.2
        have := (g u).isLt; have := (g v).isLt; omega
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Fin.rev_injective heq.2) (Fin.rev_injective heq.1)
      · intro ⟨u, v⟩ huv
        simp only [Finset.mem_filter, mem_edgeSet] at huv
        refine ⟨(Fin.rev v, Fin.rev u), ?_, by simp⟩
        simp only [Finset.mem_filter, mem_edgeSet]
        refine ⟨⟨Fin.rev_lt_rev.mpr huv.1.1, by show G.Adj (Fin.rev (Fin.rev v)) (Fin.rev (Fin.rev u)); simpa using G.symm.symm _ _ huv.1.2⟩, ?_⟩
        have hlt := huv.2
        simp only [mapG, revIdx, Equiv.trans_apply, Fin.revPerm_apply,
          finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_rev] at hlt
        show (g (Fin.rev u)).val < (g (Fin.rev v)).val
        have := (g (Fin.rev u)).isLt; have := (g (Fin.rev v)).isLt; omega
    · -- Product over blocks: reindex by `revIdx` and apply `inducedGraph_graphFlip` + `single_block_flip_dyck`.
      refine Fintype.prod_equiv revIdx _ _ (fun t => ?_)
      have hcard1 : (blockSet g t).card = α.parts[t.val] := (mem_validAssign_iff.mp hg) t
      have hpos1 : 0 < α.parts[t.val] := α.pos _ (List.getElem_mem t.isLt)
      have hpos2 : 0 < α.rev.parts[(revIdx t).val] := α.rev.pos _ (List.getElem_mem (revIdx t).isLt)
      have hflip_ind : inducedGraph (graphFlip G) (blockSet g t) hcard1 =
          graphFlip (inducedGraph G (revFinset (blockSet g t)) ((revFinset_card _).trans hcard1)) :=
        inducedGraph_graphFlip G (blockSet g t) hcard1
      have hNPoly_congr : ∀ {m : ℕ} {G1 G2 : LabelledGraph m} [d1 : DecidableRel G1.Adj] [d2 : DecidableRel G2.Adj]
          (γ : Composition m), G1 = G2 → @NPoly m G1 d1 γ = @NPoly m G2 d2 γ := by
        rintro m G1 _ d1 d2 γ rfl; congr 1
      have hsb := single_block_flip_dyck hpos1
        (isDyckGraph_induced hG (revFinset (blockSet g t)) ((revFinset_card _).trans hcard1))
      have hcast : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (S1 S2 : Finset (Fin n)) (hS : S1 = S2)
          (hc1 : S1.card = m1) (hc2 : S2.card = m2) (hp1 : 0 < m1) (hp2 : 0 < m2),
          NPoly (inducedGraph G S1 hc1) (Composition.single hp1) =
          NPoly (inducedGraph G S2 hc2) (Composition.single hp2) := by
        rintro m _ rfl S _ rfl hc1 hc2 hp1 hp2; rfl
      exact (hNPoly_congr (Composition.single hpos1) hflip_ind).trans
        (hsb.trans (hcast _ _ (hpart_rev t).symm _ _ (hblock_mapG g t).symm _ _ hpos1 hpos2))

/-! ## Theorem 4(b): Hessenberg Type 1 and Type 2 Modular Laws -/

/-- Every Type 1 Hessenberg triple induces a general Type 1 triple of Dyck graphs. -/
lemma hessenberg_type1_general {n : ℕ} {h0 h1 h2 : HessenbergFn n}
    (ht : IsType1Triple h0 h1 h2) :
    ∃ (i j : Fin n) (hj : j.val + 1 < n),
      IsGeneralType1Triple (dyckGraphOfHessenberg h0) (dyckGraphOfHessenberg h1)
        (dyckGraphOfHessenberg h2) i j hj := by
  rcases ht with ⟨i, hi, hprev, hnext, hj, hplat, h0i, h2i, hrest⟩
  let iFin : Fin n := ⟨i, by omega⟩
  let jFin : Fin n := h1 iFin
  let j1 : Fin n := ⟨jFin.val + 1, hj⟩
  have h0i' : (h0 iFin).val + 1 = jFin.val := h0i
  have h2i' : (h2 iFin).val = jFin.val + 1 := h2i
  have hij : iFin < jFin := by
    have hg : i ≤ (h0 iFin).val := h0.ge_self iFin
    show i < jFin.val; omega
  have h0j : h0 jFin = h1 jFin := (hrest jFin (ne_of_gt hij)).1
  have h0j1 : h0 j1 = h1 j1 := (hrest j1 (by dsimp [j1]; have : i < jFin.val := hij; omega)).1
  have hj_le_h1 : j1 ≤ h1 jFin := by
    have h1_le : h1 ⟨i + 1, hi⟩ ≤ h1 jFin := h1.monotone (by show i + 1 ≤ jFin.val; have : i < jFin.val := hij; omega)
    have hnext' : jFin.val < (h1 ⟨i + 1, hi⟩).val := hnext
    have h1_le' : (h1 ⟨i + 1, hi⟩).val ≤ (h1 jFin).val := h1_le
    show jFin.val + 1 ≤ (h1 jFin).val; omega
  refine ⟨iFin, jFin, hj, hij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dyckGraphOfHessenberg_adj_of_lt _ (show jFin < j1 from by simp [Fin.lt_def, j1]), h0j]
    exact hj_le_h1
  · intro v hvi hvj hvj1
    rcases lt_trichotomy v iFin with hv_lt_i | rfl | hi_lt_v
    · have h0v : h0 v = h1 v := (hrest v (ne_of_lt hv_lt_i)).1
      have h1v_lt : (h1 v).val < jFin.val := by
        rcases hprev with hi0 | hlt
        · have : v.val < i := hv_lt_i; omega
        · have hle : h1 v ≤ h1 ⟨i - 1, by omega⟩ :=
            h1.monotone (by show v.val ≤ i - 1; have : v.val < i := hv_lt_i; omega)
          exact lt_of_le_of_lt hle hlt
      have hv_lt_j : v < jFin := lt_trans hv_lt_i hij
      have hv_lt_j1 : v < j1 := lt_trans hv_lt_j (by simp [Fin.lt_def, j1])
      rw [dyckGraphOfHessenberg_adj_of_lt _ hv_lt_j, dyckGraphOfHessenberg_adj_of_lt _ hv_lt_j1, h0v]
      have hnot1 : ¬ jFin ≤ h1 v := not_le_of_gt h1v_lt
      have hnot2 : ¬ j1 ≤ h1 v := not_le_of_gt (lt_trans h1v_lt (by simp [Fin.lt_def, j1]))
      simp [hnot1, hnot2]
    · exact absurd rfl hvi
    · rcases lt_trichotomy v jFin with hv_lt_j | rfl | hj_lt_v
      · have h0v : h0 v = h1 v := (hrest v (ne_of_gt hi_lt_v)).1
        have hv_lt_j1 : v < j1 := lt_trans hv_lt_j (by simp [Fin.lt_def, j1])
        have hj1_le : j1 ≤ h1 v := by
          have hle : h1 ⟨i + 1, hi⟩ ≤ h1 v :=
            h1.monotone (by show i + 1 ≤ v.val; have : i < v.val := hi_lt_v; omega)
          have hnext' : jFin.val < (h1 ⟨i + 1, hi⟩).val := hnext
          have hle' : (h1 ⟨i + 1, hi⟩).val ≤ (h1 v).val := hle
          show jFin.val + 1 ≤ (h1 v).val; omega
        rw [dyckGraphOfHessenberg_adj_of_lt _ hv_lt_j, dyckGraphOfHessenberg_adj_of_lt _ hv_lt_j1, h0v]
        simp [hj1_le, le_trans (show jFin ≤ j1 from by simp [Fin.le_def, j1]) hj1_le]
      · exact absurd rfl hvj
      · have hj1_lt_v : j1 < v := by
          have : jFin.val < v.val := hj_lt_v
          have : v.val ≠ jFin.val + 1 := fun h => hvj1 (Fin.ext h)
          show jFin.val + 1 < v.val; omega
        rw [(dyckGraphOfHessenberg h0).adj_comm v jFin, (dyckGraphOfHessenberg h0).adj_comm v j1,
            dyckGraphOfHessenberg_adj_of_lt _ hj_lt_v, dyckGraphOfHessenberg_adj_of_lt _ hj1_lt_v,
            h0j, h0j1, hplat]
  · rw [dyckGraphOfHessenberg_adj_of_lt _ hij,
        dyckGraphOfHessenberg_adj_of_lt _ (lt_trans hij (by simp [Fin.lt_def]))]
    exact ⟨by show ¬ (jFin.val ≤ (h0 iFin).val); omega,
           by show ¬ (jFin.val + 1 ≤ (h0 iFin).val); omega⟩
  · rw [dyckGraphOfHessenberg_adj_of_lt _ hij,
        dyckGraphOfHessenberg_adj_of_lt _ (lt_trans hij (by simp [Fin.lt_def]))]
    exact ⟨le_rfl, by show ¬ (jFin.val + 1 ≤ jFin.val); omega⟩
  · rw [dyckGraphOfHessenberg_adj_of_lt _ hij,
        dyckGraphOfHessenberg_adj_of_lt _ (lt_trans hij (by simp [Fin.lt_def]))]
    exact ⟨by show jFin.val ≤ (h2 iFin).val; omega,
           by show jFin.val + 1 ≤ (h2 iFin).val; omega⟩
  · intro u v hne
    have hlt_agree : ∀ a b : Fin n, a < b → ¬ (a = iFin ∧ (b = jFin ∨ b = j1)) →
        ((dyckGraphOfHessenberg h0).Adj a b ↔ (dyckGraphOfHessenberg h1).Adj a b) ∧
        ((dyckGraphOfHessenberg h0).Adj a b ↔ (dyckGraphOfHessenberg h2).Adj a b) := by
      intro a b hab hnab
      rw [dyckGraphOfHessenberg_adj_of_lt _ hab, dyckGraphOfHessenberg_adj_of_lt _ hab,
          dyckGraphOfHessenberg_adj_of_lt _ hab]
      by_cases hai : a.val = i
      · have ha : a = iFin := Fin.ext hai
        subst ha
        have hb1 : b.val ≠ jFin.val := fun h => hnab ⟨rfl, Or.inl (Fin.ext h)⟩
        have hb2 : b.val ≠ jFin.val + 1 := fun h => hnab ⟨rfl, Or.inr (Fin.ext h)⟩
        have h1eq : (h1 iFin).val = jFin.val := rfl
        constructor <;> (simp only [Fin.le_def]; omega)
      · rw [(hrest a hai).1, (hrest a hai).2]; exact ⟨Iff.rfl, Iff.rfl⟩
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact hlt_agree u v huv (fun h => hne (Or.inl h))
    · simp [dyckGraphOfHessenberg]
    · rw [(dyckGraphOfHessenberg h0).adj_comm, (dyckGraphOfHessenberg h1).adj_comm,
          (dyckGraphOfHessenberg h2).adj_comm]
      exact hlt_agree v u hvu (fun h => hne (Or.inr h))

/-- **Theorem 4(b), Type 1**: `N_{G_h, α}(q)` satisfies the Type 1 modular law on Hessenberg functions. -/
theorem hessenberg_type1_modular {n : ℕ} {h0 h1 h2 : HessenbergFn n}
    (ht : IsType1Triple h0 h1 h2) (α : Composition n) :
    (1 + Polynomial.X) * NPoly (dyckGraphOfHessenberg h1) α =
      Polynomial.X * NPoly (dyckGraphOfHessenberg h0) α + NPoly (dyckGraphOfHessenberg h2) α := by
  obtain ⟨i, j, hj, hgen⟩ := hessenberg_type1_general ht
  exact type1_modular_law hgen α

/-- Every Type 2 Hessenberg triple becomes a general Type 1 triple after vertex reversal (`graphFlip`). -/
lemma hessenberg_type2_flip_general {n : ℕ} {h0 h1 h2 : HessenbergFn n}
    (ht : IsType2Triple h0 h1 h2) :
    ∃ (i' j' : Fin n) (hj' : j'.val + 1 < n),
      IsGeneralType1Triple
        (graphFlip (dyckGraphOfHessenberg h0))
        (graphFlip (dyckGraphOfHessenberg h1))
        (graphFlip (dyckGraphOfHessenberg h2)) i' j' hj' := by
  rcases ht with ⟨i, hi, hstep, hnoim, h0a, h0b, h2a, h2b, hrest⟩
  let k : ℕ := (h1 ⟨i, by omega⟩).val
  have hk_ge : i + 1 ≤ k := by
    have hg : i ≤ k := h1.ge_self ⟨i, by omega⟩
    have hne : k ≠ i := hnoim ⟨i, by omega⟩
    omega
  have hk1_lt : k + 1 < n := by
    have := (h1 ⟨i + 1, hi⟩).isLt; omega
  let i' : Fin n := Fin.rev ⟨k + 1, hk1_lt⟩
  let j' : Fin n := Fin.rev ⟨i + 1, hi⟩
  have hj' : j'.val + 1 < n := by simp [j', Fin.val_rev]; omega
  have hj'1_eq : (⟨j'.val + 1, hj'⟩ : Fin n) = Fin.rev ⟨i, by omega⟩ := by
    ext; simp [j', Fin.val_rev]; omega
  have hi'_lt_j' : i' < j' := Fin.rev_lt_rev.mpr (by show i + 1 < k + 1; omega)
  have hrev_i' : Fin.rev i' = ⟨k + 1, hk1_lt⟩ := Fin.rev_rev _
  have hrev_j' : Fin.rev j' = ⟨i + 1, hi⟩ := Fin.rev_rev _
  have hrev_j'1 : Fin.rev (⟨j'.val + 1, hj'⟩ : Fin n) = ⟨i, by omega⟩ := by rw [hj'1_eq, Fin.rev_rev]
  refine ⟨i', j', hj', hi'_lt_j', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(graphFlip G0).Adj j' j'1` ↔ `G0.Adj (i+1) i`
    simp only [graphFlip, hrev_j', hrev_j'1]
    rw [(dyckGraphOfHessenberg h0).adj_comm,
        dyckGraphOfHessenberg_adj_of_lt _ (by simp [Fin.lt_def]), h0a]
    show i + 1 ≤ k; omega
  · -- Twin condition in `graphFlip G0` for `v' ∉ {i', j', j'1}`
    intro v' hvi' hvj' hvj'1
    set v := Fin.rev v'
    have hne_k1 : v.val ≠ k + 1 := fun h => hvi' (by
      have hv_eq : v = ⟨k + 1, hk1_lt⟩ := Fin.ext h
      exact Fin.rev_injective (hv_eq.trans hrev_i'.symm))
    have hne_i1 : v.val ≠ i + 1 := fun h => hvj' (by
      have hv_eq : v = ⟨i + 1, hi⟩ := Fin.ext h
      exact Fin.rev_injective (hv_eq.trans hrev_j'.symm))
    have hne_i : v.val ≠ i := fun h => hvj'1 (by
      have hv_eq : v = ⟨i, by omega⟩ := Fin.ext h
      exact Fin.rev_injective (hv_eq.trans hrev_j'1.symm))
    simp only [graphFlip, hrev_j', hrev_j'1]
    change (dyckGraphOfHessenberg h0).Adj v ⟨i + 1, hi⟩ ↔ (dyckGraphOfHessenberg h0).Adj v ⟨i, by omega⟩
    by_cases hvi : v.val < i
    · rw [dyckGraphOfHessenberg_adj_of_lt _ (by show v.val < i + 1; omega),
          dyckGraphOfHessenberg_adj_of_lt _ (by show v.val < i; omega),
          (hrest v hne_i hne_i1).1]
      have hne := hnoim v
      simp only [Fin.le_def]; omega
    · have hi1_lt_v : i + 1 < v.val := by omega
      rw [(dyckGraphOfHessenberg h0).adj_comm v ⟨i + 1, hi⟩,
          (dyckGraphOfHessenberg h0).adj_comm v ⟨i, by omega⟩,
          dyckGraphOfHessenberg_adj_of_lt _ (by show i + 1 < v.val; omega),
          dyckGraphOfHessenberg_adj_of_lt _ (by show i < v.val; omega),
          h0a, h0b]
  · -- `¬ G0^flip.Adj i' j' ∧ ¬ G0^flip.Adj i' j'1`
    simp only [graphFlip, hrev_i', hrev_j', hrev_j'1]
    rw [(dyckGraphOfHessenberg h0).adj_comm ⟨k + 1, hk1_lt⟩ ⟨i + 1, hi⟩,
        (dyckGraphOfHessenberg h0).adj_comm ⟨k + 1, hk1_lt⟩ ⟨i, by omega⟩,
        dyckGraphOfHessenberg_adj_of_lt _ (by show i + 1 < k + 1; omega),
        dyckGraphOfHessenberg_adj_of_lt _ (by show i < k + 1; omega),
        h0a, h0b]
    exact ⟨by show ¬ (k + 1 ≤ k); omega, by show ¬ (k + 1 ≤ k); omega⟩
  · -- `G1^flip.Adj i' j' ∧ ¬ G1^flip.Adj i' j'1`
    simp only [graphFlip, hrev_i', hrev_j', hrev_j'1]
    rw [(dyckGraphOfHessenberg h1).adj_comm ⟨k + 1, hk1_lt⟩ ⟨i + 1, hi⟩,
        (dyckGraphOfHessenberg h1).adj_comm ⟨k + 1, hk1_lt⟩ ⟨i, by omega⟩,
        dyckGraphOfHessenberg_adj_of_lt _ (by show i + 1 < k + 1; omega),
        dyckGraphOfHessenberg_adj_of_lt _ (by show i < k + 1; omega)]
    exact ⟨by show k + 1 ≤ (h1 ⟨i + 1, hi⟩).val; omega, by show ¬ (k + 1 ≤ k); omega⟩
  · -- `G2^flip.Adj i' j' ∧ G2^flip.Adj i' j'1`
    simp only [graphFlip, hrev_i', hrev_j', hrev_j'1]
    rw [(dyckGraphOfHessenberg h2).adj_comm ⟨k + 1, hk1_lt⟩ ⟨i + 1, hi⟩,
        (dyckGraphOfHessenberg h2).adj_comm ⟨k + 1, hk1_lt⟩ ⟨i, by omega⟩,
        dyckGraphOfHessenberg_adj_of_lt _ (by show i + 1 < k + 1; omega),
        dyckGraphOfHessenberg_adj_of_lt _ (by show i < k + 1; omega),
        h2a, h2b]
    exact ⟨by show k + 1 ≤ (h1 ⟨i + 1, hi⟩).val; omega, by show k + 1 ≤ (h1 ⟨i + 1, hi⟩).val; omega⟩
  · -- Agreement on all other pairs
    intro u' v' hne
    set u := Fin.rev u'
    set v := Fin.rev v'
    have hlt_agree : ∀ a b : Fin n, a < b →
        ¬ ((a = ⟨i + 1, hi⟩ ∨ a = ⟨i, by omega⟩) ∧ b = ⟨k + 1, hk1_lt⟩) →
        ((dyckGraphOfHessenberg h0).Adj a b ↔ (dyckGraphOfHessenberg h1).Adj a b) ∧
        ((dyckGraphOfHessenberg h0).Adj a b ↔ (dyckGraphOfHessenberg h2).Adj a b) := by
      intro a b hab hnab
      rw [dyckGraphOfHessenberg_adj_of_lt _ hab, dyckGraphOfHessenberg_adj_of_lt _ hab,
          dyckGraphOfHessenberg_adj_of_lt _ hab]
      by_cases ha1 : a.val = i
      · have ha : a = ⟨i, by omega⟩ := Fin.ext ha1
        have hbne : b.val ≠ k + 1 := fun h => hnab ⟨Or.inr ha, Fin.ext h⟩
        rw [ha, h0a, h2a]; exact ⟨Iff.rfl, by simp only [Fin.le_def]; omega⟩
      · by_cases ha2 : a.val = i + 1
        · have ha : a = ⟨i + 1, hi⟩ := Fin.ext ha2
          have hbne : b.val ≠ k + 1 := fun h => hnab ⟨Or.inl ha, Fin.ext h⟩
          rw [ha, h0b, h2b]; exact ⟨by simp only [Fin.le_def]; omega, by simp only [Fin.le_def]; omega⟩
        · rw [(hrest a ha1 ha2).1, (hrest a ha1 ha2).2]; exact ⟨Iff.rfl, Iff.rfl⟩
    simp only [graphFlip]
    change ((dyckGraphOfHessenberg h0).Adj u v ↔ (dyckGraphOfHessenberg h1).Adj u v) ∧
      ((dyckGraphOfHessenberg h0).Adj u v ↔ (dyckGraphOfHessenberg h2).Adj u v)
    rcases lt_trichotomy u v with huv | heq | hvu
    · apply hlt_agree u v huv
      rintro ⟨ha | ha, hb⟩
      · exact hne (Or.inr ⟨Fin.rev_injective (hb.trans hrev_i'.symm),
          Or.inl (Fin.rev_injective (ha.trans hrev_j'.symm))⟩)
      · exact hne (Or.inr ⟨Fin.rev_injective (hb.trans hrev_i'.symm),
          Or.inr (Fin.rev_injective (ha.trans hrev_j'1.symm))⟩)
    · rw [heq]; simp [dyckGraphOfHessenberg]
    · rw [(dyckGraphOfHessenberg h0).adj_comm, (dyckGraphOfHessenberg h1).adj_comm,
          (dyckGraphOfHessenberg h2).adj_comm]
      apply hlt_agree v u hvu
      rintro ⟨ha | ha, hb⟩
      · exact hne (Or.inl ⟨Fin.rev_injective (hb.trans hrev_i'.symm),
          Or.inl (Fin.rev_injective (ha.trans hrev_j'.symm))⟩)
      · exact hne (Or.inl ⟨Fin.rev_injective (hb.trans hrev_i'.symm),
          Or.inr (Fin.rev_injective (ha.trans hrev_j'1.symm))⟩)

/-- **Theorem 4(b), Type 2**: `N_{G_h, α}(q)` satisfies the Type 2 modular law on Hessenberg functions. -/
theorem hessenberg_type2_modular {n : ℕ} {h0 h1 h2 : HessenbergFn n}
    (ht : IsType2Triple h0 h1 h2) (α : Composition n) :
    (1 + Polynomial.X) * NPoly (dyckGraphOfHessenberg h1) α =
      Polynomial.X * NPoly (dyckGraphOfHessenberg h0) α + NPoly (dyckGraphOfHessenberg h2) α := by
  obtain ⟨i', j', hj', hgen⟩ := hessenberg_type2_flip_general ht
  have hmod := type1_modular_law hgen α.rev
  rw [flip_identity_dyck (isDyckGraph_ofHessenberg h0),
      flip_identity_dyck (isDyckGraph_ofHessenberg h1),
      flip_identity_dyck (isDyckGraph_ofHessenberg h2),
      Composition.rev_rev] at hmod
  exact hmod

/-! ## Proposition 4.3: Closed Form on Disjoint Unions of Cliques -/

/-- The `q`-factorial `[m]_q! = ∏_{r=1}^m (1 + q + ... + q^{r-1}) ∈ ℤ[q]`. -/
def qFactorial : ℕ → Polynomial ℤ
  | 0 => 1
  | m + 1 => (∑ j ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℤ) ^ j) * qFactorial m

/-- Order-preserving insertion of `k : Fin (m + 1)` at position `0` ahead of a permutation `τ` on `Fin m`:
`0 ↦ k`, `j.succ ↦ k.succAbove (τ j)`. -/
def consPerm {m : ℕ} (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases k (fun j => k.succAbove (τ j)))
    (Finite.injective_iff_bijective.mp (by
      intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (k.succAbove_ne (τ j))
      | succ i =>
        induction b using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (k.succAbove_ne (τ i))
        | succ j =>
          simp only [Fin.cases_succ] at hab
          exact congrArg Fin.succ (τ.injective (k.succAbove_right_injective hab))))

lemma consPerm_zero {m : ℕ} (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    consPerm k τ 0 = k := rfl

lemma consPerm_succ {m : ℕ} (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    consPerm k τ j.succ = k.succAbove (τ j) := rfl

/-- Bijection `Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1))` via `consPerm`. -/
def consPermEquiv (m : ℕ) : Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun p => consPerm p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro ⟨k1, τ1⟩ ⟨k2, τ2⟩ heq
      have hk : k1 = k2 := by
        have h0 := Equiv.congr_fun heq 0
        simpa [consPerm_zero] using h0
      subst hk
      have hτ : τ1 = τ2 := by
        ext j
        have hs := Equiv.congr_fun heq j.succ
        simp only [consPerm_succ] at hs
        exact congrArg Fin.val (k1.succAbove_right_injective hs)
      subst hτ; rfl, by
      simp [Fintype.card_perm, Nat.factorial_succ]⟩)

/-- Classical Mahonian generating function: `∑_{π ∈ S_m} q^{inv(π)} = [m]_q!`. -/
lemma sum_perm_X_pow_inv (m : ℕ) :
    (∑ π : Equiv.Perm (Fin m), (Polynomial.X : Polynomial ℤ) ^ (permInvCount π)) = qFactorial m := by
  induction m with
  | zero =>
    simp [qFactorial, permInvCount]
  | succ m ih =>
    rw [qFactorial, ← ih]
    have hinv_cons : ∀ (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)),
        permInvCount (consPerm k τ) = k.val + permInvCount τ := by
      intro k τ
      set π := consPerm k τ
      have h0 : π 0 = k := consPerm_zero k τ
      have hsucc : ∀ j : Fin m, π j.succ = k.succAbove (τ j) := consPerm_succ k τ
      unfold permInvCount
      have hsplit :
          (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2 ∧ π p.2 < π p.1)).card =
          (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 = 0 ∧ p.1 < p.2 ∧ π p.2 < π p.1)).card +
          (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ 0 ∧ p.1 < p.2 ∧ π p.2 < π p.1)).card := by
        rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2 ∧ π p.2 < π p.1)) (p := fun p => p.1 = 0)]
        congr 1
        · congr 1; ext p; simp [and_left_comm, and_comm]
        · congr 1; ext p; simp [and_left_comm, and_comm]
      rw [hsplit]
      congr 1
      · trans (Finset.range k.val).card
        · refine Finset.card_bij (fun p _ => (π p.2).val) ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
            rw [hab.1, h0] at hab
            exact Finset.mem_range.mpr hab.2.2
          · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact Prod.ext (h1.1.trans h2.1.symm) (π.injective (Fin.ext heq))
          · intro x hx
            have hx_lt : x < k.val := Finset.mem_range.mp hx
            let v : Fin (m + 1) := ⟨x, lt_trans hx_lt k.isLt⟩
            have hv_ne_k : v ≠ k := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
            have hpos : 0 < π.symm v := by
              by_contra h0'; have heq0 : π.symm v = 0 := Fin.ext (by
                have hlt0 : ¬ (0 : Fin (m + 1)).val < (π.symm v).val := h0'
                have h0val : (0 : Fin (m + 1)).val = 0 := rfl; omega)
              have : v = π 0 := (Equiv.symm_apply_eq π).mp heq0
              exact hv_ne_k (this.trans h0)
            refine ⟨(0, π.symm v), ?_, by simp [v]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, h0]
            exact ⟨hpos, hx_lt⟩
        · exact Finset.card_range k.val
      · symm
        refine Finset.card_bij (fun p _ => (p.1.succ, p.2.succ)) ?_ ?_ ?_
        · intro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
          rw [hsucc a, hsucc b]
          exact ⟨Fin.succ_ne_zero a, Fin.succ_lt_succ_iff.mpr hab.1,
            k.succAbove_lt_succAbove_iff.mpr hab.2⟩
        · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Fin.succ_injective _ heq.1) (Fin.succ_injective _ heq.2)
        · intro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
          obtain ⟨a', rfl⟩ := Fin.eq_succ_of_ne_zero hab.1
          have hb0 : b ≠ 0 := by
            intro hb; rw [hb] at hab; exact Fin.not_lt_zero _ hab.2.1
          obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero hb0
          refine ⟨(a', b'), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsucc a', hsucc b'] at hab
          exact ⟨Fin.succ_lt_succ_iff.mp hab.2.1, k.succAbove_lt_succAbove_iff.mp hab.2.2⟩
    have hsum := Fintype.sum_equiv (consPermEquiv m).symm
      (fun π : Equiv.Perm (Fin (m + 1)) => (Polynomial.X : Polynomial ℤ) ^ permInvCount π)
      (fun p : Fin (m + 1) × Equiv.Perm (Fin m) => (Polynomial.X : Polynomial ℤ) ^ (p.1.val + permInvCount p.2))
      (fun π => by
        have hback : consPerm ((consPermEquiv m).symm π).1 ((consPermEquiv m).symm π).2 = π :=
          (consPermEquiv m).apply_symm_apply π
        rw [← hinv_cons, hback])
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => (Polynomial.X : Polynomial ℤ) ^ j)]

/-- Valid clique assignments `f : Fin α.parts.length → Fin m.length` for Proposition 4.3:
for each clique `c`, the sum of `α_t` over segments assigned to `c` equals `m_c`. -/
def validCliqueAssign {n : ℕ} (m : List ℕ) (α : Composition n) :
    Finset (Fin α.parts.length → Fin m.length) :=
  Finset.univ.filter (fun f => ∀ c : Fin m.length,
    (∑ t ∈ Finset.univ.filter (fun t : Fin α.parts.length => f t = c), α.parts[t.val]) = m[c.val])

lemma cliqueIndexOf_card {n : ℕ} (m : List ℕ) (hm_sum : m.sum = n) (c : Fin m.length) :
    (Finset.univ.filter (fun v : Fin n => cliqueIndexOf m v.val = c.val)).card = m[c.val] := by
  -- Prove by induction on `m` for arbitrary `n = m.sum`.
  subst hm_sum
  induction m with
  | nil => exact Fin.elim0 c
  | cons a rest ih =>
    cases c using Fin.cases with
    | zero =>
      trans (Finset.range a).card
      · refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [cliqueIndexOf, Fin.val_zero] at hv
          split_ifs at hv with hva
          · exact Finset.mem_range.mpr hva
          · omega
        · intro v1 _ v2 _ h; exact Fin.ext h
        · intro x hx
          have hxa : x < a := Finset.mem_range.mp hx
          refine ⟨⟨x, by simp only [List.sum_cons]; omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp [cliqueIndexOf, hxa]
      · exact Finset.card_range a
    | succ c' =>
      simp only [Fin.val_succ, List.getElem_cons_succ]
      rw [← ih c']
      symm
      refine Finset.card_bij
        (fun v _ => ⟨a + v.val, by simp only [List.sum_cons]; have := v.isLt; omega⟩)
        ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        simp only [cliqueIndexOf, show ¬ (a + v.val < a) by omega, ite_false,
          Nat.add_sub_cancel_left]
        omega
      · intro v1 _ v2 _ h
        have h1 := congrArg Fin.val h; dsimp only at h1; exact Fin.ext (by omega)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [cliqueIndexOf] at hv
        by_cases hva : v.val < a
        · rw [ite_eq_left hva] at hv; omega
        · rw [ite_eq_right hva] at hv
          refine ⟨⟨v.val - a, by have := v.isLt; simp only [List.sum_cons] at this; omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; dsimp only; omega

/-- Admissibility on a clique union: a segment `w` is `(K_{m_1} ⊔ ... ⊔ K_{m_r})`-admissible
iff all vertices of `w` belong to the same clique! -/
lemma isAdmissibleSeg_cliqueUnion_iff {n : ℕ} (m : List ℕ) (w : List (Fin n)) :
    IsAdmissibleSeg (cliqueUnionGraph m) w ↔
      ∀ a b : Fin w.length, cliqueIndexOf m w[a.val].val = cliqueIndexOf m w[b.val].val := by
  have hltP : ∀ u v : Fin n, ltP (cliqueUnionGraph m) u v ↔ cliqueIndexOf m u.val < cliqueIndexOf m v.val := by
    intro u v
    unfold ltP cliqueUnionGraph
    dsimp only
    constructor
    · rintro ⟨huv, hnadj⟩
      have hne : cliqueIndexOf m u.val ≠ cliqueIndexOf m v.val :=
        fun h => hnadj ⟨ne_of_lt huv, h⟩
      exact lt_of_le_of_ne (cliqueIndexOf_mono m (le_of_lt huv)) hne
    · intro hlt
      have huv : u < v := by
        by_contra hge
        exact not_le_of_gt hlt (cliqueIndexOf_mono m (not_lt.mp hge))
      exact ⟨huv, fun ⟨_, heq⟩ => ne_of_lt hlt heq⟩
  unfold IsAdmissibleSeg
  constructor
  · rintro ⟨hdes, hmax⟩
    have hmono : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < w.length) →
        cliqueIndexOf m (w[a]'(by omega)).val ≤ cliqueIndexOf m w[b].val := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hstep : cliqueIndexOf m (w[b]'(by omega)).val ≤ cliqueIndexOf m w[b + 1].val := by
            have := hdes b hb; rw [hltP] at this; omega
          exact le_trans (ih (by omega) (by omega)) hstep
    have hconst : ∀ r : ℕ, (hr : r < w.length) →
        cliqueIndexOf m w[r].val = cliqueIndexOf m (w[0]'(by omega)).val := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih =>
        have hle : cliqueIndexOf m (w[r]'(by omega)).val ≤ cliqueIndexOf m w[r + 1].val :=
          hmono r (r + 1) (Nat.le_succ r) hr
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact heq.symm.trans (ih (by omega))
        · exfalso
          apply hmax (r + 1) (Nat.succ_pos r) hr
          intro s hs
          rw [hltP]
          exact lt_of_le_of_lt (hmono s r (by omega) (by omega)) hlt
    intro a b
    exact (hconst a.val a.isLt).trans (hconst b.val b.isLt).symm
  · intro hconst
    refine ⟨fun i hi => ?_, fun r hr0 hr hall => ?_⟩
    · rw [hltP, hconst ⟨i + 1, hi⟩ ⟨i, by omega⟩]; exact lt_irrefl _
    · have h0 := hall 0 hr0
      rw [hltP, hconst ⟨0, by omega⟩ ⟨r, hr⟩] at h0
      exact lt_irrefl _ h0

/-- **Proposition 4.3 (Exact closed form on disjoint unions of contiguous cliques, Eq. (1.4))**:
for `G = K_{m_1} ⊔ ... ⊔ K_{m_r}` (`m_c > 0`, `∑ m_c = n`) and any composition `α`,
`N_{G, α}(q) = (∏_c [m_c]_q!) * #{f : [k] → [r] | ∀ c, ∑_{f(t)=c} α_t = m_c}`. -/
theorem clique_union_formula {n : ℕ} (m : List ℕ) (hm_sum : m.sum = n) (α : Composition n) :
    NPoly (cliqueUnionGraph m) α =
      (∏ c : Fin m.length, qFactorial m[c.val]) * ((validCliqueAssign m α).card : Polynomial ℤ) := by
  set G := cliqueUnionGraph (n := n) m
  have hcl_lt : ∀ v : Fin n, cliqueIndexOf m v.val < m.length :=
    fun v => cliqueIndexOf_lt (hm_sum.symm ▸ v.isLt)
  -- For each `f ∈ validCliqueAssign m α`, count the contribution of permutations in `NSet G α` inducing `f`.
  let posSet (f : Fin α.parts.length → Fin m.length) (c : Fin m.length) : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n => f (blockOf α p) = c)
  let vertSet (c : Fin m.length) : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n => cliqueIndexOf m v.val = c.val)
  have hpos_card : ∀ {f : Fin α.parts.length → Fin m.length}, f ∈ validCliqueAssign m α →
      ∀ c : Fin m.length, (posSet f c).card = m[c.val] := by
    intro f hf c
    have hfib : (posSet f c).card =
        ∑ t ∈ Finset.univ.filter (fun t : Fin α.parts.length => f t = c),
          (Finset.univ.filter (fun p : Fin n => blockOf α p = t)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [posSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨blockOf α p, h, rfl⟩, fun ⟨t, h1, h2⟩ => h2.symm ▸ h1⟩
      · intro t1 _ t2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hblock_card : ∀ t : Fin α.parts.length,
        (Finset.univ.filter (fun p : Fin n => blockOf α p = t)).card = α.parts[t.val] := by
      intro t
      have h1 : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)).symm x = x := fun _ => rfl
      simpa [blockSet, h1] using blockSet_card_assignOf α 1 t
    rw [hfib]
    simp_rw [hblock_card]
    exact (Finset.mem_filter.mp hf).2 c
  have hvert_card : ∀ c : Fin m.length, (vertSet c).card = m[c.val] :=
    fun c => cliqueIndexOf_card m hm_sum c
  -- Bijection between `NSet G α` and `Σ f : {f // f ∈ validCliqueAssign m α}, Π c : Fin m.length, Perm (Fin m[c])`!
  let buildPerm (f : { f : Fin α.parts.length → Fin m.length // f ∈ validCliqueAssign m α })
      (π : ∀ c : Fin m.length, Equiv.Perm (Fin m[c.val])) : Equiv.Perm (Fin n) :=
    let eP (c : Fin m.length) := (posSet f.1 c).orderIsoOfFin (hpos_card f.2 c)
    let eV (c : Fin m.length) := (vertSet c).orderIsoOfFin (hvert_card c)
    { toFun := fun p =>
        let c := f.1 (blockOf α p)
        (eV c (π c ((eP c).symm ⟨p, by simp [posSet, c]⟩))).1
      invFun := fun v =>
        let c : Fin m.length := ⟨cliqueIndexOf m v.val, hcl_lt v⟩
        (eP c ((π c).symm ((eV c).symm ⟨v, by simp [vertSet, c]⟩))).1
      left_inv := fun p => by
        dsimp only
        set c := f.1 (blockOf α p)
        have hv_mem : (eV c (π c ((eP c).symm ⟨p, by simp [posSet, c]⟩))).1 ∈ vertSet c :=
          (eV c _).2
        have hc_eq : (⟨cliqueIndexOf m (eV c (π c ((eP c).symm ⟨p, by simp [posSet, c]⟩))).1.val,
            hcl_lt _⟩ : Fin m.length) = c := Fin.ext (Finset.mem_filter.mp hv_mem).2
        have hsub : ∀ (c' : Fin m.length) (hc' : c' = c)
            (hm' : (eV c (π c ((eP c).symm ⟨p, by simp [posSet, c]⟩))).1 ∈ vertSet c'),
            (eP c' ((π c').symm ((eV c').symm ⟨(eV c (π c ((eP c).symm ⟨p, by simp [posSet, c]⟩))).1, hm'⟩))).1 = p := by
          rintro _ rfl hm'
          rw [show (⟨(eV c _).1, hm'⟩ : vertSet c) = eV c _ from rfl,
              OrderIso.symm_apply_apply, Equiv.symm_apply_apply]
          exact congrArg Subtype.val ((eP c).apply_symm_apply _)
        exact hsub _ hc_eq _
      right_inv := fun v => by
        dsimp only
        set c : Fin m.length := ⟨cliqueIndexOf m v.val, hcl_lt v⟩
        have hp_mem : (eP c ((π c).symm ((eV c).symm ⟨v, by simp [vertSet, c]⟩))).1 ∈ posSet f.1 c :=
          (eP c _).2
        have hc_eq : f.1 (blockOf α (eP c ((π c).symm ((eV c).symm ⟨v, by simp [vertSet, c]⟩))).1) = c :=
          (Finset.mem_filter.mp hp_mem).2
        have hsub : ∀ (c' : Fin m.length) (hc' : c' = c)
            (hm' : (eP c ((π c).symm ((eV c).symm ⟨v, by simp [vertSet, c]⟩))).1 ∈ posSet f.1 c'),
            (eV c' (π c' ((eP c').symm ⟨(eP c ((π c).symm ((eV c).symm ⟨v, by simp [vertSet, c]⟩))).1, hm'⟩))).1 = v := by
          rintro _ rfl hm'
          rw [show (⟨(eP c _).1, hm'⟩ : posSet f.1 c) = eP c _ from rfl,
              OrderIso.symm_apply_apply, Equiv.apply_symm_apply]
          exact congrArg Subtype.val ((eV c).apply_symm_apply _)
        exact hsub _ hc_eq _ }
  have hbuild_cl : ∀ f π (p : Fin n),
      cliqueIndexOf m (buildPerm f π p).val = (f.1 (blockOf α p)).val := by
    intro f π p
    exact (Finset.mem_filter.mp (((vertSet (f.1 (blockOf α p))).orderIsoOfFin (hvert_card _)) _).2).2
  have hbuild_inv : ∀ f π,
      invTilde G (buildPerm f π) = ∑ c : Fin m.length, permInvCount (π c) := by
    intro f π
    set σ := buildPerm f π
    rw [invTilde_eq_pos_pairs G σ]
    have hfib : (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ G.Adj (σ p.1) (σ p.2))).card =
        ∑ c : Fin m.length,
          (Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 < p.2 ∧ σ p.2 < σ p.1 ∧
            f.1 (blockOf α p.1) = c ∧ f.1 (blockOf α p.2) = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨p1, p2⟩
        have hσ_cl : ∀ p : Fin n, cliqueIndexOf m (σ p).val = (f.1 (blockOf α p)).val := hbuild_cl f π
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        simp only [G, cliqueUnionGraph, hσ_cl]
        constructor
        · rintro ⟨h1, h2, ⟨_, hcl⟩⟩
          exact ⟨f.1 (blockOf α p1), h1, h2, rfl, (Fin.ext hcl).symm⟩
        · rintro ⟨c, h1, h2, hc1, hc2⟩
          exact ⟨h1, h2, ne_of_gt h2, by rw [hc1, hc2]⟩
      · intro c1 _ c2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.2.2.1.symm.trans h2.2.2.2.1)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro c _
    let eP := (posSet f.1 c).orderIsoOfFin (hpos_card f.2 c)
    let eV := (vertSet c).orderIsoOfFin (hvert_card c)
    have hσ_eP : ∀ a : Fin m[c.val], σ (eP a).1 = (eV (π c a)).1 := by
      intro a
      dsimp only [σ, buildPerm, Equiv.coe_fn_mk]
      have hc : f.1 (blockOf α (eP a).1) = c := (Finset.mem_filter.mp (eP a).2).2
      have hsub : ∀ (c' : Fin m.length) (hc' : c' = c) (hm' : (eP a).1 ∈ posSet f.1 c'),
          ((vertSet c').orderIsoOfFin (hvert_card c')
            (π c' (((posSet f.1 c').orderIsoOfFin (hpos_card f.2 c')).symm ⟨(eP a).1, hm'⟩))).1 = (eV (π c a)).1 := by
        intro c' hc' hm'; subst hc'
        rw [show (⟨(eP a).1, hm'⟩ : posSet f.1 c') = eP a from rfl, OrderIso.symm_apply_apply]
      exact hsub _ hc _
    unfold permInvCount
    symm
    refine Finset.card_bij (fun q _ => ((eP q.1).1, (eP q.2).1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      rw [hσ_eP a, hσ_eP b]
      exact ⟨(eP.strictMono hab.1), (eV.strictMono hab.2),
        (Finset.mem_filter.mp (eP a).2).2, (Finset.mem_filter.mp (eP b).2).2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (eP.injective (Subtype.ext heq.1)) (eP.injective (Subtype.ext heq.2))
    · intro ⟨p1, p2⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 : p1 ∈ posSet f.1 c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1⟩
      have hp2 : p2 ∈ posSet f.1 c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.2⟩
      let a := eP.symm ⟨p1, hp1⟩
      let b := eP.symm ⟨p2, hp2⟩
      have ha : (eP a).1 = p1 := congrArg Subtype.val (eP.apply_symm_apply _)
      have hb : (eP b).1 = p2 := congrArg Subtype.val (eP.apply_symm_apply _)
      refine ⟨(a, b), ?_, Prod.ext ha hb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (eP a).1 < (eP b).1 := by rw [ha, hb]; exact hp.1
      have h2 : (eV (π c b)).1 < (eV (π c a)).1 := by rw [← hσ_eP a, ← hσ_eP b, ha, hb]; exact hp.2.1
      exact ⟨eP.lt_iff_lt.mp h1, eV.lt_iff_lt.mp h2⟩
  -- Rewrite the RHS via `sum_perm_X_pow_inv` and `Fintype.prod_sum`, then match by `Finset.sum_bij`.
  have hrhs : (∏ c : Fin m.length, qFactorial m[c.val]) * ((validCliqueAssign m α).card : Polynomial ℤ) =
      ∑ f : { f : Fin α.parts.length → Fin m.length // f ∈ validCliqueAssign m α },
        ∑ π : (c : Fin m.length) → Equiv.Perm (Fin m[c.val]),
          (Polynomial.X : Polynomial ℤ) ^ invTilde G (buildPerm f π) := by
    have hinner : ∀ f : { f : Fin α.parts.length → Fin m.length // f ∈ validCliqueAssign m α },
        (∑ π : (c : Fin m.length) → Equiv.Perm (Fin m[c.val]),
          (Polynomial.X : Polynomial ℤ) ^ invTilde G (buildPerm f π)) =
        ∏ c : Fin m.length, qFactorial m[c.val] := by
      intro f
      symm
      simp_rw [← sum_perm_X_pow_inv]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro π _
      rw [hbuild_inv, Finset.prod_pow_eq_pow_sum]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  rw [hrhs]
  trans (∑ x : Σ f : { f : Fin α.parts.length → Fin m.length // f ∈ validCliqueAssign m α },
      ((c : Fin m.length) → Equiv.Perm (Fin m[c.val])),
      (Polynomial.X : Polynomial ℤ) ^ invTilde G (buildPerm x.1 x.2))
  swap
  · exact Fintype.sum_sigma _
  unfold NPoly
  symm
  refine Finset.sum_bij (fun x _ => buildPerm x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨f, π⟩ _
    rw [mem_NSet_iff]
    intro t
    rw [isAdmissibleSeg_cliqueUnion_iff]
    intro a b
    have hget : ∀ (k : ℕ) (hk : k < α.parts[t.val]),
        cliqueIndexOf m ((segOfPerm α (buildPerm f π) t)[k]'(by simp [hk])).val = (f.1 t).val := by
      intro k hk
      rw [segOfPerm_getElem, hbuild_cl]
      have hbp : blockOf α ⟨α.blockStart t.val + k, by
          have := α.blockEnd_eq_add t.isLt; have := α.blockEnd_le_n t.val; omega⟩ = t := by
        rw [blockOf_eq_iff]; have := α.blockEnd_eq_add t.isLt
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [hbp]
    have ha : a.val < α.parts[t.val] := by simpa using a.isLt
    have hb : b.val < α.parts[t.val] := by simpa using b.isLt
    exact (hget a.val ha).trans (hget b.val hb).symm
  · intro ⟨⟨f1, hf1⟩, π1⟩ _ ⟨⟨f2, hf2⟩, π2⟩ _ heq
    have hf_eq : f1 = f2 := by
      funext t
      let p : Fin n := ⟨α.blockStart t.val, by
        have := α.blockStart_lt_blockEnd t.isLt; have := α.blockEnd_le_n t.val; omega⟩
      have hbp : blockOf α p = t := by
        rw [blockOf_eq_iff]; exact ⟨le_rfl, α.blockStart_lt_blockEnd t.isLt⟩
      have h1 := hbuild_cl ⟨f1, hf1⟩ π1 p
      have h2 := hbuild_cl ⟨f2, hf2⟩ π2 p
      rw [hbp] at h1 h2; rw [heq] at h1
      exact Fin.ext (h1.symm.trans h2)
    subst hf_eq
    have hπ_eq : π1 = π2 := by
      funext c; ext a
      let eP := (posSet f1 c).orderIsoOfFin (hpos_card hf1 c)
      let eV := (vertSet c).orderIsoOfFin (hvert_card c)
      have h1 : buildPerm ⟨f1, hf1⟩ π1 (eP a).1 = (eV (π1 c a)).1 := by
        dsimp only [buildPerm, Equiv.coe_fn_mk]
        have hc : f1 (blockOf α (eP a).1) = c := (Finset.mem_filter.mp (eP a).2).2
        have hsub : ∀ (c' : Fin m.length) (hc' : c' = c) (hm' : (eP a).1 ∈ posSet f1 c'),
            ((vertSet c').orderIsoOfFin (hvert_card c')
              (π1 c' (((posSet f1 c').orderIsoOfFin (hpos_card hf1 c')).symm ⟨(eP a).1, hm'⟩))).1 = (eV (π1 c a)).1 := by
          intro c' hc' hm'; subst hc'
          rw [show (⟨(eP a).1, hm'⟩ : posSet f1 c') = eP a from rfl, OrderIso.symm_apply_apply]
        exact hsub _ hc _
      have h2 : buildPerm ⟨f1, hf1⟩ π2 (eP a).1 = (eV (π2 c a)).1 := by
        dsimp only [buildPerm, Equiv.coe_fn_mk]
        have hc : f1 (blockOf α (eP a).1) = c := (Finset.mem_filter.mp (eP a).2).2
        have hsub : ∀ (c' : Fin m.length) (hc' : c' = c) (hm' : (eP a).1 ∈ posSet f1 c'),
            ((vertSet c').orderIsoOfFin (hvert_card c')
              (π2 c' (((posSet f1 c').orderIsoOfFin (hpos_card hf1 c')).symm ⟨(eP a).1, hm'⟩))).1 = (eV (π2 c a)).1 := by
          intro c' hc' hm'; subst hc'
          rw [show (⟨(eP a).1, hm'⟩ : posSet f1 c') = eP a from rfl, OrderIso.symm_apply_apply]
        exact hsub _ hc _
      rw [heq] at h1
      exact congrArg Fin.val (eV.injective (Subtype.ext (h1.symm.trans h2)))
    subst hπ_eq; rfl
  · intro σ hσ
    rw [mem_NSet_iff] at hσ
    have hconst : ∀ t : Fin α.parts.length, ∀ a b : Fin (segOfPerm α σ t).length,
        cliqueIndexOf m (segOfPerm α σ t)[a.val].val = cliqueIndexOf m (segOfPerm α σ t)[b.val].val :=
      fun t => (isAdmissibleSeg_cliqueUnion_iff m _).mp (hσ t)
    let f : Fin α.parts.length → Fin m.length := fun t =>
      let p0 : Fin n := ⟨α.blockStart t.val, by
        have := α.blockStart_lt_blockEnd t.isLt; have := α.blockEnd_le_n t.val; omega⟩
      ⟨cliqueIndexOf m (σ p0).val, hcl_lt (σ p0)⟩
    have hf_pos : ∀ p : Fin n, cliqueIndexOf m (σ p).val = (f (blockOf α p)).val := by
      intro p
      set t := blockOf α p
      have hspec : α.blockStart t.val ≤ p.val ∧ p.val < α.blockEnd t.val := blockOf_spec α p
      have hbe := α.blockEnd_eq_add t.isLt
      have hpos := α.pos _ (List.getElem_mem t.isLt)
      have h1 := hconst t ⟨p.val - α.blockStart t.val, by simp; omega⟩ ⟨0, by simp [hpos]⟩
      simp only [segOfPerm_getElem] at h1
      have hfin1 : (⟨α.blockStart t.val + (p.val - α.blockStart t.val), by
        have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = p := Fin.ext (by dsimp only; omega)
      have hfin0 : (⟨α.blockStart t.val + 0, by
        have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = ⟨α.blockStart t.val, by
          have := α.blockStart_lt_blockEnd t.isLt; have := α.blockEnd_le_n t.val; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin1, hfin0] at h1
      exact h1
    have hf_valid : f ∈ validCliqueAssign m α := by
      simp only [validCliqueAssign, Finset.mem_filter, Finset.mem_univ, true_and]
      intro c
      have hcard_pos : (posSet f c).card =
          ∑ t ∈ Finset.univ.filter (fun t : Fin α.parts.length => f t = c), α.parts[t.val] := by
        have hfib : (posSet f c).card =
            ∑ t ∈ Finset.univ.filter (fun t : Fin α.parts.length => f t = c),
              (Finset.univ.filter (fun p : Fin n => blockOf α p = t)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p
            simp only [posSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨blockOf α p, h, rfl⟩, fun ⟨t, h1, h2⟩ => h2.symm ▸ h1⟩
          · intro t1 _ t2 _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        rw [hfib]
        apply Finset.sum_congr rfl; intro t _
        have h1 : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)).symm x = x := fun _ => rfl
        simpa [blockSet, h1] using blockSet_card_assignOf α 1 t
      rw [← hcard_pos, ← hvert_card c]
      refine Finset.card_bij (fun p _ => σ p) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro p hp
        simp only [posSet, vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [hf_pos p, hp]
      · intro v hv
        simp only [vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨σ.symm v, ?_, Equiv.apply_symm_apply σ v⟩
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := hf_pos (σ.symm v)
        rw [Equiv.apply_symm_apply] at h1
        exact Fin.ext (h1.symm.trans hv)
    let eP (c : Fin m.length) := (posSet f c).orderIsoOfFin (hpos_card hf_valid c)
    let eV (c : Fin m.length) := (vertSet c).orderIsoOfFin (hvert_card c)
    let π (c : Fin m.length) : Equiv.Perm (Fin m[c.val]) :=
      { toFun := fun a =>
          (eV c).symm ⟨σ (eP c a).1, by
            simp only [vertSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hf_pos, (Finset.mem_filter.mp (eP c a).2).2]⟩
        invFun := fun b =>
          (eP c).symm ⟨σ.symm (eV c b).1, by
            simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := hf_pos (σ.symm (eV c b).1)
            rw [Equiv.apply_symm_apply] at h1
            exact Fin.ext (h1.symm.trans (Finset.mem_filter.mp (eV c b).2).2)⟩
        left_inv := fun a => by
          apply (eP c).injective; apply Subtype.ext; dsimp only
          simp only [OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
        right_inv := fun b => by
          apply (eV c).injective; apply Subtype.ext; dsimp only
          simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply] }
    refine ⟨⟨⟨f, hf_valid⟩, π⟩, Finset.mem_univ _, ?_⟩
    ext p
    dsimp only [buildPerm, Equiv.coe_fn_mk, π, eP, eV]
    simp only [OrderIso.apply_symm_apply]

lemma validCliqueAssign_card_eq_lambdaOf {n : ℕ} (m : List ℕ) (α : Composition n) :
    (validCliqueAssign m α).card = (validCliqueAssign m α.lambdaOf).card := by
  obtain ⟨e, he⟩ := list_map_perm_exists_equiv α.parts α.lambdaOf.parts id id (by simpa using (α.lambdaOf_perm).symm)
  refine Finset.card_bij (fun f _ => f ∘ e.symm) ?_ ?_ ?_
  · intro f hf
    simp only [validCliqueAssign, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro c
    rw [← hf c]
    refine Finset.sum_bij (fun t _ => e.symm t) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_ ?_
    · intro t ht; simpa using ht
    · intro t ht; exact ⟨e t, by simpa using ht, by simp⟩
    · intro t _; have := he (e.symm t); simpa using this.symm
  · intro f1 _ f2 _ h
    funext t; have := congrFun h (e t); simpa using this
  · intro g hg
    refine ⟨g ∘ e, ?_, by funext t; simp⟩
    simp only [validCliqueAssign, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    intro c
    rw [← hg c]
    refine Finset.sum_bij (fun t _ => e t) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; simpa using ht
    · intro t ht; exact ⟨e.symm t, by simpa using ht, by simp⟩
    · intro t _; exact he t

/-! ## Theorem 4 (Proof 2 of Conjecture 11.3) and Remark 4.4 (Flip Invariance) -/

/-- **Theorem 4 (Second proof of Conjecture 11.3 on all Dyck graphs via Abreu-Nigro modular law)**:
for every Dyck graph `G` (for ALL `n : ℕ`) and every composition `α`,
`N_{G, α}(q) = N_{G, λ(α)}(q)`. -/
theorem conj_11_3_dyck_proof2 {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : Composition n) :
    NPoly G α = NPoly G α.lambdaOf := by
  let F : HessenbergFn n → Polynomial ℤ :=
    fun h => NPoly (dyckGraphOfHessenberg h) α - NPoly (dyckGraphOfHessenberg h) α.lambdaOf
  have hF_zero : ∀ h : HessenbergFn n, F h = 0 := by
    apply abreu_nigro_uniqueness n F
    · intro h0 h1 h2 ht
      have hα := hessenberg_type1_modular ht α
      have hlam := hessenberg_type1_modular ht α.lambdaOf
      dsimp only [F]; linear_combination hα - hlam
    · intro h0 h1 h2 ht
      have hα := hessenberg_type2_modular ht α
      have hlam := hessenberg_type2_modular ht α.lambdaOf
      dsimp only [F]; linear_combination hα - hlam
    · intro h hh
      obtain ⟨m, _, hm_sum, hGeq⟩ := exists_cliqueUnionGraph_of_isCliqueUnion h hh
      dsimp only [F]
      have hdec : ∀ (γ : Composition n),
          NPoly (dyckGraphOfHessenberg h) γ = NPoly (cliqueUnionGraph m) γ := by
        intro γ
        have hsub : ∀ (G1 G2 : LabelledGraph n) [d1 : DecidableRel G1.Adj] [d2 : DecidableRel G2.Adj],
            G1 = G2 → @NPoly n G1 d1 γ = @NPoly n G2 d2 γ := by
          rintro G1 _ d1 d2 rfl; congr 1
        exact hsub _ _ hGeq
      rw [hdec α, hdec α.lambdaOf, clique_union_formula m hm_sum α,
          clique_union_formula m hm_sum α.lambdaOf, validCliqueAssign_card_eq_lambdaOf m α, sub_self]
  have h0 := hF_zero (hessenbergOfDyck G hG)
  dsimp only [F] at h0
  have hdecG : ∀ (γ : Composition n),
      NPoly (dyckGraphOfHessenberg (hessenbergOfDyck G hG)) γ = NPoly G γ := by
    intro γ
    have hsub : ∀ (G1 G2 : LabelledGraph n) [d1 : DecidableRel G1.Adj] [d2 : DecidableRel G2.Adj],
        G1 = G2 → @NPoly n G1 d1 γ = @NPoly n G2 d2 γ := by
      rintro G1 _ d1 d2 rfl; congr 1
    exact hsub _ _ (dyckGraphOfHessenberg_hessenbergOfDyck G hG)
  rw [hdecG α, hdecG α.lambdaOf] at h0
  exact sub_eq_zero.mp h0

/-- **Remark 4.4 (Flip invariance of `N_{G, α}(q)` on all Dyck graphs)**:
for every Dyck graph `G` and every composition `α`,
`N_{G^flip, α}(q) = N_{G, α}(q)`. -/
theorem dyck_flip_invariance {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : Composition n) :
    NPoly (graphFlip G) α = NPoly G α := by
  rw [flip_identity_dyck hG α, conj_11_3_dyck_proof2 hG α.rev,
      α.lambdaOf_rev, ← conj_11_3_dyck_proof2 hG α]

end

end DAdderioDyck
