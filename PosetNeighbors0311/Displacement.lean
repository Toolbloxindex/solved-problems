module

public import PosetNeighbors0311.Defs
public import PosetNeighbors0311.MarkedDeletion
public import PosetNeighbors0311.GapBounds
public import PosetNeighbors0311.DisplacementCert

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

/-!
# Section 4: Shifted Ideal Weights and the Displacement Recurrence

This module formalizes Section 4 of the paper:
- Ideal last-element law `rhoPt J a` and downward deletion monotonicity (`rhoPt_mono_ideal`,
  `rho_ideal_dom`) via `lem_deletion_max`.
- Prefix-ideal product law (`expect_indicator_mul_rhoPt`), proving Eq. (4.1)
  (`lem_ideal_weight_ineq`) and the bounds `Γ_a ≤ 1`, `Γ_a ≤ λ_a w_a`, and
  `Γ_a ≤ Pr(D ≤ i) + λ_a E[(D - i)_+]`.
- Shifted ideal-weight recurrence (`τ = 1/4`, Eq. (4.2), Eq. (4.3)) and our tightened
  linear cutoff proving `F_j ≤ 0` for all `j ≥ 15`.
- Real-valued soundness of the 1,374-edge pure-kernel invariant certificate from
  `DisplacementCert.lean`.
- Proposition 4.1 (`prop_disp`, `prop_disp_lt_975`): under `N(P, σ) ≤ 311/1000`,
  `|i - h_i| ≤ 967967 / 1000000 < 975 / 1000` for every element.
-/

section IdealWeights

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Downward-closed finite subset (order ideal) of `P`. -/
def IsIdeal (J : Finset P) : Prop :=
  ∀ u ∈ J, ∀ v : P, v < u → v ∈ J

/-- Probability that a uniform linear extension of ideal `J` ends in `a` (`0` if `a ∉ J`). -/
noncomputable def rhoPt (J : Finset P) (a : P) : ℝ := by
  classical
  exact if ha : a ∈ J then
    prob { u : P // u ∈ J }
      (fun g : LinExt { u : P // u ∈ J } => rank g ⟨a, ha⟩ = Fintype.card { u : P // u ∈ J })
  else 0

/-- Total last-element probability on a subset `B` of ideal `J`. -/
noncomputable def rhoSet (J B : Finset P) : ℝ :=
  ∑ a ∈ B, rhoPt J a

omit [Fintype P] in
lemma rhoPt_nonneg (J : Finset P) (a : P) : 0 ≤ rhoPt J a := by
  classical
  unfold rhoPt
  split_ifs
  · exact prob_nonneg _
  · exact le_rfl

omit [Fintype P] in
lemma rhoPt_eq_zero_of_notMem {J : Finset P} {a : P} (ha : a ∉ J) : rhoPt J a = 0 := by
  classical
  unfold rhoPt
  simp only [ha, ↓reduceDIte]

omit [Fintype P] in
lemma rhoPt_eq_zero_of_not_max {J : Finset P} {a u : P} (hu : u ∈ J) (hau : a < u) :
    rhoPt J a = 0 := by
  classical
  unfold rhoPt
  by_cases ha : a ∈ J
  · simp only [ha, ↓reduceDIte]
    rw [prob_eq_card_div]
    have hemp : (Finset.univ.filter fun g : LinExt { z : P // z ∈ J } =>
        rank g ⟨a, ha⟩ = Fintype.card { z : P // z ∈ J }) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hlt : rank g ⟨a, ha⟩ < rank g ⟨u, hu⟩ := rank_strictMono g hau
      have hle : rank g ⟨u, hu⟩ ≤ Fintype.card { z : P // z ∈ J } := rank_le_card g ⟨u, hu⟩
      omega
    rw [hemp]
    simp
  · simp only [ha, ↓reduceDIte]

omit [Fintype P] in
lemma rhoSet_univ_of_nonempty {J : Finset P} (hJ : J.Nonempty) :
    ∑ a ∈ J, rhoPt J a = 1 := by
  classical
  have hcard : 0 < Fintype.card { z : P // z ∈ J } := by
    rw [Fintype.card_coe]; exact Finset.card_pos.mpr hJ
  have hsum_sub : ∑ a ∈ J, rhoPt J a =
      ∑ a : { z : P // z ∈ J },
        prob { z : P // z ∈ J }
          (fun g : LinExt { z : P // z ∈ J } => rank g a = Fintype.card { z : P // z ∈ J }) := by
    rw [← Finset.sum_attach J (fun a => rhoPt J a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold rhoPt
    simp only [a.2, ↓reduceDIte]
  rw [hsum_sub]
  simp_rw [prob_eq_expect, expect]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ g : LinExt { z : P // z ∈ J },
      ∑ a : { z : P // z ∈ J },
        (if rank g a = Fintype.card { z : P // z ∈ J } then (1 : ℝ) else 0) = 1 := fun g => by
    let lastEl : { z : P // z ∈ J } := g.1.symm ⟨Fintype.card { z : P // z ∈ J } - 1, by omega⟩
    rw [Finset.sum_eq_single lastEl]
    · have hr : rank g lastEl = Fintype.card { z : P // z ∈ J } := by
        dsimp only [rank, lastEl]
        rw [Equiv.apply_symm_apply]
        dsimp only
        omega
      rw [hr]; simp
    · intro a _ hne
      have hnr : rank g a ≠ Fintype.card { z : P // z ∈ J } := by
        intro hr
        apply hne
        apply g.1.injective
        dsimp only [lastEl]; rw [Equiv.apply_symm_apply]
        ext; dsimp only [rank] at hr ⊢; omega
      simp only [hnr, ↓reduceIte]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (linExtCard { z : P // z ∈ J } : ℝ) / (linExtCard { z : P // z ∈ J } : ℝ) = 1
  exact div_self (linExtCard_ne_zero _)

private lemma rank_linExtEquivOfOrderIso' {A B : Type*} [Fintype A] [PartialOrder A]
    [Fintype B] [PartialOrder B] (e : A ≃o B) (g : LinExt A) (a : A) :
    rank (linExtEquivOfOrderIso e g) (e a) = rank g a := by
  simp only [rank, linExtEquivOfOrderIso, Equiv.coe_fn_mk, Equiv.trans_apply,
    finCongr_apply, Fin.val_cast]
  change (g.1 (e.symm (e a))).val + 1 = (g.1 a).val + 1
  rw [e.symm_apply_apply]

omit [Fintype P] in
/-- Single maximal-element deletion step for `rhoPt` on a finite subset `J`. -/
private lemma rhoPt_le_erase [DecidableEq P] {J : Finset P} {u a : P}
    (hu : u ∈ J) (hmax : ∀ z ∈ J, ¬ u < z) (ha : a ∈ J) (hau : a ≠ u) :
    rhoPt J a ≤ rhoPt (J.erase u) a := by
  classical
  have ha' : a ∈ J.erase u := Finset.mem_erase.mpr ⟨hau, ha⟩
  unfold rhoPt
  simp only [ha, ha', ↓reduceDIte]
  let P_J := { z : P // z ∈ J }
  let uJ : P_J := ⟨u, hu⟩
  let aJ : P_J := ⟨a, ha⟩
  have hmaxJ : ∀ z : P_J, ¬ uJ < z := fun z hz => hmax z.1 z.2 hz
  have hneJ : aJ ≠ uJ := fun h => hau (congrArg Subtype.val h)
  have hdel := lem_deletion_max (P := P_J) hmaxJ hneJ
  let e : { z : P_J // z ≠ uJ } ≃o { z : P // z ∈ J.erase u } :=
    { toFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), z.1.2⟩⟩
      invFun := fun z => ⟨⟨z.1, (Finset.mem_erase.mp z.2).2⟩,
        fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := Iff.rfl }
  have hcard_eq : Fintype.card { z : P_J // z ≠ uJ } = Fintype.card { z : P // z ∈ J.erase u } :=
    Fintype.card_congr e.toEquiv
  have he_a : e ⟨aJ, hneJ⟩ = ⟨a, ha'⟩ := rfl
  have hprob_eq :
      prob { z : P_J // z ≠ uJ }
        (fun g : LinExt { z : P_J // z ≠ uJ } =>
          rank g ⟨aJ, hneJ⟩ = Fintype.card { z : P_J // z ≠ uJ }) =
      prob { z : P // z ∈ J.erase u }
        (fun g : LinExt { z : P // z ∈ J.erase u } =>
          rank g ⟨a, ha'⟩ = Fintype.card { z : P // z ∈ J.erase u }) := by
    rw [prob_eq_card_div, prob_eq_card_div, linExtCard_of_orderIso e]
    congr 1; norm_cast
    refine Finset.card_bij (fun g _ => linExtEquivOfOrderIso e g)
      (fun g hg => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [← he_a, rank_linExtEquivOfOrderIso', ← hcard_eq]; exact hg)
      (fun g₁ _ g₂ _ h => (linExtEquivOfOrderIso e).injective h)
      (fun g hg => ⟨(linExtEquivOfOrderIso e).symm g, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        have h1 := rank_linExtEquivOfOrderIso' e ((linExtEquivOfOrderIso e).symm g) ⟨aJ, hneJ⟩
        rw [(linExtEquivOfOrderIso e).apply_symm_apply, he_a] at h1
        rw [← h1, hcard_eq]; exact hg, (linExtEquivOfOrderIso e).apply_symm_apply g⟩)
  rw [← hprob_eq]
  convert hdel

/-- Downward deletion monotonicity for ideals: if `K ⊆ J`, `K` is downward-closed inside `J`,
    and `a ∈ K`, then `rhoPt J a ≤ rhoPt K a`. -/
lemma rhoPt_mono_ideal {K J : Finset P} (hKJ : K ⊆ J)
    (hdown : ∀ u ∈ K, ∀ v ∈ J, v < u → v ∈ K) {a : P} (ha : a ∈ K) :
    rhoPt J a ≤ rhoPt K a := by
  classical
  -- Induction on `d = (J \ K).card`.
  suffices h : ∀ d : ℕ, ∀ J' : Finset P,
      K ⊆ J' → (∀ u ∈ K, ∀ v ∈ J', v < u → v ∈ K) → (J' \ K).card = d → rhoPt J' a ≤ rhoPt K a by
    exact h (J \ K).card J hKJ hdown rfl
  intro d
  induction d with
  | zero =>
    intro J' hsub _ hcard0
    have heq : J' = K := by
      have hemp : J' \ K = ∅ := Finset.card_eq_zero.mp hcard0
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hsub
    subst heq; exact le_rfl
  | succ d ih =>
    intro J' hsub hdown' hcard
    have hne : (J' \ K).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f₀⟩ := linExt_nonempty P
    obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image (J' \ K) (fun z => rank f₀ z) hne
    have huJ : u ∈ J' := (Finset.mem_sdiff.mp hu_mem).1
    have huK : u ∉ K := (Finset.mem_sdiff.mp hu_mem).2
    have hmaxJ : ∀ z ∈ J', ¬ u < z := by
      intro z hzJ huz
      by_cases hzK : z ∈ K
      · exact huK (hdown' z hzK u huJ huz)
      · have hz_diff : z ∈ J' \ K := Finset.mem_sdiff.mpr ⟨hzJ, hzK⟩
        have hle := hu_max z hz_diff
        have hlt := rank_strictMono f₀ huz
        omega
    have hau : a ≠ u := fun h => huK (h ▸ ha)
    have hstep := rhoPt_le_erase huJ hmaxJ (hsub ha) hau
    have hsub' : K ⊆ J'.erase u := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => huK (h ▸ hz), hsub hz⟩
    have hdown'' : ∀ z ∈ K, ∀ v ∈ J'.erase u, v < z → v ∈ K :=
      fun z hz v hv hvz => hdown' z hz v (Finset.mem_of_mem_erase hv) hvz
    have hcard' : (J'.erase u \ K).card = d := by
      have heq : J'.erase u \ K = (J' \ K).erase u := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hu_mem]
      omega
    exact le_trans hstep (ih (J'.erase u) hsub' hdown'' hcard')

/-- Ideal dominance inequality: for ideals `I, J` with `J` nonempty and `B ⊆ I`,
    `∑_{a ∈ B ∩ J} ρ_I({a}) ≤ ρ_J(B ∪ (P \ I))`. -/
lemma rho_ideal_dom [DecidableEq P] {I J B : Finset P}
    (hI : IsIdeal I) (hJ : IsIdeal J) (hJne : J.Nonempty) (hBI : B ⊆ I) :
    ∑ a ∈ B.filter (· ∈ J), rhoPt I a ≤ rhoSet J (B ∪ (Finset.univ \ I)) := by
  by_cases hIJ : (I ∩ J).Nonempty
  · have hdownI : ∀ u ∈ I ∩ J, ∀ v ∈ I, v < u → v ∈ I ∩ J := fun u hu v hv hvu =>
      Finset.mem_inter.mpr ⟨hv, hJ u (Finset.mem_inter.mp hu).2 v hvu⟩
    have hdownJ : ∀ u ∈ I ∩ J, ∀ v ∈ J, v < u → v ∈ I ∩ J := fun u hu v hv hvu =>
      Finset.mem_inter.mpr ⟨hI u (Finset.mem_inter.mp hu).1 v hvu, hv⟩
    have h1 : ∑ a ∈ B.filter (· ∈ J), rhoPt I a ≤ ∑ a ∈ B.filter (· ∈ J), rhoPt (I ∩ J) a := by
      refine Finset.sum_le_sum fun a ha => ?_
      have haB : a ∈ B := (Finset.mem_filter.mp ha).1
      have haJ : a ∈ J := (Finset.mem_filter.mp ha).2
      exact rhoPt_mono_ideal Finset.inter_subset_left hdownI (Finset.mem_inter.mpr ⟨hBI haB, haJ⟩)
    have hsplit_IJ : B.filter (· ∈ J) ∪ ((I ∩ J) \ B) = I ∩ J := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨hzB, hzJ⟩ | ⟨⟨hzI, hzJ⟩, _⟩)
        · exact ⟨hBI hzB, hzJ⟩
        · exact ⟨hzI, hzJ⟩
      · rintro ⟨hzI, hzJ⟩
        by_cases hzB : z ∈ B
        · exact Or.inl ⟨hzB, hzJ⟩
        · exact Or.inr ⟨⟨hzI, hzJ⟩, hzB⟩
    have hdisj_IJ : Disjoint (B.filter (· ∈ J)) ((I ∩ J) \ B) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_sdiff.mp hz2).2 (Finset.mem_filter.mp hz1).1
    have hsum_IJ : (∑ a ∈ B.filter (· ∈ J), rhoPt (I ∩ J) a) +
        (∑ a ∈ (I ∩ J) \ B, rhoPt (I ∩ J) a) = 1 := by
      rw [← Finset.sum_union hdisj_IJ, hsplit_IJ, rhoSet_univ_of_nonempty hIJ]
    have h2 : ∑ a ∈ (I ∩ J) \ B, rhoPt J a ≤ ∑ a ∈ (I ∩ J) \ B, rhoPt (I ∩ J) a := by
      refine Finset.sum_le_sum fun a ha => ?_
      exact rhoPt_mono_ideal Finset.inter_subset_right hdownJ (Finset.mem_sdiff.mp ha).1
    have hsub_J : (I ∩ J) \ B ⊆ J := fun z hz => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2
    have hsum_J : (∑ a ∈ J \ ((I ∩ J) \ B), rhoPt J a) +
        (∑ a ∈ (I ∩ J) \ B, rhoPt J a) = 1 := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hsub_J,
        rhoSet_univ_of_nonempty hJne]
    have h3 : ∑ a ∈ J \ ((I ∩ J) \ B), rhoPt J a ≤ rhoSet J (B ∪ (Finset.univ \ I)) := by
      unfold rhoSet
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => rhoPt_nonneg J a)
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_univ,
        true_and] at hz ⊢
      by_cases hzI : z ∈ I
      · left; by_contra hzB; exact hz.2 ⟨⟨hzI, hz.1⟩, hzB⟩
      · right; exact hzI
    linarith
  · have hemp : B.filter (· ∈ J) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hzB, hzJ⟩
      exact hIJ ⟨z, Finset.mem_inter.mpr ⟨hBI hzB, hzJ⟩⟩
    rw [hemp, Finset.sum_empty]
    exact Finset.sum_nonneg fun a _ => rhoPt_nonneg J a

end IdealWeights

section PrefixProductLaw

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- The `k`-prefix ideal of linear extension `f`: `{u : P | rank f u ≤ k}`. -/
def prefixIdeal (f : LinExt P) (k : ℕ) : Finset P :=
  Finset.univ.filter fun u : P => rank f u ≤ k

lemma prefixIdeal_isIdeal (f : LinExt P) (k : ℕ) : IsIdeal (prefixIdeal f k) := by
  intro u hu v hvu
  simp only [prefixIdeal, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  have := rank_strictMono f hvu
  omega

lemma prefixIdeal_card (f : LinExt P) {k : ℕ} (hk : k ≤ Fintype.card P) :
    (prefixIdeal f k).card = k := by
  classical
  have heq : prefixIdeal f k = (Finset.univ.filter fun j : Fin (Fintype.card P) => j.val < k).image f.1.symm := by
    ext u
    simp only [prefixIdeal, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨f.1 u, ?_, by simp⟩
      unfold rank at h; omega
    · rintro ⟨j, hj, rfl⟩
      simp only [rank, Equiv.apply_symm_apply]; omega
  rw [heq, Finset.card_image_of_injective _ f.1.symm.injective]
  have hbij : (Finset.univ.filter fun j : Fin (Fintype.card P) => j.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
  rw [hbij, Finset.card_range]

lemma prefixIdeal_nonempty (f : LinExt P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card P) :
    (prefixIdeal f k).Nonempty :=
  Finset.card_pos.mp (by rw [prefixIdeal_card f hkn]; omega)

/-- Product-law bijection on the fiber `{f : LinExt P // prefixIdeal f k = J}`:
    for any ideal `J` of size `k`, extensions with `k`-prefix `J` correspond bijectively to
    `LinExt J × LinExt (P \ J)`. -/
private noncomputable def prefixFiberEquiv [DecidableEq P] {k : ℕ} (hk : k ≤ Fintype.card P)
    {J : Finset P} (hJ : IsIdeal J) (hJcard : J.card = k) :
    { f : LinExt P // prefixIdeal f k = J } ≃
      LinExt { u : P // u ∈ J } × LinExt { u : P // u ∉ J } := by
  have hcard1 : Fintype.card { u : P // u ∈ J } = k := by rw [Fintype.card_coe, hJcard]
  have hcard2 : Fintype.card { u : P // u ∉ J } = Fintype.card P - k := by
    have htot := Fintype.card_subtype_compl (fun u : P => u ∈ J)
    omega
  refine
    { toFun := fun ⟨f, hf⟩ =>
        let gFun : { u : P // u ∈ J } → Fin (Fintype.card { u : P // u ∈ J }) :=
          fun u => ⟨(f.1 u.1).val, by
            have hu : u.1 ∈ prefixIdeal f k := hf.symm ▸ u.2
            have hu' : rank f u.1 ≤ k := (Finset.mem_filter.mp hu).2
            dsimp only [rank] at hu'
            omega⟩
        let gEquiv : { u : P // u ∈ J } ≃ Fin (Fintype.card { u : P // u ∈ J }) :=
          Equiv.ofBijective gFun
            ((Fintype.bijective_iff_injective_and_card gFun).mpr
              ⟨fun a b hab => by
                dsimp only [gFun] at hab
                have hval : (f.1 a.1).val = (f.1 b.1).val := by simpa only [Fin.mk.injEq] using hab
                apply Subtype.ext; apply f.1.injective; exact Fin.ext hval, by simp⟩)
        let hFun : { u : P // u ∉ J } → Fin (Fintype.card { u : P // u ∉ J }) :=
          fun u => ⟨(f.1 u.1).val - k, by
            have hu : u.1 ∉ prefixIdeal f k := hf.symm ▸ u.2
            have hu' : ¬ rank f u.1 ≤ k := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            dsimp only [rank] at hu'
            have hlt := (f.1 u.1).isLt
            omega⟩
        let hEquiv : { u : P // u ∉ J } ≃ Fin (Fintype.card { u : P // u ∉ J }) :=
          Equiv.ofBijective hFun
            ((Fintype.bijective_iff_injective_and_card hFun).mpr
              ⟨fun a b hab => by
                have ha : a.1 ∉ prefixIdeal f k := hf.symm ▸ a.2
                have hb : b.1 ∉ prefixIdeal f k := hf.symm ▸ b.2
                have ha' : ¬ rank f a.1 ≤ k := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hb' : ¬ rank f b.1 ≤ k := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                dsimp only [rank] at ha' hb'
                have hval : (f.1 a.1).val - k = (f.1 b.1).val - k := congrArg Fin.val hab
                apply Subtype.ext; apply f.1.injective; apply Fin.ext; omega, by simp⟩)
        (⟨gEquiv, fun a b hab => Fin.lt_def.mpr (Fin.lt_def.mp (f.2 hab))⟩,
         ⟨hEquiv, fun a b hab => by
            have ha : a.1 ∉ prefixIdeal f k := hf.symm ▸ a.2
            have hb : b.1 ∉ prefixIdeal f k := hf.symm ▸ b.2
            have ha' : ¬ rank f a.1 ≤ k := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hb' : ¬ rank f b.1 ≤ k := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            dsimp only [rank] at ha' hb'
            have hlt := Fin.lt_def.mp (f.2 hab)
            exact Fin.lt_def.mpr (by dsimp [hEquiv, hFun]; omega)⟩)
      invFun := fun ⟨g, h⟩ =>
        let fFun : P → Fin (Fintype.card P) :=
          fun u => if hu : u ∈ J then ⟨(g.1 ⟨u, hu⟩).val, by
              have := (g.1 ⟨u, hu⟩).isLt; omega⟩
            else ⟨k + (h.1 ⟨u, hu⟩).val, by
              have := (h.1 ⟨u, hu⟩).isLt; omega⟩
        let fEquiv : P ≃ Fin (Fintype.card P) :=
          Equiv.ofBijective fFun
            ((Fintype.bijective_iff_injective_and_card fFun).mpr
              ⟨fun a b hab => by
                dsimp only [fFun] at hab
                by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
                · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
                  exact congrArg Subtype.val (g.1.injective (Fin.ext hab))
                · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
                  have := (g.1 ⟨a, ha⟩).isLt; omega
                · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
                  have := (g.1 ⟨b, hb⟩).isLt; omega
                · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
                  have hval : (h.1 ⟨a, ha⟩).val = (h.1 ⟨b, hb⟩).val := by omega
                  exact congrArg Subtype.val (h.1.injective (Fin.ext hval)), by simp⟩)
        ⟨⟨fEquiv, fun a b hab => by
            by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
            · simp only [fEquiv, Equiv.ofBijective_apply, fFun, ha, hb, ↓reduceDIte, Fin.lt_def]
              exact Fin.lt_def.mp (g.2 (show (⟨a, ha⟩ : { u : P // u ∈ J }) < ⟨b, hb⟩ from hab))
            · simp only [fEquiv, Equiv.ofBijective_apply, fFun, ha, hb, ↓reduceDIte, Fin.lt_def]
              have := (g.1 ⟨a, ha⟩).isLt; omega
            · exact (ha (hJ b hb a hab)).elim
            · simp only [fEquiv, Equiv.ofBijective_apply, fFun, ha, hb, ↓reduceDIte, Fin.lt_def]
              have hlt := Fin.lt_def.mp (h.2 (show (⟨a, ha⟩ : { u : P // u ∉ J }) < ⟨b, hb⟩ from hab))
              omega⟩,
          by
            ext u
            dsimp only [prefixIdeal]
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, rank, fEquiv, Equiv.ofBijective_apply, fFun]
            by_cases hu : u ∈ J
            · rw [dite_eq_left_of_eq_true (eq_true hu)]
              dsimp only
              simp only [hu, iff_true]
              have hlt : (g.1 ⟨u, hu⟩).val < k := hcard1 ▸ (g.1 ⟨u, hu⟩).isLt
              omega
            · rw [dite_eq_right_of_eq_false (eq_false hu)]
              dsimp only
              simp only [hu, iff_false]
              omega⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro u
        apply Fin.ext
        by_cases hu : u ∈ J
        · simp [hu]
        · have hu' : u ∉ prefixIdeal f k := hf.symm ▸ hu
          have hnot : ¬ rank f u ≤ k := fun h => hu' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [rank] at hnot
          simp only [Equiv.ofBijective_apply, hu, ↓reduceDIte]
          omega
      right_inv := fun ⟨g, h⟩ => by
        ext1
        · apply Subtype.ext; apply Equiv.ext; intro u
          apply Fin.ext; simp
        · apply Subtype.ext; apply Equiv.ext; intro u
          apply Fin.ext; simp [u.2] }

/-- Conditional independence of `{rank f x = k}` and `{rank f y ≤ k + i}` given `prefixIdeal f k`:
    `E[1_{rank y ≤ k + i} * ρ_{J_k}({x})] = Pr(rank x = k ∧ rank y ≤ k + i)`. -/
lemma expect_indicator_mul_rhoPt {k : ℕ} (_hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card P)
    (x y : P) (i : ℕ) :
    expect P (fun f : LinExt P =>
        (if rank f y ≤ k + i then (1 : ℝ) else 0) * rhoPt (prefixIdeal f k) x) =
      prob P (fun f : LinExt P => rank f x = k ∧ rank f y ≤ k + i) := by
  classical
  rw [prob_eq_expect]
  unfold expect
  congr 1
  -- Partition `Finset.univ : Finset (LinExt P)` by `J = prefixIdeal f k`.
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (LinExt P)))
        (g := fun f => prefixIdeal f k)]
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (LinExt P)))
        (g := fun f => prefixIdeal f k)]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hne : (Finset.univ.filter fun f : LinExt P => prefixIdeal f k = J).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₀
    have hJ_ideal : IsIdeal J := hf₀ ▸ prefixIdeal_isIdeal f₀ k
    have hJ_card : J.card = k := hf₀ ▸ prefixIdeal_card f₀ hkn
    let e := prefixFiberEquiv hkn hJ_ideal hJ_card
    have hcard1 : Fintype.card { u : P // u ∈ J } = k := by rw [Fintype.card_coe, hJ_card]
    -- Rewrite both sums over the fiber via `e`.
    have hlhs : ∑ f ∈ Finset.univ.filter (fun f : LinExt P => prefixIdeal f k = J),
          (if rank f y ≤ k + i then (1 : ℝ) else 0) * rhoPt (prefixIdeal f k) x =
        ∑ p : LinExt { u : P // u ∈ J } × LinExt { u : P // u ∉ J },
          (if rank (e.symm p).1 y ≤ k + i then (1 : ℝ) else 0) * rhoPt J x := by
      refine Finset.sum_bij (fun f hf => e ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ h => congrArg Subtype.val (e.injective h))
        (fun p _ => ⟨(e.symm p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm p).2⟩,
          by simp⟩)
        (fun f hf => by
          have hfJ : prefixIdeal f k = J := (Finset.mem_filter.mp hf).2
          have hsym : e.symm (e ⟨f, hfJ⟩) = ⟨f, hfJ⟩ := e.left_inv ⟨f, hfJ⟩
          rw [hsym, hfJ])
    have hrhs : ∑ f ∈ Finset.univ.filter (fun f : LinExt P => prefixIdeal f k = J),
          (if rank f x = k ∧ rank f y ≤ k + i then (1 : ℝ) else 0) =
        ∑ p : LinExt { u : P // u ∈ J } × LinExt { u : P // u ∉ J },
          (if rank (e.symm p).1 x = k ∧ rank (e.symm p).1 y ≤ k + i then (1 : ℝ) else 0) := by
      refine Finset.sum_bij (fun f hf => e ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ h => congrArg Subtype.val (e.injective h))
        (fun p _ => ⟨(e.symm p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm p).2⟩,
          by simp⟩)
        (fun f hf => by
          have hfJ : prefixIdeal f k = J := (Finset.mem_filter.mp hf).2
          have hsym : e.symm (e ⟨f, hfJ⟩) = ⟨f, hfJ⟩ := e.left_inv ⟨f, hfJ⟩
          rw [hsym])
    rw [hlhs, hrhs]
    -- Characterize `rank (e.symm (g, h)).1 y ≤ k + i` purely in terms of `h`,
    -- and `rank (e.symm (g, h)).1 x = k` purely in terms of `g`.
    let yCond : LinExt { u : P // u ∉ J } → Prop := fun h =>
      if hy : y ∈ J then True else rank h ⟨y, hy⟩ ≤ i
    have hy_iff : ∀ g h, rank (e.symm (g, h)).1 y ≤ k + i ↔ yCond h := fun g h => by
      dsimp only [yCond, e, prefixFiberEquiv, rank, Equiv.coe_fn_symm_mk, Equiv.ofBijective_apply]
      by_cases hy : y ∈ J
      · simp only [hy, ↓reduceDIte, iff_true]
        have := (g.1 ⟨y, hy⟩).isLt; omega
      · simp only [hy, ↓reduceDIte]; omega
    by_cases hx : x ∈ J
    · have hx_iff : ∀ g h, rank (e.symm (g, h)).1 x = k ↔ rank g ⟨x, hx⟩ = Fintype.card { u : P // u ∈ J } := by
        intro g h
        dsimp only [e, prefixFiberEquiv, rank, Equiv.coe_fn_symm_mk, Equiv.ofBijective_apply]
        simp only [hx, ↓reduceDIte, hcard1]
      have hrho : rhoPt J x =
          (∑ g : LinExt { u : P // u ∈ J },
            if rank g ⟨x, hx⟩ = Fintype.card { u : P // u ∈ J } then (1 : ℝ) else 0) /
            (linExtCard { u : P // u ∈ J } : ℝ) := by
        unfold rhoPt; simp only [hx, ↓reduceDIte]; rw [prob_eq_expect]; rfl
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hy_iff, hx_iff]
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hrho]
      have hcardL : (Fintype.card (LinExt { u : P // u ∈ J }) : ℝ) =
          (linExtCard { u : P // u ∈ J } : ℝ) := rfl
      rw [hcardL]
      have hne0 : (linExtCard { u : P // u ∈ J } : ℝ) ≠ 0 := linExtCard_ne_zero _
      rw [mul_left_comm, mul_div_cancel₀ _ hne0, mul_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hg : rank g ⟨x, hx⟩ = Fintype.card { u : P // u ∈ J } <;>
        by_cases hh : yCond h <;> simp [hg, hh]
    · -- `x ∉ J`: both sides are `0`.
      have hrho0 : rhoPt J x = 0 := rhoPt_eq_zero_of_notMem hx
      have hx_false : ∀ g h, ¬ (rank (e.symm (g, h)).1 x = k) := fun g h => by
        dsimp only [e, prefixFiberEquiv, rank, Equiv.coe_fn_symm_mk, Equiv.ofBijective_apply]
        simp only [hx, ↓reduceDIte]; omega
      simp [hrho0, hx_false]
  · have hemp : Finset.univ.filter (fun f : LinExt P => prefixIdeal f k = J) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- Marginal expectation of `rhoPt (prefixIdeal f k) x` equals `Pr(rank f x = k)`. -/
lemma expect_rhoPt_eq_prob_rank {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card P) (x : P) :
    expect P (fun f : LinExt P => rhoPt (prefixIdeal f k) x) =
      prob P (fun f : LinExt P => rank f x = k) := by
  have h := expect_indicator_mul_rhoPt hk1 hkn x x (Fintype.card P)
  have h1 : (fun f : LinExt P => (if rank f x ≤ k + Fintype.card P then (1 : ℝ) else 0) *
      rhoPt (prefixIdeal f k) x) = fun f => rhoPt (prefixIdeal f k) x := by
    ext f
    have hle : rank f x ≤ k + Fintype.card P := le_trans (rank_le_card f x) (Nat.le_add_left _ _)
    simp [hle]
  have h2 : (fun f : LinExt P => rank f x = k ∧ rank f x ≤ k + Fintype.card P) =
      fun f => rank f x = k := by
    ext f
    have hle : rank f x ≤ k + Fintype.card P := le_trans (rank_le_card f x) (Nat.le_add_left _ _)
    simp [hle]
  rw [h1, h2] at h
  exact h

/-- Sum over `k = 1..n` of `Pr(rank f x = k)` equals `1`. -/
lemma sum_prob_rank_eq_one (x : P) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card P), prob P (fun f : LinExt P => rank f x = k) = 1 := by
  classical
  simp_rw [prob_eq_expect, expect]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ f : LinExt P,
      ∑ k ∈ Finset.Icc 1 (Fintype.card P), (if rank f x = k then (1 : ℝ) else 0) = 1 := fun f => by
    rw [Finset.sum_eq_single (rank f x)]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_Icc]
      exact ⟨rank_pos f x, rank_le_card f x⟩
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (linExtCard P : ℝ) / (linExtCard P : ℝ) = 1
  exact div_self (linExtCard_ne_zero P)

/-- The shifted ideal weight contribution `Γ_a = ∑_{k=1}^n E[min(λ_a, ρ_{J_k}({a}))]`. -/
noncomputable def gammaWt (I : Finset P) (a : P) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card P),
    expect P (fun f : LinExt P => min (rhoPt I a) (rhoPt (prefixIdeal f k) a))

lemma gammaWt_le_one (I : Finset P) (a : P) : gammaWt I a ≤ 1 := by
  unfold gammaWt
  calc ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P => min (rhoPt I a) (rhoPt (prefixIdeal f k) a))
      ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P => rhoPt (prefixIdeal f k) a) :=
          Finset.sum_le_sum fun k _ => expect_mono fun f => min_le_right _ _
    _ = ∑ k ∈ Finset.Icc 1 (Fintype.card P), prob P (fun f : LinExt P => rank f a = k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          exact expect_rhoPt_eq_prob_rank hk.1 hk.2 a
    _ = 1 := sum_prob_rank_eq_one a

lemma gammaWt_le_mul_waitTime (I : Finset P) (a : P) :
    gammaWt I a ≤ rhoPt I a * waitTime P a := by
  classical
  unfold gammaWt
  rw [waitTime_eq_expect_succ_sub]
  -- Pointwise: `ρ_{J_k}({a}) = 0` unless `rank f a ≤ k < succRank f a`.
  have hpt : ∀ k ∈ Finset.Icc 1 (Fintype.card P), ∀ f : LinExt P,
      min (rhoPt I a) (rhoPt (prefixIdeal f k) a) ≤
        rhoPt I a * (if rank f a ≤ k ∧ k < succRank f a then (1 : ℝ) else 0) := by
    intro k _ f
    by_cases hcond : rank f a ≤ k ∧ k < succRank f a
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, mul_one]
      exact min_le_left _ _
    · simp only [hcond, ↓reduceIte, mul_zero]
      have hzero : rhoPt (prefixIdeal f k) a = 0 := by
        by_cases ha : rank f a ≤ k
        · have hge : succRank f a ≤ k := by omega
          have hne_succ : (succSet a).Nonempty := by
            by_contra hemp
            have hsr : succRank f a = Fintype.card P + 1 := by
              unfold succRank; simp only [hemp, ↓reduceDIte]
            have hk_le : k ≤ Fintype.card P := (Finset.mem_Icc.mp ‹_›).2
            omega
          obtain ⟨u, hu_mem, hu_eq⟩ := Finset.exists_mem_eq_inf' hne_succ (fun v => rank f v)
          have hau : a < u := (Finset.mem_filter.mp hu_mem).2
          have hru : rank f u = succRank f a := by
            unfold succRank; simp only [hne_succ, ↓reduceDIte]; exact hu_eq.symm
          have huJ : u ∈ prefixIdeal f k := by
            simp only [prefixIdeal, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          exact rhoPt_eq_zero_of_not_max huJ hau
        · exact rhoPt_eq_zero_of_notMem (by
            simp only [prefixIdeal, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha)
      rw [hzero]
      exact min_le_right _ _
  calc ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P => min (rhoPt I a) (rhoPt (prefixIdeal f k) a))
      ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          rhoPt I a * (if rank f a ≤ k ∧ k < succRank f a then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun k hk => expect_mono fun f => hpt k hk f
    _ = rhoPt I a * expect P (fun f : LinExt P =>
          ∑ k ∈ Finset.Icc 1 (Fintype.card P),
            if rank f a ≤ k ∧ k < succRank f a then (1 : ℝ) else 0) := by
        simp_rw [expect_mul_left, ← Finset.mul_sum]
        congr 1
        unfold expect
        rw [← Finset.sum_div, Finset.sum_comm]
    _ = rhoPt I a * expect P (fun f : LinExt P => (succRank f a : ℝ) - (rank f a : ℝ)) := by
        congr 2; ext f
        have hlt : rank f a < succRank f a := rank_lt_succRank f a
        have hsr_le : succRank f a ≤ Fintype.card P + 1 := by
          unfold succRank
          split_ifs with hs
          · obtain ⟨u, hu⟩ := hs
            exact le_trans (Finset.inf'_le (fun v => rank f v) hu) (Nat.le_succ_of_le (rank_le_card f u))
          · exact le_rfl
        have hfilter_eq : (Finset.Icc 1 (Fintype.card P)).filter
            (fun k => rank f a ≤ k ∧ k < succRank f a) = Finset.Ico (rank f a) (succRank f a) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
          have := rank_pos f a
          omega
        rw [Finset.sum_boole, hfilter_eq, Nat.card_Ico, Nat.cast_sub hlt.le]

/-- Universal truncation bound on `Γ_a` for any companion element `y` and integer `i : ℕ`:
    `Γ_a ≤ Pr(rank y - rank a ≤ i) + λ_a * E[(rank y - rank a - i)_+]`. -/
lemma gammaWt_le_prob_add_tail (I : Finset P) (a y : P) (i : ℕ) :
    gammaWt I a ≤
      prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f a : ℤ) ≤ i) +
        rhoPt I a * expect P (fun f : LinExt P => max ((rank f y : ℝ) - (rank f a : ℝ) - (i : ℝ)) 0) := by
  classical
  unfold gammaWt
  -- Pointwise split for each `k ∈ Icc 1 n` and `f : LinExt P`.
  have hpt : ∀ k ∈ Finset.Icc 1 (Fintype.card P), ∀ f : LinExt P,
      min (rhoPt I a) (rhoPt (prefixIdeal f k) a) ≤
        (if rank f y ≤ k + i then (1 : ℝ) else 0) * rhoPt (prefixIdeal f k) a +
          rhoPt I a * (if rank f a ≤ k ∧ k + i < rank f y then (1 : ℝ) else 0) := by
    intro k _ f
    by_cases h1 : rank f y ≤ k + i
    · have h2 : ¬ (rank f a ≤ k ∧ k + i < rank f y) := by omega
      simp only [h1, h2, ↓reduceIte, one_mul, mul_zero, add_zero]
      exact min_le_right _ _
    · by_cases h2 : rank f a ≤ k
      · have hlt : k + i < rank f y := by omega
        simp only [h1, h2, hlt, and_self, ↓reduceIte, zero_mul, mul_one, zero_add]
        exact min_le_left _ _
      · have hzero : rhoPt (prefixIdeal f k) a = 0 :=
          rhoPt_eq_zero_of_notMem (by
            simp only [prefixIdeal, Finset.mem_filter, Finset.mem_univ, true_and]
            exact h2)
        have h3 : ¬ (rank f a ≤ k ∧ k + i < rank f y) := fun hc => h2 hc.1
        simp only [h1, h3, ↓reduceIte, mul_zero, add_zero, hzero]
        exact min_le_right _ _
  have hstep1 :
      ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P => min (rhoPt I a) (rhoPt (prefixIdeal f k) a)) ≤
      (∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          (if rank f y ≤ k + i then (1 : ℝ) else 0) * rhoPt (prefixIdeal f k) a)) +
      (∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          rhoPt I a * (if rank f a ≤ k ∧ k + i < rank f y then (1 : ℝ) else 0))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← expect_add]
    exact expect_mono fun f => hpt k hk f
  -- First sum equals `Pr(rank y - rank a ≤ i)`.
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          (if rank f y ≤ k + i then (1 : ℝ) else 0) * rhoPt (prefixIdeal f k) a) =
      prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f a : ℤ) ≤ i) := by
    have hterm : ∀ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          (if rank f y ≤ k + i then (1 : ℝ) else 0) * rhoPt (prefixIdeal f k) a) =
        prob P (fun f : LinExt P => rank f a = k ∧ rank f y ≤ k + i) := fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact expect_indicator_mul_rhoPt hk.1 hk.2 a y i
    rw [Finset.sum_congr rfl hterm]
    simp_rw [prob_eq_expect, expect]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hle : (rank f y : ℤ) - (rank f a : ℤ) ≤ (i : ℤ)
    · simp only [hle, ↓reduceIte]
      rw [Finset.sum_eq_single (rank f a)]
      · have hya : rank f y ≤ rank f a + i := by omega
        simp [hya]
      · intro k _ hne; simp [hne.symm]
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_Icc]; exact ⟨rank_pos f a, rank_le_card f a⟩
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (rank f a = k ∧ rank f y ≤ k + i) := by omega
      simp [hnot]
  -- Second sum equals `ρ_I({a}) * E[(rank y - rank a - i)_+]`.
  have hsum2 :
      ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          rhoPt I a * (if rank f a ≤ k ∧ k + i < rank f y then (1 : ℝ) else 0)) =
      rhoPt I a * expect P (fun f : LinExt P => max ((rank f y : ℝ) - (rank f a : ℝ) - (i : ℝ)) 0) := by
    simp_rw [expect_mul_left, ← Finset.mul_sum]
    congr 1
    unfold expect
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only
    by_cases hgt : rank f a + i < rank f y
    · have hreal : 0 ≤ (rank f y : ℝ) - (rank f a : ℝ) - (i : ℝ) := by
        have : (rank f a : ℝ) + (i : ℝ) < (rank f y : ℝ) := by exact_mod_cast hgt
        linarith
      rw [max_eq_left hreal]
      have hcard_eq : ∑ k ∈ Finset.Icc 1 (Fintype.card P),
            (if rank f a ≤ k ∧ k + i < rank f y then (1 : ℝ) else 0) =
          ((Finset.Ico (rank f a) (rank f y - i)).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 1; congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        have := rank_pos f a; have := rank_le_card f y; omega
      rw [hcard_eq, Nat.card_Ico]
      have hsub1 : rank f y - i - rank f a = rank f y - (rank f a + i) := by omega
      rw [hsub1, Nat.cast_sub (by omega), Nat.cast_add]; ring
    · have hreal : (rank f y : ℝ) - (rank f a : ℝ) - (i : ℝ) ≤ 0 := by
        have : (rank f y : ℝ) ≤ (rank f a : ℝ) + (i : ℝ) := by exact_mod_cast (not_lt.mp hgt)
        linarith
      rw [max_eq_right hreal]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ (rank f a ≤ k ∧ k + i < rank f y) := by omega
      simp [this]
  linarith

private lemma expect_finset_sum_disp {P : Type*} [Fintype P] [PartialOrder P]
    {ι : Type*} (s : Finset ι) (F : ι → LinExt P → ℝ) :
    expect P (fun f => ∑ i ∈ s, F i f) = ∑ i ∈ s, expect P (F i) := by
  unfold expect
  rw [Finset.sum_comm, Finset.sum_div]

/-- **Ideal-weight inequality (Eq. 4.1)**: for any nonempty ideal `I ⊆ P`,
    `|I| + 1 - ∑_{a ∈ I} λ_a h_a ≤ ∑_{a ∈ I} Γ_a`. -/
theorem lem_ideal_weight_ineq {I : Finset P} (hI : IsIdeal I) (hIne : I.Nonempty) :
    (I.card : ℝ) + 1 - ∑ a ∈ I, rhoPt I a * expRank P a ≤ ∑ a ∈ I, gammaWt I a := by
  classical
  -- Step 1: Pointwise for every nonempty ideal `J`:
  -- `∑_{a ∈ I} (λ_a 1_{a ∈ J} - min(λ_a, ρ_J({a}))) ≤ ρ_J(P \ I)`.
  have hJ_ineq : ∀ J : Finset P, IsIdeal J → J.Nonempty →
      ∑ a ∈ I, (rhoPt I a * (if a ∈ J then (1 : ℝ) else 0) - min (rhoPt I a) (rhoPt J a)) ≤
        rhoSet J (Finset.univ \ I) := by
    intro J hJ hJne
    let B : Finset P := I.filter fun a => a ∈ J ∧ rhoPt J a < rhoPt I a
    have hBI : B ⊆ I := Finset.filter_subset _ I
    have hdom := rho_ideal_dom hI hJ hJne hBI
    have hBF : B.filter (· ∈ J) = B := by
      ext a; simp only [B, Finset.mem_filter]; tauto
    rw [hBF] at hdom
    have hBU_disj : Disjoint B (Finset.univ \ I) := by
      rw [Finset.disjoint_left]
      intro a haB haU
      exact (Finset.mem_sdiff.mp haU).2 (hBI haB)
    have hrho_union : rhoSet J (B ∪ (Finset.univ \ I)) =
        rhoSet J B + rhoSet J (Finset.univ \ I) := Finset.sum_union hBU_disj
    have hlhs : ∑ a ∈ I, (rhoPt I a * (if a ∈ J then (1 : ℝ) else 0) - min (rhoPt I a) (rhoPt J a)) =
        ∑ a ∈ B, (rhoPt I a - rhoPt J a) := by
      rw [← Finset.sum_subset hBI]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        simp only [ha'.1, ↓reduceIte, mul_one, min_eq_right ha'.2.le]
      · intro a haI haB
        simp only [B, Finset.mem_filter, haI, true_and, not_and, not_lt] at haB
        by_cases haJ : a ∈ J
        · have hle := haB haJ
          simp [haJ, min_eq_left hle]
        · have hz := rhoPt_eq_zero_of_notMem haJ
          simp [haJ, hz, min_eq_right (rhoPt_nonneg I a)]
    rw [hlhs, Finset.sum_sub_distrib]
    change (∑ a ∈ B, rhoPt I a) - rhoSet J B ≤ rhoSet J (Finset.univ \ I)
    linarith
  -- Step 2: Take expectation over `f : LinExt P` and sum over `k ∈ Icc 1 n`.
  have hsum_exp :
      ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          ∑ a ∈ I, (rhoPt I a * (if a ∈ prefixIdeal f k then (1 : ℝ) else 0) -
            min (rhoPt I a) (rhoPt (prefixIdeal f k) a))) ≤
      ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P => rhoSet (prefixIdeal f k) (Finset.univ \ I)) := by
    refine Finset.sum_le_sum fun k hk => expect_mono fun f => ?_
    rw [Finset.mem_Icc] at hk
    exact hJ_ineq (prefixIdeal f k) (prefixIdeal_isIdeal f k) (prefixIdeal_nonempty f hk.1 hk.2)
  -- Evaluate RHS = `n - |I|`.
  have hRHS :
      ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P => rhoSet (prefixIdeal f k) (Finset.univ \ I)) =
      (Fintype.card P : ℝ) - (I.card : ℝ) := by
    have hstep : ∀ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P => rhoSet (prefixIdeal f k) (Finset.univ \ I)) =
        ∑ u ∈ Finset.univ \ I, prob P (fun f : LinExt P => rank f u = k) := fun k hk => by
      rw [Finset.mem_Icc] at hk
      unfold rhoSet
      rw [expect_finset_sum_disp (Finset.univ \ I) (fun u f => rhoPt (prefixIdeal f k) u)]
      refine Finset.sum_congr rfl fun u _ => expect_rhoPt_eq_prob_rank hk.1 hk.2 u
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    simp_rw [sum_prob_rank_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_sdiff : (Finset.univ \ I).card = Fintype.card P - I.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : I.card ≤ Fintype.card P := Finset.card_le_univ I
    rw [hcard_sdiff, Nat.cast_sub hle]
  -- Evaluate LHS = `(n + 1 - ∑_{a ∈ I} λ_a h_a) - ∑_{a ∈ I} Γ_a`.
  have hLHS :
      ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          ∑ a ∈ I, (rhoPt I a * (if a ∈ prefixIdeal f k then (1 : ℝ) else 0) -
            min (rhoPt I a) (rhoPt (prefixIdeal f k) a))) =
      ((Fintype.card P : ℝ) + 1 - ∑ a ∈ I, rhoPt I a * expRank P a) - ∑ a ∈ I, gammaWt I a := by
    have hstep1 : ∀ k ∈ Finset.Icc 1 (Fintype.card P),
        expect P (fun f : LinExt P =>
          ∑ a ∈ I, (rhoPt I a * (if a ∈ prefixIdeal f k then (1 : ℝ) else 0) -
            min (rhoPt I a) (rhoPt (prefixIdeal f k) a))) =
        (∑ a ∈ I, rhoPt I a * expect P (fun f => if a ∈ prefixIdeal f k then (1 : ℝ) else 0)) -
        (∑ a ∈ I, expect P (fun f => min (rhoPt I a) (rhoPt (prefixIdeal f k) a))) := fun k _ => by
      rw [expect_finset_sum_disp I]
      simp_rw [expect_sub, expect_mul_left]
      rw [Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_sub_distrib]
    have h2 : ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        ∑ a ∈ I, expect P (fun f => min (rhoPt I a) (rhoPt (prefixIdeal f k) a)) =
        ∑ a ∈ I, gammaWt I a := by
      rw [Finset.sum_comm]; rfl
    rw [h2]
    congr 1
    rw [Finset.sum_comm]
    have h1 : ∀ a ∈ I,
        ∑ k ∈ Finset.Icc 1 (Fintype.card P),
          rhoPt I a * expect P (fun f => if a ∈ prefixIdeal f k then (1 : ℝ) else 0) =
        rhoPt I a * ((Fintype.card P : ℝ) + 1 - expRank P a) := fun a _ => by
      rw [← Finset.mul_sum]
      congr 1
      rw [← expect_finset_sum_disp (Finset.Icc 1 (Fintype.card P))
        (fun k f => if a ∈ prefixIdeal f k then (1 : ℝ) else 0)]
      have hpt : (fun f : LinExt P => ∑ k ∈ Finset.Icc 1 (Fintype.card P),
            if a ∈ prefixIdeal f k then (1 : ℝ) else 0) =
          fun f => ((Fintype.card P : ℝ) + 1) - (rank f a : ℝ) := by
        ext f
        have hpos := rank_pos f a
        have hle := rank_le_card f a
        have hfilter_eq : (Finset.Icc 1 (Fintype.card P)).filter (fun k => a ∈ prefixIdeal f k) =
            Finset.Icc (rank f a) (Fintype.card P) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, prefixIdeal, Finset.mem_univ, true_and]
          omega
        rw [Finset.sum_boole, hfilter_eq, Nat.card_Icc,
          Nat.cast_sub (by omega : rank f a ≤ Fintype.card P + 1), Nat.cast_add, Nat.cast_one]
      rw [hpt, expect_sub, expect_const]
      rfl
    rw [Finset.sum_congr rfl h1]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, rhoSet_univ_of_nonempty hIne, one_mul]
  linarith

end PrefixProductLaw

section CertSoundness

/-- Real-valued piecewise-constant potential corresponding to a sorted table `phi`. -/
noncomputable def evalPhiReal : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | [(_, v)], _ => (v : ℝ) / 1000000
  | (_, v) :: (t', v') :: rest, x =>
      if x < (t' : ℝ) / 1000 then (v : ℝ) / 1000000
      else evalPhiReal ((t', v') :: rest) x

lemma evalPhiReal_le_cap :
    ∀ (phi : List (ℕ × ℕ)), checkPhiSorted phi = true →
      ∀ x : ℝ, evalPhiReal phi x ≤ 967967 / 1000000
  | [], h, _ => by simp [checkPhiSorted] at h
  | [(_, v)], h, _ => by
    simp only [checkPhiSorted, decide_eq_true_eq] at h
    have hv : (v : ℝ) ≤ 967967 := by exact_mod_cast h
    unfold evalPhiReal; linarith
  | (t1, v1) :: (t2, v2) :: rest, h, x => by
    simp only [checkPhiSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold evalPhiReal
    split_ifs
    · have hv : (v1 : ℝ) ≤ 967967 := by exact_mod_cast h.1.2.2
      linarith
    · exact evalPhiReal_le_cap ((t2, v2) :: rest) h.2 x

lemma evalPhiReal_mono :
    ∀ (phi : List (ℕ × ℕ)), checkPhiSorted phi = true →
      ∀ {x y : ℝ}, x ≤ y → evalPhiReal phi x ≤ evalPhiReal phi y
  | [], h, _, _, _ => by simp [checkPhiSorted] at h
  | [(_, _)], _, _, _, _ => le_rfl
  | (t1, v1) :: (t2, v2) :: rest, h, x, y, hxy => by
    simp only [checkPhiSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    -- Helper: `v2 / 10^6 ≤ evalPhiReal ((t2, v2) :: rest) z` for any `z`.
    have hge_head : ∀ (l : List (ℕ × ℕ)) (t₀ v₀ : ℕ),
        checkPhiSorted ((t₀, v₀) :: l) = true → ∀ z : ℝ, (v₀ : ℝ) / 1000000 ≤ evalPhiReal ((t₀, v₀) :: l) z := by
      intro l
      induction l with
      | nil => intro _ _ _ _; exact le_rfl
      | cons p ps ih =>
        intro t₀ v₀ hchk z
        rcases p with ⟨t', v'⟩
        simp only [checkPhiSorted, Bool.and_eq_true, decide_eq_true_eq] at hchk
        unfold evalPhiReal
        split_ifs
        · exact le_rfl
        · have hv : (v₀ : ℝ) / 1000000 ≤ (v' : ℝ) / 1000000 := by
            have : (v₀ : ℝ) ≤ (v' : ℝ) := by exact_mod_cast hchk.1.2.1
            linarith
          exact le_trans hv (ih t' v' hchk.2 z)
    unfold evalPhiReal
    split_ifs with hx hy hy
    · exact le_rfl
    · have hv : (v1 : ℝ) / 1000000 ≤ (v2 : ℝ) / 1000000 := by
        have : (v1 : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast h.1.2.1
        linarith
      exact le_trans hv (hge_head rest t2 v2 h.2 y)
    · linarith
    · exact evalPhiReal_mono ((t2, v2) :: rest) h.2 hxy

private lemma evalPhiNat_foldl_eq (t : ℕ) :
    ∀ (phi : List (ℕ × ℕ)) (acc : ℕ),
      (∀ p ∈ phi, t < p.1) →
      phi.foldl (fun a p => if p.1 ≤ t then p.2 else a) acc = acc
  | [], _, _ => rfl
  | p :: ps, acc, hgt => by
    have hp : ¬ p.1 ≤ t := not_le.mpr (hgt p (List.mem_cons_self ..))
    simp only [List.foldl_cons, hp, ↓reduceIte]
    exact evalPhiNat_foldl_eq t ps acc fun q hq => hgt q (List.mem_cons_of_mem _ hq)

private lemma checkPhiSorted_tail_gt :
    ∀ (t₀ v₀ : ℕ) (rest : List (ℕ × ℕ)),
      checkPhiSorted ((t₀, v₀) :: rest) = true → ∀ p ∈ rest, t₀ < p.1
  | _, _, [], _, _, hp => by simp at hp
  | t₀, v₀, (t1, v1) :: ps, hchk, p, hp => by
    simp only [checkPhiSorted, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hchk.1.1
    · exact lt_trans hchk.1.1 (checkPhiSorted_tail_gt t1 v1 ps hchk.2 p hmem)

lemma evalPhiNat_le_evalPhiReal :
    ∀ (phi : List (ℕ × ℕ)), checkPhiSorted phi = true →
      ∀ (t : ℕ) (x : ℝ), (t : ℝ) / 1000 ≤ x →
        (evalPhiNat phi t : ℝ) / 1000000 ≤ evalPhiReal phi x
  | [], h, _, _, _ => by simp [checkPhiSorted] at h
  | [(t1, v1)], _, t, _, _ => by
    unfold evalPhiNat evalPhiReal
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases ht1 : t1 ≤ t
    · simp only [ht1, ↓reduceIte, le_rfl]
    · simp only [ht1, ↓reduceIte, Nat.cast_zero, zero_div]
      positivity
  | (t1, v1) :: (t2, v2) :: rest, hchk, t, x, htx => by
    have hchk' := hchk
    simp only [checkPhiSorted, Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases ht2 : t2 ≤ t
    · -- Both `t1 ≤ t` and `t2 ≤ t`, and `(t2 : ℝ) / 1000 ≤ x`.
      have ht1 : t1 ≤ t := le_trans hchk.1.1.le ht2
      have htx2 : ¬ x < (t2 : ℝ) / 1000 := by
        have : (t2 : ℝ) / 1000 ≤ (t : ℝ) / 1000 := by
          have : (t2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
          linarith
        linarith
      have hfold : evalPhiNat ((t1, v1) :: (t2, v2) :: rest) t = evalPhiNat ((t2, v2) :: rest) t := by
        unfold evalPhiNat
        simp only [List.foldl_cons, ht1, ht2, ↓reduceIte]
      rw [hfold]
      unfold evalPhiReal
      simp only [htx2, ↓reduceIte]
      exact evalPhiNat_le_evalPhiReal ((t2, v2) :: rest) hchk.2 t x htx
    · push Not at ht2
      -- All elements of `(t2, v2) :: rest` have `.1 > t`.
      have hgt : ∀ p ∈ (t2, v2) :: rest, t < p.1 := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ht2
        · exact lt_trans ht2 (checkPhiSorted_tail_gt t2 v2 rest hchk.2 p hmem)
      have hval : evalPhiNat ((t1, v1) :: (t2, v2) :: rest) t = if t1 ≤ t then v1 else 0 := by
        unfold evalPhiNat
        simp only [List.foldl_cons]
        exact evalPhiNat_foldl_eq t ((t2, v2) :: rest) _ hgt
      rw [hval]
      have hge_v1 : (v1 : ℝ) / 1000000 ≤ evalPhiReal ((t1, v1) :: (t2, v2) :: rest) x := by
        by_cases hx2 : x < (t2 : ℝ) / 1000
        · unfold evalPhiReal; simp [hx2]
        · push Not at hx2
          have ht12 : (t1 : ℝ) / 1000 < (t2 : ℝ) / 1000 := by
            have : (t1 : ℝ) < (t2 : ℝ) := by exact_mod_cast hchk.1.1
            linarith
          have h0 : evalPhiReal ((t1, v1) :: (t2, v2) :: rest) ((t1 : ℝ) / 1000) = (v1 : ℝ) / 1000000 := by
            unfold evalPhiReal; simp [ht12]
          rw [← h0]
          exact evalPhiReal_mono ((t1, v1) :: (t2, v2) :: rest) hchk' (le_trans ht12.le hx2)
      split_ifs
      · exact hge_v1
      · simp only [Nat.cast_zero, zero_div]
        have hv1_nn : (0 : ℝ) ≤ (v1 : ℝ) / 1000000 := by positivity
        linarith

/-- Decomposition of `evalPhiReal`: given `x ≥ T₀ / 1000`, `x` lands in some breakpoint `(T, V)` of `phi`. -/
lemma evalPhiReal_exists_mem :
    ∀ (phi : List (ℕ × ℕ)) (T₀ : ℕ), checkPhiTable T₀ phi = true →
      ∀ x : ℝ, (T₀ : ℝ) / 1000 ≤ x →
        ∃ p ∈ phi, (p.1 : ℝ) / 1000 ≤ x ∧ evalPhiReal phi x = (p.2 : ℝ) / 1000000
  | [], _, h, _, _ => by simp [checkPhiTable] at h
  | [(t1, v1)], T₀, h, x, hx => by
    simp only [checkPhiTable, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨(t1, v1), List.mem_cons_self .., hx, rfl⟩
  | (t1, v1) :: (t2, v2) :: rest, T₀, h, x, hx => by
    simp only [checkPhiTable, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hsorted⟩ := h
    by_cases hx2 : x < (t2 : ℝ) / 1000
    · refine ⟨(t1, v1), List.mem_cons_self .., hx, ?_⟩
      unfold evalPhiReal; simp [hx2]
    · push Not at hx2
      have hsorted' : checkPhiSorted ((t2, v2) :: rest) = true := by
        simp only [checkPhiSorted, Bool.and_eq_true] at hsorted; exact hsorted.2
      have htbl : checkPhiTable t2 ((t2, v2) :: rest) = true := by
        simp [checkPhiTable, hsorted']
      obtain ⟨p, hp_mem, hp_le, hp_eq⟩ := evalPhiReal_exists_mem ((t2, v2) :: rest) t2 htbl x hx2
      refine ⟨p, List.mem_cons_of_mem _ hp_mem, hp_le, ?_⟩
      unfold evalPhiReal; simp [hx2, hp_eq]

/-- Covering lemma for `checkUSteps`: any `d` with `u_lo / 1000 ≤ d ≤ (1000 * j - T) / 1000`
    falls into a certified interval `[a / 1000, b / 1000)`. -/
lemma checkUSteps_exists {j T old : ℕ} {nextPhi : List (ℕ × ℕ)} :
    ∀ (u_lo : ℕ) (u_his : List ℕ),
      checkUSteps j T old nextPhi u_lo u_his = true →
      ∀ d : ℝ, (u_lo : ℝ) / 1000 ≤ d → (T : ℝ) / 1000 + d ≤ (j : ℝ) →
        ∃ a b : ℕ, u_lo ≤ a ∧ a < b ∧ (a : ℝ) / 1000 ≤ d ∧ d < (b : ℝ) / 1000 ∧
          old + edgeCostNat j T a b ≤ evalPhiNat nextPhi (T + a)
  | u_lo, [], hchk, d, hlo, hhi => by
    simp only [checkUSteps, decide_eq_true_eq] at hchk
    have hgt : (1000 * (j : ℝ)) < (T : ℝ) + (u_lo : ℝ) := by exact_mod_cast hchk
    linarith
  | u_lo, u_hi :: rest, hchk, d, hlo, hhi => by
    simp only [checkUSteps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hlt, hcost⟩, hrest⟩ := hchk
    by_cases hdu : d < (u_hi : ℝ) / 1000
    · exact ⟨u_lo, u_hi, le_rfl, hlt, hlo, hdu, hcost⟩
    · push Not at hdu
      obtain ⟨a, b, ha, hab, hda, hdb, hc⟩ := checkUSteps_exists u_hi rest hrest d hdu hhi
      exact ⟨a, b, le_trans hlt.le ha, hab, hda, hdb, hc⟩

/-- Extract a `u_his` list from `checkStepRows` matching any `(T, old) ∈ prevPhi`. -/
lemma checkStepRows_mem {j : ℕ} {nextPhi : List (ℕ × ℕ)} :
    ∀ (ps : List (ℕ × ℕ)) (us : List (List ℕ)),
      checkStepRows j nextPhi ps us = true →
      ∀ p ∈ ps, ∃ u_his : List ℕ, checkUSteps j p.1 p.2 nextPhi 789 u_his = true
  | [], _, _, _, hp => by simp at hp
  | _ :: _, [], hchk, _, _ => by simp [checkStepRows] at hchk
  | (T, old) :: ps, u_his :: us, hchk, p, hp => by
    simp only [checkStepRows, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨u_his, hchk.1⟩
    · exact checkStepRows_mem ps us hchk.2 p hmem

private lemma div_le_ceilDiv_real {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb_pos]
  unfold ceilDiv
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hmod
    omega
  exact_mod_cast hnat

/-- Real-valued soundness of `hUpperNat`: for incomparable `x, y` with `p ≤ qCut` and
    `d < u_hi / 1000`, we have `ℓ ≤ hUpperNat u_hi / 1000`. -/
lemma hUpperNat_sound {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut)
    {u_hi : ℕ} (hd : expRank P y - expRank P x < (u_hi : ℝ) / 1000) :
    probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1) ≤
      (hUpperNat u_hi : ℝ) / 1000 := by
  unfold hUpperNat
  by_cases hle : u_hi ≤ 1599
  · simp only [hle, ↓reduceIte]
    let idx : ℕ := if u_hi ≤ 792 then 0 else (u_hi - 790) / 3
    have hidx_lt : idx < 270 := by dsimp only [idx]; split_ifs <;> omega
    have hu_le : u_hi ≤ 789 + 3 * idx + 3 := by dsimp only [idx]; split_ifs <;> omega
    have hd' : expRank P y - expRank P x < ((789 + 3 * idx + 3 : ℕ) : ℝ) / 1000 := by
      have : (u_hi : ℝ) ≤ ((789 + 3 * idx + 3 : ℕ) : ℝ) := by exact_mod_cast hu_le
      linarith
    exact (ell_lt_hTable h1 h2 hp hidx_lt hd').le
  · simp only [hle, ↓reduceIte]
    have htail := expRank_sub_gt_016_ell h1 h2 hp
    have hceil := div_le_ceilDiv_real (a := 100 * u_hi) (b := 16) (by omega)
    have hcast : ((100 * u_hi : ℕ) : ℝ) = 100 * (u_hi : ℝ) := by push_cast; ring
    rw [hcast] at hceil
    linarith

/-- Real-valued soundness of `edgeCostNat` for a single step `j` (given the 4-branch Eq. (4.3)
    hypotheses on `F_j` and the side wait-time bounds on `w_x`, plus `w_m` when `j = 1`). -/
lemma edgeCostNat_sound {j T u_lo u_hi : ℕ} (hu_lo : 789 ≤ u_lo) (hlu : u_lo < u_hi)
    {t_prev d_j t_next w_x w_m F_j : ℝ}
    (ht_prev : (T : ℝ) / 1000 ≤ t_prev)
    (hd_lo : (u_lo : ℝ) / 1000 ≤ d_j)
    (hd_hi : d_j < (u_hi : ℝ) / 1000)
    (ht_next : t_next ≤ (j : ℝ) + 1)
    (hw_r : (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * w_x ≤ d_j)
    (hw_l : (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * w_x ≤ t_next - (t_prev + d_j))
    (hw_m1 : j = 1 → 1 ≤ w_m ∧ (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * w_m ≤ d_j)
    (hF : F_j ≤ 0 ∨ ∃ (lam ell : ℝ), 0 ≤ lam ∧ 1 ≤ ell ∧ ell ≤ (hUpperNat u_hi : ℝ) / 1000 ∧
      F_j ≤ lam * (w_x - (t_prev + d_j + 1 / 4)) ∧
      F_j ≤ 1 - lam * (t_prev + d_j + 1 / 4) ∧
      F_j ≤ qCut + lam * (qCut * ell - (t_prev + 1 / 4)) ∧
      F_j ≤ qCut + qCut / ell + lam * (qCut * ell - (t_prev + 1 / 4) - sCut)) :
    F_j + (if j = 1 then 1 / 4 - 1 / (4 * w_m) else 0) ≤
      (edgeCostNat j T u_lo u_hi : ℝ) / 1000000 := by
  -- Separate the `j = 1` central term from the base `F_j` bound.
  have hcentral : (if j = 1 then 1 / 4 - 1 / (4 * w_m) else 0) ≤
      (if j = 1 then ((250000 - 37500000 / (u_hi - 430) : ℕ) : ℝ) / 1000000 else 0) := by
    by_cases hj1 : j = 1
    · simp only [hj1, ↓reduceIte]
      obtain ⟨hwm1, hwm_d⟩ := hw_m1 hj1
      have hu430 : 430 < u_hi := by omega
      have hwm_lt : w_m < ((u_hi - 430 : ℕ) : ℝ) / 150 := by
        rw [Nat.cast_sub (by omega : 430 ≤ u_hi)]
        linarith
      have hdiv_le : ((37500000 / (u_hi - 430) : ℕ) : ℝ) / 1000000 ≤ 1 / (4 * w_m) := by
        have hnat : (37500000 / (u_hi - 430)) * (u_hi - 430) ≤ 37500000 := Nat.div_mul_le_self _ _
        have hreal : ((37500000 / (u_hi - 430) : ℕ) : ℝ) * ((u_hi - 430 : ℕ) : ℝ) ≤ 37500000 := by
          exact_mod_cast hnat
        have hu_pos : (0 : ℝ) < ((u_hi - 430 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u_hi - 430)
        have h1' : ((37500000 / (u_hi - 430) : ℕ) : ℝ) ≤ 37500000 / ((u_hi - 430 : ℕ) : ℝ) :=
          (le_div_iff₀ hu_pos).mpr hreal
        have h2' : 37500000 / ((u_hi - 430 : ℕ) : ℝ) / 1000000 ≤ 1 / (4 * w_m) := by
          have hsimp : 37500000 / ((u_hi - 430 : ℕ) : ℝ) / 1000000 =
              150 / (4 * ((u_hi - 430 : ℕ) : ℝ)) := by ring
          rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 150 * w_m < ((u_hi - 430 : ℕ) : ℝ) := by linarith
          linarith
        linarith
      have hle250 : 37500000 / (u_hi - 430) ≤ 250000 := by
        have hwm_ge : (150 : ℝ) < ((u_hi - 430 : ℕ) : ℝ) := by linarith
        have hnat_ge : 150 ≤ u_hi - 430 := by
          have : (150 : ℝ) ≤ ((u_hi - 430 : ℕ) : ℝ) := hwm_ge.le
          exact_mod_cast this
        exact Nat.div_le_of_le_mul (by omega)
      rw [Nat.cast_sub hle250]
      push_cast
      linarith
    · simp [hj1]
  -- Bound `F_j` by the `base` part of `edgeCostNat`.
  set r : ℕ := T + 250
  set w_top : ℕ := min u_hi (1000 * (j + 1) - T - u_lo)
  let base : ℕ :=
    if 430 < w_top then
      let w := w_top - 430
      if 3000 * (u_lo + r) < 20000 * w then
        let a := 20000 * w - 3000 * (u_lo + r)
        let ellN := hUpperNat u_hi
        let c1 := ceilDiv (1000000 * a) (20000 * w)
        let c2 :=
          if 311 * ellN ≤ 1000 * r then
            let b_pos := 1000 * r - 311 * ellN
            ceilDiv (311000 * a) (a + 3 * b_pos)
          else
            let b_neg := 311 * ellN - 1000 * r
            if b_neg ≤ 689000 then
              ceilDiv (311000000 * (ellN - r)) (689 * ellN)
            else
              311000 + ceilDiv (689000 * b_neg) (1000 * (u_lo + r) + b_neg)
        min c1 c2
      else 0
    else 0
  have hedge_nat : edgeCostNat j T u_lo u_hi =
      if j = 1 then base + (250000 - 37500000 / (u_hi - 430)) else base := rfl
  have hedge_eq : (edgeCostNat j T u_lo u_hi : ℝ) / 1000000 =
      (base : ℝ) / 1000000 +
        (if j = 1 then ((250000 - 37500000 / (u_hi - 430) : ℕ) : ℝ) / 1000000 else 0) := by
    rw [hedge_nat]
    split_ifs <;> push_cast <;> ring
  rw [hedge_eq]
  suffices hbase : F_j ≤ (base : ℝ) / 1000000 by linarith
  rcases hF with hF0 | ⟨lam, ell, hlam, hell1, hell_ub, hL1, hL2, hL3, hL4⟩
  · exact le_trans hF0 (by positivity)
  -- Check `w_x ≤ (w_top - 430) / 150`.
  have h150_wx1 : 150 * w_x < (u_hi : ℝ) - 430 := by linarith
  have h150_wx2 : 150 * w_x ≤ (1000 * ((j : ℝ) + 1) - (T : ℝ) - (u_lo : ℝ)) - 430 := by linarith
  by_cases hw_pos : 430 < w_top
  · have hwx_le_W : w_x ≤ ((w_top - 430 : ℕ) : ℝ) / 150 := by
      rw [Nat.cast_sub hw_pos.le]
      have hmin : (w_top : ℝ) = min (u_hi : ℝ) ((1000 * (j + 1) - T - u_lo : ℕ) : ℝ) := by
        dsimp only [w_top]; exact_mod_cast rfl
      have hle_top : 150 * w_x ≤ (w_top : ℝ) - 430 := by
        rw [hmin]
        have hsub_cast : ((1000 * (j + 1) - T - u_lo : ℕ) : ℝ) =
            1000 * ((j : ℝ) + 1) - (T : ℝ) - (u_lo : ℝ) := by
          have : T + u_lo ≤ 1000 * (j + 1) := by
            have hwtop_le : w_top ≤ 1000 * (j + 1) - T - u_lo := Nat.min_le_right _ _
            omega
          rw [Nat.cast_sub (by omega : u_lo ≤ 1000 * (j + 1) - T),
            Nat.cast_sub (by omega : T ≤ 1000 * (j + 1))]
          push_cast; ring
        rw [hsub_cast]
        have : 150 * w_x + 430 ≤ min (u_hi : ℝ) (1000 * ((j : ℝ) + 1) - (T : ℝ) - (u_lo : ℝ)) :=
          le_min (by linarith) (by linarith)
        linarith
      linarith
    set w : ℕ := w_top - 430
    set R0 : ℝ := (r : ℝ) / 1000
    set X : ℝ := ((u_lo + r : ℕ) : ℝ) / 1000
    set W : ℝ := (w : ℝ) / 150
    have hR0_le : R0 ≤ t_prev + 1 / 4 := by
      dsimp only [R0, r]; push_cast; linarith
    have hX_le : X ≤ t_prev + d_j + 1 / 4 := by
      dsimp only [X, r]; push_cast; linarith
    have hL1' : F_j ≤ lam * (W - X) := by
      have : w_x - (t_prev + d_j + 1 / 4) ≤ W - X := by linarith
      exact le_trans hL1 (mul_le_mul_of_nonneg_left this hlam)
    have hL2' : F_j ≤ 1 - lam * X := by
      have : lam * X ≤ lam * (t_prev + d_j + 1 / 4) := mul_le_mul_of_nonneg_left hX_le hlam
      linarith
    have hL3' : F_j ≤ qCut + lam * (qCut * ell - R0) := by
      have : lam * (qCut * ell - (t_prev + 1 / 4)) ≤ lam * (qCut * ell - R0) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam
      linarith
    have hL4' : F_j ≤ qCut + qCut / ell + lam * (qCut * ell - R0 - sCut) := by
      have : lam * (qCut * ell - (t_prev + 1 / 4) - sCut) ≤ lam * (qCut * ell - R0 - sCut) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam
      linarith
    by_cases ha_pos : 3000 * (u_lo + r) < 20000 * w
    · set a : ℕ := 20000 * w - 3000 * (u_lo + r)
      set ellN : ℕ := hUpperNat u_hi
      set L : ℝ := (ellN : ℝ) / 1000
      have hA_eq : W - X = (a : ℝ) / 3000000 := by
        dsimp only [W, X, a]
        rw [Nat.cast_sub ha_pos.le]
        push_cast; ring
      have hW_pos : 0 < W := by
        dsimp only [W]; have : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
        linarith
      have hX_pos : 0 < X := by
        dsimp only [X, r]; push_cast; positivity
      have hA_pos : 0 < W - X := by
        rw [hA_eq]; have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        linarith
      -- Bound 1: `F_j ≤ (W - X) / W ≤ c1 / 10^6`.
      have hc1 : F_j ≤ (ceilDiv (1000000 * a) (20000 * w) : ℝ) / 1000000 := by
        have hcomb : W * F_j ≤ W - X := by
          have h1' : X * F_j ≤ X * (lam * (W - X)) := mul_le_mul_of_nonneg_left hL1' hX_pos.le
          have h2' : (W - X) * F_j ≤ (W - X) * (1 - lam * X) :=
            mul_le_mul_of_nonneg_left hL2' hA_pos.le
          linarith
        have hF_le : F_j ≤ (W - X) / W := (le_div_iff₀' hW_pos).mpr hcomb
        have hratio : (W - X) / W = ((1000000 * a : ℕ) : ℝ) / ((20000 * w : ℕ) : ℝ) / 1000000 := by
          rw [hA_eq]; dsimp only [W]; push_cast
          have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
          rw [div_div_div_eq, div_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
        have hceil := div_le_ceilDiv_real (a := 1000000 * a) (b := 20000 * w) (by omega)
        rw [hratio] at hF_le
        linarith
      -- Bound 2: branch on `311 * ellN ≤ 1000 * r` vs `b_neg ≤ 689000` vs `689000 < b_neg`.
      let c2N : ℕ :=
        if 311 * ellN ≤ 1000 * r then
          ceilDiv (311000 * a) (a + 3 * (1000 * r - 311 * ellN))
        else if 311 * ellN - 1000 * r ≤ 689000 then
          ceilDiv (311000000 * (ellN - r)) (689 * ellN)
        else
          311000 + ceilDiv (689000 * (311 * ellN - 1000 * r))
            (1000 * (u_lo + r) + (311 * ellN - 1000 * r))
      have hbase_eq : base = min (ceilDiv (1000000 * a) (20000 * w)) c2N := by
        dsimp only [base, c2N]
        rw [ite_eq_left_iff.mpr (fun h => (h hw_pos).elim)]
        rw [ite_eq_left_iff.mpr (fun h => (h ha_pos).elim)]
      rw [hbase_eq, Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 1000000)]
      refine le_min hc1 ?_
      dsimp only [c2N]
      by_cases hb1 : 311 * ellN ≤ 1000 * r
      · simp only [hb1, ↓reduceIte]
        set b_pos : ℕ := 1000 * r - 311 * ellN
        set B0 : ℝ := R0 - qCut * L
        have hB0_eq : B0 = (b_pos : ℝ) / 1000000 := by
          dsimp only [B0, R0, L, qCut, b_pos]
          rw [Nat.cast_sub hb1]; push_cast; ring
        have hB0_nn : 0 ≤ B0 := by rw [hB0_eq]; positivity
        have hL3'' : F_j ≤ qCut - lam * B0 := by
          have : qCut * ell - R0 ≤ -B0 := by
            dsimp only [B0, qCut]; linarith
          have := mul_le_mul_of_nonneg_left this hlam
          linarith
        have hcomb : ((W - X) + B0) * F_j ≤ qCut * (W - X) := by
          have h1' : B0 * F_j ≤ B0 * (lam * (W - X)) := mul_le_mul_of_nonneg_left hL1' hB0_nn
          have h2' : (W - X) * F_j ≤ (W - X) * (qCut - lam * B0) :=
            mul_le_mul_of_nonneg_left hL3'' hA_pos.le
          linarith
        have hF_le : F_j ≤ qCut * (W - X) / ((W - X) + B0) :=
          (le_div_iff₀' (by linarith)).mpr hcomb
        have hden_pos : 0 < a + 3 * b_pos := by omega
        have hratio : qCut * (W - X) / ((W - X) + B0) =
            ((311000 * a : ℕ) : ℝ) / ((a + 3 * b_pos : ℕ) : ℝ) / 1000000 := by
          rw [hA_eq, hB0_eq]; unfold qCut; push_cast
          have hpos : (0 : ℝ) < (a : ℝ) + 3 * (b_pos : ℝ) := by exact_mod_cast hden_pos
          have hden_ne : (a : ℝ) / 3000000 + (b_pos : ℝ) / 1000000 ≠ 0 := by linarith only [hpos]
          rw [div_div, div_eq_div_iff hden_ne (by positivity)]
          ring
        have hceil := div_le_ceilDiv_real (a := 311000 * a) (b := a + 3 * b_pos) hden_pos
        rw [hratio] at hF_le
        linarith
      · simp only [hb1, ↓reduceIte]
        set b_neg : ℕ := 311 * ellN - 1000 * r
        have hb_neg_pos : 0 < b_neg := by omega
        have hellN_pos : 0 < ellN := by
          have : (1 : ℝ) ≤ (ellN : ℝ) / 1000 := le_trans hell1 hell_ub
          have : (1000 : ℝ) ≤ (ellN : ℝ) := by linarith
          have : 1000 ≤ ellN := by exact_mod_cast this
          omega
        by_cases hb2 : b_neg ≤ 689000
        · simp only [hb2, ↓reduceIte]
          -- Show `F_j ≤ (qCut / sCut) * (1 - R0 / L)`.
          have hR0_lt : R0 < qCut * L := by
            have : (1000 * r : ℝ) < (311 * ellN : ℝ) := by exact_mod_cast (not_le.mp hb1)
            dsimp only [R0, L, qCut]; linarith
          have hqL_sub : qCut * L - R0 ≤ sCut := by
            have : (b_neg : ℝ) ≤ 689000 := by exact_mod_cast hb2
            have hcast : (b_neg : ℝ) = 311 * (ellN : ℝ) - 1000 * (r : ℝ) := by
              dsimp only [b_neg]; rw [Nat.cast_sub (le_of_not_ge hb1)]; push_cast; ring
            dsimp only [R0, L, qCut, sCut]; linarith
          have hF_le : F_j ≤ (qCut / sCut) * (1 - R0 / L) := by
            by_cases hql : qCut * ell ≤ R0
            · have h1' : F_j ≤ qCut := by
                have : lam * (qCut * ell - R0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
                linarith
              have h2' : qCut ≤ (qCut / sCut) * (1 - R0 / L) := by
                have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_trans hell1 hell_ub)
                have hRL : R0 / L < qCut := (div_lt_iff₀ hL_pos).mpr hR0_lt
                unfold qCut at hRL
                unfold qCut sCut
                linarith only [hRL]
              linarith only [h1', h2']
            · push Not at hql
              have hql_s : 0 ≤ R0 + sCut - qCut * ell := by
                have : qCut * ell ≤ qCut * L := mul_le_mul_of_nonneg_left hell_ub (by unfold qCut; norm_num)
                linarith only [hqL_sub, this]
              have hcomb : sCut * F_j ≤ qCut * (1 - R0 / ell) := by
                have h1' := mul_le_mul_of_nonneg_left hL3' hql_s
                have h2' := mul_le_mul_of_nonneg_left hL4' (sub_nonneg.mpr hql.le)
                have hid : (R0 + sCut - qCut * ell) * (qCut + lam * (qCut * ell - R0)) +
                    (qCut * ell - R0) * (qCut + qCut / ell + lam * (qCut * ell - R0 - sCut)) =
                    qCut * (1 - R0 / ell) := by
                  have hell_ne : ell ≠ 0 := by linarith only [hell1]
                  have hq1 : qCut / ell * ell = qCut := div_mul_cancel₀ qCut hell_ne
                  have hq2 : R0 / ell * ell = R0 := div_mul_cancel₀ R0 hell_ne
                  apply mul_right_cancel₀ hell_ne
                  have hLHS : ((R0 + sCut - qCut * ell) * (qCut + lam * (qCut * ell - R0)) +
                      (qCut * ell - R0) * (qCut + qCut / ell + lam * (qCut * ell - R0 - sCut))) * ell =
                      ((R0 + sCut - qCut * ell) * (qCut + lam * (qCut * ell - R0)) +
                      (qCut * ell - R0) * (qCut + lam * (qCut * ell - R0 - sCut))) * ell +
                      (qCut * ell - R0) * (qCut / ell * ell) := by ring
                  have hRHS : qCut * (1 - R0 / ell) * ell = qCut * ell - qCut * (R0 / ell * ell) := by ring
                  rw [hLHS, hRHS, hq1, hq2, show qCut = 311 / 1000 from rfl, show sCut = 689 / 1000 from rfl]
                  ring
                have hsum_w : (R0 + sCut - qCut * ell) * F_j + (qCut * ell - R0) * F_j = sCut * F_j := by ring
                linarith only [h1', h2', hid, hsum_w]
              have hF_ell : F_j ≤ (qCut / sCut) * (1 - R0 / ell) := by
                have hs_pos : (0 : ℝ) < sCut := by unfold sCut; norm_num
                rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hs_pos]
                linarith only [hcomb]
              have hmono_L : 1 - R0 / ell ≤ 1 - R0 / L := by
                have hR0_nn : 0 ≤ R0 := by dsimp only [R0]; positivity
                have := div_le_div_of_nonneg_left hR0_nn (by linarith only [hell1] : 0 < ell) hell_ub
                linarith only [this]
              have hqs_nn : 0 ≤ qCut / sCut := by unfold qCut sCut; norm_num
              exact le_trans hF_ell (mul_le_mul_of_nonneg_left hmono_L hqs_nn)
          have hr_lt_ell : r < ellN := by omega
          have hratio : (qCut / sCut) * (1 - R0 / L) =
              ((311000000 * (ellN - r) : ℕ) : ℝ) / ((689 * ellN : ℕ) : ℝ) / 1000000 := by
            dsimp only [R0, L]; unfold qCut sCut
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr_lt_ell.le]
            push_cast
            have hne : (ellN : ℝ) ≠ 0 := by exact_mod_cast hellN_pos.ne'
            rw [div_div_div_cancel_right₀ (by norm_num : (1000 : ℝ) ≠ 0),
              div_div_div_cancel_right₀ (by norm_num : (1000 : ℝ) ≠ 0)]
            rw [show (1 : ℝ) - (r : ℝ) / (ellN : ℝ) = ((ellN : ℝ) - (r : ℝ)) / (ellN : ℝ) by
              rw [sub_div, div_self hne]]
            rw [mul_div_mul_comm]
            ring
          have hceil := div_le_ceilDiv_real (a := 311000000 * (ellN - r)) (b := 689 * ellN) (by omega)
          rw [hratio] at hF_le
          linarith only [hF_le, hceil]
        · simp only [hb2, ↓reduceIte]
          -- Show `F_j ≤ qCut + sCut * (qCut * L - R0) / (X + (qCut * L - R0))`.
          set Cmax : ℝ := qCut * L - R0
          have hCmax_eq : Cmax = (b_neg : ℝ) / 1000000 := by
            dsimp only [Cmax, R0, L, qCut, b_neg]
            rw [Nat.cast_sub (le_of_not_ge hb1)]; push_cast; ring
          have hCmax_pos : 0 < Cmax := by
            rw [hCmax_eq]; have : (0 : ℝ) < (b_neg : ℝ) := by exact_mod_cast hb_neg_pos
            linarith only [this]
          have hF_le : F_j ≤ qCut + sCut * Cmax / (X + Cmax) := by
            by_cases hql : qCut * ell ≤ R0
            · have h1' : F_j ≤ qCut := by
                have : lam * (qCut * ell - R0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam (by linarith only [hql])
                linarith only [hL3', this]
              have h2' : 0 ≤ sCut * Cmax / (X + Cmax) := by
                have : (0 : ℝ) < sCut := by unfold sCut; norm_num
                positivity
              linarith only [h1', h2']
            · push Not at hql
              set c : ℝ := qCut * ell - R0
              have hc_pos : 0 < c := sub_pos.mpr hql
              have hc_le : c ≤ Cmax := by
                have : qCut * ell ≤ qCut * L := mul_le_mul_of_nonneg_left hell_ub (by unfold qCut; norm_num)
                dsimp only [c, Cmax]; linarith only [this]
              have hcomb : (X + c) * F_j ≤ c + X * qCut := by
                have h1' := mul_le_mul_of_nonneg_left hL2' hc_pos.le
                have h2' := mul_le_mul_of_nonneg_left hL3' hX_pos.le
                have halg : c * (1 - lam * X) + X * (qCut + lam * c) = c + X * qCut := by ring
                have hsum_w : c * F_j + X * F_j = (X + c) * F_j := by ring
                linarith only [h1', h2', halg, hsum_w]
              have hF_c : F_j ≤ qCut + sCut * c / (X + c) := by
                have hXc : 0 < X + c := by linarith only [hX_pos, hc_pos]
                have heq : qCut + sCut * c / (X + c) = (c + X * qCut) / (X + c) := by
                  rw [add_div' _ _ _ hXc.ne']
                  congr 1
                  rw [show qCut = 311 / 1000 from rfl, show sCut = 689 / 1000 from rfl]
                  ring
                rw [heq, le_div_iff₀' hXc]
                exact hcomb
              have hmono_c : c / (X + c) ≤ Cmax / (X + Cmax) := by
                rw [div_le_div_iff₀ (by linarith only [hX_pos, hc_pos]) (by linarith only [hX_pos, hCmax_pos])]
                nlinarith only [hX_pos, hc_le]
              have hs_nn : (0 : ℝ) ≤ sCut := by unfold sCut; norm_num
              have hsc := mul_le_mul_of_nonneg_left hmono_c hs_nn
              linarith only [hF_c, hsc, show sCut * c / (X + c) = sCut * (c / (X + c)) by ring,
                show sCut * Cmax / (X + Cmax) = sCut * (Cmax / (X + Cmax)) by ring]
          have hden_pos : 0 < 1000 * (u_lo + r) + b_neg := by omega
          have hratio : qCut + sCut * Cmax / (X + Cmax) =
              (311000 + ((689000 * b_neg : ℕ) : ℝ) / ((1000 * (u_lo + r) + b_neg : ℕ) : ℝ)) / 1000000 := by
            rw [hCmax_eq]; dsimp only [X]; unfold qCut sCut; push_cast
            have hpos : (0 : ℝ) < 1000 * ((u_lo : ℝ) + (r : ℝ)) + (b_neg : ℝ) := by
              exact_mod_cast hden_pos
            have hden1 : ((u_lo : ℝ) + (r : ℝ)) / 1000 + (b_neg : ℝ) / 1000000 ≠ 0 := by
              linarith only [hpos]
            have h311 : (311000 : ℝ) / 1000000 = 311 / 1000 := by norm_num
            rw [add_div (311000 : ℝ), h311]
            congr 1
            rw [div_div, div_eq_div_iff hden1 (mul_ne_zero hpos.ne' (by norm_num))]
            ring
          have hceil := div_le_ceilDiv_real (a := 689000 * b_neg)
            (b := 1000 * (u_lo + r) + b_neg) hden_pos
          rw [hratio] at hF_le
          push_cast
          linarith only [hF_le, hceil]
    · -- `20000 * w ≤ 3000 * (u_lo + r)` -> `W ≤ X` -> `F_j ≤ 0`.
      have hWX : W ≤ X := by
        have hle : (20000 * w : ℝ) ≤ (3000 * (u_lo + r) : ℝ) := by exact_mod_cast (not_lt.mp ha_pos)
        dsimp only [W, X]; push_cast at hle ⊢; linarith
      have hF0 : F_j ≤ 0 := le_trans hL1' (mul_nonpos_of_nonneg_of_nonpos hlam (by linarith))
      exact le_trans hF0 (by positivity)
  · -- `w_top ≤ 430` -> `w_x ≤ 0` -> `w_x < t_prev + d_j + 1/4` -> `F_j ≤ 0`.
    have hwx_le0 : w_x ≤ 0 := by
      have hwtop_le : w_top ≤ 430 := not_lt.mp hw_pos
      have hmin_le : min u_hi (1000 * (j + 1) - T - u_lo) ≤ 430 := hwtop_le
      rcases le_or_gt u_hi (1000 * (j + 1) - T - u_lo) with h | h
      · rw [min_eq_left h] at hmin_le
        have : (u_hi : ℝ) ≤ 430 := by exact_mod_cast hmin_le
        linarith
      · rw [min_eq_right h.le] at hmin_le
        have hsub : 1000 * (j + 1) ≤ T + u_lo + 430 := by omega
        have hr : 1000 * ((j : ℝ) + 1) ≤ (T : ℝ) + (u_lo : ℝ) + 430 := by exact_mod_cast hsub
        linarith
    have hpos_rhs : 0 ≤ t_prev + d_j + 1 / 4 := by
      have ht0 : 0 ≤ t_prev := le_trans (by positivity) ht_prev
      have hd0 : 0 ≤ d_j := le_trans (by positivity) hd_lo
      linarith
    have hF0 : F_j ≤ 0 := le_trans hL1 (mul_nonpos_of_nonneg_of_nonpos hlam (by linarith))
    exact le_trans hF0 (by positivity)

end CertSoundness

section PropositionDisplacement

/-- One-sided displacement bound: under `N(P, σ) ≤ 311 / 1000`, every `i` satisfies
    `(i + 1) - expRank P (σ i) ≤ 967967 / 1000000`. -/
lemma prop_disp_upper {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut) :
    ∀ i : Fin (Fintype.card P),
      ((i.val + 1 : ℕ) : ℝ) - expRank P (σ i) ≤ 967967 / 1000000 := by
  classical
  let n := Fintype.card P
  by_cases hn0 : n = 0
  · intro i; exact absurd i.isLt (by omega)
  have hn_pos : 0 < n := by omega
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  -- Pick `m_idx : Fin n` maximizing `((i.val + 1 : ℕ) : ℝ) - expRank P (σ i)`.
  obtain ⟨m_idx, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i => ((i.val + 1 : ℕ) : ℝ) - expRank P (σ i))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩)
  suffices hM : ((m_idx.val + 1 : ℕ) : ℝ) - expRank P (σ m_idx) ≤ 967967 / 1000000 by
    intro i; exact le_trans (hm_max i (Finset.mem_univ i)) hM
  set M : ℝ := ((m_idx.val + 1 : ℕ) : ℝ) - expRank P (σ m_idx)
  -- Trivial cases: `M ≤ 0` or `m_idx.val = 0`.
  by_cases hM0 : M ≤ 0
  · linarith
  push Not at hM0
  by_cases hm1 : m_idx.val = 0
  · have hge1 : 1 ≤ expRank P (σ m_idx) := expRank_ge_one _
    have hM_le : M ≤ 0 := by
      dsimp only [M]; rw [hm1]; norm_num; linarith
    linarith
  -- Now `m = m_idx.val + 1 ≥ 2` and `0 < M`.
  let m : ℕ := m_idx.val + 1
  have hm2 : 2 ≤ m := by omega
  have hmn : m ≤ n := m_idx.isLt
  -- Ideal `I = {u : P | (σ.symm u).val < m}`.
  let I : Finset P := Finset.univ.filter fun u : P => (σ.symm u).val < m
  have hI_ideal : IsIdeal I := by
    intro u hu v hvu
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hlt := Fin.lt_def.mp (hlin hvu)
    omega
  have hI_card : I.card = m := by
    have heq : I = (Finset.univ.filter fun i : Fin n => i.val < m).image σ := by
      ext u
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨σ.symm u, h, σ.apply_symm_apply u⟩
      · rintro ⟨i, hi, rfl⟩; simpa using hi
    rw [heq, Finset.card_image_of_injective _ σ.injective]
    have hbij : (Finset.univ.filter fun i : Fin n => i.val < m).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by rw [hI_card]; omega)
  -- Sequence `hVal k` for `0 ≤ k ≤ m`: `hVal 0 = 0`, `hVal k = expRank P (σ ⟨k - 1, _⟩)`.
  let hVal : ℕ → ℝ := fun k =>
    if h : 1 ≤ k ∧ k ≤ n then expRank P (σ ⟨k - 1, by omega⟩) else 0
  have hhVal_eq : ∀ (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n), hVal k = expRank P (σ ⟨k - 1, by omega⟩) :=
    fun k h1 h2 => by dsimp only [hVal]; rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
  let tSeq : ℕ → ℝ := fun j => hVal m - hVal (m - j)
  let dSeq : ℕ → ℝ := fun j => tSeq j - tSeq (j - 1)
  have htSeq0 : tSeq 0 = 0 := by simp [tSeq]
  have hhVal_m : hVal m = expRank P (σ m_idx) := by
    rw [hhVal_eq m (by omega) hmn]
    congr 2
  -- Upper bound `tSeq j ≤ j` for all `j ≤ m`.
  have htSeq_le : ∀ j : ℕ, j ≤ m → tSeq j ≤ (j : ℝ) := fun j hj => by
    by_cases hjm : j = m
    · subst hjm
      have h0 : hVal 0 = 0 := by simp [hVal]
      dsimp only [tSeq]; rw [Nat.sub_self, h0, sub_zero, hhVal_m]
      dsimp only [M] at hM0
      have hm_eq : (m : ℝ) = ((m_idx.val + 1 : ℕ) : ℝ) := rfl
      linarith
    · have hj_lt : j < m := by omega
      let i_j : Fin n := ⟨m - j - 1, by omega⟩
      have hmax_i := hm_max i_j (Finset.mem_univ i_j)
      have hh_mj : hVal (m - j) = expRank P (σ i_j) := hhVal_eq (m - j) (by omega) (by omega)
      dsimp only [tSeq]
      rw [hhVal_m, hh_mj]
      have hnat : (i_j.val + 1 : ℕ) + j = m_idx.val + 1 := by dsimp [i_j, m]; omega
      have hr : ((i_j.val + 1 : ℕ) : ℝ) + (j : ℝ) = ((m_idx.val + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
  -- Spacing lower bound `789 / 1000 ≤ dSeq j` for all `1 ≤ j ≤ m`.
  have hdSeq_ge : ∀ j : ℕ, 1 ≤ j → j ≤ m → (789 / 1000 : ℝ) ≤ dSeq j := fun j hj1 hjm => by
    have hdiff : dSeq j = hVal (m - (j - 1)) - hVal (m - j) := by dsimp only [dSeq, tSeq]; ring
    rw [hdiff]
    by_cases hjeq : j = m
    · subst hjeq
      have h1 : m - (m - 1) = 1 := by omega
      have h0 : m - m = 0 := by omega
      rw [h1, h0]
      have hh0 : hVal 0 = 0 := by simp [hVal]
      have hh1 : hVal 1 = expRank P (σ ⟨0, hn_pos⟩) := hhVal_eq 1 le_rfl hn_pos
      rw [hh0, hh1, sub_zero]
      exact (prop_gap_end_left hord hnb hn_pos).2.1
    · have hj_lt : j < m := by omega
      have hh1 : hVal (m - (j - 1)) = expRank P (σ ⟨(m - j - 1) + 1, by omega⟩) := by
        rw [hhVal_eq (m - (j - 1)) (by omega) (by omega)]
        congr 2; apply Fin.ext; dsimp; omega
      have hh2 : hVal (m - j) = expRank P (σ ⟨m - j - 1, by omega⟩) :=
        hhVal_eq (m - j) (by omega) (by omega)
      rw [hh1, hh2]
      exact prop_gap_spacing hord hnb (i := m - j - 1) (by omega)
  -- Cumulative lower bound `(789 / 1000) * j ≤ tSeq j` for all `j ≤ m`.
  have htSeq_ge : ∀ j : ℕ, j ≤ m → (789 / 1000 : ℝ) * (j : ℝ) ≤ tSeq j := by
    intro j
    induction j with
    | zero => intro _; rw [htSeq0]; norm_num
    | succ j ih =>
      intro hjm
      have h1 := ih (by omega)
      have h2 := hdSeq_ge (j + 1) (by omega) hjm
      dsimp only [dSeq] at h2
      simp only [Nat.add_sub_cancel] at h2
      push_cast; linarith
  -- Side waiting-time bounds on `x = σ ⟨m - 1 - j, _⟩` for `1 ≤ j < m`, and `x_m` at `j = 0`.
  have hwm_wait : (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * waitTime P (σ m_idx) ≤ dSeq 1 := by
    have hdiff : dSeq 1 = expRank P (σ m_idx) - expRank P (σ ⟨m - 2, by omega⟩) := by
      dsimp only [dSeq, tSeq]; rw [Nat.sub_zero, hhVal_m, hhVal_eq (m - 1) (by omega) (by omega)]
      have hidx : (⟨m - 1 - 1, by omega⟩ : Fin n) = ⟨m - 2, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx]; ring
    rw [hdiff]
    have hgw := prop_gap_wait hord hnb (i := m - 2) (by omega)
    have hm_eq : (⟨m - 2 + 1, by omega⟩ : Fin n) = m_idx := by apply Fin.ext; dsimp [m]; omega
    rw [hm_eq] at hgw
    have := le_max_right (waitTime P (σ ⟨m - 2, by omega⟩)) (waitTime P (σ m_idx))
    linarith
  have hwx_wait_r : ∀ j : ℕ, 1 ≤ j → j < m →
      (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * waitTime P (σ ⟨m - 1 - j, by omega⟩) ≤ dSeq j := by
    intro j hj1 hjm
    have hdiff : dSeq j = expRank P (σ ⟨(m - 1 - j) + 1, by omega⟩) -
        expRank P (σ ⟨m - 1 - j, by omega⟩) := by
      have h1 : dSeq j = hVal (m - (j - 1)) - hVal (m - j) := by dsimp only [dSeq, tSeq]; ring
      rw [h1, hhVal_eq (m - (j - 1)) (by omega) (by omega), hhVal_eq (m - j) (by omega) (by omega)]
      congr 2
      · congr 1; apply Fin.ext; dsimp; omega
      · congr 1; apply Fin.ext; dsimp; omega
    rw [hdiff]
    have hgw := prop_gap_wait hord hnb (i := m - 1 - j) (by omega)
    have := le_max_left (waitTime P (σ ⟨m - 1 - j, by omega⟩)) (waitTime P (σ ⟨m - 1 - j + 1, by omega⟩))
    linarith
  have hwx_wait_l : ∀ j : ℕ, 1 ≤ j → j < m →
      (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * waitTime P (σ ⟨m - 1 - j, by omega⟩) ≤ dSeq (j + 1) := by
    intro j hj1 hjm
    have hdiff : dSeq (j + 1) = hVal (m - j) - hVal (m - (j + 1)) := by
      dsimp only [dSeq, tSeq]; simp only [Nat.add_sub_cancel]; ring
    rw [hdiff]
    by_cases hlast : j + 1 = m
    · have h0 : m - (j + 1) = 0 := by omega
      have h1 : m - j = 1 := by omega
      rw [h0, h1]
      have hh0 : hVal 0 = 0 := by simp [hVal]
      have hh1 : hVal 1 = expRank P (σ ⟨0, hn_pos⟩) := hhVal_eq 1 le_rfl hn_pos
      rw [hh0, hh1, sub_zero]
      have heq0 : (⟨m - 1 - j, by omega⟩ : Fin n) = ⟨0, hn_pos⟩ := by apply Fin.ext; dsimp; omega
      rw [heq0]
      exact (prop_gap_end_left hord hnb hn_pos).2.2
    · have hh1 : hVal (m - j) = expRank P (σ ⟨(m - 1 - (j + 1)) + 1, by omega⟩) := by
        rw [hhVal_eq (m - j) (by omega) (by omega)]
        congr 2; apply Fin.ext; dsimp; omega
      have hh2 : hVal (m - (j + 1)) = expRank P (σ ⟨m - 1 - (j + 1), by omega⟩) := by
        rw [hhVal_eq (m - (j + 1)) (by omega) (by omega)]
        congr 2; apply Fin.ext; dsimp; omega
      rw [hh1, hh2]
      have hgw := prop_gap_wait hord hnb (i := m - 1 - (j + 1)) (by omega)
      have heq_idx : (⟨m - 1 - (j + 1) + 1, by omega⟩ : Fin n) = ⟨m - 1 - j, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [heq_idx] at hgw ⊢
      have := le_max_right (waitTime P (σ ⟨m - 1 - (j + 1), by omega⟩))
        (waitTime P (σ ⟨m - 1 - j, by omega⟩))
      linarith
  -- Indexed weights `λSeq j`, `ΓSeq j`, `FSeq j` for `j < m`.
  let lamSeq : ℕ → ℝ := fun j => if h : j < m then rhoPt I (σ ⟨m - 1 - j, by omega⟩) else 0
  let gamSeq : ℕ → ℝ := fun j => if h : j < m then gammaWt I (σ ⟨m - 1 - j, by omega⟩) else 0
  let FSeq : ℕ → ℝ := fun j => gamSeq j - lamSeq j * (tSeq j + 1 / 4)
  -- Eq. (4.2): `M ≤ 1 / 4 - 1 + FSeq 0 + ∑_{j=1}^{m-1} FSeq j`.
  have hEq42 : M ≤ 1 / 4 - 1 + FSeq 0 + ∑ j ∈ Finset.Icc 1 (m - 1), FSeq j := by
    have hideal := lem_ideal_weight_ineq hI_ideal hI_ne
    rw [hI_card] at hideal
    -- Reindex sums over `I` as sums over `j ∈ Finset.range m` via `j ↦ σ ⟨m - 1 - j, _⟩`.
    have hsum_reindex : ∀ g : P → ℝ,
        ∑ a ∈ I, g a = ∑ j ∈ Finset.range m, if h : j < m then g (σ ⟨m - 1 - j, by omega⟩) else 0 := by
      intro g
      refine Finset.sum_bij (fun a ha => m - 1 - (σ.symm a).val) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        apply σ.symm.injective; apply Fin.ext; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨σ ⟨m - 1 - j, by omega⟩, ?_, ?_⟩
        · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]; omega
        · simp only [Equiv.symm_apply_apply]; omega
      · intro a ha
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hj : m - 1 - (σ.symm a).val < m := by omega
        simp only [hj, ↓reduceDIte]
        congr 1
        have hidx : (⟨m - 1 - (m - 1 - (σ.symm a).val), by omega⟩ : Fin n) = σ.symm a := by
          ext; dsimp; omega
        rw [hidx, σ.apply_symm_apply]
    have hsum_lam : ∑ j ∈ Finset.range m, lamSeq j = 1 := by
      have := rhoSet_univ_of_nonempty hI_ne
      rw [hsum_reindex] at this
      exact this
    have hsum_gam : ∑ j ∈ Finset.range m, gamSeq j = ∑ a ∈ I, gammaWt I a :=
      (hsum_reindex (gammaWt I)).symm
    have hsum_lam_h : ∑ j ∈ Finset.range m, lamSeq j * hVal (m - j) =
        ∑ a ∈ I, rhoPt I a * expRank P a := by
      rw [hsum_reindex (fun a => rhoPt I a * expRank P a)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      dsimp only [lamSeq]
      simp only [hj, ↓reduceDIte]
      rw [hhVal_eq (m - j) (by omega) (by omega)]
      congr 3; apply Fin.ext; dsimp; omega
    have hsum_F : FSeq 0 + ∑ j ∈ Finset.Icc 1 (m - 1), FSeq j = ∑ j ∈ Finset.range m, FSeq j := by
      have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
    rw [add_assoc (1 / 4 - 1), hsum_F]
    have hF_expand : ∑ j ∈ Finset.range m, FSeq j =
        (∑ j ∈ Finset.range m, gamSeq j) -
        (hVal m + 1 / 4) * (∑ j ∈ Finset.range m, lamSeq j) +
        (∑ j ∈ Finset.range m, lamSeq j * hVal (m - j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [FSeq, tSeq]; ring
    rw [hF_expand, hsum_gam, hsum_lam, hsum_lam_h, mul_one, hhVal_m]
    have hm_eq : (m : ℝ) = ((m_idx.val + 1 : ℕ) : ℝ) := rfl
    dsimp only [M]
    linarith
  -- Central term bound: `1 / 4 - 1 + FSeq 0 ≤ 1 / 4 - 1 / (4 * w_m)`.
  have hcentral : 1 / 4 - 1 + FSeq 0 ≤ 1 / 4 - 1 / (4 * waitTime P (σ m_idx)) := by
    have hwm_ge1 : 1 ≤ waitTime P (σ m_idx) := waitTime_ge_one _
    have hwm_pos : 0 < waitTime P (σ m_idx) := by linarith
    have h0lt : 0 < m := by omega
    have hidx0 : (⟨m - 1 - 0, by omega⟩ : Fin n) = m_idx := by apply Fin.ext; rfl
    have hlam0 : lamSeq 0 = rhoPt I (σ m_idx) := by
      dsimp only [lamSeq]; simp only [h0lt, ↓reduceDIte, hidx0]
    have hgam0 : gamSeq 0 = gammaWt I (σ m_idx) := by
      dsimp only [gamSeq]; simp only [h0lt, ↓reduceDIte, hidx0]
    have hg1 : gamSeq 0 ≤ 1 := hgam0 ▸ gammaWt_le_one I (σ m_idx)
    have hg2 : gamSeq 0 ≤ lamSeq 0 * waitTime P (σ m_idx) := by
      rw [hgam0, hlam0]; exact gammaWt_le_mul_waitTime I (σ m_idx)
    have hF0 : FSeq 0 = gamSeq 0 - lamSeq 0 * (1 / 4) := by
      dsimp only [FSeq]; rw [htSeq0, zero_add]
    rw [hF0]
    by_cases hlw : lamSeq 0 * waitTime P (σ m_idx) ≤ 1
    · have h1' : lamSeq 0 ≤ 1 / waitTime P (σ m_idx) := (le_div_iff₀ hwm_pos).mpr hlw
      have h2' : gamSeq 0 - lamSeq 0 * (1 / 4) ≤ lamSeq 0 * (waitTime P (σ m_idx) - 1 / 4) := by
        linarith
      have h3' : lamSeq 0 * (waitTime P (σ m_idx) - 1 / 4) ≤
          (1 / waitTime P (σ m_idx)) * (waitTime P (σ m_idx) - 1 / 4) :=
        mul_le_mul_of_nonneg_right h1' (by linarith)
      have h4' : (1 / waitTime P (σ m_idx)) * (waitTime P (σ m_idx) - 1 / 4) =
          1 - 1 / (4 * waitTime P (σ m_idx)) := by
        field_simp [hwm_pos.ne']
      linarith
    · push Not at hlw
      have h1' : 1 / waitTime P (σ m_idx) ≤ lamSeq 0 := (div_le_iff₀ hwm_pos).mpr hlw.le
      have h2' : 1 / (4 * waitTime P (σ m_idx)) = (1 / waitTime P (σ m_idx)) * (1 / 4) := by ring
      linarith
  -- Eq. (4.3) 4-branch bound on `FSeq j` for every `1 ≤ j ≤ m - 1`.
  have hEq43 : ∀ j : ℕ, 1 ≤ j → j < m →
      FSeq j ≤ 0 ∨
      ∃ (lam ell : ℝ), 0 ≤ lam ∧ 1 ≤ ell ∧
        (∀ u_hi : ℕ, dSeq j < (u_hi : ℝ) / 1000 → ell ≤ (hUpperNat u_hi : ℝ) / 1000) ∧
        FSeq j ≤ lam * (waitTime P (σ ⟨m - 1 - j, by omega⟩) - (tSeq (j - 1) + dSeq j + 1 / 4)) ∧
        FSeq j ≤ 1 - lam * (tSeq (j - 1) + dSeq j + 1 / 4) ∧
        FSeq j ≤ qCut + lam * (qCut * ell - (tSeq (j - 1) + 1 / 4)) ∧
        FSeq j ≤ qCut + qCut / ell + lam * (qCut * ell - (tSeq (j - 1) + 1 / 4) - sCut) := by
    intro j hj1 hjm
    let x := σ ⟨m - 1 - j, by omega⟩
    let y := σ ⟨m - 1 - j + 1, by omega⟩
    have hlam_eq : lamSeq j = rhoPt I x := by dsimp only [lamSeq]; simp only [hjm, ↓reduceDIte]; rfl
    have hgam_eq : gamSeq j = gammaWt I x := by dsimp only [gamSeq]; simp only [hjm, ↓reduceDIte]; rfl
    have hlam_nn : 0 ≤ lamSeq j := hlam_eq ▸ rhoPt_nonneg I x
    have htj_eq : tSeq j = tSeq (j - 1) + dSeq j := by dsimp only [dSeq]; ring
    have hd_eq : dSeq j = expRank P y - expRank P x := by
      have h1 : dSeq j = hVal (m - (j - 1)) - hVal (m - j) := by dsimp only [dSeq, tSeq]; ring
      rw [h1, hhVal_eq (m - (j - 1)) (by omega) (by omega), hhVal_eq (m - j) (by omega) (by omega)]
      congr 2
      · congr 1; apply Fin.ext; dsimp; omega
      · congr 1; apply Fin.ext; dsimp; omega
    rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
    · left
      have hgam0 : gamSeq j = 0 := by
        rw [hgam_eq]; unfold gammaWt
        refine Finset.sum_eq_zero fun k _ => ?_
        have hzero : (fun f : LinExt P => min (rhoPt I x) (rhoPt (prefixIdeal f k) x)) = fun _ => 0 := by
          ext f; rw [← hlam_eq, ← hlam0, min_eq_left (rhoPt_nonneg _ _)]
        rw [hzero, expect_const]
      dsimp only [FSeq]; rw [hgam0, ← hlam0]; norm_num
    · right
      -- Since `rhoPt I x > 0`, `x` is maximal in `I`; since `y ∈ I` has larger σ-index, `x` and `y` are incomparable!
      have hyI : y ∈ I := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, y, Equiv.symm_apply_apply]
        omega
      have hxy : x ≠ y := by
        intro h; have := σ.injective h; simp only [Fin.mk.injEq] at this; omega
      have hnx_le_y : ¬ x ≤ y := by
        intro hle
        have hlt := lt_of_le_of_ne hle hxy
        have hz := rhoPt_eq_zero_of_not_max hyI hlt
        linarith
      have hny_le_x : ¬ y ≤ x := by
        intro hle
        have hlt := lt_of_le_of_ne hle hxy.symm
        have hord_lt := Fin.lt_def.mp (hlin hlt)
        simp only [x, y, Equiv.symm_apply_apply] at hord_lt
        omega
      have hp_le : probLt P y x ≤ qCut :=
        le_trans (consec_probLt_and_strict_of_le_third hord hnb3 (i := m - 1 - j) (by omega)).1 hnb
      set p := probLt P y x
      set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
      set ell := p / b
      have hell1 : 1 ≤ ell := one_le_ell_of_incomp hnx_le_y hny_le_x
      have hell_pos : 0 < ell := by linarith
      have hp_pos : 0 < p := probLt_pos_of_incomp hny_le_x hnx_le_y
      have hb_pos : 0 < b := prob_adj_pos hnx_le_y hny_le_x
      have hb_eq : b = p / ell := by dsimp only [ell]; field_simp [hp_pos.ne', hb_pos.ne']
      refine ⟨lamSeq j, ell, hlam_nn, hell1, fun u_hi hdu => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd_eq] at hdu
        exact hUpperNat_sound hnx_le_y hny_le_x hp_le hdu
      · -- Line 1: `Γ_x ≤ λ_x * w_x`.
        have hg := gammaWt_le_mul_waitTime I x
        dsimp only [FSeq]; rw [hgam_eq, hlam_eq, htj_eq]; linarith
      · -- Line 2: `Γ_x ≤ 1`.
        have hg := gammaWt_le_one I x
        dsimp only [FSeq]; rw [hgam_eq, htj_eq]; linarith
      · -- Line 3: `i = 0` truncation bound.
        have hg0 := gammaWt_le_prob_add_tail I x y 0
        have hp0 : prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ (0 : ℕ)) ≤ p := by
          have := prob_diff_le_tail hnx_le_y hny_le_x 0
          simpa using this
        have htail0 : expect P (fun f : LinExt P => max ((rank f y : ℝ) - (rank f x : ℝ) - (0 : ℕ)) 0) ≤
            dSeq j + p * ell := by
          have hid : (fun f : LinExt P => max ((rank f y : ℝ) - (rank f x : ℝ) - ((0 : ℕ) : ℝ)) 0) =
              fun f => ((rank f y : ℝ) - (rank f x : ℝ)) +
                max ((0 : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0 := by
            ext f
            rcases le_total ((rank f y : ℝ) - (rank f x : ℝ)) 0 with h | h
            · rw [Nat.cast_zero, sub_zero, max_eq_right h, max_eq_left (by linarith)]; ring
            · rw [Nat.cast_zero, sub_zero, max_eq_left h, max_eq_right (by linarith)]; ring
          rw [hid, expect_add]
          have hmean : expect P (fun f : LinExt P => (rank f y : ℝ) - (rank f x : ℝ)) = dSeq j := by
            rw [hd_eq]; unfold expRank; rw [expect_sub]
          have hneg : expect P (fun f : LinExt P => max ((0 : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) ≤
              p * ell := by
            have := expect_sub_diff_pos_le hnx_le_y hny_le_x 0
            simpa [p, b, ell] using this
          linarith
        have hF_p : FSeq j ≤ p + lamSeq j * (p * ell - (tSeq (j - 1) + 1 / 4)) := by
          have hmul := mul_le_mul_of_nonneg_left htail0 hlam_nn
          dsimp only [FSeq]; rw [hgam_eq, htj_eq]
          rw [← hlam_eq] at hg0
          linarith
        have hmon : p * ell ≤ qCut * ell := mul_le_mul_of_nonneg_right hp_le hell_pos.le
        have hmon2 := mul_le_mul_of_nonneg_left (show p * ell - (tSeq (j - 1) + 1 / 4) ≤
            qCut * ell - (tSeq (j - 1) + 1 / 4) by linarith) hlam_nn
        linarith
      · -- Line 4: `i = 1` truncation bound.
        have hg1 := gammaWt_le_prob_add_tail I x y 1
        have hp1 : prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ (1 : ℕ)) ≤
            p + p / ell := by
          have h : prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ (1 : ℕ)) ≤
              p * (1 + 1 / ell) ^ 1 := prob_diff_le_tail hnx_le_y hny_le_x 1
          have hr : p * (1 + 1 / ell) ^ 1 = p + p / ell := by ring
          linarith
        have htail1 : expect P (fun f : LinExt P => max ((rank f y : ℝ) - (rank f x : ℝ) - (1 : ℕ)) 0) ≤
            dSeq j - 1 + p * ell + p := by
          have hid : (fun f : LinExt P => max ((rank f y : ℝ) - (rank f x : ℝ) - ((1 : ℕ) : ℝ)) 0) =
              fun f => ((rank f y : ℝ) - (rank f x : ℝ) - 1) +
                max ((1 : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0 := by
            ext f
            rcases le_total ((rank f y : ℝ) - (rank f x : ℝ)) 1 with h | h
            · rw [Nat.cast_one, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
            · rw [Nat.cast_one, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          rw [hid, expect_add]
          have hmean : expect P (fun f : LinExt P => (rank f y : ℝ) - (rank f x : ℝ) - 1) = dSeq j - 1 := by
            rw [hd_eq]; unfold expRank; rw [expect_sub, expect_sub, expect_const]
          have hneg : expect P (fun f : LinExt P => max ((1 : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) ≤
              p * ell + p := by
            have h : expect P (fun f : LinExt P => max (((1 : ℕ) : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) ≤
                p * ell * (1 + 1 / ell) ^ 1 := expect_sub_diff_pos_le hnx_le_y hny_le_x 1
            have hr : p * ell * (1 + 1 / ell) ^ 1 = p * ell + p := by
              field_simp [hell_pos.ne']
            simpa only [Nat.cast_one] using h.trans_eq hr
          linarith
        have hF_p : FSeq j ≤ (p + p / ell) + lamSeq j * (p * (ell + 1) - 1 - (tSeq (j - 1) + 1 / 4)) := by
          have hmul := mul_le_mul_of_nonneg_left htail1 hlam_nn
          dsimp only [FSeq]; rw [hgam_eq, htj_eq]
          rw [← hlam_eq] at hg1
          have hcomb : gammaWt I x ≤ (p + p / ell) + lamSeq j * (dSeq j - 1 + p * ell + p) :=
            le_trans hg1 (add_le_add hp1 hmul)
          have halg : lamSeq j * (dSeq j - 1 + p * ell + p) - lamSeq j * (tSeq (j - 1) + dSeq j + 1 / 4) =
              lamSeq j * (p * (ell + 1) - 1 - (tSeq (j - 1) + 1 / 4)) := by ring
          linarith [hcomb, halg]
        have hmon1 : p + p / ell ≤ qCut + qCut / ell := by
          have := div_le_div_of_nonneg_right hp_le hell_pos.le
          linarith
        have hmon2 : p * (ell + 1) - 1 ≤ qCut * ell - sCut := by
          have := mul_le_mul_of_nonneg_right hp_le (by linarith : 0 ≤ ell + 1)
          have hqs : qCut + sCut = 1 := by unfold qCut sCut; norm_num
          linarith
        have hmon3 := mul_le_mul_of_nonneg_left (show p * (ell + 1) - 1 - (tSeq (j - 1) + 1 / 4) ≤
            qCut * ell - (tSeq (j - 1) + 1 / 4) - sCut by linarith) hlam_nn
        linarith
  -- Linear cutoff: `FSeq j ≤ 0` for EVERY `j ≥ 15` (`j < m`)!
  have hcutoff : ∀ j : ℕ, 15 ≤ j → j < m → FSeq j ≤ 0 := by
    intro j hj15 hjm
    rcases hEq43 j (by omega) hjm with hle0 | ⟨lam, _, hlam, _, _, hL1, _, _, _⟩
    · exact hle0
    · by_contra hpos
      push Not at hpos
      have hw_gt : tSeq (j - 1) + dSeq j + 1 / 4 < waitTime P (σ ⟨m - 1 - j, by omega⟩) := by
        by_contra hle
        push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hle)
        linarith
      have htj_eq : tSeq j = tSeq (j - 1) + dSeq j := by dsimp only [dSeq]; ring
      have hwr := hwx_wait_r j (by omega) hjm
      have hwl := hwx_wait_l j (by omega) hjm
      have htp1 : tSeq (j + 1) ≤ (j : ℝ) + 1 := by
        have := htSeq_le (j + 1) (by omega); push_cast at this; exact this
      have htm1 : (789 / 1000 : ℝ) * ((j : ℝ) - 1) ≤ tSeq (j - 1) := by
        have := htSeq_ge (j - 1) (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at this
        exact this
      have hdj1 : dSeq (j + 1) = tSeq (j + 1) - tSeq j := by
        dsimp only [dSeq]; simp only [Nat.add_sub_cancel]
      have hj_r : (15 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj15
      -- Eliminate `tSeq j`: `0.850 t_j > t_{j-1} + 0.4675` and `1.150 t_j < j + 0.5325`
      -- give `1.150 t_{j-1} + 0.085 < 0.850 j`, contradicting `t_{j-1} ≥ 0.789 (j - 1)` for `j ≥ 15`!
      linarith
  -- Inductive step invariant for `0 ≤ k ≤ min (m - 1) 14`.
  let K : ℕ := min (m - 1) 14
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_le14 : K ≤ 14 := Nat.min_le_right _ _
  have hK_lt_m : K < m := by dsimp only [K]; omega
  have hinv : ∀ k : ℕ, k ≤ K →
      (if 1 ≤ k then 1 / 4 - 1 / (4 * waitTime P (σ m_idx)) else 0) +
        ∑ j ∈ Finset.Icc 1 k, FSeq j ≤ evalPhiReal (phiStep k) (tSeq k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [phiStep, phiStep0, evalPhiReal]
    | succ k ih =>
      intro hkK
      let j := k + 1
      have hj1 : 1 ≤ j := by omega
      have hj14 : j ≤ 14 := by omega
      have hjm : j < m := by omega
      have hprev_inv := ih (by omega)
      -- Obtain the certified transitions for step `j`.
      obtain ⟨us, hus⟩ := all_step_certs_ok j hj1 hj14
      have htbl_prev : checkPhiTable (789 * k) (phiStep k) = true :=
        phiStep_sorted_ok ⟨k, by omega⟩
      have htbl_next : checkPhiTable (789 * j) (phiStep j) = true :=
        phiStep_sorted_ok ⟨j, by omega⟩
      have hsorted_next : checkPhiSorted (phiStep j) = true := by
        cases hphi : phiStep j with
        | nil => rw [hphi] at htbl_next; simp [checkPhiTable] at htbl_next
        | cons p ps =>
          rw [hphi] at htbl_next
          simp only [checkPhiTable, Bool.and_eq_true] at htbl_next
          exact htbl_next.2
      have htk_ge : ((789 * k : ℕ) : ℝ) / 1000 ≤ tSeq k := by
        have := htSeq_ge k (by omega); push_cast; linarith
      obtain ⟨⟨T, old⟩, hp_mem, hT_le, hphi_eq⟩ :=
        evalPhiReal_exists_mem (phiStep k) (789 * k) htbl_prev (tSeq k) htk_ge
      obtain ⟨u_his, hu_chk⟩ := checkStepRows_mem (phiStep k) us (by simpa [j] using hus) (T, old) hp_mem
      have hdj_ge : (789 : ℝ) / 1000 ≤ dSeq j := hdSeq_ge j hj1 (by omega)
      have hT_dj_le : (T : ℝ) / 1000 + dSeq j ≤ (j : ℝ) := by
        have ht_eq : tSeq k + dSeq j = tSeq j := by
          dsimp only [dSeq, j]; simp only [Nat.add_sub_cancel]; ring
        have := htSeq_le j (by omega)
        linarith
      obtain ⟨a, b, ha789, hab, hda, hdb, hcost_nat⟩ :=
        checkUSteps_exists 789 u_his hu_chk (dSeq j) hdj_ge hT_dj_le
      -- Apply `edgeCostNat_sound` at `(j, T, a, b)`.
      have hF_step : FSeq j + (if j = 1 then 1 / 4 - 1 / (4 * waitTime P (σ m_idx)) else 0) ≤
          (edgeCostNat j T a b : ℝ) / 1000000 := by
        have ht_next_le : tSeq (j + 1) ≤ (j : ℝ) + 1 := by
          have := htSeq_le (j + 1) (by omega); push_cast at this; exact this
        have hwl_eq : tSeq (j + 1) - (tSeq k + dSeq j) = dSeq (j + 1) := by
          dsimp only [dSeq, j]; simp only [Nat.add_sub_cancel]; ring
        have hF_hyps : FSeq j ≤ 0 ∨
            ∃ (lam ell : ℝ), 0 ≤ lam ∧ 1 ≤ ell ∧ ell ≤ (hUpperNat b : ℝ) / 1000 ∧
              FSeq j ≤ lam * (waitTime P (σ ⟨m - 1 - j, by omega⟩) - (tSeq k + dSeq j + 1 / 4)) ∧
              FSeq j ≤ 1 - lam * (tSeq k + dSeq j + 1 / 4) ∧
              FSeq j ≤ qCut + lam * (qCut * ell - (tSeq k + 1 / 4)) ∧
              FSeq j ≤ qCut + qCut / ell + lam * (qCut * ell - (tSeq k + 1 / 4) - sCut) := by
          rcases hEq43 j hj1 hjm with h0 | ⟨lam, ell, hlam, hell1, hell_fn, h1, h2, h3, h4⟩
          · exact Or.inl h0
          · refine Or.inr ⟨lam, ell, hlam, hell1, hell_fn b hdb, ?_, ?_, ?_, ?_⟩
            · simpa [j] using h1
            · simpa [j] using h2
            · simpa [j] using h3
            · simpa [j] using h4
        exact edgeCostNat_sound ha789 hab hT_le hda hdb ht_next_le
          (hwx_wait_r j hj1 hjm) (by rw [hwl_eq]; exact hwx_wait_l j hj1 hjm)
          (fun hj1' => ⟨waitTime_ge_one _, by rw [hj1'] at *; exact hwm_wait⟩) hF_hyps
      -- Combine with `evalPhiNat_le_evalPhiReal` at `t = T + a`, `x = tSeq j`.
      have hTa_le : ((T + a : ℕ) : ℝ) / 1000 ≤ tSeq j := by
        have ht_eq : tSeq k + dSeq j = tSeq j := by
          dsimp only [dSeq, j]; simp only [Nat.add_sub_cancel]; ring
        push_cast; linarith
      have hphi_next := evalPhiNat_le_evalPhiReal (phiStep j) hsorted_next (T + a) (tSeq j) hTa_le
      have hcost_real : (old : ℝ) / 1000000 + (edgeCostNat j T a b : ℝ) / 1000000 ≤
          (evalPhiNat (phiStep j) (T + a) : ℝ) / 1000000 := by
        have : ((old + edgeCostNat j T a b : ℕ) : ℝ) ≤ (evalPhiNat (phiStep j) (T + a) : ℝ) := by
          exact_mod_cast hcost_nat
        push_cast at this; linarith
      have hsum_split : ∑ i ∈ Finset.Icc 1 (k + 1), FSeq i =
          (∑ i ∈ Finset.Icc 1 k, FSeq i) + FSeq (k + 1) := by
        have : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp), add_comm]
      rw [hsum_split]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [le_refl, ↓reduceIte, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
          Finset.sum_empty, zero_add] at hprev_inv ⊢
        simp only [j, Nat.zero_add, ↓reduceIte] at hF_step
        have hold0 : (old : ℝ) / 1000000 = 0 := by
          rw [← hphi_eq]; simp [phiStep, phiStep0, evalPhiReal]
        linarith
      · have hk1 : 1 ≤ k := by omega
        have hjne1 : j ≠ 1 := by omega
        simp only [hk1, show 1 ≤ k + 1 by omega, ↓reduceIte] at hprev_inv ⊢
        simp only [hjne1, ↓reduceIte, add_zero] at hF_step
        linarith
  -- Final assembly: split `∑_{j=1}^{m-1} FSeq j` at `K = min (m - 1) 14`.
  have htail_le0 : ∑ j ∈ Finset.Icc (K + 1) (m - 1), FSeq j ≤ 0 :=
    Finset.sum_nonpos fun j hj => by
      rw [Finset.mem_Icc] at hj
      exact hcutoff j (by dsimp only [K] at hj; omega) (by omega)
  have hsum_all : ∑ j ∈ Finset.Icc 1 (m - 1), FSeq j =
      (∑ j ∈ Finset.Icc 1 K, FSeq j) + ∑ j ∈ Finset.Icc (K + 1) (m - 1), FSeq j := by
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (m - 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 (m - 1) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (m - 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hinv_K := hinv K le_rfl
  simp only [hK_ge1, ↓reduceIte] at hinv_K
  have htbl_K : checkPhiTable (789 * K) (phiStep K) = true := phiStep_sorted_ok ⟨K, by omega⟩
  have hsorted_K : checkPhiSorted (phiStep K) = true := by
    cases hphi : phiStep K with
    | nil => rw [hphi] at htbl_K; simp [checkPhiTable] at htbl_K
    | cons p ps =>
      rw [hphi] at htbl_K
      simp only [checkPhiTable, Bool.and_eq_true] at htbl_K
      exact htbl_K.2
  have hcap := evalPhiReal_le_cap (phiStep K) hsorted_K (tSeq K)
  linarith

/-- **Proposition 4.1 (Certified displacement bound)**:
    under `N(P, σ) ≤ 311 / 1000`, every element satisfies
    `|i - h_i| ≤ 967967 / 1000000`. -/
theorem prop_disp {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut) :
    ∀ i : Fin (Fintype.card P),
      |((i.val + 1 : ℕ) : ℝ) - expRank P (σ i)| ≤ 967967 / 1000000 := by
  intro i
  rw [abs_le]
  constructor
  · -- Apply `prop_disp_upper` to `Pᵒᵈ` with `dualOrder σ`!
    have hord_d := isExpectedRankOrder_dual hord
    have hnb_d : neighborBalance Pᵒᵈ (dualOrder σ) ≤ qCut := by
      rw [neighborBalance_dual]; exact hnb
    have hcard : Fintype.card Pᵒᵈ = Fintype.card P := by simp
    let j : Fin (Fintype.card Pᵒᵈ) := ⟨Fintype.card P - 1 - i.val, by omega⟩
    have hup_d := prop_disp_upper hord_d hnb_d j
    have hσ_d : dualOrder σ j = OrderDual.toDual (σ i) := by
      simp only [dualOrder, Equiv.trans_apply, finRev, finCongr, Equiv.coe_fn_mk, j]
      congr 2; ext; dsimp; have := i.isLt; omega
    rw [hσ_d, expRank_dual] at hup_d
    have hnat : j.val + 1 + (i.val + 1) = Fintype.card P + 1 := by
      dsimp [j]; have := i.isLt; omega
    have hreal : ((j.val + 1 : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) = (Fintype.card P : ℝ) + 1 := by
      exact_mod_cast hnat
    linarith
  · exact prop_disp_upper hord hnb i

/-- Corollary: `|i - h_i| < 975 / 1000` under `N(P, σ) ≤ 311 / 1000`. -/
theorem prop_disp_lt_975 {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut) :
    ∀ i : Fin (Fintype.card P),
      |((i.val + 1 : ℕ) : ℝ) - expRank P (σ i)| < 975 / 1000 := fun i =>
  lt_of_le_of_lt (prop_disp hord hnb i) (by norm_num)

end PropositionDisplacement

end PosetNeighbors0311
