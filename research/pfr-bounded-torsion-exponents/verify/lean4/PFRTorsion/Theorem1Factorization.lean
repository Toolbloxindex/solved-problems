import PFRTorsion.PenaltyAndEnsemble
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.OrderOfElement

/-!
# Prime-Factorization Theorem for Bounded-Torsion PFR (Theorem 1 and Corollary 1.1)

This module proves:
- **Theorem 1 (`theorem_1_prime_factorization`)**:
  `ValidDiagBound m₁ B₁ → ValidDiagBound m₂ B₂ → ValidDiagBound (m₁ * m₂) (B₁ + B₂ + 2 + f(min m₁ m₂))`,
  where `f = bukhF` is the Bukh self-dilate constant from `PFRTorsion.Ruzsa`.
- **Corollary 1.1(a)-(b) (`corollary_two_groups`, `corollary_two_groups_B2_eight`, and covering bounds)**:
  For every `a ≥ 1`, `B(2^a) ≤ (B(2) + 5) * a - 5`; specializing to `B(2) ≤ 8` gives
  `B(2^a) ≤ 13 * a - 5`, difference-doubling covering `2 * K^(13 * a - 4)`, and
  sum-doubling covering `2 * K^(26 * a - 9)`.
- **Corollary 1.1(c) (`corollary_two_group_lower_bound`)**:
  Exact matching `Ω(log m)` lower bound on `ZMod (2 ^ (2 * h))`:
  `A = {0, ..., 2^h - 1}` has `|A + A| = |A - A| = 2^(h + 1) - 1 < 2 |A|`,
  `2 * τ_A(U_H) ≥ h` for every subgroup `H`, forcing `B(2^(2*h)) ≥ h` and `B_+(2^(2*h)) ≥ h`,
  and every subgroup `H` with `|H| ≤ |A|` requires at least `2^h` translates to cover `A`.
- **Corollary 1.1(d) (`corollary_prime_power`, `corollary_prime_factorization`)**:
  General prime-power and prime-factorization bounds for arbitrary `m ≥ 2`.
-/

namespace PFRTorsion

open scoped Pointwise

/-! ### Subgroup Restriction Helpers -/

section SubgroupRestriction

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Restrict a distribution supported on a subgroup `S ≤ G` to a distribution on `S`. -/
noncomputable def restrictToSubgroup (S : AddSubgroup G) [Fintype S] (Z : Dist G)
    (hsupp : ∀ g : G, 0 < Z.p g → g ∈ S) : Dist S where
  p := fun x => Z.p x.1
  nonneg := fun x => Z.nonneg x.1
  sum_eq_one := by
    classical
    have hsum : ∑ x : S, Z.p x.1 = ∑ g ∈ Dist.subgroupFinset S, Z.p g := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Dist.mem_subgroupFinset.mpr x.2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro g hg; exact ⟨⟨g, Dist.mem_subgroupFinset.mp hg⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsum]
    have hcompl : ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ S), Z.p g = 0 := by
      refine Finset.sum_eq_zero (fun g hg => ?_)
      have hgnot : g ∉ S := (Finset.mem_filter.mp hg).2
      exact le_antisymm (not_lt.mp (fun hpos => hgnot (hsupp g hpos))) (Z.nonneg g)
    have hsplit : ∑ g : G, Z.p g =
        (∑ g ∈ Dist.subgroupFinset S, Z.p g) +
          ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ S), Z.p g := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
        (p := fun g : G => g ∈ S) (f := Z.p)).symm
      simpa [Dist.subgroupFinset] using h1
    linarith [Z.sum_eq_one]

theorem restrictToSubgroup_map_subtype (S : AddSubgroup G) [Fintype S] (Z : Dist G)
    (hsupp : ∀ g : G, 0 < Z.p g → g ∈ S) :
    (restrictToSubgroup S Z hsupp).map S.subtype = Z := by
  classical
  ext g
  by_cases hg : g ∈ S
  · rw [Dist.map_p]
    rw [Finset.sum_eq_single ⟨g, hg⟩]
    · rfl
    · intro x hx hne
      exfalso
      have hxeq : x.1 = g := (Finset.mem_filter.mp hx).2
      exact hne (Subtype.ext hxeq)
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · have hzero : Z.p g = 0 := le_antisymm (not_lt.mp (fun hp => hg (hsupp g hp))) (Z.nonneg g)
    rw [hzero]
    exact Dist.map_p_injective_eq_zero _ (fun x hx => hg (hx ▸ x.2))

theorem ruzsaDist_map_injective {G' : Type*} [AddCommGroup G'] [Fintype G']
    (φ : G →+ G') (hφ : Function.Injective φ) (X Y : Dist G) :
    ruzsaDist (X.map φ) (Y.map φ) = ruzsaDist X Y := by
  unfold ruzsaDist
  rw [← Dist.sub_map_hom φ X Y, H_map_injective (X.sub Y) hφ, H_map_injective X hφ,
    H_map_injective Y hφ]

/-- Restrict a penalty on `G` to a subgroup `S ≤ G` via the inclusion `S.subtype`. -/
noncomputable def restrictPenalty (τ : Dist G → ℝ) (S : AddSubgroup G) [Fintype S] : Dist S → ℝ :=
  fun Z => τ (Z.map S.subtype)

theorem restrictPenalty_twoSidedAdmissible {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ)
    (S : AddSubgroup G) [Fintype S] : TwoSidedAdmissible (restrictPenalty τ S) where
  trans_inv := fun Z s => by
    unfold restrictPenalty
    have htr : (Z.translate s).map S.subtype = (Z.map S.subtype).translate s.1 := by
      unfold Dist.translate
      rw [Dist.map_comp, Dist.map_comp]
      rfl
    rw [htr, hτ.trans_inv]
  cond_bound := fun {ι} _ μ => by
    let μG : Dist (G × ι) := μ.map (fun p => (S.subtype p.1, p.2))
    have hfst : μG.fst = μ.fst.map S.subtype := by
      rw [← Dist.map_fst_eq_fst, ← Dist.map_fst_eq_fst, Dist.map_comp, Dist.map_comp]; rfl
    have hsnd : μG.snd = μ.snd := by
      rw [← Dist.map_snd_eq_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    have hcond : ∀ i : ι, μG.condFst i = (μ.condFst i).map S.subtype := fun i =>
      Dist.condFst_map_left μ S.subtype i
    have hcp : condPenalty (restrictPenalty τ S) μ = condPenalty τ μG := by
      unfold condPenalty restrictPenalty
      rw [hsnd]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcond i]
    have hfst' : restrictPenalty τ S μ.fst = τ μG.fst := by
      unfold restrictPenalty; rw [hfst]
    have hI : I_mut μG = I_mut μ := by
      unfold I_mut
      have hinj : Function.Injective (fun p : S × ι => (S.subtype p.1, p.2)) := fun p₁ p₂ h =>
        Prod.ext (S.subtype_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
      rw [hfst, hsnd, H_map_injective μ.fst S.subtype_injective, H_map_injective μ hinj]
    rw [hcp, hfst', ← hI]
    exact hτ.cond_bound μG

end SubgroupRestriction

/-! ### Quotient Lifting and Pushforward Penalty (Step 2 of Theorem 1) -/

section QuotientPushforward

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Cardinality of a fibre of `QuotientAddGroup.mk' K` is `|K|`. -/
private theorem card_fiber_mk' (K : AddSubgroup G) [DecidableEq (G ⧸ K)] (c : G ⧸ K) :
    (Finset.univ.filter (fun g : G => QuotientAddGroup.mk' K g = c)).card =
      (Dist.subgroupFinset K).card := by
  classical
  induction c using QuotientAddGroup.induction_on with
  | H g₀ =>
    refine Finset.card_bij (fun g _ => g - g₀) ?_ ?_ ?_
    · intro g hg
      rw [Dist.mem_subgroupFinset]
      have hq := (Finset.mem_filter.mp hg).2
      change (g : G ⧸ K) = (g₀ : G ⧸ K) at hq
      rw [QuotientAddGroup.eq] at hq
      simpa [sub_eq_add_neg, add_comm] using K.neg_mem hq
    · intro g₁ _ g₂ _ h; exact sub_left_injective h
    · intro k hk
      rw [Dist.mem_subgroupFinset] at hk
      refine ⟨k + g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right k g₀⟩
      change ((k + g₀ : G) : G ⧸ K) = (g₀ : G ⧸ K)
      rw [QuotientAddGroup.eq]
      simpa using K.neg_mem hk

/-- `|Hbar.comap q| = |Hbar| * |K|` for `q = QuotientAddGroup.mk' K`. -/
private theorem card_comap_mk' (K : AddSubgroup G) [Fintype (G ⧸ K)]
    (Hbar : AddSubgroup (G ⧸ K)) :
    (Dist.subgroupFinset (Hbar.comap (QuotientAddGroup.mk' K))).card =
      (Dist.subgroupFinset Hbar).card * (Dist.subgroupFinset K).card := by
  classical
  let q := QuotientAddGroup.mk' K
  have htot := Finset.card_eq_sum_card_fiberwise
    (s := Dist.subgroupFinset (Hbar.comap q)) (t := Dist.subgroupFinset Hbar) (f := q)
    (fun g hg => Finset.mem_coe.mpr ((Dist.mem_subgroupFinset (H := Hbar)).mpr
      ((Dist.mem_subgroupFinset (H := Hbar.comap q)).mp (Finset.mem_coe.mp hg))))
  rw [htot]
  have hfib : ∀ c ∈ Dist.subgroupFinset Hbar,
      (Finset.filter (fun g => q g = c) (Dist.subgroupFinset (Hbar.comap q))).card =
        (Dist.subgroupFinset K).card := by
    intro c hc
    have hfilt : Finset.filter (fun g => q g = c) (Dist.subgroupFinset (Hbar.comap q)) =
        Finset.univ.filter (fun g : G => q g = c) := by
      ext g
      simp only [Finset.mem_filter, Dist.mem_subgroupFinset, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      intro hgc
      change q g ∈ Hbar
      rw [hgc]
      exact Dist.mem_subgroupFinset.mp hc
    rw [hfilt]
    exact card_fiber_mk' K c
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Canonical lift of a distribution on `G ⧸ K` to `G` by spreading mass uniformly on each `K`-coset. -/
noncomputable def liftDist (K : AddSubgroup G) [Fintype (G ⧸ K)]
    (Zbar : Dist (G ⧸ K)) : Dist G where
  p := fun g => Zbar.p (QuotientAddGroup.mk' K g) / ((Dist.subgroupFinset K).card : ℝ)
  nonneg := fun g => div_nonneg (Zbar.nonneg _) (Nat.cast_nonneg _)
  sum_eq_one := by
    classical
    let q := QuotientAddGroup.mk' K
    have hKpos : (0 : ℝ) < ((Dist.subgroupFinset K).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty K))
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := q)
      (fun _ _ => Finset.mem_univ _)]
    have hinner : ∀ c : G ⧸ K,
        ∑ g ∈ Finset.univ.filter (fun g : G => q g = c),
          Zbar.p (q g) / ((Dist.subgroupFinset K).card : ℝ) = Zbar.p c := by
      intro c
      have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => q g = c),
          Zbar.p (q g) / ((Dist.subgroupFinset K).card : ℝ) =
            Zbar.p c / ((Dist.subgroupFinset K).card : ℝ) := fun g hg => by
        rw [(Finset.mem_filter.mp hg).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_fiber_mk' K c]
      exact mul_div_cancel₀ (Zbar.p c) hKpos.ne'
    rw [Finset.sum_congr rfl (fun c _ => hinner c)]
    exact Zbar.sum_eq_one

theorem liftDist_eq_conv_uniformSubgroup (K : AddSubgroup G) [Fintype (G ⧸ K)] (Z : Dist G) :
    liftDist K (Z.map (QuotientAddGroup.mk' K)) = Z.conv (Dist.uniformSubgroup K) := by
  classical
  let q := QuotientAddGroup.mk' K
  ext g
  dsimp [liftDist]
  rw [Dist.conv_p, Dist.map_p]
  have hterm : ∀ x : G, Z.p x * (Dist.uniformSubgroup K).p (g - x) =
      if q x = q g then Z.p x / ((Dist.subgroupFinset K).card : ℝ) else 0 := by
    intro x
    rw [Dist.uniformSubgroup_p]
    have hiff : g - x ∈ K ↔ q x = q g := by
      change g - x ∈ K ↔ (x : G ⧸ K) = (g : G ⧸ K)
      rw [QuotientAddGroup.eq]
      constructor
      · intro h; simpa [sub_eq_add_neg, add_comm] using h
      · intro h; simpa [sub_eq_add_neg, add_comm] using h
    by_cases h : g - x ∈ K
    · rw [if_pos h, if_pos (hiff.mp h)]; ring
    · rw [if_neg h, if_neg (mt hiff.mpr h)]; ring
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    (fun _ _ => rfl)

theorem liftDist_translate (K : AddSubgroup G) [Fintype (G ⧸ K)]
    (Zbar : Dist (G ⧸ K)) (g₀ : G) :
    liftDist K (Zbar.translate (QuotientAddGroup.mk' K g₀)) = (liftDist K Zbar).translate g₀ := by
  ext g
  rw [Dist.translate_p]
  dsimp [liftDist]
  rw [Dist.translate_p]

theorem liftDist_uniformSubgroup (K : AddSubgroup G) [Fintype (G ⧸ K)]
    (Hbar : AddSubgroup (G ⧸ K)) :
    liftDist K (Dist.uniformSubgroup Hbar) =
      Dist.uniformSubgroup (Hbar.comap (QuotientAddGroup.mk' K)) := by
  ext g
  dsimp [liftDist]
  rw [Dist.uniformSubgroup_p, Dist.uniformSubgroup_p]
  have hmem : (g : G ⧸ K) ∈ Hbar ↔ g ∈ Hbar.comap (QuotientAddGroup.mk' K) := Iff.rfl
  by_cases hg : g ∈ Hbar.comap (QuotientAddGroup.mk' K)
  · rw [if_pos (hmem.mpr hg), if_pos hg, card_comap_mk' K Hbar, Nat.cast_mul, div_div]
  · rw [if_neg (mt hmem.mp hg), if_neg hg, zero_div]

theorem H_liftDist (K : AddSubgroup G) [Fintype (G ⧸ K)] (Zbar : Dist (G ⧸ K)) :
    H (liftDist K Zbar) = H Zbar + Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) := by
  let q := QuotientAddGroup.mk' K
  let s : G ⧸ K → G := Quotient.out
  have hqs : ∀ c : G ⧸ K, q (s c) = c := fun c => Quotient.out_eq' c
  have hmap : (Zbar.map s).map q = Zbar := by
    rw [Dist.map_comp]
    have hid : q ∘ s = id := funext hqs
    rw [hid, Dist.map_id]
  have hconv := liftDist_eq_conv_uniformSubgroup K (Zbar.map s)
  rw [hmap] at hconv
  rw [hconv, H_conv_uniformSubgroup (Zbar.map s) K, hmap]

/-- Canonical lift of a joint distribution on `(G ⧸ K) × ι` to `G × ι`. -/
noncomputable def liftJoint (K : AddSubgroup G) [Fintype (G ⧸ K)]
    {ι : Type*} [Fintype ι] (μbar : Dist ((G ⧸ K) × ι)) : Dist (G × ι) where
  p := fun p => μbar.p (QuotientAddGroup.mk' K p.1, p.2) / ((Dist.subgroupFinset K).card : ℝ)
  nonneg := fun p => div_nonneg (μbar.nonneg _) (Nat.cast_nonneg _)
  sum_eq_one := by
    classical
    let q := QuotientAddGroup.mk' K
    have hKpos : (0 : ℝ) < ((Dist.subgroupFinset K).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty K))
    rw [Fintype.sum_prod_type]
    have hswap : ∑ g : G, ∑ i : ι, μbar.p (q g, i) / ((Dist.subgroupFinset K).card : ℝ) =
        ∑ i : ι, ∑ g : G, μbar.p (q g, i) / ((Dist.subgroupFinset K).card : ℝ) :=
      Finset.sum_comm
    rw [hswap]
    have hinner : ∀ i : ι,
        ∑ g : G, μbar.p (q g, i) / ((Dist.subgroupFinset K).card : ℝ) =
          ∑ c : G ⧸ K, μbar.p (c, i) := by
      intro i
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := q)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => q g = c),
          μbar.p (q g, i) / ((Dist.subgroupFinset K).card : ℝ) =
            μbar.p (c, i) / ((Dist.subgroupFinset K).card : ℝ) := fun g hg => by
        rw [(Finset.mem_filter.mp hg).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_fiber_mk' K c]
      exact mul_div_cancel₀ _ hKpos.ne'
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_comm, ← Fintype.sum_prod_type]
    exact μbar.sum_eq_one

theorem liftJoint_fst (K : AddSubgroup G) [Fintype (G ⧸ K)]
    {ι : Type*} [Fintype ι] (μbar : Dist ((G ⧸ K) × ι)) :
    (liftJoint K μbar).fst = liftDist K μbar.fst := by
  ext g
  simp only [Dist.fst_p, liftJoint, liftDist, ← Finset.sum_div]

theorem liftJoint_snd (K : AddSubgroup G) [Fintype (G ⧸ K)]
    {ι : Type*} [Fintype ι] (μbar : Dist ((G ⧸ K) × ι)) :
    (liftJoint K μbar).snd = μbar.snd := by
  classical
  let q := QuotientAddGroup.mk' K
  have hKpos : (0 : ℝ) < ((Dist.subgroupFinset K).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty K))
  ext i
  simp only [Dist.snd_p, liftJoint]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := q)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => q g = c),
      μbar.p (q g, i) / ((Dist.subgroupFinset K).card : ℝ) =
        μbar.p (c, i) / ((Dist.subgroupFinset K).card : ℝ) := fun g hg => by
    rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_fiber_mk' K c]
  exact mul_div_cancel₀ _ hKpos.ne'

theorem liftJoint_condFst (K : AddSubgroup G) [Fintype (G ⧸ K)]
    {ι : Type*} [Fintype ι] (μbar : Dist ((G ⧸ K) × ι)) (i : ι) :
    (liftJoint K μbar).condFst i = liftDist K (μbar.condFst i) := by
  by_cases hi : 0 < μbar.snd.p i
  · have hi' : 0 < (liftJoint K μbar).snd.p i := by rwa [liftJoint_snd]
    ext g
    rw [Dist.condFst_p_of_pos hi', liftJoint_snd]
    dsimp [liftDist, liftJoint]
    rw [Dist.condFst_p_of_pos hi]
    ring
  · have hi' : ¬ 0 < (liftJoint K μbar).snd.p i := by rwa [liftJoint_snd]
    dsimp [Dist.condFst]
    rw [dif_neg hi', dif_neg hi, liftJoint_fst]

theorem I_mut_liftJoint (K : AddSubgroup G) [Fintype (G ⧸ K)]
    {ι : Type*} [Fintype ι] (μbar : Dist ((G ⧸ K) × ι)) :
    I_mut (liftJoint K μbar) = I_mut μbar := by
  rw [I_mut_eq_sub_cond, I_mut_eq_sub_cond, liftJoint_fst, H_liftDist]
  have hcond : H_cond (liftJoint K μbar) =
      H_cond μbar + Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) := by
    unfold H_cond
    rw [liftJoint_snd]
    simp_rw [liftJoint_condFst, H_liftDist, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      μbar.snd.sum_eq_one, one_mul]
  rw [hcond]
  ring

/-- Pushforward penalty `τbar(Zbar) := τ(liftDist K Zbar)` on `G ⧸ K`. -/
noncomputable def pushforwardPenalty (τ : Dist G → ℝ) (K : AddSubgroup G) [Fintype (G ⧸ K)] :
    Dist (G ⧸ K) → ℝ :=
  fun Zbar => τ (liftDist K Zbar)

theorem pushforwardPenalty_twoSidedAdmissible {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ)
    (K : AddSubgroup G) [Fintype (G ⧸ K)] :
    TwoSidedAdmissible (pushforwardPenalty τ K) where
  trans_inv := fun Zbar c => by
    induction c using QuotientAddGroup.induction_on with
    | H g₀ =>
      unfold pushforwardPenalty
      have htr := liftDist_translate K Zbar g₀
      change τ (liftDist K (Zbar.translate (QuotientAddGroup.mk' K g₀))) = τ (liftDist K Zbar)
      rw [htr, hτ.trans_inv]
  cond_bound := fun {ι} _ μbar => by
    have hcp : condPenalty (pushforwardPenalty τ K) μbar = condPenalty τ (liftJoint K μbar) := by
      unfold condPenalty pushforwardPenalty
      rw [liftJoint_snd]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [liftJoint_condFst]
    have hfst : pushforwardPenalty τ K μbar.fst = τ (liftJoint K μbar).fst := by
      unfold pushforwardPenalty
      rw [liftJoint_fst]
    rw [hcp, hfst, ← I_mut_liftJoint K μbar]
    exact hτ.cond_bound (liftJoint K μbar)

theorem pushforwardPenalty_uniformSubgroup (τ : Dist G → ℝ) (K : AddSubgroup G) [Fintype (G ⧸ K)]
    (Hbar : AddSubgroup (G ⧸ K)) :
    pushforwardPenalty τ K (Dist.uniformSubgroup Hbar) =
      τ (Dist.uniformSubgroup (Hbar.comap (QuotientAddGroup.mk' K))) := by
  unfold pushforwardPenalty
  rw [liftDist_uniformSubgroup]

theorem pushforwardPenalty_bound {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ)
    (K : AddSubgroup G) [Fintype (G ⧸ K)] (X : Dist G) :
    2 * pushforwardPenalty τ K (X.map (QuotientAddGroup.mk' K)) - 2 * τ X ≤
      Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) -
        H_cond (X.map (fun x => (x, QuotientAddGroup.mk' K x))) := by
  let q := QuotientAddGroup.mk' K
  unfold pushforwardPenalty
  rw [liftDist_eq_conv_uniformSubgroup K X]
  have hconv := hτ.conv_bound_abs X (Dist.uniformSubgroup K)
  have hle : 2 * τ (X.conv (Dist.uniformSubgroup K)) - 2 * τ X ≤
      H (X.conv (Dist.uniformSubgroup K)) - H X := by
    have habs := le_abs_self (τ (X.conv (Dist.uniformSubgroup K)) - τ X)
    linarith
  have hHconv := H_conv_uniformSubgroup X K
  have hchain : H X = H (X.map q) + H_cond (X.map (fun x => (x, q x))) := by
    have h := H_chain_rule (X.map (fun x => (x, q x)))
    have hsnd : (X.map (fun x => (x, q x))).snd = X.map q := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [H_pair_deterministic, hsnd] at h
    exact h
  linarith

end QuotientPushforward

/-! ### Theorem 1: Prime-Factorization Theorem for Bounded-Torsion PFR -/

/-- Asymmetric form of Theorem 1: `B(m₁ * m₂) ≤ B(m₁) + B(m₂) + 2 + f(m₂)`. -/
theorem theorem_1_prime_factorization_asym.{u} {m₁ m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    {B₁ B₂ : ℝ} (hB₁ : ValidDiagBound.{u} m₁ B₁) (hB₂ : ValidDiagBound.{u} m₂ B₂) :
    ValidDiagBound.{u} (m₁ * m₂) (B₁ + B₂ + 2 + (bukhF m₂ : ℝ)) := by
  have hB_nn : 0 ≤ B₁ + B₂ + 2 + (bukhF m₂ : ℝ) := by
    have : (0 : ℝ) ≤ (bukhF m₂ : ℝ) := Nat.cast_nonneg _
    linarith [hB₁.1, hB₂.1]
  refine ⟨hB_nn, fun G _ _ htor τ hτ X => ?_⟩
  classical
  -- Step 1: Fibre projection onto G[m₁]
  let π : G →+ G :=
    { toFun := fun x => m₁ • x
      map_zero' := by simp
      map_add' := fun x y => by simp [smul_add] }
  let S₁ : AddSubgroup G := π.ker
  have htor₁ : HasTorsion m₁ S₁ := fun ⟨x, hx⟩ => Subtype.ext hx
  -- Choose coset representatives c_y for y ∈ supp(π(X))
  have hex_rep : ∀ y : G, 0 < (X.map π).p y → ∃ c : G, π c = y := by
    intro y hy
    by_contra hnone
    push Not at hnone
    have h0 : (X.map π).p y = 0 := Dist.map_p_injective_eq_zero X (fun x hx => hnone x hx)
    linarith
  let Xtilde : G → Dist S₁ := fun y =>
    if hy : 0 < (X.map π).p y then
      restrictToSubgroup S₁ ((condFib X π y).translate (-(hex_rep y hy).choose)) (fun g hg => by
        have htr : 0 < (condFib X π y).p (g + (hex_rep y hy).choose) := by
          simpa [Dist.translate_p, sub_neg_eq_add] using hg
        have hy' : 0 < (X.map (fun x => (x, π x))).snd.p y := by
          have hsnd : (X.map (fun x => (x, π x))).snd = X.map π := by
            rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
          rwa [hsnd]
        unfold condFib at htr
        rw [Dist.condFst_p_of_pos hy'] at htr
        have hp : 0 < (X.map (fun x => (x, π x))).p (g + (hex_rep y hy).choose, y) :=
          (div_pos_iff_of_pos_right hy').mp htr
        have hπeq : π (g + (hex_rep y hy).choose) = y := by
          by_contra hne
          have h0 : (X.map (fun x => (x, π x))).p (g + (hex_rep y hy).choose, y) = 0 :=
            Dist.map_p_injective_eq_zero X (fun x hx => hne ((Prod.mk.inj hx).1 ▸ (Prod.mk.inj hx).2))
          linarith
        change π g = 0
        rw [map_add, (hex_rep y hy).choose_spec] at hπeq
        have : π g + y = 0 + y := by simpa using hπeq
        exact add_right_cancel this)
    else Dist.dirac 0
  have hXtilde_map : ∀ (y : G) (hy : 0 < (X.map π).p y),
      (Xtilde y).map S₁.subtype = (condFib X π y).translate (-(hex_rep y hy).choose) := by
    intro y hy
    dsimp [Xtilde]
    rw [dif_pos hy]
    exact restrictToSubgroup_map_subtype S₁ _ _
  let τfib : Dist S₁ → ℝ := fun Z => ∑ y : G, (X.map π).p y * ruzsaDist (Xtilde y) Z
  have hτfib : TwoSidedAdmissible τfib :=
    twoSidedAdmissible_convexComb (X.map π) (fun y Z => ruzsaDist (Xtilde y) Z)
      (fun y => reference_twoSidedAdmissible (Xtilde y))
  obtain ⟨K₀, hK₀⟩ := chain_power_ensemble htor₁ hτfib hB₁ (X.map π) Xtilde
  let K : AddSubgroup G := K₀.map S₁.subtype
  have hK_le : K ≤ S₁ := by
    rintro g ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  have hstep1 : 2 * ∑ y : G, (X.map π).p y * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K) ≤
      (2 + B₁) * ruzsaDist X X := by
    have hL : τfib (Dist.uniformSubgroup K₀) =
        ∑ y : G, (X.map π).p y * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K) := by
      dsimp [τfib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : 0 < (X.map π).p y
      · congr 1
        rw [← ruzsaDist_map_injective S₁.subtype S₁.subtype_injective,
          hXtilde_map y hy, Dist.uniformSubgroup_map_hom, ruzsaDist_translate_left]
      · have hy0 : (X.map π).p y = 0 := le_antisymm (not_lt.mp hy) ((X.map π).nonneg y)
        simp [hy0]
    have hD : ∑ y : G, ∑ y' : G, (X.map π).p y * (X.map π).p y' * ruzsaDist (Xtilde y) (Xtilde y') =
        ∑ y : G, ∑ y' : G, (X.map π).p y * (X.map π).p y' *
          ruzsaDist (condFib X π y) (condFib X π y') := by
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
      by_cases hy : 0 < (X.map π).p y
      · by_cases hy' : 0 < (X.map π).p y'
        · congr 1
          rw [← ruzsaDist_map_injective S₁.subtype S₁.subtype_injective,
            hXtilde_map y hy, hXtilde_map y' hy', ruzsaDist_translate_left,
            ruzsaDist_translate_right]
        · have h0 : (X.map π).p y' = 0 := le_antisymm (not_lt.mp hy') ((X.map π).nonneg y')
          simp [h0]
      · have h0 : (X.map π).p y = 0 := le_antisymm (not_lt.mp hy) ((X.map π).nonneg y)
        simp [h0]
    have hR1 : ∑ y : G, (X.map π).p y * τfib (Xtilde y) =
        ∑ y : G, ∑ y' : G, (X.map π).p y * (X.map π).p y' * ruzsaDist (Xtilde y) (Xtilde y') := by
      dsimp [τfib]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
      rw [ruzsaDist_comm]
      ring
    have hfib_le := ruzsaDist_fibres_le π X X
    rw [hL, hR1, hD] at hK₀
    nlinarith [hB₁.1]
  -- Step 2: Exact quotient identity and pushforward penalty
  let q := QuotientAddGroup.mk' K
  let Xbar : Dist (G ⧸ K) := X.map q
  let πbar : (G ⧸ K) →+ G := QuotientAddGroup.lift K π (fun x hx => hK_le hx)
  have hπbar_q : ∀ x : G, πbar (q x) = π x := fun _ => rfl
  have hXbar_πbar : Xbar.map πbar = X.map π := by
    dsimp [Xbar]; rw [Dist.map_comp]; rfl
  have hquot_id :
      2 * ∑ y : G, (X.map π).p y * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K) =
        H_cond (Xbar.map (fun z => (z, πbar z))) +
          (Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) -
            H_cond (X.map (fun x => (x, q x)))) := by
    have hterm : ∀ y : G,
        2 * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K) =
          2 * H ((condFib X π y).map q) + Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) -
            H (condFib X π y) := fun y => by
      unfold ruzsaDist
      rw [Dist.sub_eq_conv_neg, Dist.uniformSubgroup_neg, H_conv_uniformSubgroup (condFib X π y) K,
        H_uniformSubgroup]
      ring
    have hLHS :
        2 * ∑ y : G, (X.map π).p y * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K) =
          2 * (∑ y : G, (X.map π).p y * H ((condFib X π y).map q)) +
            Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) -
            ∑ y : G, (X.map π).p y * H (condFib X π y) := by
      rw [Finset.mul_sum]
      have hrw : ∀ y : G, 2 * ((X.map π).p y * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K)) =
          2 * ((X.map π).p y * H ((condFib X π y).map q)) +
            (X.map π).p y * Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) -
            (X.map π).p y * H (condFib X π y) := fun y => by
        have h := hterm y
        calc 2 * ((X.map π).p y * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K))
            = (X.map π).p y * (2 * ruzsaDist (condFib X π y) (Dist.uniformSubgroup K)) := by ring
          _ = (X.map π).p y * (2 * H ((condFib X π y).map q) +
                Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) - H (condFib X π y)) := by rw [h]
          _ = 2 * ((X.map π).p y * H ((condFib X π y).map q)) +
                (X.map π).p y * Real.logb 2 ((Dist.subgroupFinset K).card : ℝ) -
                (X.map π).p y * H (condFib X π y) := by ring
      simp_rw [hrw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, (X.map π).sum_eq_one, one_mul]
    have hcond_X : ∑ y : G, (X.map π).p y * H (condFib X π y) =
        H_cond (X.map (fun x => (x, π x))) := by
      unfold H_cond condFib
      have hsnd : (X.map (fun x => (x, π x))).snd = X.map π := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [hsnd]
    have hcond_Xbar : ∑ y : G, (X.map π).p y * H ((condFib X π y).map q) =
        H_cond (Xbar.map (fun z => (z, πbar z))) := by
      unfold H_cond condFib
      have hsnd : (Xbar.map (fun z => (z, πbar z))).snd = X.map π := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact hXbar_πbar
      rw [hsnd]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hcf : ((X.map (fun x => (x, π x))).condFst y).map q =
          (Xbar.map (fun z => (z, πbar z))).condFst y := by
        rw [← Dist.condFst_map_left (X.map (fun x => (x, π x))) q y]
        congr 1
        dsimp [Xbar]
        rw [Dist.map_comp, Dist.map_comp]
        rfl
      rw [hcf]
    have hchain_split : H_cond (X.map (fun x => (x, π x))) =
        H_cond (Xbar.map (fun z => (z, πbar z))) + H_cond (X.map (fun x => (x, q x))) := by
      have h1 : H X = H (X.map π) + H_cond (X.map (fun x => (x, π x))) := by
        have h := H_chain_rule (X.map (fun x => (x, π x)))
        have hsnd : (X.map (fun x => (x, π x))).snd = X.map π := by
          rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
        rw [H_pair_deterministic, hsnd] at h; exact h
      have h2 : H X = H Xbar + H_cond (X.map (fun x => (x, q x))) := by
        have h := H_chain_rule (X.map (fun x => (x, q x)))
        have hsnd : (X.map (fun x => (x, q x))).snd = Xbar := by
          rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
        rw [H_pair_deterministic, hsnd] at h; exact h
      have h3 : H Xbar = H (X.map π) + H_cond (Xbar.map (fun z => (z, πbar z))) := by
        have h := H_chain_rule (Xbar.map (fun z => (z, πbar z)))
        have hsnd : (Xbar.map (fun z => (z, πbar z))).snd = X.map π := by
          rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact hXbar_πbar
        rw [H_pair_deterministic, hsnd] at h; exact h
      linarith
    rw [hLHS, hcond_X, hcond_Xbar, hchain_split]
    ring
  let τbar : Dist (G ⧸ K) → ℝ := pushforwardPenalty τ K
  have hτbar : TwoSidedAdmissible τbar := pushforwardPenalty_twoSidedAdmissible hτ K
  have hpush := pushforwardPenalty_bound hτ K X
  -- Step 3: Killing the torsion lift via the m₂-dilate
  let ψ : (G ⧸ K) →+ (G ⧸ K) :=
    { toFun := fun z => m₂ • z
      map_zero' := by simp
      map_add' := fun x y => by simp [smul_add] }
  have hπbar_m2 : ∀ z : G ⧸ K, m₂ • πbar z = 0 := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      change m₂ • (m₁ • x) = 0
      rw [← mul_smul, mul_comm]
      exact htor x
  have hstep3 : H (Xbar.map ψ) ≤
      H_cond (Xbar.map (fun z => (z, πbar z))) + (bukhF m₂ : ℝ) * ruzsaDist Xbar Xbar := by
    let W : Dist (G ⧸ K) := Xbar.sub (Xbar.map ψ)
    have hW_eq : W = (Xbar.prod Xbar).map (fun p => p.1 - m₂ • p.2) := by
      unfold W Dist.sub
      calc (Xbar.prod (Xbar.map ψ)).map (fun p => p.1 - p.2)
          = ((Xbar.map id).prod (Xbar.map ψ)).map (fun p => p.1 - p.2) := by rw [Dist.map_id]
        _ = ((Xbar.prod Xbar).map (fun p => (id p.1, ψ p.2))).map (fun p => p.1 - p.2) := by
            rw [← Dist.prod_map]
        _ = (Xbar.prod Xbar).map (fun p => p.1 - m₂ • p.2) := by rw [Dist.map_comp]; rfl
    have hW_pair : W.map (fun w => (w, πbar w)) =
        (Xbar.prod Xbar).map (fun p => (p.1 - m₂ • p.2, πbar p.1)) := by
      rw [hW_eq, Dist.map_comp]
      congr 1
      funext ⟨z₁, z₂⟩
      simp only [Function.comp_apply, map_sub, map_nsmul, hπbar_m2 z₂, sub_zero]
    have hW_πbar : W.map πbar = Xbar.map πbar := by
      rw [hW_eq, Dist.map_comp]
      have hf : (πbar ∘ fun p : (G ⧸ K) × (G ⧸ K) => p.1 - m₂ • p.2) =
          (πbar ∘ Prod.fst) := by
        funext ⟨z₁, z₂⟩
        simp only [Function.comp_apply, map_sub, map_nsmul, hπbar_m2 z₂, sub_zero]
      rw [hf, ← Dist.map_comp, Dist.map_fst_eq_fst, Dist.prod_fst]
    have hW_chain : H W = H (Xbar.map πbar) +
        H_cond ((Xbar.prod Xbar).map (fun p => (p.1 - m₂ • p.2, πbar p.1))) := by
      have h := H_chain_rule (W.map (fun w => (w, πbar w)))
      have hsnd : (W.map (fun w => (w, πbar w))).snd = Xbar.map πbar := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact hW_πbar
      rw [H_pair_deterministic, hsnd, hW_pair] at h
      exact h
    have hcond_le :
        H_cond ((Xbar.prod Xbar).map (fun p => (p.1 - m₂ • p.2, p.1))) ≤
          H_cond ((Xbar.prod Xbar).map (fun p => (p.1 - m₂ • p.2, πbar p.1))) :=
      H_cond_le_of_factor_on_supp ⟨πbar, fun _ _ => rfl⟩
    have hcond_eval :
        H_cond ((Xbar.prod Xbar).map (fun p => (p.1 - m₂ • p.2, p.1))) = H (Xbar.map ψ) := by
      let Ω := (Xbar.prod Xbar).map (fun p => (p.1 - m₂ • p.2, p.1))
      have hΩ_snd : Ω.snd = Xbar := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]
        change (Xbar.prod Xbar).map Prod.fst = Xbar
        rw [Dist.map_fst_eq_fst, Dist.prod_fst]
      have hΩ_H : H Ω = H Xbar + H (Xbar.map ψ) := by
        have hdet : H Ω = H ((Xbar.prod Xbar).map (fun p => (p.1, ψ p.2))) :=
          H_map_eq_of_determine_on_supp
            ⟨fun q => (q.2, q.2 - q.1), fun ⟨z₁, z₂⟩ _ => by simp [ψ]⟩
            ⟨fun q => (q.1 - q.2, q.1), fun ⟨z₁, z₂⟩ _ => by simp [ψ]⟩
        have hprod : (Xbar.prod Xbar).map (fun p => (p.1, ψ p.2)) = Xbar.prod (Xbar.map ψ) := by
          have : (Xbar.prod Xbar).map (fun p => (id p.1, ψ p.2)) =
              (Xbar.map id).prod (Xbar.map ψ) := Dist.prod_map Xbar Xbar id ψ
          simpa [Dist.map_id] using this
        rw [hdet, hprod, H_prod]
      have hchain := H_chain_rule Ω
      rw [hΩ_H, hΩ_snd] at hchain
      linarith
    have hbukh : H W - H Xbar ≤ (bukhF m₂ : ℝ) * ruzsaDist Xbar Xbar :=
      bukh_self_dilate m₂ hm₂ Xbar
    have hXbar_chain : H Xbar = H (Xbar.map πbar) + H_cond (Xbar.map (fun z => (z, πbar z))) := by
      have h := H_chain_rule (Xbar.map (fun z => (z, πbar z)))
      have hsnd : (Xbar.map (fun z => (z, πbar z))).snd = Xbar.map πbar := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [H_pair_deterministic, hsnd] at h
      exact h
    linarith
  -- Step 4: Fibre projection onto (G ⧸ K)[m₂] and pullback
  let S₂ : AddSubgroup (G ⧸ K) := ψ.ker
  have htor₂ : HasTorsion m₂ S₂ := fun ⟨z, hz⟩ => Subtype.ext hz
  have hex_rep₂ : ∀ z : G ⧸ K, 0 < (Xbar.map ψ).p z → ∃ c : G ⧸ K, ψ c = z := by
    intro z hz
    by_contra hnone
    push Not at hnone
    have h0 : (Xbar.map ψ).p z = 0 := Dist.map_p_injective_eq_zero Xbar (fun x hx => hnone x hx)
    linarith
  let XbarTilde : (G ⧸ K) → Dist S₂ := fun z =>
    if hz : 0 < (Xbar.map ψ).p z then
      restrictToSubgroup S₂ ((condFib Xbar ψ z).translate (-(hex_rep₂ z hz).choose)) (fun g hg => by
        have htr : 0 < (condFib Xbar ψ z).p (g + (hex_rep₂ z hz).choose) := by
          simpa [Dist.translate_p, sub_neg_eq_add] using hg
        have hz' : 0 < (Xbar.map (fun x => (x, ψ x))).snd.p z := by
          have hsnd : (Xbar.map (fun x => (x, ψ x))).snd = Xbar.map ψ := by
            rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
          rwa [hsnd]
        unfold condFib at htr
        rw [Dist.condFst_p_of_pos hz'] at htr
        have hp : 0 < (Xbar.map (fun x => (x, ψ x))).p (g + (hex_rep₂ z hz).choose, z) :=
          (div_pos_iff_of_pos_right hz').mp htr
        have hψeq : ψ (g + (hex_rep₂ z hz).choose) = z := by
          by_contra hne
          have h0 : (Xbar.map (fun x => (x, ψ x))).p (g + (hex_rep₂ z hz).choose, z) = 0 :=
            Dist.map_p_injective_eq_zero Xbar (fun x hx => hne ((Prod.mk.inj hx).1 ▸ (Prod.mk.inj hx).2))
          linarith
        change ψ g = 0
        rw [map_add, (hex_rep₂ z hz).choose_spec] at hψeq
        have : ψ g + z = 0 + z := by simpa using hψeq
        exact add_right_cancel this)
    else Dist.dirac 0
  have hXbarTilde_map : ∀ (z : G ⧸ K) (hz : 0 < (Xbar.map ψ).p z),
      (XbarTilde z).map S₂.subtype = (condFib Xbar ψ z).translate (-(hex_rep₂ z hz).choose) := by
    intro z hz
    dsimp [XbarTilde]
    rw [dif_pos hz]
    exact restrictToSubgroup_map_subtype S₂ _ _
  obtain ⟨Hbar₀, hHbar₀⟩ := chain_power_ensemble htor₂ (restrictPenalty_twoSidedAdmissible hτbar S₂)
    hB₂ (Xbar.map ψ) XbarTilde
  let Hbar : AddSubgroup (G ⧸ K) := Hbar₀.map S₂.subtype
  let Hsub : AddSubgroup G := Hbar.comap q
  have hstep4 : 2 * τ (Dist.uniformSubgroup Hsub) ≤
      2 * τbar Xbar + H (Xbar.map ψ) + B₂ * ruzsaDist Xbar Xbar := by
    have hL : restrictPenalty τbar S₂ (Dist.uniformSubgroup Hbar₀) = τ (Dist.uniformSubgroup Hsub) := by
      unfold restrictPenalty
      rw [Dist.uniformSubgroup_map_hom]
      exact pushforwardPenalty_uniformSubgroup τ K Hbar
    have hR1 : ∑ z : G ⧸ K, (Xbar.map ψ).p z * restrictPenalty τbar S₂ (XbarTilde z) =
        condPenalty τbar (Xbar.map (fun x => (x, ψ x))) := by
      unfold condPenalty restrictPenalty
      have hsnd : (Xbar.map (fun x => (x, ψ x))).snd = Xbar.map ψ := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [hsnd]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases hz : 0 < (Xbar.map ψ).p z
      · rw [hXbarTilde_map z hz, hτbar.trans_inv]; rfl
      · have h0 : (Xbar.map ψ).p z = 0 := le_antisymm (not_lt.mp hz) ((Xbar.map ψ).nonneg z)
        simp [h0]
    have hR2 : ∑ z : G ⧸ K, ∑ z' : G ⧸ K,
          (Xbar.map ψ).p z * (Xbar.map ψ).p z' * ruzsaDist (XbarTilde z) (XbarTilde z') =
        ∑ z : G ⧸ K, ∑ z' : G ⧸ K,
          (Xbar.map ψ).p z * (Xbar.map ψ).p z' *
            ruzsaDist (condFib Xbar ψ z) (condFib Xbar ψ z') := by
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun z' _ => ?_))
      by_cases hz : 0 < (Xbar.map ψ).p z
      · by_cases hz' : 0 < (Xbar.map ψ).p z'
        · congr 1
          rw [← ruzsaDist_map_injective S₂.subtype S₂.subtype_injective,
            hXbarTilde_map z hz, hXbarTilde_map z' hz', ruzsaDist_translate_left,
            ruzsaDist_translate_right]
        · have h0 : (Xbar.map ψ).p z' = 0 := le_antisymm (not_lt.mp hz') ((Xbar.map ψ).nonneg z')
          simp [h0]
      · have h0 : (Xbar.map ψ).p z = 0 := le_antisymm (not_lt.mp hz) ((Xbar.map ψ).nonneg z)
        simp [h0]
    have hcond_bd := hτbar.cond_bound_any (Xbar.map (fun x => (x, ψ x)))
    have hfst : (Xbar.map (fun x => (x, ψ x))).fst = Xbar := by
      rw [← Dist.map_fst_eq_fst, Dist.map_comp]
      exact Dist.map_id Xbar
    have hImut : I_mut (Xbar.map (fun x => (x, ψ x))) = H (Xbar.map ψ) :=
      I_mut_deterministic_right Xbar ψ
    rw [hfst, hImut] at hcond_bd
    have hcp_le : 2 * condPenalty τbar (Xbar.map (fun x => (x, ψ x))) ≤
        2 * τbar Xbar + H (Xbar.map ψ) := by
      have habs := le_abs_self (condPenalty τbar (Xbar.map (fun x => (x, ψ x))) - τbar Xbar)
      linarith
    have hfib_le := ruzsaDist_fibres_le ψ Xbar Xbar
    rw [hL, hR1, hR2] at hHbar₀
    nlinarith [hB₂.1]
  -- Step 5: Exact cancellation
  have hcontr : ruzsaDist Xbar Xbar ≤ ruzsaDist X X := ruzsaDist_map_le q X X
  have hB2_bukh_nn : 0 ≤ (bukhF m₂ : ℝ) + B₂ := by
    have : (0 : ℝ) ≤ (bukhF m₂ : ℝ) := Nat.cast_nonneg _
    linarith [hB₂.1]
  refine ⟨Hsub, ?_⟩
  nlinarith

/-- **Theorem 1 (Prime-Factorization Theorem for Bounded-Torsion PFR)**:
If `B₁` is a valid diagonal PFR bound for torsion `m₁ ≥ 1` and `B₂` for torsion `m₂ ≥ 1`, then
`B₁ + B₂ + 2 + f(min m₁ m₂)` is a valid diagonal PFR bound for torsion `m₁ * m₂`. -/
theorem theorem_1_prime_factorization.{u} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {B₁ B₂ : ℝ} (hB₁ : ValidDiagBound.{u} m₁ B₁) (hB₂ : ValidDiagBound.{u} m₂ B₂) :
    ValidDiagBound.{u} (m₁ * m₂) (B₁ + B₂ + 2 + (bukhF (min m₁ m₂) : ℝ)) := by
  by_cases hle : m₁ ≤ m₂
  · rw [min_eq_left hle]
    have h := theorem_1_prime_factorization_asym hm₁ hB₂ hB₁
    rw [mul_comm] at h
    convert h using 1
    ring
  · rw [min_eq_right (le_of_not_ge hle)]
    exact theorem_1_prime_factorization_asym hm₂ hB₁ hB₂

/-! ### Corollary 1.1: Prime Powers, Prime Factorization, 2-Groups, and Matching Lower Bound -/

/-- Monotonicity of `ValidDiagBound` in the constant `B`. -/
theorem ValidDiagBound.mono.{u} {m : ℕ} {B B' : ℝ} (hB : ValidDiagBound.{u} m B) (hle : B ≤ B') :
    ValidDiagBound.{u} m B' := by
  refine ⟨hB.1.trans hle, fun G _ _ htor τ hτ X => ?_⟩
  obtain ⟨H, hH⟩ := hB.2 G htor τ hτ X
  refine ⟨H, hH.trans ?_⟩
  have hd := ruzsaDist_nonneg X X
  nlinarith

/-- Monotonicity of `ValidSumBound` in the constant `B`. -/
theorem ValidSumBound.mono.{u} {m : ℕ} {B B' : ℝ} (hB : ValidSumBound.{u} m B) (hle : B ≤ B') :
    ValidSumBound.{u} m B' := by
  refine ⟨hB.1.trans hle, fun G _ _ htor τ hτ X => ?_⟩
  obtain ⟨H, hH⟩ := hB.2 G htor τ hτ X
  refine ⟨H, hH.trans ?_⟩
  have hd := ruzsaDist_nonneg X X.neg
  nlinarith

/-- Corollary 1.1(d) specialized to prime powers `m^a`:
`B(m^a) ≤ a * B(m) + (a - 1) * (2 + f(m))` for every `m ≥ 1` and `a ≥ 1`. -/
theorem corollary_prime_power.{u} {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a)
    {Bm : ℝ} (hBm : ValidDiagBound.{u} m Bm) :
    ValidDiagBound.{u} (m ^ a) ((a : ℝ) * Bm + ((a - 1 : ℕ) : ℝ) * (2 + (bukhF m : ℝ))) := by
  induction a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa using hBm
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      have hpow_ge : m ≤ m ^ (k' + 1) := by
        calc m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ (k' + 1) := Nat.pow_le_pow_right hm hk1
      have hih := ih hk1
      have hcomb := theorem_1_prime_factorization hm (hm.trans hpow_ge) hBm hih
      rw [min_eq_left hpow_ge] at hcomb
      have heq_pow : m * m ^ (k' + 1) = m ^ (k' + 2) := by
        ring
      rw [heq_pow] at hcomb
      convert hcomb using 1
      have hcast1 : ((k' + 1 + 1 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((k' + 1 + 1 - 1 : ℕ) : ℝ) = ((k' + 1 - 1 : ℕ) : ℝ) + 1 := by
        have : k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hcast1, hcast2]
      ring

private theorem one_le_list_prod : ∀ (l : List ℕ), (∀ r ∈ l, 1 ≤ r) → 1 ≤ l.prod
  | [], _ => le_rfl
  | a :: as, h => by
    rw [List.prod_cons]
    have h1 := h a (by simp)
    have h2 := one_le_list_prod as (fun r hr => h r (List.mem_cons_of_mem a hr))
    nlinarith

/-- Helper: inductive factorization along a sorted (nondecreasing) list of factors `≥ 2`. -/
theorem validDiagBound_list_prod.{u} (l : List ℕ) (hl : l ≠ [])
    (hge : ∀ q ∈ l, 1 ≤ q) (hsorted : l.Pairwise (· ≤ ·))
    (B : ℕ → ℝ) (hB : ∀ q ∈ l, ValidDiagBound.{u} q (B q)) :
    ValidDiagBound.{u} l.prod
      ((l.map B).sum + (l.dropLast.map (fun q => (2 : ℝ) + (bukhF q : ℝ))).sum) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons q rest ih =>
    cases rest with
    | nil =>
      simpa using hB q (by simp)
    | cons q' tail =>
      have hrest_ne : q' :: tail ≠ [] := List.cons_ne_nil _ _
      have hrest_ge : ∀ r ∈ q' :: tail, 1 ≤ r := fun r hr => hge r (List.mem_cons_of_mem q hr)
      have hrest_sorted : (q' :: tail).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsorted).2
      have hrest_B : ∀ r ∈ q' :: tail, ValidDiagBound.{u} r (B r) := fun r hr =>
        hB r (List.mem_cons_of_mem q hr)
      have hih := ih hrest_ne hrest_ge hrest_sorted hrest_B
      have hq_le_q' : q ≤ q' := (List.pairwise_cons.mp hsorted).1 q' (by simp)
      have hprod_ge_q' : q' ≤ (q' :: tail).prod := by
        rw [List.prod_cons]
        have htail_pos : 1 ≤ tail.prod :=
          one_le_list_prod tail (fun r hr => hrest_ge r (List.mem_cons_of_mem q' hr))
        calc q' = q' * 1 := (mul_one q').symm
          _ ≤ q' * tail.prod := Nat.mul_le_mul_left q' htail_pos
      have hq_le_prod : q ≤ (q' :: tail).prod := hq_le_q'.trans hprod_ge_q'
      have hq_ge : 1 ≤ q := hge q (by simp)
      have hcomb := theorem_1_prime_factorization hq_ge (hq_ge.trans hq_le_prod)
        (hB q (by simp)) hih
      rw [min_eq_left hq_le_prod, ← List.prod_cons] at hcomb
      convert hcomb using 1
      simp only [List.map_cons, List.sum_cons, List.dropLast_cons_of_ne_nil hrest_ne]
      ring

/-- Corollary 1.1(d): Prime-factorization bound for every `m ≥ 2` using `m.primeFactorsList`. -/
theorem corollary_prime_factorization.{u} {m : ℕ} (hm : 2 ≤ m)
    (B : ℕ → ℝ) (hB : ∀ q ∈ m.primeFactorsList, ValidDiagBound.{u} q (B q)) :
    ValidDiagBound.{u} m
      ((m.primeFactorsList.map B).sum +
        (m.primeFactorsList.dropLast.map (fun q => (2 : ℝ) + (bukhF q : ℝ))).sum) := by
  have hm0 : m ≠ 0 := by omega
  have hne : m.primeFactorsList ≠ [] := by
    intro hnil
    have hprod := Nat.prod_primeFactorsList hm0
    rw [hnil, List.prod_nil] at hprod
    omega
  have hge : ∀ q ∈ m.primeFactorsList, 1 ≤ q := fun q hq =>
    (Nat.prime_of_mem_primeFactorsList hq).one_le
  have hsorted : m.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted m).pairwise
  have hres := validDiagBound_list_prod m.primeFactorsList hne hge hsorted B hB
  rwa [Nat.prod_primeFactorsList hm0] at hres

/-- Corollary 1.1(a): Exact `2`-group bound `B(2^a) ≤ (B₂ + 5) * a - 5` for every `a ≥ 1`. -/
theorem corollary_two_groups.{u} {a : ℕ} (ha : 1 ≤ a) {B₂ : ℝ} (hB₂ : ValidDiagBound.{u} 2 B₂) :
    ValidDiagBound.{u} (2 ^ a) ((B₂ + 5) * (a : ℝ) - 5) := by
  have h := corollary_prime_power (m := 2) (a := a) (by omega) ha hB₂
  convert h using 1
  rw [bukhF_two]
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  rw [hcast]
  norm_num
  ring

/-- Corollary 1.1(a) specialized to `B(2) ≤ 8`: `B(2^a) ≤ 13 * a - 5`. -/
theorem corollary_two_groups_B2_eight.{u} {a : ℕ} (ha : 1 ≤ a)
    (hB₂ : ValidDiagBound.{u} 2 8) :
    ValidDiagBound.{u} (2 ^ a) (13 * (a : ℝ) - 5) := by
  have h := corollary_two_groups ha hB₂
  convert h using 1
  ring

/-- `maxPrimeFactor (2 ^ a) = 2` for `a ≥ 1`. -/
theorem maxPrimeFactor_two_pow {a : ℕ} (ha : 1 ≤ a) : maxPrimeFactor (2 ^ a) = 2 :=
  maxPrimeFactor_prime_pow Nat.prime_two ha

/-- Corollary 1.1(b) difference-doubling covering for `2`-groups: `2 * K^(13 * a - 4)` translates. -/
theorem corollary_two_groups_covering_diff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a : ℕ} (ha : 1 ≤ a) (htor : HasTorsion (2 ^ a) G)
    (hB₂ : ValidDiagBound.{0} 2 8)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdoub : ((A - A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup G) (X : Finset G),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ 2 * K ^ (13 * (a : ℝ) - 4) ∧
      ∀ a' ∈ A, ∃ x ∈ X, a' - x ∈ H' := by
  have hpow2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  obtain ⟨H', X, hH'A, hXcard, hXcov⟩ :=
    covering_of_validDiagBound_diff hpow2 htor (corollary_two_groups_B2_eight ha hB₂) hA hK hdoub
  rw [maxPrimeFactor_two_pow ha] at hXcard
  refine ⟨H', X, hH'A, ?_, hXcov⟩
  convert hXcard using 1
  push_cast
  ring_nf

/-- Corollary 1.1(b) sum-doubling covering for `2`-groups: `2 * K^(26 * a - 9)` translates. -/
theorem corollary_two_groups_covering_add {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a : ℕ} (ha : 1 ≤ a) (htor : HasTorsion (2 ^ a) G)
    (hB₂ : ValidDiagBound.{0} 2 8)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdoub : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup G) (X : Finset G),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ 2 * K ^ (26 * (a : ℝ) - 9) ∧
      ∀ a' ∈ A, ∃ x ∈ X, a' - x ∈ H' := by
  have hpow2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  obtain ⟨H', X, hH'A, hXcard, hXcov⟩ :=
    covering_of_validDiagBound_add hpow2 htor (corollary_two_groups_B2_eight ha hB₂) hA hK hdoub
  rw [maxPrimeFactor_two_pow ha] at hXcard
  refine ⟨H', X, hH'A, ?_, hXcov⟩
  convert hXcard using 1
  push_cast
  ring_nf

/-! ### Corollary 1.1(c): Matching `Ω(log m)` Lower Bound on `ZMod (2^(2*h))` -/

/-- Every subgroup `H ≤ ZMod (2^n)` has cardinality `2^(n - k)` for some `k ≤ n`,
and every element `x ∈ H` satisfies `2^k ∣ x.val`. -/
private theorem zmod_two_pow_subgroup_dvd {n : ℕ} (H : AddSubgroup (ZMod (2 ^ n))) :
    ∃ k ≤ n, (Dist.subgroupFinset H).card = 2 ^ (n - k) ∧
      ∀ x ∈ H, 2 ^ k ∣ x.val := by
  classical
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have hdvd_card : (Dist.subgroupFinset H).card ∣ 2 ^ n := by
    rw [Dist.subgroupFinset_card]
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at hlag
    exact ⟨Fintype.card (ZMod (2 ^ n) ⧸ H), by linarith⟩
  obtain ⟨j, hjle, hjcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_card
  let k := n - j
  have hkle : k ≤ n := Nat.sub_le n j
  have hnk : n - k = j := Nat.sub_sub_self hjle
  refine ⟨k, hkle, by rw [hnk, hjcard], fun x hx => ?_⟩
  -- In the finite group H of order 2^j, 2^j • ⟨x, hx⟩ = 0
  have hord_dvd : addOrderOf (⟨x, hx⟩ : H) ∣ Fintype.card H := addOrderOf_dvd_card
  rw [← Dist.subgroupFinset_card, hjcard] at hord_dvd
  have hzeroH : (2 ^ j) • (⟨x, hx⟩ : H) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hord_dvd
  have hzero : (2 ^ j) • x = 0 := congrArg Subtype.val hzeroH
  have hcast : ((2 ^ j * x.val : ℕ) : ZMod (2 ^ n)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hzero]
  have h2n_dvd : 2 ^ n ∣ 2 ^ j * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hsplit : 2 ^ n = 2 ^ j * 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have h2n_dvd' : 2 ^ j * 2 ^ k ∣ 2 ^ j * x.val := dvd_trans (dvd_of_eq hsplit.symm) h2n_dvd
  exact (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < 2) j)).mp h2n_dvd'

/-- Interval `A_h = {0, 1, ..., 2^h - 1}` inside `ZMod (2^(2*h))`. -/
def lowerBoundSet (h : ℕ) : Finset (ZMod (2 ^ (2 * h))) :=
  (Finset.range (2 ^ h)).image (Nat.cast : ℕ → ZMod (2 ^ (2 * h)))

theorem lowerBoundSet_card (h : ℕ) : (lowerBoundSet h).card = 2 ^ h := by
  have : NeZero (2 ^ (2 * h)) := ⟨by positivity⟩
  unfold lowerBoundSet
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range (2 ^ h)
  · intro a ha b hb heq
    have ha_lt : a < 2 ^ (2 * h) :=
      (Finset.mem_range.mp ha).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hb_lt : b < 2 ^ (2 * h) :=
      (Finset.mem_range.mp hb).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

theorem lowerBoundSet_nonempty (h : ℕ) : (lowerBoundSet h).Nonempty := by
  rw [← Finset.card_pos, lowerBoundSet_card]
  exact pow_pos (by omega) h

theorem lowerBoundSet_add_card {h : ℕ} (hh : 1 ≤ h) :
    (lowerBoundSet h + lowerBoundSet h).card = 2 ^ (h + 1) - 1 := by
  have : NeZero (2 ^ (2 * h)) := ⟨by positivity⟩
  have hsub : lowerBoundSet h + lowerBoundSet h =
      (Finset.range (2 ^ (h + 1) - 1)).image (Nat.cast : ℕ → ZMod (2 ^ (2 * h))) := by
    ext z
    simp only [Finset.mem_add, lowerBoundSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a + b, ?_, Nat.cast_add a b⟩
      have h2pow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, mul_two]
      omega
    · rintro ⟨c, hc, rfl⟩
      have h2pow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, mul_two]
      by_cases hc' : c < 2 ^ h
      · exact ⟨(c : ZMod _), ⟨c, hc', rfl⟩, (0 : ZMod _), ⟨0, pow_pos (by omega) h, Nat.cast_zero⟩, by simp⟩
      · refine ⟨((2 ^ h - 1 : ℕ) : ZMod _), ⟨2 ^ h - 1, by
            have := pow_pos (by omega : 0 < 2) h; omega, rfl⟩,
          ((c - (2 ^ h - 1) : ℕ) : ZMod _), ⟨c - (2 ^ h - 1), by omega, rfl⟩, ?_⟩
        rw [← Nat.cast_add]
        congr 1
        have := pow_pos (by omega : 0 < 2) h
        omega
  rw [hsub, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq
  have h2le : 2 ^ (h + 1) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by omega) (by omega)
  have ha_lt : a < 2 ^ (2 * h) := lt_of_lt_of_le (Finset.mem_range.mp ha) ((Nat.sub_le _ _).trans h2le)
  have hb_lt : b < 2 ^ (2 * h) := lt_of_lt_of_le (Finset.mem_range.mp hb) ((Nat.sub_le _ _).trans h2le)
  have hval := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

theorem lowerBoundSet_sub_card {h : ℕ} (hh : 1 ≤ h) :
    (lowerBoundSet h - lowerBoundSet h).card = 2 ^ (h + 1) - 1 := by
  have : NeZero (2 ^ (2 * h)) := ⟨by positivity⟩
  have hsub : lowerBoundSet h - lowerBoundSet h =
      (Finset.range (2 ^ (h + 1) - 1)).image
        (fun c : ℕ => ((c : ZMod (2 ^ (2 * h))) - ((2 ^ h - 1 : ℕ) : ZMod (2 ^ (2 * h))))) := by
    ext z
    simp only [Finset.mem_sub, lowerBoundSet, Finset.mem_image, Finset.mem_range]
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
    have h2pow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, mul_two]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a + (2 ^ h - 1 - b), by omega, ?_⟩
      have h1 : (a + (2 ^ h - 1 - b) : ℕ) + b = a + (2 ^ h - 1) := by omega
      have h2 : (((a + (2 ^ h - 1 - b) : ℕ) : ZMod (2 ^ (2 * h))) + (b : ZMod _)) =
          (a : ZMod _) + ((2 ^ h - 1 : ℕ) : ZMod _) := by
        rw [← Nat.cast_add, ← Nat.cast_add, h1]
      exact sub_eq_of_eq_add' (by linear_combination h2)
    · rintro ⟨c, hc, rfl⟩
      by_cases hc' : c < 2 ^ h
      · refine ⟨(c : ZMod _), ⟨c, hc', rfl⟩,
          ((2 ^ h - 1 : ℕ) : ZMod _), ⟨2 ^ h - 1, by omega, rfl⟩, rfl⟩
      · refine ⟨((2 ^ h - 1 : ℕ) : ZMod _), ⟨2 ^ h - 1, by omega, rfl⟩,
          ((2 ^ (h + 1) - 2 - c : ℕ) : ZMod _), ⟨2 ^ (h + 1) - 2 - c, by omega, rfl⟩, ?_⟩
        have h1 : c + (2 ^ (h + 1) - 2 - c) = (2 ^ h - 1) + (2 ^ h - 1) := by omega
        have h2 : ((c : ZMod (2 ^ (2 * h))) + ((2 ^ (h + 1) - 2 - c : ℕ) : ZMod _)) =
            ((2 ^ h - 1 : ℕ) : ZMod _) + ((2 ^ h - 1 : ℕ) : ZMod _) := by
          rw [← Nat.cast_add, ← Nat.cast_add, h1]
        linear_combination -h2
  rw [hsub, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq
  have h2le : 2 ^ (h + 1) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by omega) (by omega)
  have ha_lt : a < 2 ^ (2 * h) := lt_of_lt_of_le (Finset.mem_range.mp ha) ((Nat.sub_le _ _).trans h2le)
  have hb_lt : b < 2 ^ (2 * h) := lt_of_lt_of_le (Finset.mem_range.mp hb) ((Nat.sub_le _ _).trans h2le)
  have heq' : (a : ZMod (2 ^ (2 * h))) = (b : ZMod (2 ^ (2 * h))) := sub_left_injective heq
  have hval := congrArg ZMod.val heq'
  rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

/-- Upper bound on coset intersections `|A_h ∩ (H + t)|` for any subgroup `H ≤ ZMod (2^(2*h))`. -/
private theorem lowerBoundSet_coset_card_le {h k : ℕ}
    (H : AddSubgroup (ZMod (2 ^ (2 * h))))
    (hHdvd : ∀ x ∈ H, 2 ^ k ∣ x.val) (t : ZMod (2 ^ (2 * h))) :
    cosetInterCard (lowerBoundSet h) H t ≤
      if k ≤ h then 2 ^ (h - k) else 1 := by
  classical
  unfold cosetInterCard
  have : NeZero (2 ^ (2 * h)) := ⟨by positivity⟩
  let S := (lowerBoundSet h).filter (fun a => a - t ∈ H)
  change S.card ≤ if k ≤ h then 2 ^ (h - k) else 1
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hx₀A := (Finset.mem_filter.mp hx₀).1
    have hx₀H := (Finset.mem_filter.mp hx₀).2
    rcases Finset.mem_image.mp hx₀A with ⟨a₀, ha₀_lt, rfl⟩
    have ha₀ : a₀ < 2 ^ h := Finset.mem_range.mp ha₀_lt
    -- Every element of S comes from some a < 2^h with a % 2^k = a₀ % 2^k
    have hmod_eq : ∀ x ∈ S, ∃ (a : ℕ), a < 2 ^ h ∧ (a : ZMod (2 ^ (2 * h))) = x ∧ a % 2 ^ k = a₀ % 2 ^ k := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨a, ha_lt, rfl⟩
      have ha : a < 2 ^ h := Finset.mem_range.mp ha_lt
      have hxH : (a : ZMod (2 ^ (2 * h))) - t ∈ H := (Finset.mem_filter.mp hx).2
      have hdiffH : (a : ZMod (2 ^ (2 * h))) - (a₀ : ZMod (2 ^ (2 * h))) ∈ H := by
        have h := H.sub_mem hxH hx₀H
        simpa [sub_sub_sub_cancel_right] using h
      refine ⟨a, ha, rfl, ?_⟩
      by_cases hle : a₀ ≤ a
      · have hcast : ((a - a₀ : ℕ) : ZMod (2 ^ (2 * h))) =
            (a : ZMod (2 ^ (2 * h))) - (a₀ : ZMod (2 ^ (2 * h))) := Nat.cast_sub hle
        have hlt : a - a₀ < 2 ^ (2 * h) := by
          have h2le : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hdvd := hHdvd _ hdiffH
        rw [← hcast, ZMod.val_natCast_of_lt hlt] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have haeq : a = a₀ + 2 ^ k * q := by omega
        rw [haeq, Nat.add_mul_mod_self_left]
      · have hle' : a ≤ a₀ := le_of_not_ge hle
        have hdiffH' : (a₀ : ZMod (2 ^ (2 * h))) - (a : ZMod (2 ^ (2 * h))) ∈ H := by
          simpa using H.neg_mem hdiffH
        have hcast : ((a₀ - a : ℕ) : ZMod (2 ^ (2 * h))) =
            (a₀ : ZMod (2 ^ (2 * h))) - (a : ZMod (2 ^ (2 * h))) := Nat.cast_sub hle'
        have hlt : a₀ - a < 2 ^ (2 * h) := by
          have h2le : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hdvd := hHdvd _ hdiffH'
        rw [← hcast, ZMod.val_natCast_of_lt hlt] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have haeq : a₀ = a + 2 ^ k * q := by omega
        rw [haeq, Nat.add_mul_mod_self_left]
    split_ifs with hkh
    · -- k ≤ h: inject S into Finset.range (2 ^ (h - k)) via x ↦ x.val / 2 ^ k
      have hcard_le : S.card ≤ (Finset.range (2 ^ (h - k))).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / 2 ^ k) ?_ ?_
        · intro x hx
          obtain ⟨a, ha, rfl, _⟩ := hmod_eq x hx
          have ha_lt : a < 2 ^ (2 * h) := ha.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          rw [ZMod.val_natCast_of_lt ha_lt]
          have hmul : 2 ^ k * 2 ^ (h - k) = 2 ^ h := by
            rw [← pow_add, Nat.add_sub_of_le hkh]
          exact Nat.div_lt_of_lt_mul (by rwa [hmul])
        · intro x₁ hx₁ x₂ hx₂ heq
          obtain ⟨a₁, ha₁, rfl, hm₁⟩ := hmod_eq x₁ hx₁
          obtain ⟨a₂, ha₂, rfl, hm₂⟩ := hmod_eq x₂ hx₂
          have ha₁_lt : a₁ < 2 ^ (2 * h) := ha₁.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
          have ha₂_lt : a₂ < 2 ^ (2 * h) := ha₂.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
          dsimp only at heq
          rw [ZMod.val_natCast_of_lt ha₁_lt, ZMod.val_natCast_of_lt ha₂_lt] at heq
          have haeq : a₁ = a₂ := by
            rw [← Nat.div_add_mod a₁ (2 ^ k), ← Nat.div_add_mod a₂ (2 ^ k), heq, hm₁, hm₂]
          rw [haeq]
      simpa [Finset.card_range] using hcard_le
    · -- k > h: S has at most 1 element
      have hhk : h < k := not_le.mp hkh
      have h2le : 2 ^ h ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (le_of_lt hhk)
      have hsub : S ⊆ {(a₀ : ZMod (2 ^ (2 * h)))} := by
        intro x hx
        obtain ⟨a, ha, rfl, hmod⟩ := hmod_eq x hx
        rw [Nat.mod_eq_of_lt (ha.trans_le h2le), Nat.mod_eq_of_lt (ha₀.trans_le h2le)] at hmod
        simp [hmod]
      exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    split_ifs <;> exact Nat.zero_le _

/-- **Corollary 1.1(c) (Matching `Ω(log m)` Lower Bound)**:
For every `h ≥ 1`, let `m = 2^(2*h)` and `A = {0, ..., 2^h - 1} ⊆ ZMod m`. Then:
1. `|A| = 2^h` and `|A + A| = |A - A| = 2^(h+1) - 1 < 2 * |A|`.
2. `d[U_A; U_A] < 1` and `d[U_A; -U_A] < 1`.
3. For every subgroup `H ≤ ZMod m`, `2 * τ_A(U_H) ≥ h`.
4. Consequently, `ValidDiagBound (2^(2*h)) B → h ≤ B` and `ValidSumBound (2^(2*h)) B → h ≤ B`.
5. Every subgroup `H ≤ ZMod m` with `|H| ≤ |A|` requires at least `2^h` translates to cover `A`. -/
theorem corollary_two_group_lower_bound {h : ℕ} (hh : 1 ≤ h) :
    let m := 2 ^ (2 * h)
    let A := lowerBoundSet h
    let hA := lowerBoundSet_nonempty h
    A.card = 2 ^ h ∧
    (A + A).card = 2 ^ (h + 1) - 1 ∧
    (A - A).card = 2 ^ (h + 1) - 1 ∧
    ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA) < 1 ∧
    ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA).neg < 1 ∧
    (∀ H : AddSubgroup (ZMod m), (h : ℝ) ≤ 2 * tauA A hA (Dist.uniformSubgroup H)) ∧
    (∀ B : ℝ, ValidDiagBound.{0} m B → (h : ℝ) ≤ B) ∧
    (∀ B : ℝ, ValidSumBound.{0} m B → (h : ℝ) ≤ B) ∧
    (∀ (H : AddSubgroup (ZMod m)) (X : Finset (ZMod m)),
      (Dist.subgroupFinset H).card ≤ A.card →
      (∀ a ∈ A, ∃ x ∈ X, a - x ∈ H) →
      2 ^ h ≤ X.card) := by
  intro m A hA
  have hAcard : A.card = 2 ^ h := lowerBoundSet_card h
  have hadd : (A + A).card = 2 ^ (h + 1) - 1 := lowerBoundSet_add_card hh
  have hsub : (A - A).card = 2 ^ (h + 1) - 1 := lowerBoundSet_sub_card hh
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hlog2_lt : ∀ {n : ℕ}, 0 < n → n < 2 * 2 ^ h →
      Real.logb 2 (n : ℝ) - Real.logb 2 ((2 ^ h : ℕ) : ℝ) < 1 := by
    intro n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2h_pos : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) h)
    rw [← logb2_div hn_pos.ne' h2h_pos.ne']
    have hdiv_lt : (n : ℝ) / ((2 ^ h : ℕ) : ℝ) < 2 := by
      rw [div_lt_iff₀ h2h_pos]
      exact_mod_cast (show n < 2 * 2 ^ h from hlt)
    calc Real.logb 2 ((n : ℝ) / ((2 ^ h : ℕ) : ℝ))
        < Real.logb 2 2 := by
          unfold Real.logb
          exact div_lt_div_of_pos_right
            (Real.log_lt_log (div_pos hn_pos h2h_pos) hdiv_lt)
            (Real.log_pos (by norm_num))
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hd_diff : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA) < 1 := by
    rw [ruzsaDist_self_eq, H_uniform A hA, hAcard]
    have hdiff_ne : (A - A).Nonempty := by
      obtain ⟨a, ha⟩ := hA; exact ⟨0, by simpa using Finset.sub_mem_sub ha ha⟩
    have hsupp : ∀ z : ZMod m, 0 < ((Dist.uniform A hA).sub (Dist.uniform A hA)).p z → z ∈ A - A := by
      intro z hz
      rw [Dist.sub_eq_conv_neg, Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : ZMod m, (Dist.uniform A hA).p x * (Dist.uniform A hA).neg.p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.neg_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso; apply hnot
          have heq : z = x - (-(z - x)) := by abel
          rw [heq]; exact Finset.sub_mem_sub hx hzx
        · ring
        · ring
        · ring
      linarith
    have hle := H_le_log_supp ((Dist.uniform A hA).sub (Dist.uniform A hA)) hdiff_ne hsupp
    have hlt_nat : (A - A).card < 2 * 2 ^ h := by
      rw [hsub, pow_succ, mul_two]
      have := pow_pos (by omega : 0 < 2) h; omega
    linarith [hlog2_lt (Finset.card_pos.mpr hdiff_ne) hlt_nat]
  have hd_sum : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA).neg < 1 := by
    rw [ruzsaDist_self_neg_eq, H_uniform A hA, hAcard]
    have hsum_ne : (A + A).Nonempty := by
      obtain ⟨a, ha⟩ := hA; exact ⟨a + a, Finset.add_mem_add ha ha⟩
    have hsupp : ∀ z : ZMod m, 0 < ((Dist.uniform A hA).conv (Dist.uniform A hA)).p z → z ∈ A + A := by
      intro z hz
      rw [Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : ZMod m, (Dist.uniform A hA).p x * (Dist.uniform A hA).p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso; apply hnot
          have heq : z = x + (z - x) := by abel
          rw [heq]; exact Finset.add_mem_add hx hzx
        · ring
        · ring
        · ring
      linarith
    have hle := H_le_log_supp ((Dist.uniform A hA).conv (Dist.uniform A hA)) hsum_ne hsupp
    have hlt_nat : (A + A).card < 2 * 2 ^ h := by
      rw [hadd, pow_succ, mul_two]
      have := pow_pos (by omega : 0 < 2) h; omega
    linarith [hlog2_lt (Finset.card_pos.mpr hsum_ne) hlt_nat]
  have htau_ge : ∀ H : AddSubgroup (ZMod m), (h : ℝ) ≤ 2 * tauA A hA (Dist.uniformSubgroup H) := by
    intro H
    rw [tauA_uniformSubgroup A hA H]
    obtain ⟨k, hkle, hHcard, hHdvd⟩ := zmod_two_pow_subgroup_dvd H
    have hm_pos : (0 : ℝ) < (maxCosetInter A H : ℝ) := by
      have h1 := one_le_maxCosetInter hA H
      exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1)
    have hm_le : maxCosetInter A H ≤ if k ≤ h then 2 ^ (h - k) else 1 := by
      unfold maxCosetInter
      exact Finset.sup_le (fun t _ => lowerBoundSet_coset_card_le H hHdvd t)
    have hratio : ((2 : ℝ) ^ h) ≤
        ((A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ)) / ((maxCosetInter A H : ℝ) ^ 2) := by
      rw [le_div_iff₀ (pow_pos hm_pos 2), hAcard, hHcard]
      by_cases hkh : k ≤ h
      · rw [if_pos hkh] at hm_le
        have hm_R : (maxCosetInter A H : ℝ) ≤ (2 : ℝ) ^ (h - k) := by exact_mod_cast hm_le
        have hsq : (maxCosetInter A H : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (h - k)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm_R 2
        have h1 : (2 : ℝ) ^ h * (maxCosetInter A H : ℝ) ^ 2 ≤
            (2 : ℝ) ^ h * ((2 : ℝ) ^ (h - k)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h2 : (2 : ℝ) ^ h * ((2 : ℝ) ^ (h - k)) ^ 2 = (2 : ℝ) ^ (3 * h - 2 * k) := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        have h3 : ((2 ^ h : ℕ) : ℝ) * ((2 ^ (2 * h - k) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * h - k) := by
          push_cast; rw [← pow_add]; congr 1; omega
        have h4 : (2 : ℝ) ^ (3 * h - 2 * k) ≤ (2 : ℝ) ^ (3 * h - k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · rw [if_neg hkh] at hm_le
        have hm_R : (maxCosetInter A H : ℝ) ≤ 1 := by exact_mod_cast hm_le
        have hsq : (maxCosetInter A H : ℝ) ^ 2 ≤ 1 := by nlinarith
        have h1 : (2 : ℝ) ^ h * (maxCosetInter A H : ℝ) ^ 2 ≤ (2 : ℝ) ^ h := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) h]
        have h3 : ((2 ^ h : ℕ) : ℝ) * ((2 ^ (2 * h - k) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * h - k) := by
          push_cast; rw [← pow_add]; congr 1; omega
        have h4 : (2 : ℝ) ^ h ≤ (2 : ℝ) ^ (3 * h - k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    have hlog := logb2_le_logb2 (pow_pos (by norm_num : (0 : ℝ) < 2) h) hratio
    have hlog2pow : Real.logb 2 ((2 : ℝ) ^ h) = (h : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rwa [hlog2pow] at hlog
  have htor : HasTorsion m (ZMod m) := fun x => by
    have : NeZero m := ⟨by positivity⟩
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hBdiag : ∀ B : ℝ, ValidDiagBound.{0} m B → (h : ℝ) ≤ B := by
    intro B hB
    obtain ⟨H, hH⟩ := hB.2 (ZMod m) htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
    rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
    have hlo := htau_ge H
    have hBd : B * ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA) ≤ B := by
      nlinarith [hB.1, hd_diff]
    linarith
  have hBsum : ∀ B : ℝ, ValidSumBound.{0} m B → (h : ℝ) ≤ B := by
    intro B hB
    obtain ⟨H, hH⟩ := hB.2 (ZMod m) htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
    rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
    have hlo := htau_ge H
    have hBd : B * ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA).neg ≤ B := by
      nlinarith [hB.1, hd_sum]
    linarith
  have hcov : ∀ (H : AddSubgroup (ZMod m)) (X : Finset (ZMod m)),
      (Dist.subgroupFinset H).card ≤ A.card →
      (∀ a ∈ A, ∃ x ∈ X, a - x ∈ H) →
      2 ^ h ≤ X.card := by
    classical
    intro H X hHle hXcov
    obtain ⟨k, hkle, hHcard, hHdvd⟩ := zmod_two_pow_subgroup_dvd H
    rw [hHcard, hAcard] at hHle
    have h2h_k : 2 * h - k ≤ h := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hHle
    have hhk : h ≤ k := by omega
    have hfib_le : ∀ x : ZMod m, (A.filter (fun a => a - x ∈ H)).card ≤ 1 := by
      intro x
      have hc : cosetInterCard A H x ≤ if k ≤ h then 2 ^ (h - k) else 1 :=
        lowerBoundSet_coset_card_le H hHdvd x
      have hce : (A.filter (fun a => a - x ∈ H)).card = cosetInterCard A H x := by
        unfold cosetInterCard; congr 1
      rw [hce]
      by_cases hkh : k ≤ h
      · have heq : k = h := by omega
        rw [if_pos hkh, heq, Nat.sub_self, pow_zero] at hc
        exact hc
      · rw [if_neg hkh] at hc
        exact hc
    -- Assign each a ∈ A to a covering x ∈ X
    let f : ZMod m → ZMod m := fun a =>
      if ha : a ∈ A then (hXcov a ha).choose else 0
    have hmaps : ∀ a ∈ A, f a ∈ X := fun a ha => by
      dsimp [f]; rw [dif_pos ha]; exact (hXcov a ha).choose_spec.1
    have htot := Finset.card_eq_sum_card_fiberwise (s := A) (t := X) (f := f)
      (fun a ha => Finset.mem_coe.mpr (hmaps a (Finset.mem_coe.mp ha)))
    rw [hAcard] at htot
    have hsum_le : ∑ x ∈ X, (A.filter (fun a => f a = x)).card ≤ ∑ _x ∈ X, 1 := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      have hsub : A.filter (fun a => f a = x) ⊆ A.filter (fun a => a - x ∈ H) := by
        intro a ha
        have haA := (Finset.mem_filter.mp ha).1
        have hfa := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨haA, ?_⟩
        dsimp [f] at hfa
        rw [dif_pos haA] at hfa
        rw [← hfa]
        exact (hXcov a haA).choose_spec.2
      exact (Finset.card_le_card hsub).trans (hfib_le x)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    omega
  exact ⟨hAcard, hadd, hsub, hd_diff, hd_sum, htau_ge, hBdiag, hBsum, hcov⟩

end PFRTorsion
