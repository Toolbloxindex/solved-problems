module

public import PFRShear

@[expose] public section

open Filter

namespace PFRShearBridge

private def toOrigLaw {α : Type*} [Fintype α] (X : PFRShear.Spec.FinLaw α) : PFRShear.FinLaw α :=
  ⟨X.p, X.nonneg, X.sum_eq_one⟩

private def ofOrigLaw {α : Type*} [Fintype α] (X : PFRShear.FinLaw α) : PFRShear.Spec.FinLaw α :=
  ⟨X.p, X.nonneg, X.sum_eq_one⟩

private lemma toOrigLaw_ofOrigLaw {α : Type*} [Fintype α] (X : PFRShear.FinLaw α) :
    toOrigLaw (ofOrigLaw X) = X := rfl

private lemma ofOrigLaw_toOrigLaw {α : Type*} [Fintype α] (X : PFRShear.Spec.FinLaw α) :
    ofOrigLaw (toOrigLaw X) = X := rfl

private lemma toOrigLaw_map {α β : Type*} [Fintype α] [Fintype β]
    (X : PFRShear.Spec.FinLaw α) (f : α → β) :
    toOrigLaw (X.map f) = (toOrigLaw X).map f := by
  ext b; rfl

private lemma toOrigLaw_prod {α β : Type*} [Fintype α] [Fintype β]
    (X : PFRShear.Spec.FinLaw α) (Y : PFRShear.Spec.FinLaw β) :
    toOrigLaw (X.prod Y) = (toOrigLaw X).prod (toOrigLaw Y) := by
  ext ab; rfl

private lemma toOrigLaw_uniform {α : Type*} [Fintype α] (S : Finset α) (hS : S.Nonempty) :
    toOrigLaw (PFRShear.Spec.FinLaw.uniform S hS) = PFRShear.FinLaw.uniform S hS := by
  ext x; rfl

private lemma toOrigLaw_uniformSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) :
    toOrigLaw (PFRShear.Spec.FinLaw.uniformSubgroup H) = PFRShear.FinLaw.uniformSubgroup H := by
  ext x; rfl

private lemma toOrigLaw_fst {α β : Type*} [Fintype α] [Fintype β]
    (J : PFRShear.Spec.FinLaw (α × β)) :
    toOrigLaw J.fst = (toOrigLaw J).fst := by
  ext a; rfl

private lemma toOrigLaw_snd {α β : Type*} [Fintype α] [Fintype β]
    (J : PFRShear.Spec.FinLaw (α × β)) :
    toOrigLaw J.snd = (toOrigLaw J).snd := by
  ext b; rfl

private lemma toOrigLaw_condSnd {α β : Type*} [Fintype α] [Fintype β]
    (J : PFRShear.Spec.FinLaw (α × β)) (b : β) :
    toOrigLaw (J.condSnd b) = (toOrigLaw J).condSnd b := by
  classical
  ext a
  show (J.condSnd b).p a = ((toOrigLaw J).condSnd b).p a
  unfold PFRShear.Spec.FinLaw.condSnd PFRShear.FinLaw.condSnd
  by_cases hb : 0 < J.snd.p b
  · have hb' : 0 < (toOrigLaw J).snd.p b := hb
    simp only [hb, hb', ↓reduceDIte]
    rfl
  · have hb' : ¬ 0 < (toOrigLaw J).snd.p b := hb
    simp only [hb, hb', ↓reduceDIte]
    rfl

private lemma toOrigLaw_translate {G : Type*} [AddCommGroup G] [Fintype G]
    (X : PFRShear.Spec.FinLaw G) (a : G) :
    toOrigLaw (X.translate a) = (toOrigLaw X).translate a := by
  ext x; rfl

private lemma toOrigLaw_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (X : PFRShear.Spec.FinLaw G) :
    toOrigLaw X.neg = (toOrigLaw X).neg := by
  ext x; rfl

private lemma toOrigLaw_convAdd {G : Type*} [AddCommGroup G] [Fintype G]
    (X Y : PFRShear.Spec.FinLaw G) :
    toOrigLaw (X.convAdd Y) = (toOrigLaw X).convAdd (toOrigLaw Y) := by
  ext x; rfl

private lemma toOrigLaw_convSub {G : Type*} [AddCommGroup G] [Fintype G]
    (X Y : PFRShear.Spec.FinLaw G) :
    toOrigLaw (X.convSub Y) = (toOrigLaw X).convSub (toOrigLaw Y) := by
  ext x; rfl

private lemma shannonH_eq {α : Type*} [Fintype α] (X : PFRShear.Spec.FinLaw α) :
    PFRShear.Spec.shannonH X = PFRShear.shannonH (toOrigLaw X) := rfl

private lemma mutInfo_eq {α β : Type*} [Fintype α] [Fintype β]
    (J : PFRShear.Spec.FinLaw (α × β)) :
    PFRShear.Spec.mutInfo J = PFRShear.mutInfo (toOrigLaw J) := rfl

private lemma ruzsaDiff_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (X Y : PFRShear.Spec.FinLaw G) :
    PFRShear.Spec.ruzsaDiff X Y = PFRShear.ruzsaDiff (toOrigLaw X) (toOrigLaw Y) := rfl

private lemma ruzsaSum_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (X Y : PFRShear.Spec.FinLaw G) :
    PFRShear.Spec.ruzsaSum X Y = PFRShear.ruzsaSum (toOrigLaw X) (toOrigLaw Y) := rfl

private def toOrigPen {G : Type*} [AddCommGroup G] [Fintype G]
    (F : PFRShear.Spec.AdmissiblePenalty G) : PFRShear.AdmissiblePenalty G where
  val := fun X => F.val (ofOrigLaw X)
  translate_inv := fun X a => F.translate_inv (ofOrigLaw X) a
  admissible := fun J => by
    have h := F.admissible (ofOrigLaw J)
    have hcond : ∀ c, (ofOrigLaw J).condSnd c = ofOrigLaw (J.condSnd c) := fun c => by
      rw [← ofOrigLaw_toOrigLaw ((ofOrigLaw J).condSnd c), toOrigLaw_condSnd, toOrigLaw_ofOrigLaw]
    have hsnd : ∀ c, (ofOrigLaw J).snd.p c = J.snd.p c := fun _ => rfl
    have hfst : (ofOrigLaw J).fst = ofOrigLaw J.fst := rfl
    simpa only [hcond, hsnd, hfst, mutInfo_eq, toOrigLaw_ofOrigLaw] using h

private def ofOrigPen {G : Type*} [AddCommGroup G] [Fintype G]
    (F : PFRShear.AdmissiblePenalty G) : PFRShear.Spec.AdmissiblePenalty G where
  val := fun X => F.val (toOrigLaw X)
  translate_inv := fun X a => F.translate_inv (toOrigLaw X) a
  admissible := fun J => by
    have h := F.admissible (toOrigLaw J)
    have hcond : ∀ c, (toOrigLaw J).condSnd c = toOrigLaw (J.condSnd c) := fun c =>
      (toOrigLaw_condSnd J c).symm
    have hsnd : ∀ c, (toOrigLaw J).snd.p c = J.snd.p c := fun _ => rfl
    have hfst : (toOrigLaw J).fst = toOrigLaw J.fst := rfl
    simpa only [hcond, hsnd, hfst, mutInfo_eq] using h

private lemma toOrigPen_val {G : Type*} [AddCommGroup G] [Fintype G]
    (F : PFRShear.Spec.AdmissiblePenalty G) (X : PFRShear.FinLaw G) :
    (toOrigPen F).val X = F.val (ofOrigLaw X) := rfl

private lemma ofOrigPen_val {G : Type*} [AddCommGroup G] [Fintype G]
    (F : PFRShear.AdmissiblePenalty G) (X : PFRShear.Spec.FinLaw G) :
    (ofOrigPen F).val X = F.val (toOrigLaw X) := rfl

private lemma ofOrigLaw_toOrigLaw_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (X : PFRShear.Spec.FinLaw G) :
    ofOrigLaw (toOrigLaw X).neg = X.neg := by
  ext x; rfl

private lemma penMinSubgroup_toOrigPen {G : Type*} [AddCommGroup G] [Fintype G]
    (F : PFRShear.Spec.AdmissiblePenalty G) :
    PFRShear.Spec.penMinSubgroup F = PFRShear.penMinSubgroup (toOrigPen F) := rfl

private lemma penMinSubgroup_ofOrigPen {G : Type*} [AddCommGroup G] [Fintype G]
    (F : PFRShear.AdmissiblePenalty G) :
    PFRShear.Spec.penMinSubgroup (ofOrigPen F) = PFRShear.penMinSubgroup F := rfl

private lemma subgroupKL_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (P : PFRShear.Spec.FinLaw G) :
    PFRShear.Spec.subgroupKL P = PFRShear.subgroupKL (toOrigLaw P) := rfl

private lemma isDiffCap_iff {m : ℕ} {b : ℝ} :
    PFRShear.Spec.IsDiffCap m b ↔ PFRShear.IsDiffCap m b := by
  constructor
  · intro h G _ _ ht F X
    simpa only [penMinSubgroup_ofOrigPen, ofOrigPen_val, ruzsaDiff_eq, toOrigLaw_ofOrigLaw] using
      h G ht (ofOrigPen F) (ofOrigLaw X)
  · intro h G _ _ ht F X
    simpa only [penMinSubgroup_toOrigPen, toOrigPen_val, ruzsaDiff_eq, ofOrigLaw_toOrigLaw] using
      h G ht (toOrigPen F) (toOrigLaw X)

private lemma isSumCap_iff {m : ℕ} {b : ℝ} :
    PFRShear.Spec.IsSumCap m b ↔ PFRShear.IsSumCap m b := by
  constructor
  · intro h G _ _ ht F X
    simpa only [penMinSubgroup_ofOrigPen, ofOrigPen_val, ruzsaSum_eq, toOrigLaw_ofOrigLaw] using
      h G ht (ofOrigPen F) (ofOrigLaw X)
  · intro h G _ _ ht F X
    simpa only [penMinSubgroup_toOrigPen, toOrigPen_val, ruzsaSum_eq, ofOrigLaw_toOrigLaw] using
      h G ht (toOrigPen F) (toOrigLaw X)

private lemma isKLDiffCap_iff {m : ℕ} {b : ℝ} :
    PFRShear.Spec.IsKLDiffCap m b ↔ PFRShear.IsKLDiffCap m b := by
  constructor
  · intro h G _ _ ht P
    simpa only [subgroupKL_eq, shannonH_eq, toOrigLaw_convSub, toOrigLaw_ofOrigLaw] using
      h G ht (ofOrigLaw P)
  · intro h G _ _ ht P
    simpa only [subgroupKL_eq, shannonH_eq, toOrigLaw_convSub] using
      h G ht (toOrigLaw P)

private lemma isKLSumCap_iff {m : ℕ} {b : ℝ} :
    PFRShear.Spec.IsKLSumCap m b ↔ PFRShear.IsKLSumCap m b := by
  constructor
  · intro h G _ _ ht P
    simpa only [subgroupKL_eq, shannonH_eq, toOrigLaw_convAdd, toOrigLaw_ofOrigLaw] using
      h G ht (ofOrigLaw P)
  · intro h G _ _ ht P
    simpa only [subgroupKL_eq, shannonH_eq, toOrigLaw_convAdd] using
      h G ht (toOrigLaw P)

private lemma isKLCap_iff {m : ℕ} {b : ℝ} :
    PFRShear.Spec.IsKLCap m b ↔ PFRShear.IsKLCap m b :=
  and_congr isKLDiffCap_iff isKLSumCap_iff

private lemma isPairCap_iff {m : ℕ} {b : ℝ} :
    PFRShear.Spec.IsPairCap m b ↔ PFRShear.IsPairCap m b := by
  constructor
  · intro h G _ _ ht F X Y
    simpa only [penMinSubgroup_ofOrigPen, ofOrigPen_val, ruzsaSum_eq, toOrigLaw_neg,
      toOrigLaw_ofOrigLaw] using h G ht (ofOrigPen F) (ofOrigLaw X) (ofOrigLaw Y)
  · intro h G _ _ ht F X Y
    simpa only [penMinSubgroup_toOrigPen, toOrigPen_val, ruzsaSum_eq, ofOrigLaw_toOrigLaw_neg,
      ofOrigLaw_toOrigLaw] using h G ht (toOrigPen F) (toOrigLaw X) (toOrigLaw Y)

private lemma constB_eq (m : ℕ) : PFRShear.Spec.constB m = PFRShear.constB m := by
  unfold PFRShear.Spec.constB PFRShear.constB
  congr 1; ext b; exact isDiffCap_iff

private lemma constBPlus_eq (m : ℕ) : PFRShear.Spec.constBPlus m = PFRShear.constBPlus m := by
  unfold PFRShear.Spec.constBPlus PFRShear.constBPlus
  congr 1; ext b; exact isSumCap_iff

private lemma constCKLDiff_eq (m : ℕ) : PFRShear.Spec.constCKLDiff m = PFRShear.constCKLDiff m := by
  unfold PFRShear.Spec.constCKLDiff PFRShear.constCKLDiff
  congr 1; ext b; exact isKLDiffCap_iff

private lemma constCKLSum_eq (m : ℕ) : PFRShear.Spec.constCKLSum m = PFRShear.constCKLSum m := by
  unfold PFRShear.Spec.constCKLSum PFRShear.constCKLSum
  congr 1; ext b; exact isKLSumCap_iff

private lemma constCKL_eq (m : ℕ) : PFRShear.Spec.constCKL m = PFRShear.constCKL m := by
  unfold PFRShear.Spec.constCKL PFRShear.constCKL
  congr 1; ext b; exact isKLCap_iff

end PFRShearBridge

open PFRShear.Spec PFRShearBridge

/-- Theorem 1 (Universal diagonal, pair, and KL bounds): For every `m ≥ 2`,
`B(m), B_+(m), c_KL(m) ≤ b(m)` (in particular `b(2) = 11/2`, `b(3) = 133/10`, `b(4) = 17`,
and `min(44 L, 16 L + 120, 12 L + 300, 10 L + 1500)` for `m ≥ 5`). Moreover, the universal
pair and KL constants satisfy `44 L` for all `m ≥ 2`, `6 L` for all sufficiently large `m`,
and `(27 / 5) L` whenever `(27 / 5) L ≥ 2^2060`. -/
theorem bounded_torsion_pfr_universal_bounds :
    (∀ m : ℕ, 2 ≤ m →
      IsDiffCap m (bBound m) ∧ IsSumCap m (bBound m) ∧ IsKLCap m (bBound m) ∧
      constB m ≤ bBound m ∧ constBPlus m ≤ bBound m ∧ constCKL m ≤ bBound m) ∧
    (∀ m : ℕ, 2 ≤ m →
      IsPairCap m (44 * (logCeil m : ℝ)) ∧
      constB m ≤ 44 * (logCeil m : ℝ) ∧
      constBPlus m ≤ 44 * (logCeil m : ℝ) ∧
      constCKL m ≤ 44 * (logCeil m : ℝ)) ∧
    (∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      2 ≤ m ∧
      IsPairCap m (6 * (logCeil m : ℝ)) ∧
      constB m ≤ 6 * (logCeil m : ℝ) ∧
      constBPlus m ≤ 6 * (logCeil m : ℝ) ∧
      constCKL m ≤ 6 * (logCeil m : ℝ)) ∧
    (∀ m : ℕ, 2 ≤ m → (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) →
      IsPairCap m ((27 : ℝ) / 5 * (logCeil m : ℝ)) ∧
      constB m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) ∧
      constBPlus m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) ∧
      constCKL m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ)) := by
  rcases PFRShear.theorem_1_bounded_torsion_pfr with ⟨h1, h2, h3, h4, h5, _, _, _⟩
  refine ⟨fun m hm => ?_, fun m hm => ?_, ?_, fun m hm hl => ?_⟩
  · obtain ⟨hd, hs, hkl⟩ := h1 m hm
    obtain ⟨hb1, hb2, hb3⟩ := h2 m hm
    exact ⟨isDiffCap_iff.mpr hd, isSumCap_iff.mpr hs, isKLCap_iff.mpr hkl,
      by rwa [constB_eq], by rwa [constBPlus_eq], by rwa [constCKL_eq]⟩
  · obtain ⟨hp, hb1, hb2, hb3⟩ := h3 m hm
    exact ⟨isPairCap_iff.mpr hp, by rwa [constB_eq], by rwa [constBPlus_eq], by rwa [constCKL_eq]⟩
  · obtain ⟨M₀, hM₀⟩ := h4
    refine ⟨M₀, fun m hm => ?_⟩
    obtain ⟨hm2, hp, hb1, hb2, hb3⟩ := hM₀ m hm
    exact ⟨hm2, isPairCap_iff.mpr hp, by rwa [constB_eq], by rwa [constBPlus_eq], by rwa [constCKL_eq]⟩
  · obtain ⟨hp, hb1, hb2, hb3⟩ := h5 m hm hl
    exact ⟨isPairCap_iff.mpr hp, by rwa [constB_eq], by rwa [constBPlus_eq], by rwa [constCKL_eq]⟩

/-- Theorem 1 (Subgroup covering): For every `m ≥ 2`, every finite abelian `m`-torsion group `G`,
and every nonempty `A ⊆ G` with `|A - A| ≤ K |A|` (or `|A + A| ≤ K |A|`), `A` is covered by at
most `p_max(m) * K^{1 + b(m)}` cosets of a subgroup `H ≤ G` with `|H| ≤ |A|`, yielding
`3 K^{143/10}` for `m = 3` and `2 K^{18}` for `m = 4`. -/
theorem bounded_torsion_pfr_covering :
    (∀ {m : ℕ} (_hm : 2 ≤ m) {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion m G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + bBound m)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + bBound m))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion 3 G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 3 * K ^ ((143 : ℝ) / 10)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 3 * K ^ ((143 : ℝ) / 10))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion 4 G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 2 * K ^ (18 : ℝ)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 2 * K ^ (18 : ℝ))) := by
  rcases PFRShear.theorem_1_bounded_torsion_pfr with ⟨_, _, _, _, _, h6, h7, h8⟩
  exact ⟨h6, h7, h8⟩

/-- Theorem 2 (Doubled universal lower bound, type-class equality, and binary witnesses):
For every `m ≥ 2`, `B(m), B_+(m), c_KL(m) ≥ binomialLowerBound m = log_2 m - 8 - o(1)`,
pinning the asymptotic ratio in `[1, 27 / 5]`; exact type-class equality holds for every
`m ≥ 2` (`c_{KL,-}(m) = B(m)`, `c_{KL,+}(m) = B_+(m)`, `c_KL(m) = max(B(m), B_+(m))`);
and in characteristic two `B(2), B_+(2), c_KL(2) > 6 / 5` with an explicit one-law witness
above `117 / 100`. -/
theorem bounded_torsion_pfr_lower_and_type_class :
    (∀ m : ℕ, 2 ≤ m →
      binomialLowerBound m ≤ constB m ∧
      binomialLowerBound m ≤ constBPlus m ∧
      binomialLowerBound m ≤ constCKL m) ∧
    Tendsto (fun m : ℕ => binomialLowerBound m - (Real.logb 2 (m : ℝ) - 8)) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ => binomialLowerBound m / Real.logb 2 (m : ℝ)) atTop (nhds 1) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    (∀ m : ℕ, 2 ≤ m →
      constCKLDiff m = constB m ∧
      constCKLSum m = constBPlus m ∧
      constCKL m = max (constB m) (constBPlus m)) ∧
    ((6 / 5 : ℝ) < constB 2 ∧ (6 / 5 : ℝ) < constBPlus 2 ∧ (6 / 5 : ℝ) < constCKL 2 ∧
     ∃ X : FinLaw (ZMod 2),
       (∀ H : AddSubgroup (ZMod 2),
         (117 / 100 : ℝ) * ruzsaDiff X X < ruzsaDiff X (FinLaw.uniformSubgroup H)) ∧
       (∀ H : AddSubgroup (ZMod 2),
         (117 / 50 : ℝ) * ruzsaDiff X X < 2 * ruzsaDiff X (FinLaw.uniformSubgroup H))) := by
  rcases PFRShear.theorem_2_lower_and_type_class with
    ⟨h1, h2, h3, h4, h5, h6, h7, hb1, hb2, hb3, h1law, h2law⟩
  simp only [constB_eq, constBPlus_eq, constCKLDiff_eq, constCKLSum_eq, constCKL_eq]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, hb1, hb2, hb3, ofOrigLaw PFRShear.binaryOneLawWitness, ?_, ?_⟩
  · intro H
    simpa only [ruzsaDiff_eq, toOrigLaw_ofOrigLaw, toOrigLaw_uniformSubgroup] using h1law H
  · intro H
    simpa only [ruzsaDiff_eq, toOrigLaw_ofOrigLaw, toOrigLaw_uniformSubgroup] using h2law H

/-- Theorem 3 (Weighted-triangle `U^3(F_p^n)` inverse theorem): Direct correlation bounds
against classical and fourth-root quadratic phases without subset-BSG passage, including
`16 + 24 b(p)` for general primes `p`, `1676 / 5 = 335.2` for `p = 3`, uniform `16 + 1056 L`
and asymptotic `16 + (648 / 5) L` for odd primes, and sharpened binary cyclic bounds `632 / 5`
(fourth-root) and `1269 / 10` (classical for `η ≤ 1 / 2`). -/
theorem weighted_triangle_u3_inverse :
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        (if p = 2 then (Real.sqrt 2)⁻¹ else 1) * η ^ (16 + 24 * bBound p) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 3) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 3) → ℂ,
        IsClassicalQuadPhase 3 n ψ ∧
        η ^ ((1676 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 3) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 3, f x * star (ψ x)‖) ∧
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (_hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        η ^ (16 + 1056 * (logCeil p : ℝ)) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (_hp : p ≠ 2)
        (_hlarge : (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil p : ℝ))
        (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        η ^ (16 + (648 : ℝ) / 5 * (logCeil p : ℝ)) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsFourthRootQuadPhase n ψ ∧
        η ^ ((632 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsClassicalQuadPhase 2 n ψ ∧
        (Real.sqrt 2)⁻¹ * η ^ ((632 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη_half : η ≤ 1 / 2)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsClassicalQuadPhase 2 n ψ ∧
        η ^ ((1269 : ℝ) / 10) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) := by
  rcases PFRShear.theorem_3_u3_inverse_and_energy with ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Theorem 3 (Energy-to-subgroup bounds): If a nonempty set `A` in an `m`-torsion group has
additive energy `E(A) ≥ |A|^3 / K`, then some coset `x + V` of a subgroup `V ≤ G` meets `A`
in `m_* > 0` points with `|A| |V| / m_*^2 ≤ K^γ`, where `γ = 9` for `m = 2` and `γ = 2 b` for
any difference cap `IsDiffCap m b` with `b ≥ 1`. -/
theorem energy_to_subgroup_bounds :
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (_ht : IsTorsion 2 G)
        (A : Finset G) (_hA : A.Nonempty) {K : ℝ} (_hK : 0 < K)
        (_hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)),
      ∃ (V : AddSubgroup G) (x : G),
        0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
        (A.card : ℝ) * (Nat.card ↥V : ℝ) /
            ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
          K ^ (9 : ℝ)) ∧
    (∀ {m : ℕ} {b : ℝ} (_hb : IsDiffCap m b) (_hb1 : 1 ≤ b)
        {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (_ht : IsTorsion m G)
        (A : Finset G) (_hA : A.Nonempty) {K : ℝ} (_hK : 0 < K)
        (_hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)),
      ∃ (V : AddSubgroup G) (x : G),
        0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
        (A.card : ℝ) * (Nat.card ↥V : ℝ) /
            ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
          K ^ (2 * b)) := by
  rcases PFRShear.theorem_3_u3_inverse_and_energy with ⟨_, _, _, _, _, _, _, h8, h9⟩
  refine ⟨h8, ?_⟩
  intro m b hb hb1 G _ _ _ ht A hA K hK hE
  exact h9 (isDiffCap_iff.mp hb) hb1 ht A hA hK hE

#print axioms bounded_torsion_pfr_universal_bounds
#print axioms bounded_torsion_pfr_covering
#print axioms bounded_torsion_pfr_lower_and_type_class
#print axioms weighted_triangle_u3_inverse
#print axioms energy_to_subgroup_bounds
