import OMAStatements.S_mo_443702

open OMA.S_mo_443702
open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace OMA.Mo443702

-- At each vertex, the later neighbors of one color form the leaves of a star.
noncomputable def starVertices {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k)
    (t : Fin n × Fin k) : Finset (Fin n) := by
  classical
  exact insert t.1 (Finset.univ.filter fun b => t.1 < b ∧ G.Adj t.1 b ∧ f b = t.2)

lemma starVertices_mem {n k : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → Fin k}
    {a b : Fin n} {i : Fin k} :
    b ∈ starVertices G f (a,i) ↔ b = a ∨ (a < b ∧ G.Adj a b ∧ f b = i) := by
  classical
  simp [starVertices]

lemma starVertices_tree {n k : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → Fin k}
    (hf : ∀ ⦃a b⦄, G.Adj a b → f a ≠ f b) (a : Fin n) (i : Fin k) :
    (G.induce (starVertices G f (a,i) : Set (Fin n))).IsTree := by
  let r : (starVertices G f (a,i) : Set (Fin n)) :=
    ⟨a, starVertices_mem.mpr (Or.inl rfl)⟩
  have heq : G.induce (starVertices G f (a,i) : Set (Fin n)) = starGraph r := by
    ext x y
    have hr (u : (starVertices G f (a,i) : Set (Fin n))) : u = r ↔ u.val = a :=
      Subtype.ext_iff
    have hx := starVertices_mem.mp x.property
    have hy := starVertices_mem.mp y.property
    change G.Adj x.val y.val ↔ (starGraph r).Adj x y
    rw [starGraph_adj]
    simp only [hr]
    rcases hx with hx | ⟨hx, hxa, hxf⟩ <;> rcases hy with hy | ⟨hy, hya, hyf⟩
    · have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      simp [hy, hxy]
    · have hxy : x ≠ y := by
        intro h
        have := congrArg Subtype.val h
        omega
      simp [hx, hxy, hya]
    · have hxy : x ≠ y := by
        intro h
        have := congrArg Subtype.val h
        omega
      simp [hy, hxy, hxa.symm]
    · have hne : ¬ G.Adj x.val y.val := fun h => hf h (hxf.trans hyf.symm)
      simp [hne, ne_of_gt hx, ne_of_gt hy]
  rw [heq]
  exact isTree_starGraph r

lemma star_partition {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k)
    (hf : ∀ ⦃a b⦄, G.Adj a b → f a ≠ f b) :
    ∃ P, TreePartition G P ∧ P.card ≤ n*k := by
  classical
  let P := Finset.univ.image (starVertices G f)
  refine ⟨P, ⟨?_, ?_⟩, Finset.card_image_le.trans (by simp)⟩
  · intro S hS
    obtain ⟨⟨a,i⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact starVertices_tree hf a i
  · have forward (u v : Fin n) (huv : G.Adj u v) (hlt : u < v) :
        ∃! S, S ∈ P ∧ u ∈ S ∧ v ∈ S := by
      refine ⟨starVertices G f (u,f v), ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
        starVertices_mem.mpr (Or.inl rfl),
        starVertices_mem.mpr (Or.inr ⟨hlt, huv, rfl⟩)⟩, ?_⟩
      rintro S ⟨hS, hu, hv⟩
      obtain ⟨⟨a,i⟩, _, rfl⟩ := Finset.mem_image.mp hS
      rcases starVertices_mem.mp hu with rfl | ⟨hu, _, hfu⟩
      · rcases starVertices_mem.mp hv with h | ⟨_, _, hfv⟩
        · omega
        · rw [← hfv]
      · rcases starVertices_mem.mp hv with h | ⟨_, _, hfv⟩
        · omega
        · exact (hf huv (hfu.trans hfv.symm)).elim
    intro u v huv
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact forward u v huv hlt
    · simpa only [and_left_comm, and_comm, and_assoc] using forward v u huv.symm hgt

lemma stc_coloring {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k)
    (hf : ∀ ⦃a b⦄, G.Adj a b → f a ≠ f b) : stc G ≤ n*k := by
  obtain ⟨P, hP, hcard⟩ := star_partition G f hf
  exact (Nat.sInf_le (s := {j : ℕ | ∃ Q, TreePartition G Q ∧ Q.card = j}) (show ∃ Q, TreePartition G Q ∧ Q.card = P.card from ⟨P, hP, rfl⟩)).trans hcard

end OMA.Mo443702

open OMA.S_mo_443702 SimpleGraph
open scoped BigOperators

namespace OMA.Mo443702
open Classical

noncomputable def rectPairs {n : ℕ} (G : SimpleGraph (Fin n)) (b : Prop)
    (A B : Finset (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (A ×ˢ B).filter fun z => G.Adj z.1 z.2 ↔ b

-- Density is tested across equally sized disjoint vertex sets.
def DenseRects {n : ℕ} (G : SimpleGraph (Fin n)) (b : Prop) (δ k : ℝ) : Prop :=
  ∀ (A B : Finset (Fin n)), Disjoint A B → A.card = B.card → k ≤ A.card →
    δ * (A.card : ℝ)^2 ≤ (rectPairs G b A B).card

lemma split_halves {n : ℕ} (S : Finset (Fin n)) :
    ∃ A B, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card = S.card / 2 ∧ B.card = A.card := by
  classical
  obtain ⟨A, hAS, hc⟩ := Finset.exists_subset_card_eq
    (show S.card / 2 ≤ S.card by omega)
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq
    (s := S \ A) (n := A.card) (by rw [Finset.card_sdiff_of_subset hAS, hc]; omega)
  refine ⟨A, B, hAS, hB.trans Finset.sdiff_subset, Finset.disjoint_left.mpr ?_, hc, hBc⟩
  intro x hx hxB
  exact (Finset.mem_sdiff.mp (hB hxB)).2 hx

lemma rect_induced_bound {n : ℕ} (G : SimpleGraph (Fin n)) {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ S) (hab : Disjoint A B) :
    (rectPairs G True A B).card ≤ (G.induce (S : Set (Fin n))).edgeFinset.card := by
  classical
  let R := rectPairs G True A B
  have hr (z : R) : z.val.1 ∈ A ∧ z.val.2 ∈ B ∧ G.Adj z.val.1 z.val.2 := by
    simpa [R, rectPairs, and_assoc] using z.property
  let f (z : R) : (G.induce (S : Set (Fin n))).edgeFinset :=
    ⟨s(⟨z.val.1, hA (hr z).1⟩, ⟨z.val.2, hB (hr z).2.1⟩),
      SimpleGraph.mem_edgeFinset.mpr ((G.induce _).mem_edgeSet.mpr (hr z).2.2)⟩
  have hfin := Fintype.card_le_of_injective f (show Function.Injective f from by
    intro x y heq
    have h := Sym2.eq_iff.mp (congrArg Subtype.val heq)
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
    · have hxy : x.val.1 = y.val.2 := congrArg Subtype.val h₁
      exact (Finset.disjoint_left.mp hab (hr x).1 (hxy.symm ▸ (hr y).2.1)).elim)
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact hfin

lemma rect_fiber {n : ℕ} (G : SimpleGraph (Fin n)) {δ : ℝ} {A B : Finset (Fin n)}
    (hA : A.Nonempty)
    (h : δ*(A.card : ℝ)^2 ≤ (rectPairs G False A B).card) :
    ∃ a ∈ A, δ*(A.card : ℝ) ≤ ((B.filter fun x => ¬G.Adj a x).card : ℝ) := by
  classical
  by_contra! hnone
  let F (a : Fin n) := (B.filter fun x => ¬G.Adj a x).image (Prod.mk a)
  have heq : rectPairs G False A B = A.biUnion F := by
    ext z
    rcases z with ⟨a, x⟩
    simp [rectPairs, F, and_assoc]
  have hle : (rectPairs G False A B).card ≤
      ∑ a ∈ A, (B.filter fun x => ¬G.Adj a x).card := by
    rw [heq]
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun a ha => Finset.card_image_le)
  have hle' : ((rectPairs G False A B).card : ℝ) ≤
      ∑ a ∈ A, ((B.filter fun x => ¬G.Adj a x).card : ℝ) := by exact_mod_cast hle
  have hlt : (∑ a ∈ A, ((B.filter fun x => ¬G.Adj a x).card : ℝ)) <
      ∑ _a ∈ A, δ*(A.card : ℝ) := Finset.sum_lt_sum_of_nonempty hA hnone
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  nlinarith [hle'.trans_lt hlt]

lemma indep_large {n : ℕ} {G : SimpleGraph (Fin n)} {δ k θ : ℝ}
    (hd : DenseRects G False δ k)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hθδ : 3*θ ≤ δ) (hk : 0 ≤ k)
    (l : ℕ) (S : Finset (Fin n)) (hS : 3*(k+1) ≤ θ^l * S.card) :
    ∃ I ⊆ S, I.card = l ∧ G.IsIndepSet (I : Set (Fin n)) := by
  classical
  induction l generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ l ih =>
    have hδ : 0 ≤ δ := by linarith
    have hSc : 3*(k+1) ≤ (S.card : ℝ) := hS.trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hθ.le hθ'))
    have hsmall : 3 ≤ S.card := by
      exact_mod_cast (show (3:ℝ) ≤ S.card by linarith)
    obtain ⟨A, B, hA, hB, hdAB, hcA, hcB⟩ := split_halves S
    have hthird : (S.card : ℝ) ≤ 3 * A.card := by
      exact_mod_cast (show S.card ≤ 3 * A.card by omega)
    have hAnon : A.Nonempty := Finset.card_pos.mp (by omega)
    have hkA : k ≤ A.card := by linarith
    obtain ⟨a, haA, ha⟩ := rect_fiber G hAnon (hd A B hdAB hcB.symm hkA)
    let T := B.filter fun x => ¬G.Adj a x
    have hT : θ * S.card ≤ (T.card : ℝ) := calc
      θ * (S.card : ℝ) ≤ θ * (3 * A.card) := mul_le_mul_of_nonneg_left hthird hθ.le
      _ = (3*θ)*A.card := by ring
      _ ≤ δ*A.card := mul_le_mul_of_nonneg_right hθδ (by positivity)
      _ ≤ T.card := ha
    have hi : 3*(k+1) ≤ θ^l * T.card := hS.trans (by
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hT (pow_nonneg hθ.le l)])
    obtain ⟨I, hI, hcI, hind⟩ := ih T hi
    have haI : a ∉ I := fun hh =>
      Finset.disjoint_left.mp hdAB haA (Finset.mem_filter.mp (hI hh)).1
    refine ⟨insert a I, Finset.insert_subset_iff.mpr ⟨hA haA, hI.trans
      ((Finset.filter_subset _ _).trans hB)⟩, by simp [hcI, haI], ?_⟩
    intro x hx y hy hne hxy
    change x ∈ insert a I at hx
    change y ∈ insert a I at hy
    rcases Finset.mem_insert.mp hx with hxa | hxi
    · subst x
      rcases Finset.mem_insert.mp hy with hya | hyi
      · exact hne hya.symm
      · exact (Finset.mem_filter.mp (hI hyi)).2 hxy
    · rcases Finset.mem_insert.mp hy with hya | hyi
      · subst y
        exact (Finset.mem_filter.mp (hI hxi)).2 hxy.symm
      · exact hind hxi hyi hne hxy

lemma coloring_from_indep {n l R : ℕ} {G : SimpleGraph (Fin n)}
    (hl : 0 < l)
    (hi : ∀ S : Finset (Fin n), R < S.card →
      ∃ I ⊆ S, I.card = l ∧ G.IsIndepSet (I : Set (Fin n))) :
    ∃ f : Fin n → Fin (n/l+R), ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y := by
  classical
  have aux (S : Finset (Fin n)) : ∃ f : Fin n → ℕ,
      (∀ x ∈ S, f x < S.card/l + R) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : S.card ≤ R
      · let e := Finset.equivFinOfCardEq (s := S) rfl
        let f (x : Fin n) := if hx : x ∈ S then (e ⟨x, hx⟩).val else 0
        refine ⟨f, ?_, ?_⟩
        · intro x hx
          simpa [f, hx] using (e ⟨x, hx⟩).isLt.trans_le (h.trans (Nat.le_add_left _ _))
        · intro x hx y hy hxy heq
          simp [f, hx, hy] at heq
          exact hxy.ne (congrArg Subtype.val (e.injective (Fin.ext heq)))
      · obtain ⟨I, hI, hcI, hInd⟩ := hi S (by omega)
        have hcard : (S \ I).card + l = S.card := by
          rw [Finset.card_sdiff_of_subset hI, ← hcI]
          exact Nat.sub_add_cancel (Finset.card_le_card hI)
        have hsub : S \ I ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun he => by rw [he] at hcard; omega⟩
        obtain ⟨f, hf, hf'⟩ := ih (S \ I) hsub
        have hdiv : S.card / l = (S \ I).card / l + 1 := by
          rw [← hcard, Nat.add_div_right _ hl]
        refine ⟨fun x => if x ∈ I then 0 else f x + 1, ?_, ?_⟩
        · intro x hx
          by_cases hxi : x ∈ I
          · simp [hxi, hdiv]
          · have := hf x (Finset.mem_sdiff.mpr ⟨hx, hxi⟩)
            simp only [if_neg hxi]
            omega
        · intro x hx y hy hxy
          by_cases hxi : x ∈ I <;> by_cases hyi : y ∈ I
          · exact (hInd hxi hyi hxy.ne hxy).elim
          · simp [hxi, hyi]
          · simp [hxi, hyi]
          · simp only [if_neg hxi, if_neg hyi]
            intro heq
            exact hf' x (Finset.mem_sdiff.mpr ⟨hx,hxi⟩)
              y (Finset.mem_sdiff.mpr ⟨hy,hyi⟩) hxy (Nat.add_right_cancel heq)
  obtain ⟨f, hf, hf'⟩ := aux (Finset.univ : Finset (Fin n))
  refine ⟨fun x => ⟨f x, by simpa using hf x (Finset.mem_univ _)⟩, ?_⟩
  intro x y hxy heq
  exact hf' x (Finset.mem_univ _) y (Finset.mem_univ _) hxy (congrArg Fin.val heq)

end OMA.Mo443702

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace OMA.Mo443702

noncomputable def edgeRate (p : Set.Icc (0 : ℝ) 1) (b : Prop) : ℝ := by
  classical
  exact if b then p.val else 1 - p.val

-- Each pattern event lies inside the corresponding independent-coordinate cylinder.
lemma pattern_bound {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (b : Prop)
    (U T : Finset (Sym2 (Fin n))) (hT : T ⊆ U) (hU : ∀ e ∈ U, ¬e.IsDiag) :
    (binomialRandom (Fin n) p)
          {G | ∀ e ∈ U, (e ∈ G.edgeSet ↔ b) ↔ e ∈ T} ≤
      ENNReal.ofReal ((edgeRate p b)^T.card * (1-edgeRate p b)^(U.card-T.card)) := by
  classical
  let μ (e : Sym2 (Fin n)) : Measure Prop :=
    unitInterval.toNNReal p • Measure.dirac (¬e.IsDiag) +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False
  let t (e : Sym2 (Fin n)) : Set Prop := {if e ∈ T then b else ¬b}
  have hei (e : Sym2 (Fin n)) : IsProbabilityMeasure (μ e) := by
    constructor
    simp [μ]
  let _ : ∀ e, IsProbabilityMeasure (μ e) := hei
  rw [binomialRandom_apply]
  change (Measure.infinitePi μ) _ ≤ _
  calc
    _ ≤ (Measure.infinitePi μ) ((U : Set _).pi t) := by
      apply measure_mono
      rintro _ ⟨G, hG, rfl⟩ e he
      have hh := hG e he
      change (e ∈ G.edgeSet) = (if e ∈ T then b else ¬b)
      apply propext
      by_cases ht : e ∈ T <;> simp [ht] at hh ⊢ <;> tauto
    _ = ∏ e ∈ U, μ e (t e) := Measure.infinitePi_pi μ
      (fun e _ => measurableSet_singleton _)
    _ = _ := by
      have ht (e : Sym2 (Fin n)) (he : e ∈ U) :
          μ e (t e) = if e ∈ T then ENNReal.ofReal (edgeRate p b)
            else ENNReal.ofReal (1-edgeRate p b) := by
        have hd := hU e he
        have hmeas : MeasurableSet (t e) := measurableSet_singleton _
        change ((unitInterval.toNNReal p • Measure.dirac (¬e.IsDiag)) +
          (unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False)) (t e) = _
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
          Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
        change (↑(unitInterval.toNNReal p) : ℝ≥0∞) * _ +
          (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) * _ = _
        by_cases hb : b <;> by_cases he' : e ∈ T <;>
          simp [t, hd, hb, he', edgeRate, unitInterval.toNNReal,
            unitInterval.symm, ENNReal.ofReal, Real.toNNReal_of_nonneg p.prop.1,
            Real.toNNReal_of_nonneg (sub_nonneg.mpr p.prop.2)] <;> rfl
      rw [Finset.prod_congr rfl ht, Finset.prod_ite]
      have hfil : U.filter (· ∈ T) = T := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hh => ⟨hT hh, hh⟩⟩
      have hsub : U.filter (· ∉ T) = U \ T := by ext e; simp
      rw [hfil, hsub, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hT]
      have hr : 0 ≤ edgeRate p b := by
        by_cases hb : b <;> simp [edgeRate, hb, p.prop.1, sub_nonneg.mpr p.prop.2]
      have hr' : 0 ≤ 1 - edgeRate p b := by
        by_cases hb : b <;> simp [edgeRate, hb, p.prop.1, sub_nonneg.mpr p.prop.2]
      rw [ENNReal.ofReal_mul (pow_nonneg hr _), ENNReal.ofReal_pow hr,
        ENNReal.ofReal_pow hr']


end OMA.Mo443702

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace OMA.Mo443702
open Classical

noncomputable def selectedEdges {n : ℕ} (G : SimpleGraph (Fin n)) (b : Prop)
    (U : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  U.filter fun e => e ∈ G.edgeSet ↔ b

-- Weight each selected coordinate by one half and sum over all patterns.
lemma sparse_bound {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (b : Prop)
    (U : Finset (Sym2 (Fin n))) (hU : ∀ e ∈ U, ¬e.IsDiag)
    {r a δ : ℝ} (hr : r = edgeRate p b)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ha : 1-r/2 = Real.exp (-2*a))
    (hδ : δ * Real.log 2 = a) :
    (binomialRandom (Fin n) p) {G | ((selectedEdges G b U).card : ℝ) < δ * U.card}
      ≤ ENNReal.ofReal (Real.exp (-a * U.card)) := by
  let μ := binomialRandom (Fin n) p
  let F := U.powerset.filter fun T => (T.card : ℝ) < δ*U.card
  let E (T : Finset (Sym2 (Fin n))) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ e ∈ U, (e ∈ G.edgeSet ↔ b) ↔ e ∈ T}
  let w (T : Finset (Sym2 (Fin n))) : ℝ :=
    Real.exp (a*U.card) * ((r/2)^T.card * (1-r)^(U.card-T.card))
  have hw (T) : 0 ≤ w T := by dsimp [w]; positivity
  have hsub : {G | ((selectedEdges G b U).card : ℝ) < δ * U.card}
      ⊆ ⋃ T ∈ F, E T := by
    intro G hG
    let T := selectedEdges G b U
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hG⟩
    · intro e he
      simp [T, selectedEdges, he]
  calc
    _ ≤ μ (⋃ T ∈ F, E T) := measure_mono hsub
    _ ≤ ∑ T ∈ F, μ (E T) := measure_biUnion_finset_le F E
    _ ≤ ∑ T ∈ F, ENNReal.ofReal (w T) := by
      apply Finset.sum_le_sum
      intro T hTF
      obtain ⟨hTU, hTc⟩ := Finset.mem_filter.mp hTF
      refine (pattern_bound p b U T (Finset.mem_powerset.mp hTU) hU).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [← hr]
      have hpow : (2:ℝ)^T.card ≤ Real.exp (a * U.card) := by
        rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        calc
          (T.card : ℝ) * Real.log 2 ≤ δ * U.card * Real.log 2 :=
            mul_le_mul_of_nonneg_right hTc.le hlog
          _ = a * U.card := by rw [mul_right_comm, hδ]
      have hfac : r^T.card = (2:ℝ)^T.card * (r/2)^T.card := by rw [← mul_pow]; congr 1; ring
      rw [hfac, mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ ∑ T ∈ U.powerset, ENNReal.ofReal (w T) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw _)]
      congr 1
      dsimp [w]
      rw [← Finset.mul_sum, Finset.sum_powerset_apply_card
        (fun j => (r/2)^j * (1-r)^(U.card-j))]
      simp only [nsmul_eq_mul]
      have hsum : (∑ j ∈ Finset.range (U.card + 1),
          (U.card.choose j : ℝ) * ((r/2)^j * (1-r)^(U.card-j))) =
            (1-r/2)^U.card := by
        rw [show 1-r/2 = r/2 + (1-r) by ring, add_pow]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hsum, ha, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

end OMA.Mo443702

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace OMA.Mo443702
open Classical

lemma rect_sparse_bound {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (b : Prop)
    (A B : Finset (Fin n)) (hAB : Disjoint A B) (hcard : A.card = B.card)
    {r a δ : ℝ} (hr : r = edgeRate p b)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ha : 1-r/2 = Real.exp (-2*a))
    (hδ : δ * Real.log 2 = a) :
    (binomialRandom (Fin n) p) {G | ((rectPairs G b A B).card : ℝ) < δ * (A.card : ℝ)^2}
      ≤ ENNReal.ofReal (Real.exp (-a * (A.card : ℝ)^2)) := by
  let f (z : Fin n × Fin n) : Sym2 (Fin n) := s(z.1,z.2)
  let U := (A ×ˢ B).image f
  have hf : Set.InjOn f (↑(A ×ˢ B) : Set (Fin n × Fin n)) := by
    intro x hx y hy he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · exact (Finset.disjoint_left.mp hAB (Finset.mem_product.mp hx).1
        (h₁.symm ▸ (Finset.mem_product.mp hy).2)).elim
  have hU (e : Sym2 (Fin n)) (he : e ∈ U) : ¬e.IsDiag := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hza,hzb⟩ := Finset.mem_product.mp hz
    have hz' : z.1 ≠ z.2 := fun hh => Finset.disjoint_left.mp hAB hza (hh.symm ▸ hzb)
    simpa [f] using hz'
  have hcardU : (U.card : ℝ) = (A.card : ℝ)^2 := by
    rw [show U.card = A.card*A.card by
      rw [Finset.card_image_of_injOn hf, Finset.card_product, ← hcard], Nat.cast_mul, pow_two]
  have hrect (G : SimpleGraph (Fin n)) : (selectedEdges G b U).card = (rectPairs G b A B).card := by
    have heq : selectedEdges G b U = (rectPairs G b A B).image f := by
      ext e
      simp only [selectedEdges, rectPairs, Finset.mem_filter, U, Finset.mem_image]
      constructor
      · rintro ⟨⟨z,hz,rfl⟩, h⟩
        exact ⟨z, ⟨hz, (G.mem_edgeSet.trans h)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, h⟩, rfl⟩
        exact ⟨⟨z,hz,rfl⟩, G.mem_edgeSet.symm.trans h⟩
    rw [heq, Finset.card_image_of_injOn (hf.mono (by
      intro z hz
      exact (Finset.mem_filter.mp hz).1))]
  have heq : {G | ((rectPairs G b A B).card : ℝ) < δ * (A.card : ℝ)^2} =
      {G | ((selectedEdges G b U).card : ℝ) < δ * U.card} := by
    ext G
    simp only [Set.mem_ofPred_eq, hrect, hcardU]
  rw [heq, ← hcardU]
  exact sparse_bound p b U hU hr hr₀ hr₁ ha hδ

lemma count_times_tail {n s : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    (hs : 4/a * Real.log n ≤ s) :
    (n : ℝ)^(2*s) * Real.exp (-a*(s : ℝ)^2) ≤ 1/(n:ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs₁ : 1 ≤ s := by
    have hh := (mul_pos (div_pos (by norm_num : (0:ℝ)<4) ha) hln).trans_le hs
    exact_mod_cast (show 0 < (s : ℝ) from hh)
  have hs₄ : 4 * Real.log n ≤ a * (s : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hs
    simpa [mul_comm] using hs
  have hs₁' : (1:ℝ) ≤ s := by exact_mod_cast hs₁
  calc
    _ = Real.exp ((2*(s : ℝ))*Real.log n - a*(s : ℝ)^2) := by
      have hN : Real.exp (((2*s:ℕ):ℝ)*Real.log n) = (n:ℝ)^(2*s) := by
        rw [Real.exp_nat_mul, Real.exp_log hn']
      rw [← hN, ← Real.exp_add]
      push_cast
      congr 1
      ring
    _ ≤ Real.exp (-(2*Real.log n)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hs₄ (show 0 ≤ (s : ℝ) by positivity),
        mul_le_mul_of_nonneg_right hs₁' (show 0 ≤ Real.log n by positivity)]
    _ = _ := by
      have he : Real.exp (2*Real.log n) = (n:ℝ)^2 := by
        simpa [Real.exp_log hn'] using Real.exp_nat_mul (Real.log n) 2
      rw [Real.exp_neg, he, one_div]

-- Sum the exponential tail over pairs of vertex sets of every possible size.
lemma rectangles_whp (p : Set.Icc (0 : ℝ) 1) (hp : 0 < p.val) (hp' : p.val < 1)
    (b : Prop) : ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ᶠ n : ℕ in atTop, (binomialRandom (Fin n) p)
      {G | ¬DenseRects G b δ (K * Real.log n)} ≤ ENNReal.ofReal (2/(n:ℝ)) := by
  let r := edgeRate p b
  have hr₀ : 0 < r := by by_cases hb : b <;> simp [r, edgeRate, hb, hp, sub_pos.mpr hp']
  have hr₁ : r ≤ 1 := by by_cases hb : b <;> simp [r, edgeRate, hb, hp.le, hp'.le]
  let a := -Real.log (1-r/2)/2
  have hh : 0 < 1-r/2 := by linarith
  have ha : 0 < a := by
    dsimp [a]
    have := Real.log_neg hh (show 1-r/2 < 1 by linarith)
    linarith
  let δ := a / Real.log 2
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : δ * Real.log 2 = a := div_mul_cancel₀ _ hl₂.ne'
  have ha₁ : 1-r/2 = Real.exp (-2*a) := by
    rw [show -2*a = Real.log (1-r/2) by dsimp [a]; ring, Real.exp_log hh]
  let K := 4/a
  have hK : 0 < K := div_pos (by norm_num) ha
  refine ⟨δ,K,div_pos ha hl₂,hK,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  let μ := binomialRandom (Fin n) p
  let P (s : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard s
  let F (s : ℕ) := (P s ×ˢ P s).filter fun z => Disjoint z.1 z.2 ∧ K*Real.log n ≤ (s:ℝ)
  let E (z : Finset (Fin n) × Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | ((rectPairs G b z.1 z.2).card : ℝ) < δ*(z.1.card : ℝ)^2}
  have hsub : {G | ¬DenseRects G b δ (K*Real.log n)} ⊆
      ⋃ s ∈ Finset.range (n+1), ⋃ z ∈ F s, E z := by
    intro G hG
    change ¬ DenseRects G b δ (K*Real.log n) at hG
    unfold DenseRects at hG
    push Not at hG
    obtain ⟨A,B,hAB,hc,hlarge,hbad⟩ := hG
    have hcard : A.card ≤ n := by simpa using Finset.card_le_univ A
    refine Set.mem_iUnion.mpr ⟨A.card, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨(A,B), Set.mem_iUnion.mpr ⟨?_, hbad⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc.symm⟩⟩,hAB,hlarge⟩
  have hsingle (s : ℕ) : ∑ z ∈ F s, μ (E z) ≤ ENNReal.ofReal (1/(n:ℝ)^2) := by
    by_cases hsize : K*Real.log n ≤ (s:ℝ)
    · have hcount : (F s).card ≤ n^(2*s) := calc
        _ ≤ (P s ×ˢ P s).card := Finset.card_filter_le _ _
        _ = n.choose s * n.choose s := by
          simp [P, Finset.card_product, Finset.card_powersetCard]
        _ ≤ n^s * n^s := Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
        _ = _ := by rw [← pow_add]; congr 1; omega
      calc
        _ ≤ ∑ _z ∈ F s, ENNReal.ofReal (Real.exp (-a*(s:ℝ)^2)) := by
          apply Finset.sum_le_sum
          intro z hz
          obtain ⟨hzp, hzdis, _⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hzp
          have hc₁ := (Finset.mem_powersetCard.mp hz₁).2
          have hc₂ := (Finset.mem_powersetCard.mp hz₂).2
          rw [← hc₁]
          exact rect_sparse_bound p b z.1 z.2 hzdis (hc₁.trans hc₂.symm)
            rfl hr₀.le hr₁ ha₁ hδ
        _ = ENNReal.ofReal ((F s).card * Real.exp (-a*(s:ℝ)^2)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
          simp [nsmul_eq_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans (count_times_tail hn ha hsize)
          exact_mod_cast hcount
    · simp [F, hsize]
  calc
    _ ≤ μ (⋃ s ∈ Finset.range (n+1), ⋃ z ∈ F s, E z) := measure_mono hsub
    _ ≤ ∑ s ∈ Finset.range (n+1), μ (⋃ z ∈ F s, E z) := measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range (n+1), ENNReal.ofReal (1/(n:ℝ)^2) :=
      Finset.sum_le_sum fun s _ => (measure_biUnion_finset_le _ _).trans (hsingle s)
    _ = ENNReal.ofReal (((n:ℝ)+1)/(n:ℝ)^2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      field_simp
      linarith

end OMA.Mo443702

open OMA.S_mo_443702 SimpleGraph Filter
open scoped BigOperators

namespace OMA.Mo443702
open Classical

lemma edgeFinset_le_partition {n : ℕ} (G : SimpleGraph (Fin n)) {P}
    (hP : TreePartition G P) {M : ℝ} (hM : ∀ S ∈ P, (S.card : ℝ) ≤ M) :
    (G.edgeFinset.card : ℝ) ≤ P.card * M := by
  let F (S : Finset (Fin n)) := ((G.induce (S : Set (Fin n))).edgeFinset).image
    (Sym2.map (fun x => x.val))
  have hsub : G.edgeFinset ⊆ P.biUnion F := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      have huv := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      obtain ⟨S, ⟨hSP, hu, hv⟩, _⟩ := hP.2 u v huv
      let x : (S : Set (Fin n)) := ⟨u, hu⟩
      let y : (S : Set (Fin n)) := ⟨v, hv⟩
      exact Finset.mem_biUnion.mpr ⟨S, hSP, Finset.mem_image.mpr
        ⟨s(x,y), SimpleGraph.mem_edgeFinset.mpr ((G.induce _).mem_edgeSet.mpr huv), rfl⟩⟩
  have hc : G.edgeFinset.card ≤ ∑ S ∈ P, (F S).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hc' : (G.edgeFinset.card : ℝ) ≤ ∑ S ∈ P, ((F S).card : ℝ) := by exact_mod_cast hc
  refine hc'.trans ?_
  calc
    _ ≤ ∑ _S ∈ P, M := by
      apply Finset.sum_le_sum
      intro S hS
      have htree := (hP.1 S hS).card_edgeFinset
      change _ = Fintype.card ↥S at htree
      rw [Fintype.card_coe] at htree
      have hbound : (F S).card ≤ S.card := Finset.card_image_le.trans (by omega)
      exact (by exact_mod_cast hbound : ((F S).card : ℝ) ≤ S.card).trans (hM S hS)
    _ = _ := by simp [nsmul_eq_mul]

lemma rect_full_bound {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (hAB : Disjoint A B) : (rectPairs G True A B).card ≤ G.edgeFinset.card := by
  let f (z : Fin n × Fin n) : Sym2 (Fin n) := s(z.1,z.2)
  have hr {z : Fin n × Fin n} (hz : z ∈ rectPairs G True A B) :
      z.1 ∈ A ∧ z.2 ∈ B ∧ G.Adj z.1 z.2 := by
    simpa [rectPairs, and_assoc] using hz
  have hinj : Set.InjOn f (↑(rectPairs G True A B) : Set (Fin n × Fin n)) := by
    intro x hx y hy he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · exact (Finset.disjoint_left.mp hAB (hr hx).1 (h₁.symm ▸ (hr hy).2.1)).elim
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  rintro e he
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
  exact SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hr hz).2.2)

-- A large induced tree would have too many edges between two of its vertex subsets.
lemma trees_small {n : ℕ} {G : SimpleGraph (Fin n)} {δ K : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hln : 1 ≤ Real.log n)
    (hd : DenseRects G True δ (K * Real.log n)) (S : Finset (Fin n))
    (hS : (G.induce (S : Set (Fin n))).IsTree) :
    (S.card : ℝ) ≤ (3*K+9/δ+3)*Real.log n := by
  by_contra! h
  have hM : 3*K+9/δ+3 ≤ (3*K+9/δ+3)*Real.log n :=
    le_mul_of_one_le_right (by positivity) hln
  have hSc : 3 ≤ S.card := by
    exact_mod_cast (show (3:ℝ) ≤ S.card by linarith [hM.trans h.le, div_pos (by norm_num : (0:ℝ)<9) hδ])
  obtain ⟨A,B,hA,hB,hdAB,hcA,hcB⟩ := split_halves S
  have hthird : (S.card : ℝ) ≤ 3*A.card := by
    exact_mod_cast (show S.card ≤ 3*A.card by omega)
  have hlarge : K * Real.log n ≤ (A.card : ℝ) := by
    nlinarith only [h, hthird, mul_nonneg (show 0 ≤ 9/δ+3 by positivity) (show 0 ≤ Real.log n by linarith)]
  have he := (hd A B hdAB hcB.symm hlarge).trans
    (show ((rectPairs G True A B).card : ℝ) ≤ (G.induce (S : Set (Fin n))).edgeFinset.card by
      exact_mod_cast rect_induced_bound G hA hB hdAB)
  have htree := hS.card_edgeFinset
  change _ = Fintype.card ↥S at htree
  rw [Fintype.card_coe] at htree
  have hc : (((G.induce (S : Set (Fin n))).edgeFinset.card : ℕ) : ℝ) ≤ S.card := by
    exact_mod_cast (show (G.induce (S : Set (Fin n))).edgeFinset.card ≤ S.card by omega)
  have hsquare : (S.card : ℝ)^2 ≤ 9*(A.card : ℝ)^2 := by
    nlinarith only [hthird, sq_nonneg (3*(A.card : ℝ)-(S.card : ℝ)),
      mul_nonneg (sub_nonneg.mpr hthird) (show 0 ≤ (S.card : ℝ) by positivity)]
  have hδS : 9 < δ*(S.card : ℝ) := by
    have hbig : 9/δ < (S.card : ℝ) := by linarith [hM.trans_lt h]
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hbig
  nlinarith only [he.trans hc, mul_le_mul_of_nonneg_left hsquare hδ.le,
    mul_lt_mul_of_pos_right hδS (show 0 < (S.card : ℝ) by exact_mod_cast (show 0 < S.card by omega))]

lemma stc_log_lower (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      DenseRects G True δ (K * Real.log n) →
      (δ/(9*(3*K+9/δ+3))) * (n:ℝ)^2 ≤ (stc G : ℝ) * Real.log n := by
  have htlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3:ℕ), htlog.eventually_ge_atTop 1,
    htlog.eventually_ge_atTop (6*K)] with n hn hln hbig
  intro G hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 ≤ Real.log n := by linarith
  have hsqlog : (Real.log n)^2/2 ≤ (n:ℝ) := by
    simpa [Nat.factorial, Real.exp_log hn'] using Real.pow_div_factorial_le_exp _ hlog 2
  have hkln : 3*K*Real.log n ≤ n := by
    nlinarith only [hsqlog, mul_le_mul_of_nonneg_right hbig hlog]
  obtain ⟨A,B,_,_,hdAB,hA,hB⟩ := split_halves (Finset.univ : Finset (Fin n))
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have hthird : (n:ℝ) ≤ 3*A.card := by
    exact_mod_cast (show n ≤ 3*A.card by omega)
  have hlarge : K*Real.log n ≤ (A.card:ℝ) := by linarith
  have hrect := (hd A B hdAB hB.symm hlarge).trans
    (show ((rectPairs G True A B).card : ℝ) ≤ G.edgeFinset.card by
      exact_mod_cast rect_full_bound G A B hdAB)
  have hsq : (n:ℝ)^2 ≤ 9*(A.card:ℝ)^2 := by
    nlinarith only [hthird, mul_nonneg (sub_nonneg.mpr hthird)
      (show 0 ≤ 3*(A.card:ℝ)+(n:ℝ) by positivity)]
  have hG : δ*(n:ℝ)^2 ≤ 9 * (G.edgeFinset.card : ℝ) := by
    nlinarith only [hrect, mul_le_mul_of_nonneg_left hsq hδ.le]
  have hne : {j : ℕ | ∃ P, TreePartition G P ∧ P.card = j}.Nonempty := by
    obtain ⟨P,hP,_⟩ := star_partition G id (by intro u v huv; exact huv.ne)
    exact ⟨P.card,P,hP,rfl⟩
  obtain ⟨P,hP,hc⟩ := Nat.sInf_mem hne
  change P.card = stc G at hc
  have hcount := edgeFinset_le_partition G hP (fun S hS =>
    trees_small hδ hK hln hd S (hP.1 S hS))
  rw [hc] at hcount
  have hM : 0 < 9*(3*K+9/δ+3) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  nlinarith only [hG, hcount]

end OMA.Mo443702

open OMA.S_mo_443702 SimpleGraph Filter
open scoped Topology BigOperators

namespace OMA.Mo443702

-- Greedy removal of logarithmic independent sets yields a coloring.
lemma stc_log_upper (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      DenseRects G False δ (K * Real.log n) →
      (stc G : ℝ) * Real.log n ≤ U*(n:ℝ)^2 := by
  let θ := min (δ/3) (1/2)
  have hθ : 0 < θ := lt_min (div_pos hδ (by norm_num)) (by norm_num)
  have hθ' : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hθδ : 3*θ ≤ δ := by linarith [min_le_left (δ/3) (1/2)]
  have hlt : Real.log θ < 0 := Real.log_neg hθ hθ'
  let ε := 1/(-2*Real.log θ)
  have hε : 0 < ε := div_pos zero_lt_one (mul_pos_of_neg_of_neg (by norm_num) hlt)
  have hεθ : ε * Real.log θ = -(1/2) := by
    dsimp [ε]
    field_simp [hlt.ne]
  refine ⟨4/ε, by positivity, ?_⟩
  have htlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), htlog.eventually_ge_atTop 1,
    htlog.eventually_ge_atTop (2/ε), htlog.eventually_ge_atTop (144*(K+1)*ε)] with
    n hn hln₁ hln₂ hln₃
  intro G hd
  have hln : 0 < Real.log n := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let l := ⌊ε*Real.log n⌋₊
  have hlf : (l:ℝ) ≤ ε*Real.log n := Nat.floor_le (by positivity)
  have hεlog : 2 ≤ ε*Real.log n := by
    have h := (div_le_iff₀ hε).mp hln₂
    linarith
  have hfl : ε*Real.log n < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : 0 < l := by
    exact_mod_cast (show (0:ℝ) < (l:ℝ) by linarith)
  have hL : ε*Real.log n ≤ 2*(l:ℝ) := by linarith
  have hpower : Real.exp (-(Real.log n/2)) ≤ θ^l := by
    calc
      _ = Real.exp ((ε*Real.log n)*Real.log θ) := by
        congr 1
        rw [mul_right_comm, hεθ]
        ring
      _ ≤ Real.exp ((l:ℝ)*Real.log θ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlf hlt.le)
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hθ]
  have hexp : 3*(K*Real.log n+1)*(ε*Real.log n) ≤ Real.exp (Real.log n/2) := by
    have hpoly : 3*(K*Real.log n+1)*(ε*Real.log n) ≤ 3*(K+1)*ε*(Real.log n)^2 := by
      have hc : K*Real.log n+1 ≤ (K+1)*Real.log n := by nlinarith only [hln₁]
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ 3*(ε*Real.log n) by positivity)]
    refine hpoly.trans ?_
    have hcub : 3*(K+1)*ε*(Real.log n)^2 ≤ (Real.log n/2)^3 / 6 := by
      nlinarith only [mul_le_mul_of_nonneg_right hln₃ (sq_nonneg (Real.log n))]
    refine hcub.trans ?_
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp _ (show 0 ≤ Real.log n/2 by positivity) 3
  have hi (S : Finset (Fin n)) (hS : n/l < S.card) :
      ∃ I ⊆ S, I.card = l ∧ G.IsIndepSet (I : Set (Fin n)) := by
    apply indep_large hd hθ hθ'.le hθδ (by positivity)
    have hcard : (n:ℝ) ≤ (S.card:ℝ)*(l:ℝ) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hl).mp hS |>.le
    have hprod : 0 < ε*Real.log n := by positivity
    apply le_of_mul_le_mul_right _ hprod
    calc
      _ ≤ Real.exp (Real.log n/2) := hexp
      _ = Real.exp (-(Real.log n/2))*n := by
        calc
          _ = Real.exp (-(Real.log n/2) + Real.log n) := by congr 1; ring
          _ = _ := by rw [Real.exp_add, Real.exp_log hn']
      _ ≤ θ^l*((S.card:ℝ)*(ε*Real.log n)) :=
        mul_le_mul hpower (hcard.trans (mul_le_mul_of_nonneg_left hlf (by positivity)))
          (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨f,hf⟩ := coloring_from_indep hl hi
  have hs := stc_coloring G f hf
  have hs' : (stc G : ℝ) ≤ (n:ℝ)*(2*((n/l : ℕ):ℝ)) := by
    exact_mod_cast (show stc G ≤ n * (2*(n/l)) by simpa [two_mul] using hs)
  have hdv : ((n/l : ℕ):ℝ)*(l:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n l
  have hres : (stc G:ℝ)*(ε*Real.log n) ≤ 4*(n:ℝ)^2 := calc
    _ ≤ (stc G:ℝ)*(2*(l:ℝ)) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ ≤ ((n:ℝ)*(2*((n/l : ℕ):ℝ)))*(2*(l:ℝ)) :=
      mul_le_mul_of_nonneg_right hs' (by positivity)
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hdv (show 0 ≤ 4*(n:ℝ) by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith only [hres]

end OMA.Mo443702

open OMA.S_mo_443702 OMA.Mo443702
open SimpleGraph Filter MeasureTheory
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_443702.main := by
  intro p hp hp'
  obtain ⟨δ,K,hδ,hK,hδprob⟩ := rectangles_whp p hp hp' True
  obtain ⟨δ',K',hδ',hK',hδ'prob⟩ := rectangles_whp p hp hp' False
  obtain ⟨U,_hU,hupper⟩ := stc_log_upper δ' K' hδ' hK'
  have hlower := stc_log_lower δ K hδ hK
  let c := δ/(9*(3*K+9/δ+3))
  let C := max c (U/p.val)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : c ≤ C := le_max_left _ _
  have hCU : U ≤ C*p.val := (div_le_iff₀ hp).mp (le_max_right _ _)
  refine ⟨c,C,hc,hC,?_⟩
  let E (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | c * (p.val * (n:ℝ)^2 / Real.log n) ≤ (stc G : ℝ) ∧
        (stc G : ℝ) ≤ C * (p.val * (n:ℝ)^2 / Real.log n)}
  change Tendsto (fun n => (binomialRandom (Fin n) p) (E n)) atTop (nhds 1)
  have hbad : ∀ᶠ n : ℕ in atTop, (binomialRandom (Fin n) p) (E n)ᶜ ≤
      ENNReal.ofReal (2/(n:ℝ)) + ENNReal.ofReal (2/(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (2:ℕ), hδprob, hδ'prob, hlower, hupper] with
      n hn hp₁ hp₂ hl hu
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    let S : Set (SimpleGraph (Fin n)) := {G | ¬DenseRects G True δ (K*Real.log n)}
    let T : Set (SimpleGraph (Fin n)) := {G | ¬DenseRects G False δ' (K'*Real.log n)}
    have hsub : (E n)ᶜ ⊆ S ∪ T := by
      intro G hG
      by_cases h₁ : DenseRects G True δ (K*Real.log n)
      · by_cases h₂ : DenseRects G False δ' (K'*Real.log n)
        · exfalso
          apply hG
          change c * (p.val * (n:ℝ)^2 / Real.log n) ≤ (stc G : ℝ) ∧
              (stc G : ℝ) ≤ C * (p.val * (n:ℝ)^2 / Real.log n)
          constructor
          · rw [← mul_div_assoc, div_le_iff₀ hln]
            have hpn : p.val*(n:ℝ)^2 ≤ (n:ℝ)^2 := mul_le_of_le_one_left (by positivity) hp'.le
            exact (mul_le_mul_of_nonneg_left hpn hc.le).trans (hl G h₁)
          · rw [← mul_div_assoc, le_div_iff₀ hln, ← mul_assoc]
            exact (hu G h₂).trans (mul_le_mul_of_nonneg_right hCU (by positivity))
        · exact Or.inr h₂
      · exact Or.inl h₁
    exact (measure_mono hsub).trans (measure_union_le S T |>.trans (add_le_add hp₁ hp₂))
  have hr : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using h.const_mul (2:ℝ)
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal (2/(n:ℝ))) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hr
  have hz₂ : Tendsto (fun n : ℕ => ENNReal.ofReal (2/(n:ℝ)) + ENNReal.ofReal (2/(n:ℝ)))
      atTop (nhds 0) := by simpa using hz.add hz
  apply ENNReal.tendsto_nhds_of_Icc
  intro ε hε
  filter_upwards [hbad, hz₂.eventually (gt_mem_nhds hε)] with n hb he
  let μ := binomialRandom (Fin n) p
  have heq : 1 ≤ μ (E n) + μ (E n)ᶜ := by
    simpa only [Set.union_compl_self, measure_univ] using
      measure_union_le (μ := μ) (E n) (E n)ᶜ
  refine ⟨tsub_le_iff_right.mpr ?_, ?_⟩
  · exact heq.trans (add_le_add le_rfl (hb.trans he.le))
  · have hle : μ (E n) ≤ 1 := (measure_mono (Set.subset_univ _)).trans (by simp)
    exact hle.trans (le_self_add)
