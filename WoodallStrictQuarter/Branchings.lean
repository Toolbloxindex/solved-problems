module

public import WoodallStrictQuarter.Connectivity

@[expose] public section

namespace WoodallStrictQuarter

namespace Digraph

variable {V E : Type*}

/-! ### Directed reachability and outward/inward branchings -/

/-- One directed step along an arc in `F`. -/
def DirStep (D : Digraph V E) (F : Finset E) (u v : V) : Prop :=
  ∃ e ∈ F, D.tail e = u ∧ D.head e = v

/-- Directed reachability in an arc subset `F`. -/
def DirReach (D : Digraph V E) (F : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (D.DirStep F) u v

lemma dirReach_refl (D : Digraph V E) (F : Finset E) (v : V) : D.DirReach F v v :=
  Relation.ReflTransGen.refl

lemma dirReach_trans {D : Digraph V E} {F : Finset E} {u v w : V}
    (h1 : D.DirReach F u v) (h2 : D.DirReach F v w) : D.DirReach F u w :=
  Relation.ReflTransGen.trans h1 h2

lemma dirReach_mono {D : Digraph V E} {F₁ F₂ : Finset E} (hsub : F₁ ⊆ F₂) {u v : V}
    (h : D.DirReach F₁ u v) : D.DirReach F₂ u v := by
  induction h with
  | refl => exact dirReach_refl D F₂ u
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, ht, hh⟩
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, ht, hh⟩

lemma dirReach_to_weakReach {D : Digraph V E} {F : Finset E} {u v : V}
    (h : D.DirReach F u v) : D.WeakReach F u v := by
  induction h with
  | refl => exact weakReach_refl D F u
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, ht, hh⟩
    exact Relation.ReflTransGen.tail ih ⟨e, he, Or.inl ⟨ht, hh⟩⟩

lemma dirReach_reverse_iff {D : Digraph V E} {F : Finset E} {u v : V} :
    D.reverse.DirReach F u v ↔ D.DirReach F v u := by
  constructor
  · intro h
    induction h with
    | refl => exact dirReach_refl D F u
    | tail _ hstep ih =>
      rcases hstep with ⟨e, he, ht, hh⟩
      exact Relation.ReflTransGen.head ⟨e, he, hh, ht⟩ ih
  · intro h
    induction h with
    | refl => exact dirReach_refl D.reverse F v
    | tail _ hstep ih =>
      rcases hstep with ⟨e, he, ht, hh⟩
      exact Relation.ReflTransGen.head ⟨e, he, hh, ht⟩ ih

/-- An outward spanning forest rooted at `A`: every vertex is reachable from `A` along `F`. -/
def IsOutBranching (D : Digraph V E) (A : Finset V) (F : Finset E) : Prop :=
  ∀ v : V, ∃ r ∈ A, D.DirReach F r v

/-- An inward spanning forest directed into `B`: every vertex reaches `B` along `F`. -/
def IsInBranching (D : Digraph V E) (B : Finset V) (F : Finset E) : Prop :=
  ∀ v : V, ∃ r ∈ B, D.DirReach F v r

lemma isInBranching_iff_reverse {D : Digraph V E} {B : Finset V} {F : Finset E} :
    D.IsInBranching B F ↔ D.reverse.IsOutBranching B F := by
  unfold IsInBranching IsOutBranching
  simp only [dirReach_reverse_iff]

section MultiRootBranchings

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
lemma exists_inArc_of_dirReach {D : Digraph V E} {F : Finset E} {Z : Finset V} {u v : V}
    (h : D.DirReach F u v) (hu : u ∉ Z) (hv : v ∈ Z) :
    (D.inArcs Z ∩ F).Nonempty := by
  induction h with
  | refl => exact absurd hv hu
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ Z
    · exact ih hb
    · rcases hbc with ⟨e, heF, ht, hh⟩
      exact ⟨e, Finset.mem_inter.mpr ⟨mem_inArcs.mpr ⟨ht ▸ hb, hh ▸ hv⟩, heF⟩⟩

omit [Fintype V] in
lemma IsOutBranching.inArc_nonempty {D : Digraph V E} {A : Finset V} {F : Finset E}
    (hF : D.IsOutBranching A F) {Z : Finset V} (hZne : Z.Nonempty) (hdisj : Disjoint A Z) :
    (D.inArcs Z ∩ F).Nonempty := by
  rcases hZne with ⟨v, hv⟩
  rcases hF v with ⟨r, hrA, hreach⟩
  exact D.exists_inArc_of_dirReach hreach (Finset.disjoint_left.mp hdisj hrA) hv

omit [Fintype V] in
lemma IsInBranching.outArc_nonempty {D : Digraph V E} {B : Finset V} {F : Finset E}
    (hF : D.IsInBranching B F) {Z : Finset V} (hZne : Z.Nonempty) (hdisj : Disjoint B Z) :
    (D.outArcs Z ∩ F).Nonempty := by
  have h := (isInBranching_iff_reverse.mp hF).inArc_nonempty hZne hdisj
  simpa using h

omit [Fintype V] in
/-- Submodularity of `Z ↦ (D.inArcs Z ∩ U).card` for any arc subset `U`. -/
lemma inArcs_inter_submodular (D : Digraph V E) (U : Finset E) (Z₁ Z₂ : Finset V) :
    (D.inArcs (Z₁ ∩ Z₂) ∩ U).card + (D.inArcs (Z₁ ∪ Z₂) ∩ U).card ≤
    (D.inArcs Z₁ ∩ U).card + (D.inArcs Z₂ ∩ U).card := by
  have hsum : ∀ Z : Finset V, (D.inArcs Z ∩ U).card =
      ∑ e ∈ U, if D.tail e ∉ Z ∧ D.head e ∈ Z then 1 else 0 := by
    intro Z
    rw [← Finset.card_filter]
    congr 1; ext e
    simp [and_comm]
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases ht1 : D.tail e ∈ Z₁ <;> by_cases ht2 : D.tail e ∈ Z₂ <;>
    by_cases hh1 : D.head e ∈ Z₁ <;> by_cases hh2 : D.head e ∈ Z₂ <;>
    simp [ht1, ht2, hh1, hh2]

omit [Fintype V] in
/-- Supermodularity of the missing-set indicator `Z ↦ 1_{Disjoint R Z}`. -/
lemma disjoint_indicator_supermodular (R Z₁ Z₂ : Finset V) :
    (if Disjoint R Z₁ then (1 : ℕ) else 0) + (if Disjoint R Z₂ then 1 else 0) ≤
    (if Disjoint R (Z₁ ∩ Z₂) then 1 else 0) + (if Disjoint R (Z₁ ∪ Z₂) then 1 else 0) := by
  by_cases h1 : Disjoint R Z₁ <;> by_cases h2 : Disjoint R Z₂
  · have hi : Disjoint R (Z₁ ∩ Z₂) := Finset.disjoint_of_subset_right Finset.inter_subset_left h1
    have hu : Disjoint R (Z₁ ∪ Z₂) := Finset.disjoint_union_right.mpr ⟨h1, h2⟩
    simp [h1, h2, hi, hu]
  · have hi : Disjoint R (Z₁ ∩ Z₂) := Finset.disjoint_of_subset_right Finset.inter_subset_left h1
    simp [h1, h2, hi]
  · have hi : Disjoint R (Z₁ ∩ Z₂) := Finset.disjoint_of_subset_right Finset.inter_subset_right h2
    simp [h1, h2, hi]
  · simp [h1, h2]

/-- Lemma 3.1 (Arc-disjoint spanning outward forests with prescribed root sets):
If `A₁, ..., A_k ⊆ V` are nonempty and every nonempty `Z ⊆ V` satisfies
`#{i | Disjoint (A i) Z} ≤ d^-(Z)`, then `D` packs pairwise arc-disjoint outward spanning
forests `F₁, ..., F_k` rooted at `A₁, ..., A_k`. -/
theorem lem_multi_root_forests (D : Digraph V E) {k : ℕ} (A : Fin k → Finset V)
    (hAne : ∀ i, (A i).Nonempty)
    (hcond : ∀ Z : Finset V, Z.Nonempty →
      (Finset.univ.filter (fun i : Fin k => Disjoint (A i) Z)).card ≤ D.inDeg Z) :
    ∃ F : Fin k → Finset E,
      (∀ i, D.IsOutBranching (A i) (F i)) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) := by
  -- Maintain `(F, R)` with `A i ⊆ R i`, every `v ∈ R i` reachable from `A i` in `F i`,
  -- `F` pairwise disjoint, and the Edmonds invariant on unused arcs `U = univ \ ⋃_i F i`.
  let unused : (Fin k → Finset E) → Finset E := fun F =>
    Finset.univ \ (Finset.univ.biUnion F)
  let demand : (Fin k → Finset V) → Finset V → ℕ := fun R Z =>
    (Finset.univ.filter (fun i : Fin k => Disjoint (R i) Z)).card
  have hstep : ∀ m : ℕ, ∀ (F : Fin k → Finset E) (R : Fin k → Finset V),
      Pairwise (fun i j => Disjoint (F i) (F j)) →
      (∀ i, A i ⊆ R i) →
      (∀ i, ∀ v ∈ R i, ∃ r ∈ A i, D.DirReach (F i) r v) →
      (∀ Z : Finset V, Z.Nonempty → demand R Z ≤ (D.inArcs Z ∩ unused F).card) →
      (∑ i : Fin k, (Finset.univ \ R i).card) ≤ m →
      ∃ F' : Fin k → Finset E,
        (∀ i, D.IsOutBranching (A i) (F' i)) ∧ Pairwise (fun i j => Disjoint (F' i) (F' j)) := by
    intro m
    induction m with
    | zero =>
      intro F R hdisj _ hreach _ hrem
      refine ⟨F, ?_, hdisj⟩
      intro i v
      have h0 : (Finset.univ \ R i).card = 0 := by
        have hle : (Finset.univ \ R i).card ≤ ∑ j : Fin k, (Finset.univ \ R j).card :=
          Finset.single_le_sum (f := fun j => (Finset.univ \ R j).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hvR : v ∈ R i := by
        by_contra hnot
        have : v ∈ Finset.univ \ R i := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
        have hpos : 0 < (Finset.univ \ R i).card := Finset.card_pos.mpr ⟨v, this⟩
        omega
      exact hreach i v hvR
    | succ m' ih =>
      intro F R hdisj hAR hreach hinv hrem
      by_cases hall : ∀ i : Fin k, R i = Finset.univ
      · refine ⟨F, fun i v => hreach i v (by rw [hall i]; exact Finset.mem_univ v), hdisj⟩
      push Not at hall
      rcases hall with ⟨i₀, hi₀ne⟩
      have hRi₀_ne : (R i₀).Nonempty := (hAne i₀).mono (hAR i₀)
      have hcomp_ne : (Finset.univ \ R i₀).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        apply hi₀ne
        ext v; simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        have : v ∈ Finset.univ \ R i₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      -- Tight sets `Z` meeting `R i₀` and having `Z \ R i₀` nonempty.
      let tight : Finset V → Prop := fun Z =>
        Z.Nonempty ∧ demand R Z = (D.inArcs Z ∩ unused F).card
      have huniv_tight : tight Finset.univ := by
        refine ⟨hRi₀_ne.mono (Finset.subset_univ _), ?_⟩
        have hd0 : demand R Finset.univ = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [Finset.mem_filter] at hj
          rcases (hAne j).mono (hAR j) with ⟨v, hv⟩
          exact Finset.disjoint_left.mp hj.2 hv (Finset.mem_univ v)
        simp [hd0]
      let cands : Finset (Finset V) :=
        Finset.univ.filter (fun Z => tight Z ∧ (R i₀ ∩ Z).Nonempty ∧ (Z \ R i₀).Nonempty)
      have hcands_ne : cands.Nonempty :=
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv_tight,
          by simpa using hRi₀_ne, hcomp_ne⟩⟩
      rcases Finset.exists_min_image cands Finset.card hcands_ne with ⟨Z, hZmem, hZmin⟩
      rw [Finset.mem_filter] at hZmem
      rcases hZmem.2 with ⟨hZtight, hZhit, hZmiss⟩
      let Y' : Finset V := Z \ R i₀
      have hY'ne : Y'.Nonempty := hZmiss
      -- `demand R Z + 1 ≤ demand R Y'` since `i₀` misses `Y'` but meets `Z`, and `Y' ⊆ Z`.
      have hdem_inc : demand R Z + 1 ≤ demand R Y' := by
        have hsub : insert i₀ (Finset.univ.filter (fun i : Fin k => Disjoint (R i) Z)) ⊆
            Finset.univ.filter (fun i : Fin k => Disjoint (R i) Y') := by
          intro i hi
          rw [Finset.mem_filter]
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact ⟨Finset.mem_univ _, Finset.disjoint_sdiff⟩
          · rw [Finset.mem_filter] at hi'
            exact ⟨Finset.mem_univ _, Finset.disjoint_of_subset_right Finset.sdiff_subset hi'.2⟩
        have hi₀_notin : i₀ ∉ Finset.univ.filter (fun i : Fin k => Disjoint (R i) Z) := by
          intro h
          rw [Finset.mem_filter] at h
          rcases hZhit with ⟨v, hv⟩
          rw [Finset.mem_inter] at hv
          exact Finset.disjoint_left.mp h.2 hv.1 hv.2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hi₀_notin] at hcard
        exact hcard
      have hinvY' := hinv Y' hY'ne
      have hcard_lt : (D.inArcs Z ∩ unused F).card < (D.inArcs Y' ∩ unused F).card := by
        have := hZtight.2; omega
      -- Therefore there is an arc `e ∈ (D.inArcs Y' ∩ unused F) \ (D.inArcs Z ∩ unused F)`.
      have hex_e : ∃ e : E, e ∈ D.inArcs Y' ∩ unused F ∧ e ∉ D.inArcs Z ∩ unused F := by
        by_contra hno
        push Not at hno
        have hsub : D.inArcs Y' ∩ unused F ⊆ D.inArcs Z ∩ unused F := fun e he => hno e he
        have := Finset.card_le_card hsub
        omega
      rcases hex_e with ⟨e, heY', heNotZ⟩
      rw [Finset.mem_inter, mem_inArcs] at heY'
      have he_unused : e ∈ unused F := heY'.2
      have hhead_Y' : D.head e ∈ Y' := heY'.1.2
      have hhead_Z : D.head e ∈ Z := (Finset.mem_sdiff.mp hhead_Y').1
      have hhead_notR : D.head e ∉ R i₀ := (Finset.mem_sdiff.mp hhead_Y').2
      have htail_Z : D.tail e ∈ Z := by
        by_contra hnot
        exact heNotZ (Finset.mem_inter.mpr ⟨mem_inArcs.mpr ⟨hnot, hhead_Z⟩, he_unused⟩)
      have htail_R : D.tail e ∈ R i₀ := by
        by_contra hnot
        exact heY'.1.1 (Finset.mem_sdiff.mpr ⟨htail_Z, hnot⟩)
      -- Add `e` to `F i₀` and `D.head e` to `R i₀`!
      let F' : Fin k → Finset E := Function.update F i₀ (insert e (F i₀))
      let R' : Fin k → Finset V := Function.update R i₀ (insert (D.head e) (R i₀))
      have he_notF : ∀ j : Fin k, e ∉ F j := by
        intro j hj
        have hbi : e ∈ Finset.univ.biUnion F :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
        exact (Finset.mem_sdiff.mp he_unused).2 hbi
      have hdisj' : Pairwise (fun i j => Disjoint (F' i) (F' j)) := by
        intro i j hij
        by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i := Ne.symm hij
          simp only [F', Function.update_self, Function.update_of_ne hj]
          exact Finset.disjoint_insert_left.mpr ⟨he_notF j, hdisj hij⟩
        · by_cases hj : j = i₀
          · subst hj
            simp only [F', Function.update_self, Function.update_of_ne hi]
            exact Finset.disjoint_insert_right.mpr ⟨he_notF i, hdisj hij⟩
          · simp only [F', Function.update_of_ne hi, Function.update_of_ne hj]
            exact hdisj hij
      have hAR' : ∀ i, A i ⊆ R' i := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp only [R', Function.update_self]
          exact Finset.Subset.trans (hAR i) (Finset.subset_insert _ _)
        · simp only [R', Function.update_of_ne hi]; exact hAR i
      have hreach' : ∀ i, ∀ v ∈ R' i, ∃ r ∈ A i, D.DirReach (F' i) r v := by
        intro i v hv
        by_cases hi : i = i₀
        · subst hi
          simp only [R', F', Function.update_self] at hv ⊢
          rcases Finset.mem_insert.mp hv with rfl | hvR
          · rcases hreach i (D.tail e) htail_R with ⟨r, hrA, hr⟩
            refine ⟨r, hrA, dirReach_trans (dirReach_mono (Finset.subset_insert e _) hr) ?_⟩
            exact Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e _, rfl, rfl⟩
          · rcases hreach i v hvR with ⟨r, hrA, hr⟩
            exact ⟨r, hrA, dirReach_mono (Finset.subset_insert e _) hr⟩
        · simp only [R', F', Function.update_of_ne hi] at hv ⊢
          exact hreach i v hv
      have hunused' : unused F' = (unused F).erase e := by
        ext a
        simp only [unused, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_erase, not_exists]
        constructor
        · intro h
          refine ⟨?_, fun j => ?_⟩
          · intro hEq; subst hEq
            have := h i₀; simp [F'] at this
          · by_cases hj : j = i₀
            · subst hj; have := h j; simp [F'] at this; exact this.2
            · have := h j; simp [F', hj] at this; exact this
        · rintro ⟨hane, hnot⟩ j
          by_cases hj : j = i₀
          · subst hj; simp [F', hane, hnot j]
          · simp [F', hj, hnot j]
      -- Verify the Edmonds invariant for `(F', R')`!
      have hinv' : ∀ W : Finset V, W.Nonempty → demand R' W ≤ (D.inArcs W ∩ unused F').card := by
        intro W hWne
        have hcard_in : (D.inArcs W ∩ unused F').card =
            (D.inArcs W ∩ unused F).card - (if e ∈ D.inArcs W then 1 else 0) := by
          rw [hunused']
          have hEq : D.inArcs W ∩ (unused F).erase e = (D.inArcs W ∩ unused F).erase e := by
            ext a; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
          rw [hEq]
          by_cases heW : e ∈ D.inArcs W
          · have hmem : e ∈ D.inArcs W ∩ unused F := Finset.mem_inter.mpr ⟨heW, he_unused⟩
            have := Finset.card_erase_add_one hmem
            simp only [heW, ↓reduceIte]; omega
          · have hnot : e ∉ D.inArcs W ∩ unused F := fun h => heW (Finset.mem_inter.mp h).1
            rw [Finset.erase_eq_of_notMem hnot]
            simp [heW]
        -- Compare `demand R' W` vs `demand R W`.
        have hdem_diff : demand R' W =
            demand R W - (if Disjoint (R i₀) W ∧ D.head e ∈ W then 1 else 0) := by
          have hfilt : Finset.univ.filter (fun i : Fin k => Disjoint (R' i) W) =
              if Disjoint (R i₀) W ∧ D.head e ∈ W then
                (Finset.univ.filter (fun i : Fin k => Disjoint (R i) W)).erase i₀
              else Finset.univ.filter (fun i : Fin k => Disjoint (R i) W) := by
            split_ifs with hc
            · ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hi : i = i₀
              · subst hi
                simp only [R', Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false]
                intro hd
                exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) hc.2
              · simp [R', hi]
            · ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i = i₀
              · subst hi
                simp only [R', Function.update_self, Finset.disjoint_insert_left]
                constructor
                · intro h; exact h.2
                · intro hd
                  exact ⟨fun hh => hc ⟨hd, hh⟩, hd⟩
              · simp [R', hi]
          unfold demand
          rw [hfilt]
          split_ifs with hc
          · have hi₀_in : i₀ ∈ Finset.univ.filter (fun i : Fin k => Disjoint (R i) W) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩
            have := Finset.card_erase_add_one hi₀_in
            omega
          · simp
        rw [hcard_in, hdem_diff]
        have hinvW := hinv W hWne
        by_cases heW : e ∈ D.inArcs W
        · by_cases hdisjW : Disjoint (R i₀) W
          · have hheadW : D.head e ∈ W := (mem_inArcs.mp heW).2
            simp only [heW, hdisjW, hheadW, and_self, ↓reduceIte]
            omega
          · simp only [heW, hdisjW, false_and, ↓reduceIte, Nat.sub_zero]
            -- If `W` was NOT tight, `demand R W + 1 ≤ inArcs W`, so we're safe!
            by_cases hWtight : demand R W = (D.inArcs W ∩ unused F).card
            · -- `W` and `Z` are intersecting tight sets both meeting `R i₀`:
              -- show `W ∩ Z` contradicts minimality of `Z`!
              exfalso
              have hheadW : D.head e ∈ W := (mem_inArcs.mp heW).2
              have htailNotW : D.tail e ∉ W := (mem_inArcs.mp heW).1
              have hWZ_ne : (W ∩ Z).Nonempty :=
                ⟨D.head e, Finset.mem_inter.mpr ⟨hheadW, hhead_Z⟩⟩
              have hWZ_union_ne : (W ∪ Z).Nonempty := hWne.mono Finset.subset_union_left
              have hsubmod := D.inArcs_inter_submodular (unused F) W Z
              have hsuper : demand R W + demand R Z ≤ demand R (W ∩ Z) + demand R (W ∪ Z) := by
                have hcard_sum : ∀ S : Finset V, demand R S =
                    ∑ i : Fin k, if Disjoint (R i) S then 1 else 0 := by
                  intro S; dsimp only [demand]; rw [Finset.card_filter]
                rw [hcard_sum, hcard_sum, hcard_sum, hcard_sum,
                    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                exact Finset.sum_le_sum (fun i _ => disjoint_indicator_supermodular (R i) W Z)
              have hinv_int := hinv (W ∩ Z) hWZ_ne
              have hinv_uni := hinv (W ∪ Z) hWZ_union_ne
              have hWZ_tight : tight (W ∩ Z) :=
                ⟨hWZ_ne, by have := hZtight.2; omega⟩
              -- Furthermore equality holds in `hsuper`, so for `i₀` (which meets both `W` and `Z`),
              -- `R i₀` MUST meet `W ∩ Z`!
              have hWZ_hit : (R i₀ ∩ (W ∩ Z)).Nonempty := by
                by_contra hnohit
                rw [Finset.not_nonempty_iff_eq_empty] at hnohit
                have hdisj_int : Disjoint (R i₀) (W ∩ Z) :=
                  Finset.disjoint_iff_inter_eq_empty.mpr hnohit
                have hnotW : ¬ Disjoint (R i₀) W := hdisjW
                have hnotZ : ¬ Disjoint (R i₀) Z := by
                  intro hd
                  rcases hZhit with ⟨v, hv⟩
                  rw [Finset.mem_inter] at hv
                  exact Finset.disjoint_left.mp hd hv.1 hv.2
                have hstrict_i₀ :
                    (if Disjoint (R i₀) W then (1 : ℕ) else 0) +
                    (if Disjoint (R i₀) Z then 1 else 0) + 1 ≤
                    (if Disjoint (R i₀) (W ∩ Z) then 1 else 0) +
                    (if Disjoint (R i₀) (W ∪ Z) then 1 else 0) := by
                  simp [hnotW, hnotZ, hdisj_int]
                have hstrict_sum : demand R W + demand R Z + 1 ≤
                    demand R (W ∩ Z) + demand R (W ∪ Z) := by
                  have hcard_sum : ∀ S : Finset V, demand R S =
                      ∑ i : Fin k, if Disjoint (R i) S then 1 else 0 := by
                    intro S; dsimp only [demand]; rw [Finset.card_filter]
                  rw [hcard_sum, hcard_sum, hcard_sum, hcard_sum,
                      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
                  have hrest : ∑ i ∈ Finset.univ.erase i₀,
                        ((if Disjoint (R i) W then 1 else 0) + (if Disjoint (R i) Z then 1 else 0)) ≤
                      ∑ i ∈ Finset.univ.erase i₀,
                        ((if Disjoint (R i) (W ∩ Z) then 1 else 0) + (if Disjoint (R i) (W ∪ Z) then 1 else 0)) :=
                    Finset.sum_le_sum (fun i _ => disjoint_indicator_supermodular (R i) W Z)
                  omega
                have := hZtight.2
                omega
              have hWZ_miss : ((W ∩ Z) \ R i₀).Nonempty :=
                ⟨D.head e, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hheadW, hhead_Z⟩, hhead_notR⟩⟩
              have hWZ_cand : W ∩ Z ∈ cands :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWZ_tight, hWZ_hit, hWZ_miss⟩
              have hWZ_ssub : W ∩ Z ⊂ Z := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
                intro hEq
                have : D.tail e ∈ W ∩ Z := hEq.symm ▸ htail_Z
                exact htailNotW (Finset.mem_inter.mp this).1
              have hlt := Finset.card_lt_card hWZ_ssub
              have hmin_le := hZmin (W ∩ Z) hWZ_cand
              omega
            · omega
        · simp only [heW, ↓reduceIte, Nat.sub_zero]
          omega
      -- Potential strictly decreases by 1 since `D.head e ∉ R i₀`.
      have hrem' : ∑ i : Fin k, (Finset.univ \ R' i).card ≤ m' := by
        have hEq : ∑ i : Fin k, (Finset.univ \ R' i).card + 1 =
            ∑ i : Fin k, (Finset.univ \ R i).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, (Finset.univ \ R' i).card =
              ∑ i ∈ Finset.univ.erase i₀, (Finset.univ \ R i).card := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [R', Finset.ne_of_mem_erase hi]
          rw [hrest]
          have hdrop : (Finset.univ \ R' i₀).card + 1 = (Finset.univ \ R i₀).card := by
            have hsdiff : Finset.univ \ R' i₀ = (Finset.univ \ R i₀).erase (D.head e) := by
              ext v
              simp only [R', Function.update_self, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_erase, not_or]
            rw [hsdiff]
            exact Finset.card_erase_add_one
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hhead_notR⟩)
          omega
        omega
      exact ih F' R' hdisj' hAR' hreach' hinv' hrem'
  -- Initialize `F i = ∅`, `R i = A i`.
  refine hstep (∑ i : Fin k, (Finset.univ \ A i).card) (fun _ => ∅) A
    (fun _ _ _ => Finset.disjoint_empty_left _)
    (fun _ => Finset.Subset.rfl)
    (fun i v hv => ⟨v, hv, dirReach_refl D ∅ v⟩)
    (fun Z hZ => by
      have hu : unused (fun _ => (∅ : Finset E)) = Finset.univ := by ext e; simp [unused]
      rw [hu, Finset.inter_univ]
      exact hcond Z hZ)
    le_rfl

/-- Dual version of Lemma 3.1: arc-disjoint spanning inward forests directed into `B₁, ..., B_k`. -/
theorem lem_multi_root_in_forests (D : Digraph V E) {k : ℕ} (B : Fin k → Finset V)
    (hBne : ∀ i, (B i).Nonempty)
    (hcond : ∀ Z : Finset V, Z.Nonempty →
      (Finset.univ.filter (fun i : Fin k => Disjoint (B i) Z)).card ≤ D.outDeg Z) :
    ∃ F : Fin k → Finset E,
      (∀ i, D.IsInBranching (B i) (F i)) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) := by
  have hcond' : ∀ Z : Finset V, Z.Nonempty →
      (Finset.univ.filter (fun i : Fin k => Disjoint (B i) Z)).card ≤ D.reverse.inDeg Z := by
    intro Z hZ; simpa using hcond Z hZ
  rcases D.reverse.lem_multi_root_forests B hBne hcond' with ⟨F, hF, hdisj⟩
  exact ⟨F, fun i => isInBranching_iff_reverse.mpr (hF i), hdisj⟩

/-- Lemma 3.2 (Reduction from a red-blue bipartition to a `k`-coloring):
If `R ⊆ E` (red) and `Rᶜ` (blue) meet every ideal shore `I` at least `j_R(I)` times and every
filter shore `F` at least `j_B(F)` times, then `D` admits a `k`-coloring `c` such that on every
ideal shore `I`, `C(I)` sees every color `i` with `Disjoint (A i) I ∨ Disjoint (B i) Iᶜ`. -/
theorem lem_split_to_coloring (D : Digraph V E) {k : ℕ} (hk : 1 ≤ k)
    (A B : Fin k → Finset V)
    (hAne : ∀ i, (A i).Nonempty) (hBne : ∀ i, (B i).Nonempty)
    (R : Finset E)
    (hR : ∀ I : Finset V, D.IsIdealShore I →
      (Finset.univ.filter (fun i : Fin k => Disjoint (A i) I)).card ≤ (D.cut I ∩ R).card)
    (hB : ∀ F : Finset V, D.IsFilterShore F →
      (Finset.univ.filter (fun i : Fin k => Disjoint (B i) F)).card ≤ (D.cut F ∩ Rᶜ).card) :
    ∃ c : E → Fin k, ∀ I : Finset V, D.IsIdealShore I →
      ∀ i : Fin k, (Disjoint (A i) I ∨ Disjoint (B i) Iᶜ) → ∃ e ∈ D.cut I, c e = i := by
  -- Auxiliary digraph `H_out`: `k` forward copies of every arc + 1 reversed copy of each `e ∈ R`.
  let E_out := (Fin k × E) ⊕ {e : E // e ∈ R}
  let H_out : Digraph V E_out :=
    ⟨fun a => match a with | Sum.inl (_, e) => D.tail e | Sum.inr e => D.head e.1,
     fun a => match a with | Sum.inl (_, e) => D.head e | Sum.inr e => D.tail e.1⟩
  have hH_out : ∀ Z : Finset V, Z.Nonempty →
      (Finset.univ.filter (fun i : Fin k => Disjoint (A i) Z)).card ≤ H_out.inDeg Z := by
    intro Z hZne
    by_cases hZuniv : Z = Finset.univ
    · subst hZuniv
      have h0 : (Finset.univ.filter (fun i : Fin k => Disjoint (A i) Finset.univ)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases hAne i with ⟨v, hv⟩
        exact Finset.disjoint_left.mp hi.2 hv (Finset.mem_univ v)
      omega
    · have hShore : IsShore Z := ⟨hZne, hZuniv⟩
      by_cases hin : 0 < D.inDeg Z
      · -- At least 1 arc enters `Z`, contributing `k` copies in `H_out`!
        rcases Finset.card_pos.mp hin with ⟨e₀, he₀⟩
        rw [mem_inArcs] at he₀
        have hk_le : k ≤ H_out.inDeg Z := by
          have hsub : (Finset.univ.image (fun i : Fin k => (Sum.inl (i, e₀) : E_out))) ⊆
              H_out.inArcs Z := by
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
            exact mem_inArcs.mpr he₀
          have hcard := Finset.card_le_card hsub
          have hinj : Function.Injective (fun i : Fin k => (Sum.inl (i, e₀) : E_out)) := by
            intro i j h; exact congrArg Prod.fst (Sum.inl.inj h)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard
        have hle_k : (Finset.univ.filter (fun i : Fin k => Disjoint (A i) Z)).card ≤ k := by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin k => Disjoint (A i) Z))
        omega
      · -- `D.inDeg Z = 0`, so `Z` is an ideal shore!
        have hZideal : D.IsIdealShore Z := ⟨hShore, by omega⟩
        have hRZ := hR Z hZideal
        rw [cut_eq_outArcs_of_inDeg_zero hZideal.2] at hRZ
        refine le_trans hRZ ?_
        -- Injection `D.outArcs Z ∩ R ↪ H_out.inArcs Z` via `Sum.inr`.
        unfold inDeg
        refine Finset.card_le_card_of_injOn
          (fun e => if h : e ∈ R then Sum.inr ⟨e, h⟩ else Sum.inl (⟨0, hk⟩, e)) ?_ ?_
        · intro e he
          rw [Finset.mem_coe, Finset.mem_inter, mem_outArcs] at he
          simp only [he.2, ↓reduceDIte, Finset.mem_coe, mem_inArcs, H_out]
          exact ⟨he.1.2, he.1.1⟩
        · intro e₁ h₁ e₂ h₂ hEq
          rw [Finset.mem_coe, Finset.mem_inter] at h₁ h₂
          simp only [h₁.2, h₂.2, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (Sum.inr.inj hEq)
  rcases H_out.lem_multi_root_forests A hAne hH_out with ⟨F_out, hF_out, hdisj_out⟩
  -- Auxiliary digraph `H_in`: `k` forward copies + 1 reversed copy of each `e ∈ Rᶜ`.
  let E_in := (Fin k × E) ⊕ {e : E // e ∈ Rᶜ}
  let H_in : Digraph V E_in :=
    ⟨fun a => match a with | Sum.inl (_, e) => D.tail e | Sum.inr e => D.head e.1,
     fun a => match a with | Sum.inl (_, e) => D.head e | Sum.inr e => D.tail e.1⟩
  have hH_in : ∀ Z : Finset V, Z.Nonempty →
      (Finset.univ.filter (fun i : Fin k => Disjoint (B i) Z)).card ≤ H_in.outDeg Z := by
    intro Z hZne
    by_cases hZuniv : Z = Finset.univ
    · subst hZuniv
      have h0 : (Finset.univ.filter (fun i : Fin k => Disjoint (B i) Finset.univ)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases hBne i with ⟨v, hv⟩
        exact Finset.disjoint_left.mp hi.2 hv (Finset.mem_univ v)
      omega
    · have hShore : IsShore Z := ⟨hZne, hZuniv⟩
      by_cases hout : 0 < D.outDeg Z
      · rcases Finset.card_pos.mp hout with ⟨e₀, he₀⟩
        rw [mem_outArcs] at he₀
        have hk_le : k ≤ H_in.outDeg Z := by
          have hsub : (Finset.univ.image (fun i : Fin k => (Sum.inl (i, e₀) : E_in))) ⊆
              H_in.outArcs Z := by
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
            exact mem_outArcs.mpr he₀
          have hcard := Finset.card_le_card hsub
          have hinj : Function.Injective (fun i : Fin k => (Sum.inl (i, e₀) : E_in)) := by
            intro i j h; exact congrArg Prod.fst (Sum.inl.inj h)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard
        have hle_k : (Finset.univ.filter (fun i : Fin k => Disjoint (B i) Z)).card ≤ k := by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin k => Disjoint (B i) Z))
        omega
      · have hZfilt : D.IsFilterShore Z := ⟨hShore, by omega⟩
        have hBZ := hB Z hZfilt
        rw [cut_eq_inArcs_of_outDeg_zero hZfilt.2] at hBZ
        refine le_trans hBZ ?_
        unfold outDeg
        refine Finset.card_le_card_of_injOn
          (fun e => if h : e ∈ Rᶜ then Sum.inr ⟨e, h⟩ else Sum.inl (⟨0, hk⟩, e)) ?_ ?_
        · intro e he
          rw [Finset.mem_coe, Finset.mem_inter, mem_inArcs] at he
          simp only [he.2, ↓reduceDIte, Finset.mem_coe, mem_outArcs, H_in]
          exact ⟨he.1.2, he.1.1⟩
        · intro e₁ h₁ e₂ h₂ hEq
          rw [Finset.mem_coe, Finset.mem_inter] at h₁ h₂
          simp only [h₁.2, h₂.2, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (Sum.inr.inj hEq)
  rcases H_in.lem_multi_root_in_forests B hBne hH_in with ⟨F_in, hF_in, hdisj_in⟩
  -- Build color classes `classE i : Finset E` from reversed red/blue copies.
  let classE : Fin k → Finset E := fun i =>
    Finset.univ.filter (fun e : E =>
      (∃ h : e ∈ R, Sum.inr ⟨e, h⟩ ∈ F_out i) ∨
      (∃ h : e ∈ Rᶜ, Sum.inr ⟨e, h⟩ ∈ F_in i))
  have hclass_disj : Pairwise (fun i j => Disjoint (classE i) (classE j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    simp only [classE, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases hi with ⟨hR1, h1⟩ | ⟨hB1, h1⟩ <;> rcases hj with ⟨hR2, h2⟩ | ⟨hB2, h2⟩
    · exact Finset.disjoint_left.mp (hdisj_out hij) h1 h2
    · exact Finset.mem_compl.mp hB2 hR1
    · exact Finset.mem_compl.mp hB1 hR2
    · exact Finset.disjoint_left.mp (hdisj_in hij) h1 h2
  classical
  let c : E → Fin k := fun e =>
    if h : ∃ i : Fin k, e ∈ classE i then h.choose else ⟨0, hk⟩
  have hc_of_mem : ∀ (i : Fin k) (e : E), e ∈ classE i → c e = i := by
    intro i e he
    have hex : ∃ j : Fin k, e ∈ classE j := ⟨i, he⟩
    have hch : e ∈ classE hex.choose := hex.choose_spec
    have hEq : hex.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hclass_disj hne) hch he
    dsimp only [c]
    simp [hex, hEq]
  refine ⟨c, ?_⟩
  intro I hI i hreq
  rcases hreq with hA | hB'
  · -- `F_out i` must enter `I` via a reversed red arc!
    rcases (hF_out i).inArc_nonempty hI.1.1 hA with ⟨a, ha⟩
    rw [Finset.mem_inter, mem_inArcs] at ha
    cases a with
    | inl pe =>
      -- Forward copy cannot enter ideal `I`!
      have he_in : pe.2 ∈ D.inArcs I := mem_inArcs.mpr ha.1
      have hpos : 0 < D.inDeg I := Finset.card_pos.mpr ⟨pe.2, he_in⟩
      have h0 := hI.2; omega
    | inr eR =>
      have he_cut : eR.1 ∈ D.cut I := mem_cut.mpr (Or.inl ⟨ha.1.2, ha.1.1⟩)
      have he_cls : eR.1 ∈ classE i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨eR.2, ha.2⟩⟩
      exact ⟨eR.1, he_cut, hc_of_mem i eR.1 he_cls⟩
  · -- `F_in i` must leave `Iᶜ` via a reversed blue arc!
    have hIc_ne : Iᶜ.Nonempty := (isShore_iff.mp hI.1).2
    rcases (hF_in i).outArc_nonempty hIc_ne hB' with ⟨a, ha⟩
    rw [Finset.mem_inter, mem_outArcs] at ha
    cases a with
    | inl pe =>
      -- Forward copy cannot leave filter `Iᶜ`!
      have he_in : pe.2 ∈ D.inArcs I := by
        rw [mem_inArcs]
        simpa using ha.1
      have hpos : 0 < D.inDeg I := Finset.card_pos.mpr ⟨pe.2, he_in⟩
      have h0 := hI.2; omega
    | inr eB =>
      have he_cut : eB.1 ∈ D.cut I := by
        rw [mem_cut]
        left
        simpa [H_in, and_comm] using ha.1
      have he_cls : eB.1 ∈ classE i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨eB.2, ha.2⟩⟩
      exact ⟨eB.1, he_cut, hc_of_mem i eB.1 he_cls⟩

/-- Corollary of Lemma 3.2 for a single global root `o`: if `R` hits every ideal shore avoiding `o`
at least `k` times and `Rᶜ` hits every filter shore avoiding `o` at least `k` times, then
`D.PacksDijoins k`. -/
theorem packsDijoins_of_single_root_split (D : Digraph V E) {k : ℕ} (hk : 1 ≤ k) (o : V)
    (R : Finset E)
    (hR : ∀ I : Finset V, D.IsIdealShore I → o ∉ I → k ≤ (D.cut I ∩ R).card)
    (hB : ∀ F : Finset V, D.IsFilterShore F → o ∉ F → k ≤ (D.cut F ∩ Rᶜ).card) :
    D.PacksDijoins k := by
  rw [D.packsDijoins_iff_exists_coloring hk]
  rcases D.lem_split_to_coloring hk (fun _ => {o}) (fun _ => {o})
      (fun _ => Finset.singleton_nonempty o) (fun _ => Finset.singleton_nonempty o) R
      (fun I hI => by
        by_cases ho : o ∈ I
        · have h0 : (Finset.univ.filter (fun _ : Fin k => Disjoint ({o} : Finset V) I)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi; rw [Finset.mem_filter] at hi
            exact Finset.disjoint_left.mp hi.2 (Finset.mem_singleton_self o) ho
          omega
        · have hle : (Finset.univ.filter (fun _ : Fin k => Disjoint ({o} : Finset V) I)).card ≤ k := by
            calc (Finset.univ.filter (fun _ : Fin k => Disjoint ({o} : Finset V) I)).card
                ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = k := by simp
          exact le_trans hle (hR I hI ho))
      (fun F hF => by
        by_cases ho : o ∈ F
        · have h0 : (Finset.univ.filter (fun _ : Fin k => Disjoint ({o} : Finset V) F)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi; rw [Finset.mem_filter] at hi
            exact Finset.disjoint_left.mp hi.2 (Finset.mem_singleton_self o) ho
          omega
        · have hle : (Finset.univ.filter (fun _ : Fin k => Disjoint ({o} : Finset V) F)).card ≤ k := by
            calc (Finset.univ.filter (fun _ : Fin k => Disjoint ({o} : Finset V) F)).card
                ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = k := by simp
          exact le_trans hle (hB F hF ho)) with ⟨c, hc⟩
  refine ⟨c, fun I hI i => hc I hI.1 i ?_⟩
  by_cases ho : o ∈ I
  · right; exact Finset.disjoint_singleton_left.mpr (by simpa using ho)
  · left; exact Finset.disjoint_singleton_left.mpr ho

/-! ### Directed simple paths and Hakimi's orientation lemma (via path reversal) -/

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Extract a shortest (hence vertex-simple and edge-simple) directed path from `DirReach F u v`. -/
lemma exists_simple_dirPath_of_dirReach {D : Digraph V E} {F : Finset E} {u v : V}
    (h : D.DirReach F u v) :
    ∃ (vs : List V) (es : List E),
      vs.Nodup ∧ es.Nodup ∧
      vs.head? = some u ∧ vs.getLast? = some v ∧
      vs.length = es.length + 1 ∧
      (∀ e ∈ es, e ∈ F) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        D.tail es[i] = vs[i] ∧ D.head es[i] = vs[i + 1]) := by
  have hwalk : ∃ n : ℕ, ∃ (vs : List V) (es : List E),
      vs.length = n + 1 ∧ es.length = n ∧
      vs.head? = some u ∧ vs.getLast? = some v ∧
      (∀ e ∈ es, e ∈ F) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        D.tail es[i] = vs[i] ∧ D.head es[i] = vs[i + 1]) := by
    induction h with
    | refl =>
      refine ⟨0, [u], [], rfl, rfl, rfl, rfl, fun _ h => absurd h (by simp),
        fun _ hi _ _ => by simp at hi⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, vs, es, hvlen, helen, hhd, hlast, hF, hstep⟩
      rcases hbc with ⟨e, heF, ht, hh⟩
      refine ⟨n + 1, vs ++ [c], es ++ [e], by simp [hvlen], by simp [helen], ?_, ?_, ?_, ?_⟩
      · cases vs with
        | nil => simp at hvlen
        | cons x xs => simpa using hhd
      · simp
      · intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hF a ha1
        · rw [List.mem_singleton.mp ha2]; exact heF
      · intro i hi h1 h2
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < es.length
        · have h1' : (es ++ [e])[i] = es[i] := List.getElem_append_left hilt
          have h2' : (vs ++ [c])[i] = vs[i]'(by omega) := List.getElem_append_left (by omega)
          have h3' : (vs ++ [c])[i + 1] = vs[i + 1]'(by omega) := List.getElem_append_left (by omega)
          simpa only [h1', h2', h3'] using hstep i hilt (by omega) (by omega)
        · have hieq : i = es.length := by omega
          subst hieq
          have h1' : (es ++ [e])[es.length] = e := by simp
          have hne_vs : vs ≠ [] := by intro h; simp [h] at hvlen
          have h2' : (vs ++ [c])[es.length] = b := by
            rw [List.getElem_append_left (by omega)]
            have hgl : vs.getLast hne_vs = b := by
              rw [List.getLast?_eq_some_getLast hne_vs] at hlast
              exact Option.some.inj hlast
            rw [List.getLast_eq_getElem] at hgl
            simpa [hvlen, helen] using hgl
          have h3' : (vs ++ [c])[es.length + 1] = c := by
            have : es.length + 1 = vs.length := by omega
            simp [this]
          exact ⟨h1'.symm ▸ h2'.symm ▸ ht, h1'.symm ▸ h3'.symm ▸ hh⟩
  classical
  let P : ℕ → Prop := fun n => ∃ (vs : List V) (es : List E),
      vs.length = n + 1 ∧ es.length = n ∧
      vs.head? = some u ∧ vs.getLast? = some v ∧
      (∀ e ∈ es, e ∈ F) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        D.tail es[i] = vs[i] ∧ D.head es[i] = vs[i + 1])
  let n₀ := Nat.find hwalk
  have hn₀ : P n₀ := Nat.find_spec hwalk
  have hmin : ∀ m < n₀, ¬ P m := fun m hm => Nat.find_min hwalk hm
  rcases hn₀ with ⟨vs, es, hvlen, helen, hhd, hlast, hF, hstep⟩
  have hvs_nodup : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have haux : ∀ i j : Fin vs.length, vs[i.1] = vs[j.1] → i.1 < j.1 → False := by
      intro i j hEq hlt
      let vs' := vs.take (i.1 + 1) ++ vs.drop (j.1 + 1)
      let es' := es.take i.1 ++ es.drop j.1
      have hlt_n : es'.length < n₀ := by
        simp only [es', List.length_append, List.length_take, List.length_drop, helen]
        have hi_le : i.1 ≤ n₀ := by omega
        have hj_le : j.1 ≤ n₀ := by omega
        omega
      apply hmin es'.length hlt_n
      refine ⟨vs', es', ?_, rfl, ?_, ?_, ?_, ?_⟩
      · simp only [vs', es', List.length_append, List.length_take, List.length_drop, hvlen, helen]
        omega
      · cases vs with
        | nil => simp at hvlen
        | cons x xs =>
          simp only [vs', List.take_succ_cons, List.cons_append, List.head?_cons]
          simpa using hhd
      · by_cases hjend : j.1 + 1 = vs.length
        · have hdrop_nil : vs.drop (j.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [vs', hdrop_nil, List.append_nil]
          have hgl_take : (vs.take (i.1 + 1)).getLast? = some vs[i.1] := by
            have hne_take : vs.take (i.1 + 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this
            rw [List.getLast?_eq_some_getLast hne_take, List.getLast_eq_getElem]
            have hlen_t : (vs.take (i.1 + 1)).length = i.1 + 1 :=
              List.length_take_of_le (by omega)
            simp [hlen_t]
          rw [hgl_take, hEq]
          have hne_vs : vs ≠ [] := by intro h; simp [h] at hvlen
          rw [List.getLast?_eq_some_getLast hne_vs, List.getLast_eq_getElem] at hlast
          have : j.1 = vs.length - 1 := by omega
          simpa [this] using hlast
        · have hne_drop : vs.drop (j.1 + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [List.getLast?_append_of_ne_nil _ hne_drop, List.getLast?_drop]
          rw [ite_eq_right (by omega)]
          exact hlast
      · intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hF a (List.mem_of_mem_take ha1)
        · exact hF a (List.mem_of_mem_drop ha2)
      · intro k hk h1' h2'
        have hlen_take_e : (es.take i.1).length = i.1 := List.length_take_of_le (by omega)
        have hlen_take_v : (vs.take (i.1 + 1)).length = i.1 + 1 := List.length_take_of_le (by omega)
        by_cases hki : k < i.1
        · have he_k : es'[k] = es[k]'(by omega) := by
            simp only [es']; rw [List.getElem_append_left (by omega), List.getElem_take]
          have hv_k : vs'[k] = vs[k]'(by omega) := by
            simp only [vs']; rw [List.getElem_append_left (by omega), List.getElem_take]
          have hv_k1 : vs'[k + 1] = vs[k + 1]'(by omega) := by
            simp only [vs']; rw [List.getElem_append_left (by omega), List.getElem_take]
          simpa only [he_k, hv_k, hv_k1] using hstep k (by omega) (by omega) (by omega)
        · have hk_bound : j.1 + (k - i.1) < es.length := by
            simp only [es', List.length_append, List.length_take, List.length_drop, helen] at hk
            omega
          have he_k : es'[k] = es[j.1 + (k - i.1)] := by
            simp only [es']; rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
          have hv_k1 : vs'[k + 1] = vs[j.1 + (k - i.1) + 1]'(by omega) := by
            simp only [vs']; rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
          have hv_k : vs'[k] = vs[j.1 + (k - i.1)]'(by omega) := by
            by_cases hkeq : k = i.1
            · subst hkeq
              simp only [vs']; rw [List.getElem_append_left (by omega), List.getElem_take]
              simpa using hEq
            · simp only [vs']; rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
          simpa only [he_k, hv_k, hv_k1] using hstep (j.1 + (k - i.1)) hk_bound (by omega) (by omega)
    intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact haux i j hEq hlt
    · exact haux j i hEq.symm hgt
  have hes_nodup : es.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    dsimp only at hEq
    have hsi := hstep i.1 i.2 (by omega) (by omega)
    have hsj := hstep j.1 j.2 (by omega) (by omega)
    rw [hEq] at hsi
    have hinj := List.nodup_iff_injective_getElem.mp hvs_nodup
    have hfin : (⟨i.1, by omega⟩ : Fin vs.length) = ⟨j.1, by omega⟩ := hinj (hsi.1.symm.trans hsj.1)
    exact Fin.ext (congrArg (Fin.val (n := vs.length)) hfin)
  exact ⟨vs, es, hvs_nodup, hes_nodup, hhd, hlast, by omega, hF, hstep⟩

/-- Internal arcs of a vertex subset `Z`. -/
def internalArcs (D : Digraph V E) (Z : Finset V) : Finset E :=
  Finset.univ.filter (fun e => D.tail e ∈ Z ∧ D.head e ∈ Z)

omit [Fintype V] in
/-- In a loopless digraph, `∑_{v ∈ Z} d^-(v) = |internalArcs Z| + d^-(Z)`. -/
lemma sum_inDeg_singletons_eq (D : Digraph V E) (hL : D.IsLoopless) (Z : Finset V) :
    ∑ v ∈ Z, D.inDeg {v} = (D.internalArcs Z).card + D.inDeg Z := by
  have h1 : ∀ v : V, D.inDeg {v} = (Finset.univ.filter (fun e : E => D.head e = v)).card := by
    intro v
    unfold inDeg inArcs
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨fun ht => hL e (ht.trans h.symm), h⟩⟩
  simp_rw [h1]
  have hfib : ∑ v ∈ Z, (Finset.univ.filter (fun e : E => D.head e = v)).card =
      (Finset.univ.filter (fun e : E => D.head e ∈ Z)).card :=
    Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Z) (g := D.head)
  rw [hfib]
  have hsplit : Finset.univ.filter (fun e : E => D.head e ∈ Z) =
      D.internalArcs Z ∪ D.inArcs Z := by
    ext e; simp only [internalArcs, inArcs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]; tauto
  have hdisj : Disjoint (D.internalArcs Z) (D.inArcs Z) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [internalArcs, inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, inDeg]

/-- Hakimi's orientation lemma (proved elementarily by reversing simple directed paths):
A loopless digraph `D` admits a reorientation with in-degrees `dStar : V → ℕ` whenever
`∑_v dStar v = |E|` and `|internalArcs Z| ≤ ∑_{v ∈ Z} dStar v` for all `Z ⊆ V`. -/
theorem hakimi_orientation (D : Digraph V E) (hL : D.IsLoopless) (dStar : V → ℕ)
    (htot : ∑ v : V, dStar v = Fintype.card E)
    (hsub : ∀ Z : Finset V, (D.internalArcs Z).card ≤ ∑ v ∈ Z, dStar v) :
    ∃ flip : E → Bool, ∀ v : V, (D.reorient flip).inDeg {v} = dStar v := by
  let pot : (E → Bool) → ℕ := fun flip =>
    ∑ v : V, Int.natAbs (((D.reorient flip).inDeg {v} : ℤ) - (dStar v : ℤ))
  have hreorient_loopless : ∀ flip : E → Bool, (D.reorient flip).IsLoopless := by
    intro flip e
    simp only [reorient]
    cases flip e
    · exact hL e
    · exact Ne.symm (hL e)
  have hreorient_int : ∀ (flip : E → Bool) (Z : Finset V),
      (D.reorient flip).internalArcs Z = D.internalArcs Z := by
    intro flip Z; ext e
    simp only [internalArcs, reorient, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfe : flip e <;> simp [hfe, and_comm]
  have hstep : ∀ m : ℕ, ∀ flip : E → Bool, pot flip ≤ m →
      ∃ flip' : E → Bool, ∀ v : V, (D.reorient flip').inDeg {v} = dStar v := by
    intro m
    induction m with
    | zero =>
      intro flip hm
      refine ⟨flip, fun v => ?_⟩
      have hle : Int.natAbs (((D.reorient flip).inDeg {v} : ℤ) - (dStar v : ℤ)) ≤ pot flip :=
        Finset.single_le_sum
          (f := fun w => Int.natAbs (((D.reorient flip).inDeg {w} : ℤ) - (dStar w : ℤ)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have h0 : Int.natAbs (((D.reorient flip).inDeg {v} : ℤ) - (dStar v : ℤ)) = 0 := by omega
      have hdiff : ((D.reorient flip).inDeg {v} : ℤ) - (dStar v : ℤ) = 0 :=
        Int.natAbs_eq_zero.mp h0
      omega
    | succ m' ih =>
      intro flip hm
      by_cases hdone : ∀ v : V, (D.reorient flip).inDeg {v} = dStar v
      · exact ⟨flip, hdone⟩
      have hsum_in : ∑ v : V, (D.reorient flip).inDeg {v} = ∑ v : V, dStar v := by
        have h1 := (D.reorient flip).sum_inDeg_singletons_eq (hreorient_loopless flip) Finset.univ
        simp only [inDeg_univ, add_zero] at h1
        have hint : ((D.reorient flip).internalArcs Finset.univ).card = Fintype.card E := by
          simp [internalArcs]
        rw [h1, hint, htot]
      -- Since `∑ inDeg = ∑ dStar` and they differ somewhere, some `u` has `inDeg {u} > dStar u`.
      have hex_u : ∃ u : V, dStar u < (D.reorient flip).inDeg {u} := by
        by_contra hno
        push Not at hno
        apply hdone
        intro v
        by_contra hne
        have hlt : (D.reorient flip).inDeg {v} < dStar v := lt_of_le_of_ne (hno v) hne
        have hsum_lt : ∑ w : V, (D.reorient flip).inDeg {w} < ∑ w : V, dStar w :=
          Finset.sum_lt_sum (fun w _ => hno w) ⟨v, Finset.mem_univ v, hlt⟩
        omega
      rcases hex_u with ⟨u, hu⟩
      -- Let `Z` be the set of vertices that can reach `u` in `D.reorient flip`.
      classical
      let Z : Finset V := Finset.univ.filter (fun w => (D.reorient flip).DirReach Finset.univ w u)
      have huZ : u ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ u, dirReach_refl _ _ u⟩
      have hinZ0 : (D.reorient flip).inDeg Z = 0 := by
        rw [inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_inArcs] at he
        have hh_reach : (D.reorient flip).DirReach Finset.univ ((D.reorient flip).head e) u :=
          (Finset.mem_filter.mp he.2).2
        have ht_reach : (D.reorient flip).DirReach Finset.univ ((D.reorient flip).tail e) u :=
          Relation.ReflTransGen.head ⟨e, Finset.mem_univ e, rfl, rfl⟩ hh_reach
        exact he.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_reach⟩)
      -- Some `w ∈ Z` must satisfy `inDeg {w} < dStar w`.
      have hex_w : ∃ w ∈ Z, (D.reorient flip).inDeg {w} < dStar w := by
        by_contra hno
        push Not at hno
        have hsum_gt : ∑ v ∈ Z, dStar v < ∑ v ∈ Z, (D.reorient flip).inDeg {v} :=
          Finset.sum_lt_sum (fun v hv => hno v hv) ⟨u, huZ, hu⟩
        have hsum_eq := (D.reorient flip).sum_inDeg_singletons_eq (hreorient_loopless flip) Z
        rw [hinZ0, add_zero, hreorient_int] at hsum_eq
        have hle := hsub Z
        omega
      rcases hex_w with ⟨w, hwZ, hw⟩
      have hw_ne_u : w ≠ u := by intro hEq; subst hEq; omega
      have hreach : (D.reorient flip).DirReach Finset.univ w u := (Finset.mem_filter.mp hwZ).2
      rcases (D.reorient flip).exists_simple_dirPath_of_dirReach hreach with
        ⟨vs, es, hvs_nodup, hes_nodup, hhd, hlast, hlen, _, hpath⟩
      -- Reverse every arc in `es`!
      let flip' : E → Bool := fun e => if e ∈ es then !(flip e) else flip e
      -- Compute the exact in-degree change at every vertex `v`!
      have hdeg_change : ∀ v : V,
          ((D.reorient flip').inDeg {v} : ℤ) =
            ((D.reorient flip).inDeg {v} : ℤ) +
            (if v = w then 1 else 0) - (if v = u then 1 else 0) := by
        intro v
        have hin_eq : ∀ fl : E → Bool, (D.reorient fl).inDeg {v} =
            ∑ e : E, if (D.reorient fl).head e = v then 1 else 0 := by
          intro fl
          rw [← Finset.card_filter]
          unfold inDeg inArcs
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨fun ht => hreorient_loopless fl e (ht.trans h.symm), h⟩⟩
        rw [hin_eq flip', hin_eq flip]
        push_cast
        -- Difference comes only from arcs `e ∈ es`!
        have hdiff : ∑ e : E, ((if (D.reorient flip').head e = v then (1 : ℤ) else 0) -
            (if (D.reorient flip).head e = v then (1 : ℤ) else 0)) =
            ∑ e ∈ es.toFinset, ((if (D.reorient flip).tail e = v then (1 : ℤ) else 0) -
              (if (D.reorient flip).head e = v then (1 : ℤ) else 0)) := by
          rw [← Finset.sum_subset (Finset.subset_univ es.toFinset)]
          · apply Finset.sum_congr rfl
            intro e he
            have he_es : e ∈ es := List.mem_toFinset.mp he
            have hhead' : (D.reorient flip').head e = (D.reorient flip).tail e := by
              simp only [reorient, flip', he_es, ↓reduceIte]
              cases flip e <;> rfl
            rw [hhead']
          · intro e _ he
            have hnot : e ∉ es := fun h => he (List.mem_toFinset.mpr h)
            have hhead' : (D.reorient flip').head e = (D.reorient flip).head e := by
              simp [reorient, flip', hnot]
            rw [hhead', sub_self]
        -- Telescoping along `es` using `List.sum_toFinset` and `hes_nodup`!
        have htele : ∑ e ∈ es.toFinset, ((if (D.reorient flip).tail e = v then (1 : ℤ) else 0) -
              (if (D.reorient flip).head e = v then (1 : ℤ) else 0)) =
            (if v = w then (1 : ℤ) else 0) - (if v = u then (1 : ℤ) else 0) := by
          rw [List.sum_toFinset _ hes_nodup]
          let g : ℕ → ℤ := fun k =>
            if hk : k < vs.length then (if vs[k] = v then 1 else 0) else 0
          have hfin : (es.map (fun e => (if (D.reorient flip).tail e = v then (1 : ℤ) else 0) -
                (if (D.reorient flip).head e = v then (1 : ℤ) else 0))).sum =
              ∑ i : Fin es.length, (g i.1 - g (i.1 + 1)) := by
            rw [← List.sum_ofFn, List.ofFn_eq_map]
            congr 1
            rw [List.ext_getElem_iff]
            refine ⟨by simp, fun i hi1 hi2 => ?_⟩
            have hi_lt : i < es.length := by simpa using hi1
            have hp := hpath i hi_lt (by omega) (by omega)
            have h1 : i < vs.length := by omega
            have h2 : i + 1 < vs.length := by omega
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
              hp.1, hp.2, g, h1, h2, ↓reduceDIte]
          rw [hfin, Fin.sum_univ_eq_sum_range (fun i => g i - g (i + 1))]
          have hrange_tele : ∀ t : ℕ, ∑ i ∈ Finset.range t, (g i - g (i + 1)) = g 0 - g t := by
            intro t
            induction t with
            | zero => simp
            | succ t' iht => rw [Finset.sum_range_succ, iht]; ring
          rw [hrange_tele es.length]
          have hv0 : vs[0]'(by omega) = w := by
            cases vs with
            | nil => simp at hlen
            | cons x xs => simpa using hhd
          have hvlast : vs[es.length]'(by omega) = u := by
            have hne_vs : vs ≠ [] := by intro h; simp [h] at hlen
            rw [List.getLast?_eq_some_getLast hne_vs, List.getLast_eq_getElem] at hlast
            have := Option.some.inj hlast
            simpa [hlen] using this
          dsimp only [g]
          have h1 : 0 < vs.length := by omega
          have h2 : es.length < vs.length := by omega
          simp only [h1, h2, ↓reduceDIte, hv0, hvlast]
          by_cases hvw : v = w <;> by_cases hvu : v = u
          · subst hvw; subst hvu; simp
          · subst hvw; simp [hvu, Ne.symm hvu]
          · subst hvu; simp [hvw, Ne.symm hvw]
          · simp [hvw, hvu, Ne.symm hvw, Ne.symm hvu]
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      -- Potential strictly decreases by 2!
      have hpot_drop : pot flip' + 2 = pot flip := by
        unfold pot
        have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
        have hw_mem : w ∈ (Finset.univ : Finset V).erase u :=
          Finset.mem_erase.mpr ⟨hw_ne_u, Finset.mem_univ w⟩
        rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hw_mem,
            ← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hw_mem]
        have hrest : ∑ v ∈ (Finset.univ.erase u).erase w,
              Int.natAbs (((D.reorient flip').inDeg {v} : ℤ) - (dStar v : ℤ)) =
            ∑ v ∈ (Finset.univ.erase u).erase w,
              Int.natAbs (((D.reorient flip).inDeg {v} : ℤ) - (dStar v : ℤ)) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.mem_erase, Finset.mem_erase] at hv
          have hc := hdeg_change v
          simp only [hv.1, hv.2.1, ↓reduceIte, add_zero, sub_zero] at hc
          rw [hc]
        rw [hrest]
        have hcu := hdeg_change u
        have hcw := hdeg_change w
        simp only [hw_ne_u, Ne.symm hw_ne_u, ↓reduceIte, add_zero, sub_zero] at hcu hcw
        have hdu : Int.natAbs (((D.reorient flip').inDeg {u} : ℤ) - (dStar u : ℤ)) + 1 =
            Int.natAbs (((D.reorient flip).inDeg {u} : ℤ) - (dStar u : ℤ)) := by omega
        have hdw : Int.natAbs (((D.reorient flip').inDeg {w} : ℤ) - (dStar w : ℤ)) + 1 =
            Int.natAbs (((D.reorient flip).inDeg {w} : ℤ) - (dStar w : ℤ)) := by omega
        omega
      exact ih flip' (by omega)
  exact hstep (pot (fun _ => false)) (fun _ => false) le_rfl

/-! ### Partitions and the Tutte-Nash-Williams spanning-tree packing theorem -/

/-- A partition `P` of `V` into nonempty pairwise-disjoint parts covering `V`. -/
def IsPartition (P : Finset (Finset V)) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧
  Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
  P.biUnion id = Finset.univ

/-- Arcs crossing between distinct parts of a partition `P`. -/
def crossingArcs (D : Digraph V E) (P : Finset (Finset V)) : Finset E :=
  Finset.univ.filter (fun e => ∀ S ∈ P, ¬ (D.tail e ∈ S ∧ D.head e ∈ S))

/-- Number `e_G(P)` of arcs joining distinct parts of `P`. -/
def crossingCount (D : Digraph V E) (P : Finset (Finset V)) : ℕ :=
  (D.crossingArcs P).card

lemma isPartition_discrete : IsPartition (Finset.univ.image (fun v : V => ({v} : Finset V))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS; rcases Finset.mem_image.mp hS with ⟨v, _, rfl⟩; exact Finset.singleton_nonempty v
  · intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
    exact Finset.disjoint_singleton.mpr (fun h => hne (by subst h; rfl))
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩

lemma sum_cutDeg_partition (D : Digraph V E) {P : Finset (Finset V)} (hP : IsPartition P) :
    ∑ S ∈ P, D.cutDeg S = 2 * D.crossingCount P := by
  have hpart : ∀ v : V, ∃! S ∈ P, v ∈ S := by
    intro v
    have hv : v ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ v
    rcases Finset.mem_biUnion.mp hv with ⟨S, hSP, hvS⟩
    refine ⟨S, ⟨hSP, hvS⟩, ?_⟩
    rintro T ⟨hTP, hvT⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 hTP hSP hne) hvT hvS
  have hsum : ∑ S ∈ P, D.cutDeg S =
      ∑ e : E, ∑ S ∈ P, if e ∈ D.cut S then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [cutDeg, ← Finset.card_filter]
    congr 1; ext e; simp
  rw [hsum, crossingCount, crossingArcs, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rcases hpart (D.tail e) with ⟨St, ⟨hStP, htSt⟩, hSt_uniq⟩
  rcases hpart (D.head e) with ⟨Sh, ⟨hShP, hhSh⟩, hSh_uniq⟩
  by_cases hEq : St = Sh
  · -- Both endpoints lie in `St`, so `e` crosses 0 parts and is not a crossing arc.
    have hhSt : D.head e ∈ St := hEq ▸ hhSh
    have hnot_cross : ¬ ∀ S ∈ P, ¬ (D.tail e ∈ S ∧ D.head e ∈ S) :=
      fun h => h St hStP ⟨htSt, hhSt⟩
    simp only [hnot_cross, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero
    intro S hSP
    have hnot : e ∉ D.cut S := by
      rw [mem_cut]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h2 ((hSt_uniq S ⟨hSP, h1⟩).symm ▸ hhSt)
      · exact h1 ((hSh_uniq S ⟨hSP, h2⟩).symm ▸ hEq ▸ htSt)
    simp [hnot]
  · -- Endpoints lie in distinct parts `St ≠ Sh`, so `e` crosses exactly `St` and `Sh`.
    have hcross : ∀ S ∈ P, ¬ (D.tail e ∈ S ∧ D.head e ∈ S) := by
      intro S hSP ⟨h1, h2⟩
      exact hEq ((hSt_uniq S ⟨hSP, h1⟩).symm.trans (hSh_uniq S ⟨hSP, h2⟩))
    have hcross_val : 2 * (if ∀ S ∈ P, ¬ (D.tail e ∈ S ∧ D.head e ∈ S) then 1 else 0) = 2 := by
      split_ifs
      rfl
    rw [hcross_val]
    have ht_not_Sh : D.tail e ∉ Sh := fun h => hEq (hSt_uniq Sh ⟨hShP, h⟩).symm
    have hh_not_St : D.head e ∉ St := fun h => hEq (hSh_uniq St ⟨hStP, h⟩)
    have hcut_iff : ∀ S ∈ P, e ∈ D.cut S ↔ S = St ∨ S = Sh := by
      intro S hSP
      rw [mem_cut]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact Or.inl (hSt_uniq S ⟨hSP, h1⟩)
        · exact Or.inr (hSh_uniq S ⟨hSP, h2⟩)
      · rintro (rfl | rfl)
        · exact Or.inl ⟨htSt, hh_not_St⟩
        · exact Or.inr ⟨ht_not_Sh, hhSh⟩
    rw [← Finset.add_sum_erase _ _ hStP]
    have hSh_in : Sh ∈ P.erase St := Finset.mem_erase.mpr ⟨Ne.symm hEq, hShP⟩
    rw [← Finset.add_sum_erase _ _ hSh_in]
    have hrest : ∑ S ∈ (P.erase St).erase Sh, (if e ∈ D.cut S then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      rw [Finset.mem_erase, Finset.mem_erase] at hS
      have hnot : e ∉ D.cut S := by
        rw [hcut_iff S hS.2.2]; push Not; exact ⟨hS.2.1, hS.1⟩
      simp [hnot]
    rw [hrest, add_zero]
    have h1 : e ∈ D.cut St := (hcut_iff St hStP).mpr (Or.inl rfl)
    have h2 : e ∈ D.cut Sh := (hcut_iff Sh hShP).mpr (Or.inr rfl)
    simp only [h1, h2, ↓reduceIte]

omit [DecidableEq E] in
lemma crossingCount_delLoops (D : Digraph V E) {P : Finset (Finset V)} (hP : IsPartition P) :
    D.delLoops.crossingCount P = D.crossingCount P := by
  unfold crossingCount crossingArcs
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simpa [delLoops] using he
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    rw [Finset.mem_filter] at he
    have hne : D.tail e ≠ D.head e := by
      intro hEq
      have hv : D.tail e ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hv with ⟨S, hSP, htS⟩
      exact he.2 S hSP ⟨htS, hEq ▸ htS⟩
    exact ⟨⟨e, hne⟩, by simpa [delLoops] using he, rfl⟩

lemma sum_card_partition {P : Finset (Finset V)} (hP : IsPartition P) :
    ∑ S ∈ P, S.card = Fintype.card V := by
  have h := Finset.card_biUnion hP.2.1
  rw [hP.2.2, Finset.card_univ] at h
  simpa using h.symm

lemma card_le_of_isPartition {P : Finset (Finset V)} (hP : IsPartition P) :
    P.card ≤ Fintype.card V := by
  have h1 : P.card = ∑ _S ∈ P, 1 := by simp
  have h2 : ∑ _S ∈ P, 1 ≤ ∑ S ∈ P, S.card :=
    Finset.sum_le_sum (fun S hS => Finset.card_pos.mpr (hP.1 S hS))
  rw [sum_card_partition hP] at h2
  omega

/-- Tutte-Nash-Williams spanning-tree packing theorem (self-contained proof via
partition contraction + Hakimi orientation + Edmonds' multi-root branching theorem). -/
lemma tuttenash_aux :
    ∀ n : ℕ, ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      [Nonempty V] (D : Digraph V E) (k : ℕ),
      D.IsLoopless → Fintype.card V + Fintype.card E ≤ n →
      (∀ P : Finset (Finset V), IsPartition P → k * (P.card - 1) ≤ D.crossingCount P) →
      ∃ T : Fin k → Finset E,
        (∀ i, D.IsSpanningTree (T i)) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) := by
  intro n
  induction n with
  | zero =>
    intro V E _ _ _ _ hne D _ _ hle _
    have := Fintype.card_pos_iff.mpr hne
    omega
  | succ m ih =>
    intro V E _ _ _ _ hne D k hL hle hpart
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    by_cases hV1 : Fintype.card V ≤ 1
    · refine ⟨fun _ => ∅, ?_, fun _ _ _ => Finset.disjoint_empty_left _⟩
      intro _
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
      refine ⟨fun u v => ?_, by simp; omega⟩
      rw [Subsingleton.elim u v]; exact weakReach_refl D ∅ v
    have hV2 : 2 ≤ Fintype.card V := by omega
    -- Discrete partition gives `k * (|V| - 1) ≤ |E|`.
    have hE_ge : k * (Fintype.card V - 1) ≤ Fintype.card E := by
      let P₀ : Finset (Finset V) := Finset.univ.image (fun v : V => ({v} : Finset V))
      have hP₀ : IsPartition P₀ := isPartition_discrete
      have hP₀_card : P₀.card = Fintype.card V := by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
      have hP₀_cross : D.crossingCount P₀ = Fintype.card E := by
        unfold crossingCount crossingArcs
        have hEq : Finset.univ.filter (fun e : E => ∀ S ∈ P₀, ¬ (D.tail e ∈ S ∧ D.head e ∈ S)) =
            Finset.univ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P₀, Finset.mem_image]
          rintro S ⟨v, rfl⟩ ⟨ht, hh⟩
          rw [Finset.mem_singleton] at ht hh
          exact hL e (ht.trans hh.symm)
        rw [hEq, Finset.card_univ]
      have := hpart P₀ hP₀
      rw [hP₀_card, hP₀_cross] at this
      exact this
    by_cases hE_eq : Fintype.card E = k * (Fintype.card V - 1)
    · -- Tight edge count `|E| = k (|V| - 1)`: orient via Hakimi and branch via Lemma 3.1!
      obtain ⟨r⟩ := hne
      let dStar : V → ℕ := fun v => if v = r then 0 else k
      have htot : ∑ v : V, dStar v = Fintype.card E := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hr0 : dStar r = 0 := by simp [dStar]
        have hrest : ∑ v ∈ Finset.univ.erase r, dStar v = k * (Fintype.card V - 1) := by
          have h1 : ∀ v ∈ Finset.univ.erase r, dStar v = k := fun v hv => by
            simp [dStar, Finset.ne_of_mem_erase hv]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, mul_comm]
        rw [hr0, zero_add, hrest, hE_eq]
      -- For every nonempty `Z`, `|internalArcs Z| ≤ k * (Z.card - 1)`.
      have hint_bound : ∀ Z : Finset V, Z.Nonempty →
          (D.internalArcs Z).card ≤ k * (Z.card - 1) := by
        intro Z hZne
        let P_Z : Finset (Finset V) := insert Z (Zᶜ.image (fun v => ({v} : Finset V)))
        have hZ_notin : Z ∉ Zᶜ.image (fun v => ({v} : Finset V)) := by
          intro h
          rcases Finset.mem_image.mp h with ⟨v, hv, hvZ⟩
          have hv_in : v ∈ Z := hvZ ▸ Finset.mem_singleton_self v
          exact Finset.mem_compl.mp hv hv_in
        have hPZ : IsPartition P_Z := by
          refine ⟨?_, ?_, ?_⟩
          · intro S hS
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hZne
            · rcases Finset.mem_image.mp hS' with ⟨v, _, rfl⟩
              exact Finset.singleton_nonempty v
          · intro A hA B hB hneAB
            rcases Finset.mem_insert.mp hA with rfl | hA' <;>
              rcases Finset.mem_insert.mp hB with rfl | hB'
            · exact absurd rfl hneAB
            · rcases Finset.mem_image.mp hB' with ⟨v, hv, rfl⟩
              exact Finset.disjoint_singleton_right.mpr (Finset.mem_compl.mp hv)
            · rcases Finset.mem_image.mp hA' with ⟨v, hv, rfl⟩
              exact Finset.disjoint_singleton_left.mpr (Finset.mem_compl.mp hv)
            · rcases Finset.mem_image.mp hA' with ⟨u, _, rfl⟩
              rcases Finset.mem_image.mp hB' with ⟨v, _, rfl⟩
              exact Finset.disjoint_singleton.mpr (fun h => hneAB (by subst h; rfl))
          · ext v
            simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, P_Z,
              Finset.mem_insert, Finset.mem_image]
            by_cases hvZ : v ∈ Z
            · exact ⟨Z, Or.inl rfl, hvZ⟩
            · exact ⟨{v}, Or.inr ⟨v, Finset.mem_compl.mpr hvZ, rfl⟩, Finset.mem_singleton_self v⟩
        have hPZ_card : P_Z.card = 1 + (Fintype.card V - Z.card) := by
          rw [Finset.card_insert_of_notMem hZ_notin,
              Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_compl]
          omega
        have hPZ_cross : D.crossingCount P_Z + (D.internalArcs Z).card = Fintype.card E := by
          have hdisj : Disjoint (D.crossingArcs P_Z) (D.internalArcs Z) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            rw [crossingArcs, Finset.mem_filter] at h1
            rw [internalArcs, Finset.mem_filter] at h2
            exact h1.2 Z (Finset.mem_insert_self _ _) h2.2
          have hunion : D.crossingArcs P_Z ∪ D.internalArcs Z = Finset.univ := by
            ext e
            simp only [Finset.mem_union, Finset.mem_univ, iff_true, crossingArcs, internalArcs,
              Finset.mem_filter, true_and]
            by_cases hint : D.tail e ∈ Z ∧ D.head e ∈ Z
            · exact Or.inr hint
            · left
              intro S hS
              rcases Finset.mem_insert.mp hS with rfl | hS'
              · exact hint
              · rcases Finset.mem_image.mp hS' with ⟨v, _, rfl⟩
                rintro ⟨ht, hh⟩
                rw [Finset.mem_singleton] at ht hh
                exact hL e (ht.trans hh.symm)
          rw [crossingCount, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        have hcond := hpart P_Z hPZ
        rw [hPZ_card, Nat.add_sub_cancel_left] at hcond
        have hZle : Z.card ≤ Fintype.card V := Finset.card_le_univ Z
        have hZpos : 1 ≤ Z.card := Finset.card_pos.mpr hZne
        have hmul_eq : k * (Fintype.card V - Z.card) + k * (Z.card - 1) =
            k * (Fintype.card V - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      have hhak : ∀ Z : Finset V, (D.internalArcs Z).card ≤ ∑ v ∈ Z, dStar v := by
        intro Z
        by_cases hZne : Z.Nonempty
        · have hb := hint_bound Z hZne
          by_cases hrZ : r ∈ Z
          · have hsumZ : ∑ v ∈ Z, dStar v = k * (Z.card - 1) := by
              rw [← Finset.add_sum_erase _ _ hrZ]
              have hr0 : dStar r = 0 := by simp [dStar]
              have hrest : ∑ v ∈ Z.erase r, dStar v = k * (Z.card - 1) := by
                have h1 : ∀ v ∈ Z.erase r, dStar v = k := fun v hv => by
                  simp [dStar, Finset.ne_of_mem_erase hv]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
                    Finset.card_erase_of_mem hrZ, mul_comm]
              rw [hr0, zero_add, hrest]
            omega
          · have hsumZ : ∑ v ∈ Z, dStar v = k * Z.card := by
              have h1 : ∀ v ∈ Z, dStar v = k := fun v hv => by
                have hvr : v ≠ r := fun h => hrZ (h ▸ hv)
                simp [dStar, hvr]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
            have hle : k * (Z.card - 1) ≤ k * Z.card := Nat.mul_le_mul_left k (Nat.sub_le _ _)
            omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hZne
          subst hZne; simp [internalArcs]
      rcases D.hakimi_orientation hL dStar htot hhak with ⟨flip, hflip⟩
      -- In `D' := D.reorient flip`, every nonempty `Z` with `r ∉ Z` has `inDeg Z ≥ k`.
      let D' := D.reorient flip
      have hD'L : D'.IsLoopless := fun e => by
        simp only [D', reorient]; cases flip e; exact hL e; exact Ne.symm (hL e)
      have hD'int : ∀ Z : Finset V, D'.internalArcs Z = D.internalArcs Z := fun Z => by
        ext e; simp only [D', internalArcs, reorient, Finset.mem_filter, Finset.mem_univ, true_and]
        cases flip e <;> simp [and_comm]
      have hEdm : ∀ Z : Finset V, Z.Nonempty →
          (Finset.univ.filter (fun _ : Fin k => Disjoint ({r} : Finset V) Z)).card ≤ D'.inDeg Z := by
        intro Z hZne
        by_cases hrZ : r ∈ Z
        · have h0 : (Finset.univ.filter (fun _ : Fin k => Disjoint ({r} : Finset V) Z)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi; rw [Finset.mem_filter] at hi
            exact Finset.disjoint_left.mp hi.2 (Finset.mem_singleton_self r) hrZ
          omega
        · have hsum_in := D'.sum_inDeg_singletons_eq hD'L Z
          rw [hD'int] at hsum_in
          have hsumZ : ∑ v ∈ Z, D'.inDeg {v} = k * Z.card := by
            have h1 : ∀ v ∈ Z, D'.inDeg {v} = k := fun v hv => by
              rw [hflip v]; have hvr : v ≠ r := fun h => hrZ (h ▸ hv); simp [dStar, hvr]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
          have hb := hint_bound Z hZne
          have hZpos : 1 ≤ Z.card := Finset.card_pos.mpr hZne
          have hmul : k * (Z.card - 1) + k = k * Z.card := by
            rw [← Nat.mul_succ]; congr 1; omega
          have hle_k : (Finset.univ.filter (fun _ : Fin k => Disjoint ({r} : Finset V) Z)).card ≤ k := by
            calc (Finset.univ.filter (fun _ : Fin k => Disjoint ({r} : Finset V) Z)).card
                ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = k := by simp
          omega
      rcases D'.lem_multi_root_forests (fun _ : Fin k => {r})
          (fun _ => Finset.singleton_nonempty r) hEdm with ⟨F, hF, hFdisj⟩
      -- Each `F i` is weakly connected in `D'` (hence in `D`!), so contains a spanning tree `T i ⊆ F i`!
      have hweak : ∀ i : Fin k, D.IsWeaklyConnected (F i) := by
        intro i u v
        rcases hF i u with ⟨r₁, hr₁, hru⟩
        rcases hF i v with ⟨r₂, hr₂, hrv⟩
        rw [Finset.mem_singleton] at hr₁ hr₂
        subst hr₁; subst hr₂
        have hD'reach : D'.WeakReach (F i) u v :=
          weakReach_trans (weakReach_symm (dirReach_to_weakReach hru)) (dirReach_to_weakReach hrv)
        have htransfer : ∀ x y : V, D'.WeakReach (F i) x y → D.WeakReach (F i) x y := by
          intro x y hr
          induction hr with
          | refl => exact weakReach_refl D (F i) x
          | tail _ hstep ih' =>
            refine Relation.ReflTransGen.tail ih' ?_
            rcases hstep with ⟨e, heF, hdir⟩
            refine ⟨e, heF, ?_⟩
            simp only [D', reorient] at hdir
            cases hfe : flip e <;> simp [hfe] at hdir
            · exact hdir
            · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
        exact htransfer u v hD'reach
      have : Nonempty V := ⟨r⟩
      have htrees : ∀ i : Fin k, ∃ T ⊆ F i, D.IsSpanningTree T :=
        fun i => D.exists_spanningTree_of_weaklyConnected (hweak i)
      refine ⟨fun i => (htrees i).choose, fun i => (htrees i).choose_spec.2, ?_⟩
      intro i j hij
      exact Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp (hFdisj hij) ((htrees i).choose_spec.1 h1) ((htrees j).choose_spec.1 h2)
    · -- Strict excess `k * (|V| - 1) < |E|`:
      have hE_gt : k * (Fintype.card V - 1) < Fintype.card E := by omega
      -- Check whether some arc `e` can be deleted while keeping the partition condition.
      by_cases hdel : ∃ e : E, ∀ P : Finset (Finset V), IsPartition P →
          k * (P.card - 1) ≤ (D.subdigraph (Finset.univ.erase e)).crossingCount P
      · rcases hdel with ⟨e, he_cond⟩
        let D' := D.subdigraph (Finset.univ.erase e)
        have hD'L : D'.IsLoopless := fun a => hL a.1
        have hcardE' : Fintype.card ↥(Finset.univ.erase e) < Fintype.card E := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
          have hpos : 0 < Fintype.card E := by
            have : 1 ≤ k * (Fintype.card V - 1) := Nat.mul_pos (by omega) (by omega)
            omega
          omega
        have hsum_le : Fintype.card V + Fintype.card ↥(Finset.univ.erase e) ≤ m := by omega
        rcases ih D' k hD'L hsum_le he_cond with ⟨T', hT', hT'disj⟩
        refine ⟨fun i => (T' i).image Subtype.val, ?_, ?_⟩
        · intro i
          refine ⟨?_, ?_⟩
          · intro u v
            have h := (hT' i).1 u v
            induction h with
            | refl => exact weakReach_refl D _ u
            | tail _ hstep ih' =>
              rcases hstep with ⟨a, ha, hdir⟩
              exact Relation.ReflTransGen.tail ih' ⟨a.1, Finset.mem_image_of_mem _ ha, hdir⟩
          · rw [Finset.card_image_of_injective _ Subtype.val_injective]
            exact (hT' i).2
        · intro i j hij
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨a₁, h1, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨a₂, h2, hEq⟩
          exact Finset.disjoint_left.mp (hT'disj hij) h1 (Subtype.ext hEq.symm ▸ h2)
      · -- No arc is deletable: pick any arc `e₀` (exists since `|E| > 0`), it has a tight partition `P`!
        have hE_pos : 0 < Fintype.card E := by
          have : 1 ≤ k * (Fintype.card V - 1) := Nat.mul_pos (by omega) (by omega)
          omega
        obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hE_pos
        push Not at hdel
        rcases hdel e₀ with ⟨P, hP, hP_viol⟩
        -- Since `D \ {e₀}` violates the bound on `P` while `D` satisfies it, `e₀` crosses `P` and `P` is tight!
        have hdiff_le : D.crossingCount P ≤ (D.subdigraph (Finset.univ.erase e₀)).crossingCount P + 1 := by
          unfold crossingCount
          have hcard_sub : ((D.subdigraph (Finset.univ.erase e₀)).crossingArcs P).card =
              ((D.crossingArcs P).erase e₀).card := by
            refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
            · intro a ha
              rw [crossingArcs, Finset.mem_filter] at ha
              exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase a.2,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩⟩
            · intro a₁ _ a₂ _ h; exact Subtype.ext h
            · intro a ha
              rw [Finset.mem_erase, crossingArcs, Finset.mem_filter] at ha
              exact ⟨⟨a, Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ a⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2.2⟩, rfl⟩
          rw [hcard_sub]
          by_cases hmem : e₀ ∈ D.crossingArcs P
          · have := Finset.card_erase_add_one hmem; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        have hP_ge := hpart P hP
        have hP_tight : D.crossingCount P = k * (P.card - 1) := by omega
        have he₀_cross : e₀ ∈ D.crossingArcs P := by
          by_contra hnot
          have hEq : (D.subdigraph (Finset.univ.erase e₀)).crossingCount P = D.crossingCount P := by
            unfold crossingCount
            refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
            · intro a ha; rw [crossingArcs, Finset.mem_filter] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩
            · intro a₁ _ a₂ _ h; exact Subtype.ext h
            · intro a ha
              have hane : a ≠ e₀ := fun h => hnot (h ▸ ha)
              rw [crossingArcs, Finset.mem_filter] at ha
              exact ⟨⟨a, Finset.mem_erase.mpr ⟨hane, Finset.mem_univ a⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
          omega
        -- `2 ≤ P.card < Fintype.card V`!
        have hP_ge2 : 2 ≤ P.card := by
          have hne_P : P.Nonempty := by
            obtain ⟨v₀⟩ := hne
            have hv : v₀ ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ v₀
            rcases Finset.mem_biUnion.mp hv with ⟨S, hSP, _⟩
            exact ⟨S, hSP⟩
          by_contra hlt2
          have hP1 : P.card = 1 := by have := Finset.card_pos.mpr hne_P; omega
          rcases Finset.card_eq_one.mp hP1 with ⟨S, rfl⟩
          have hSuniv : S = Finset.univ := by simpa using hP.2.2
          rw [crossingArcs, Finset.mem_filter] at he₀_cross
          exact he₀_cross.2 S (Finset.mem_singleton_self S)
            ⟨hSuniv.symm ▸ Finset.mem_univ _, hSuniv.symm ▸ Finset.mem_univ _⟩
        have hP_lt : P.card < Fintype.card V := by
          have hleV := card_le_of_isPartition hP
          by_contra hnotlt
          have hEqV : P.card = Fintype.card V := by omega
          -- Every part of `P` is a singleton, so `D.crossingCount P = |E|`, contradicting `hE_gt`!
          have hall1 : ∀ S ∈ P, S.card = 1 := by
            by_contra hno
            push Not at hno
            rcases hno with ⟨S₀, hS₀P, hS₀ne1⟩
            have hS₀pos : 1 ≤ S₀.card := Finset.card_pos.mpr (hP.1 S₀ hS₀P)
            have hS₀ge2 : 2 ≤ S₀.card := by omega
            have hsum_gt : P.card < ∑ S ∈ P, S.card := by
              rw [show P.card = ∑ _S ∈ P, 1 by simp]
              exact Finset.sum_lt_sum (fun S hS => Finset.card_pos.mpr (hP.1 S hS))
                ⟨S₀, hS₀P, by omega⟩
            rw [sum_card_partition hP] at hsum_gt
            omega
          have hcross_all : D.crossingArcs P = Finset.univ := by
            ext e
            simp only [crossingArcs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro S hSP ⟨ht, hh⟩
            rcases Finset.card_eq_one.mp (hall1 S hSP) with ⟨v, rfl⟩
            rw [Finset.mem_singleton] at ht hh
            exact hL e (ht.trans hh.symm)
          have hEqE : D.crossingCount P = Fintype.card E := by
            rw [crossingCount, hcross_all, Finset.card_univ]
          rw [hEqV] at hP_tight
          omega
        -- Unique part map `partOf : V → {S // S ∈ P}`.
        have hpart_ex : ∀ v : V, ∃ S ∈ P, v ∈ S := by
          intro v
          have hv : v ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ v
          exact Finset.mem_biUnion.mp hv
        classical
        let partOf : V → {S : Finset V // S ∈ P} := fun v =>
          ⟨(hpart_ex v).choose, (hpart_ex v).choose_spec.1⟩
        have hmem_partOf : ∀ v : V, v ∈ (partOf v).1 := fun v => (hpart_ex v).choose_spec.2
        have hpartOf_eq : ∀ {v : V} {S : Finset V} (hSP : S ∈ P), v ∈ S → partOf v = ⟨S, hSP⟩ := by
          intro v S hSP hvS
          apply Subtype.ext
          by_contra hneS
          exact Finset.disjoint_left.mp (hP.2.1 (partOf v).2 hSP hneS) (hmem_partOf v) hvS
        -- Step A: Contract `P` to `D_q` on `{S // S ∈ P}` with arcs `{e // e ∈ D.crossingArcs P}`.
        let Vq := {S : Finset V // S ∈ P}
        let Eq := {e : E // e ∈ D.crossingArcs P}
        let Dq : Digraph Vq Eq := ⟨fun e => partOf (D.tail e.1), fun e => partOf (D.head e.1)⟩
        have hDq_ne : Nonempty Vq := ⟨partOf (Classical.choice hne)⟩
        have hDqL : Dq.IsLoopless := by
          intro e hEq
          change partOf (D.tail e.1) = partOf (D.head e.1) at hEq
          have hmem := (Finset.mem_filter.mp e.2).2
          have ht : D.tail e.1 ∈ (partOf (D.tail e.1)).1 := hmem_partOf _
          have hh : D.head e.1 ∈ (partOf (D.tail e.1)).1 := hEq.symm ▸ hmem_partOf _
          exact hmem (partOf (D.tail e.1)).1 (partOf (D.tail e.1)).2 ⟨ht, hh⟩
        have hDq_card : Fintype.card Vq + Fintype.card Eq ≤ m := by
          rw [Fintype.card_coe, Fintype.card_coe]
          have hleE : (D.crossingArcs P).card ≤ Fintype.card E := Finset.card_le_univ _
          omega
        have hDq_part : ∀ Q : Finset (Finset Vq), IsPartition Q → k * (Q.card - 1) ≤ Dq.crossingCount Q := by
          intro Q hQ
          -- Lift `Q` to a coarsening `P'` of `P` on `V`.
          let liftBlock : Finset Vq → Finset V := fun B => B.biUnion (fun S => S.1)
          have hlift_inj : ∀ B₁ ∈ Q, ∀ B₂ ∈ Q, liftBlock B₁ = liftBlock B₂ → B₁ = B₂ := by
            intro B₁ hB₁ B₂ hB₂ hEq
            by_contra hneB
            rcases hQ.1 B₁ hB₁ with ⟨S, hSB₁⟩
            rcases hP.1 S.1 S.2 with ⟨v, hvS⟩
            have hv1 : v ∈ liftBlock B₁ := Finset.mem_biUnion.mpr ⟨S, hSB₁, hvS⟩
            have hv2 : v ∈ liftBlock B₂ := hEq ▸ hv1
            rcases Finset.mem_biUnion.mp hv2 with ⟨S', hS'B₂, hvS'⟩
            have hSS' : S = S' := (hpartOf_eq S.2 hvS).symm.trans (hpartOf_eq S'.2 hvS')
            exact Finset.disjoint_left.mp (hQ.2.1 hB₁ hB₂ hneB) hSB₁ (hSS' ▸ hS'B₂)
          let P' : Finset (Finset V) := Q.image liftBlock
          have hP' : IsPartition P' := by
            refine ⟨?_, ?_, ?_⟩
            · intro X hX
              rcases Finset.mem_image.mp hX with ⟨B, hBQ, rfl⟩
              rcases hQ.1 B hBQ with ⟨S, hSB⟩
              rcases hP.1 S.1 S.2 with ⟨v, hvS⟩
              exact ⟨v, Finset.mem_biUnion.mpr ⟨S, hSB, hvS⟩⟩
            · intro X hX Y hY hneXY
              rcases Finset.mem_image.mp hX with ⟨B₁, hB₁, rfl⟩
              rcases Finset.mem_image.mp hY with ⟨B₂, hB₂, rfl⟩
              have hneB : B₁ ≠ B₂ := fun h => hneXY (congrArg liftBlock h)
              change Disjoint (liftBlock B₁) (liftBlock B₂)
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              rcases Finset.mem_biUnion.mp hv1 with ⟨S₁, hS₁, hvS₁⟩
              rcases Finset.mem_biUnion.mp hv2 with ⟨S₂, hS₂, hvS₂⟩
              have hEqS : S₁ = S₂ := (hpartOf_eq S₁.2 hvS₁).symm.trans (hpartOf_eq S₂.2 hvS₂)
              exact Finset.disjoint_left.mp (hQ.2.1 hB₁ hB₂ hneB) hS₁ (hEqS ▸ hS₂)
            · ext v
              simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, P', Finset.mem_image]
              have hv : partOf v ∈ Q.biUnion id := by rw [hQ.2.2]; exact Finset.mem_univ _
              rcases Finset.mem_biUnion.mp hv with ⟨B, hBQ, hvB⟩
              exact ⟨liftBlock B, ⟨B, hBQ, rfl⟩, Finset.mem_biUnion.mpr ⟨partOf v, hvB, hmem_partOf v⟩⟩
          have hP'_card : P'.card = Q.card :=
            Finset.card_image_of_injOn (fun B₁ h₁ B₂ h₂ h => hlift_inj B₁ h₁ B₂ h₂ h)
          have hcross_le : D.crossingCount P' ≤ Dq.crossingCount Q := by
            unfold crossingCount
            refine Finset.card_le_card_of_injOn (fun e =>
              if h : e ∈ D.crossingArcs P then ⟨e, h⟩ else ⟨e₀, he₀_cross⟩) ?_ ?_
            · intro e he
              rw [Finset.mem_coe, crossingArcs, Finset.mem_filter] at he
              have heP : e ∈ D.crossingArcs P := by
                rw [crossingArcs, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun S hSP ⟨ht, hh⟩ => ?_⟩
                have hS_in : (⟨S, hSP⟩ : Vq) ∈ Q.biUnion id := by rw [hQ.2.2]; exact Finset.mem_univ _
                rcases Finset.mem_biUnion.mp hS_in with ⟨B, hBQ, hSB⟩
                exact he.2 (liftBlock B) (Finset.mem_image_of_mem _ hBQ)
                  ⟨Finset.mem_biUnion.mpr ⟨⟨S, hSP⟩, hSB, ht⟩,
                   Finset.mem_biUnion.mpr ⟨⟨S, hSP⟩, hSB, hh⟩⟩
              have hite : (if h : e ∈ D.crossingArcs P then (⟨e, h⟩ : Eq) else ⟨e₀, he₀_cross⟩) =
                  ⟨e, heP⟩ := by split_ifs; rfl
              change (if h : e ∈ D.crossingArcs P then (⟨e, h⟩ : Eq) else ⟨e₀, he₀_cross⟩) ∈
                (Dq.crossingArcs Q : Set Eq)
              rw [hite, Finset.mem_coe]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun B hBQ ⟨htB, hhB⟩ =>
                he.2 (liftBlock B) (Finset.mem_image_of_mem _ hBQ)
                  ⟨Finset.mem_biUnion.mpr ⟨partOf (D.tail e), htB, hmem_partOf _⟩,
                   Finset.mem_biUnion.mpr ⟨partOf (D.head e), hhB, hmem_partOf _⟩⟩⟩
            · intro e₁ h₁ e₂ h₂ hEq
              have hsub_P : ∀ e ∈ D.crossingArcs P', e ∈ D.crossingArcs P := by
                intro e he
                rw [crossingArcs, Finset.mem_filter] at he ⊢
                refine ⟨Finset.mem_univ _, fun S hSP ⟨ht, hh⟩ => ?_⟩
                have hS_in : (⟨S, hSP⟩ : Vq) ∈ Q.biUnion id := by rw [hQ.2.2]; exact Finset.mem_univ _
                rcases Finset.mem_biUnion.mp hS_in with ⟨B, hBQ, hSB⟩
                exact he.2 (liftBlock B) (Finset.mem_image_of_mem _ hBQ)
                  ⟨Finset.mem_biUnion.mpr ⟨⟨S, hSP⟩, hSB, ht⟩,
                   Finset.mem_biUnion.mpr ⟨⟨S, hSP⟩, hSB, hh⟩⟩
              have he₁ := hsub_P e₁ (Finset.mem_coe.mp h₁)
              have he₂ := hsub_P e₂ (Finset.mem_coe.mp h₂)
              simp only [he₁, he₂, ↓reduceDIte] at hEq
              exact congrArg Subtype.val hEq
          have := hpart P' hP'
          rw [hP'_card] at this
          omega
        rcases @ih Vq Eq _ _ _ _ hDq_ne Dq k hDqL hDq_card hDq_part with ⟨Tq, hTq, hTq_disj⟩
        -- Step B: For each `S ∈ P`, `D.induce S` packs `k` disjoint spanning trees!
        have hpart_trees : ∀ S : Vq,
            ∃ Ts : Fin k → Finset {e : E // D.tail e ∈ S.1 ∧ D.head e ∈ S.1},
              (∀ i, (D.induce S.1).IsSpanningTree (Ts i)) ∧
              Pairwise (fun i j => Disjoint (Ts i) (Ts j)) := by
          intro S
          have hSne : Nonempty {v : V // v ∈ S.1} := by
            rcases hP.1 S.1 S.2 with ⟨v, hv⟩; exact ⟨⟨v, hv⟩⟩
          have hScard_lt : S.1.card < Fintype.card V := by
            have hex_other : ∃ T ∈ P, T ≠ S.1 := by
              by_contra hno; push Not at hno
              have hsub : P ⊆ {S.1} := fun T hT => Finset.mem_singleton.mpr (hno T hT)
              have := Finset.card_le_card hsub; simp at this; omega
            rcases hex_other with ⟨T, hTP, hTS⟩
            rcases hP.1 T hTP with ⟨w, hwT⟩
            have hwNotS : w ∉ S.1 := fun hwS => Finset.disjoint_left.mp (hP.2.1 hTP S.2 hTS) hwT hwS
            have hssub : S.1 ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun hEq => hwNotS (hEq.symm ▸ Finset.mem_univ w)⟩
            simpa using Finset.card_lt_card hssub
          have hS_le : Fintype.card {v : V // v ∈ S.1} +
              Fintype.card {e : E // D.tail e ∈ S.1 ∧ D.head e ∈ S.1} ≤ m := by
            rw [Fintype.card_coe]
            have hEsub : Fintype.card {e : E // D.tail e ∈ S.1 ∧ D.head e ∈ S.1} ≤ Fintype.card E :=
              Fintype.card_subtype_le _
            omega
          have hSL : (D.induce S.1).IsLoopless := fun a hEq =>
            hL a.1 (congrArg Subtype.val hEq)
          have hS_cond : ∀ Q : Finset (Finset {v : V // v ∈ S.1}), IsPartition Q →
              k * (Q.card - 1) ≤ (D.induce S.1).crossingCount Q := by
            intro Q hQ
            -- Refine `P` by replacing `S.1` with `Q.image (image Subtype.val)`!
            let Qlift : Finset (Finset V) := Q.image (fun B => B.image Subtype.val)
            have hQlift_sub : ∀ X ∈ Qlift, X ⊆ S.1 := by
              intro X hX; rcases Finset.mem_image.mp hX with ⟨B, _, rfl⟩
              intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
            have hdisj_PQ : Disjoint (P.erase S.1) Qlift := by
              rw [Finset.disjoint_left]
              intro X hXP hXQ
              have hXne : X.Nonempty := hP.1 X (Finset.mem_of_mem_erase hXP)
              rcases hXne with ⟨v, hvX⟩
              have hvS : v ∈ S.1 := hQlift_sub X hXQ hvX
              exact Finset.disjoint_left.mp
                (hP.2.1 (Finset.mem_of_mem_erase hXP) S.2 (Finset.ne_of_mem_erase hXP)) hvX hvS
            let P' : Finset (Finset V) := (P.erase S.1) ∪ Qlift
            have hP' : IsPartition P' := by
              refine ⟨?_, ?_, ?_⟩
              · intro X hX
                rcases Finset.mem_union.mp hX with hXP | hXQ
                · exact hP.1 X (Finset.mem_of_mem_erase hXP)
                · rcases Finset.mem_image.mp hXQ with ⟨B, hBQ, rfl⟩
                  rcases hQ.1 B hBQ with ⟨x, hxB⟩
                  exact ⟨x.1, Finset.mem_image_of_mem _ hxB⟩
              · intro X hX Y hY hneXY
                rcases Finset.mem_union.mp hX with hXP | hXQ <;>
                  rcases Finset.mem_union.mp hY with hYP | hYQ
                · exact hP.2.1 (Finset.mem_of_mem_erase hXP) (Finset.mem_of_mem_erase hYP) hneXY
                · exact Finset.disjoint_of_subset_right (hQlift_sub Y hYQ)
                    (hP.2.1 (Finset.mem_of_mem_erase hXP) S.2 (Finset.ne_of_mem_erase hXP))
                · exact Finset.disjoint_of_subset_left (hQlift_sub X hXQ)
                    (hP.2.1 S.2 (Finset.mem_of_mem_erase hYP) (Ne.symm (Finset.ne_of_mem_erase hYP)))
                · rcases Finset.mem_image.mp hXQ with ⟨B₁, hB₁, rfl⟩
                  rcases Finset.mem_image.mp hYQ with ⟨B₂, hB₂, rfl⟩
                  have hneB : B₁ ≠ B₂ := fun h => hneXY (by subst h; rfl)
                  change Disjoint (B₁.image Subtype.val) (B₂.image Subtype.val)
                  rw [Finset.disjoint_left]
                  intro v hv1 hv2
                  rcases Finset.mem_image.mp hv1 with ⟨x₁, hx₁, rfl⟩
                  rcases Finset.mem_image.mp hv2 with ⟨x₂, hx₂, hEq⟩
                  exact Finset.disjoint_left.mp (hQ.2.1 hB₁ hB₂ hneB) hx₁ (Subtype.ext hEq.symm ▸ hx₂)
              · ext v
                simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, P', Finset.mem_union]
                by_cases hvS : v ∈ S.1
                · have hx : (⟨v, hvS⟩ : {w : V // w ∈ S.1}) ∈ Q.biUnion id := by
                    rw [hQ.2.2]; exact Finset.mem_univ _
                  rcases Finset.mem_biUnion.mp hx with ⟨B, hBQ, hxB⟩
                  exact ⟨B.image Subtype.val, Or.inr (Finset.mem_image_of_mem _ hBQ),
                    Finset.mem_image_of_mem _ hxB⟩
                · have hvP : v ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ v
                  rcases Finset.mem_biUnion.mp hvP with ⟨T, hTP, hvT⟩
                  have hTS : T ≠ S.1 := fun h => hvS (h ▸ hvT)
                  exact ⟨T, Or.inl (Finset.mem_erase.mpr ⟨hTS, hTP⟩), hvT⟩
            have hQlift_card : Qlift.card = Q.card := by
              refine Finset.card_image_of_injective _ ?_
              intro B₁ B₂ hEq
              ext x
              have := congrArg (fun X => x.1 ∈ X) hEq
              simp only [Finset.mem_image] at this
              constructor
              · intro hx
                rcases this.mp ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
                exact Subtype.ext hyx ▸ hy
              · intro hx
                rcases this.mpr ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
                exact Subtype.ext hyx ▸ hy
            have hP'_card : P'.card = P.card - 1 + Q.card := by
              rw [Finset.card_union_of_disjoint hdisj_PQ, Finset.card_erase_of_mem S.2, hQlift_card]
            -- `D.crossingArcs P' = D.crossingArcs P ∪ ((D.induce S.1).crossingArcs Q).image Subtype.val`!
            have hcross_eq : D.crossingCount P' = D.crossingCount P + (D.induce S.1).crossingCount Q := by
              let S_cross : Finset E := ((D.induce S.1).crossingArcs Q).image Subtype.val
              have hdisj_c : Disjoint (D.crossingArcs P) S_cross := by
                rw [Finset.disjoint_left]
                intro e h1 h2
                rw [crossingArcs, Finset.mem_filter] at h1
                rcases Finset.mem_image.mp h2 with ⟨a, _, rfl⟩
                exact h1.2 S.1 S.2 a.2
              have hunion_c : D.crossingArcs P' = D.crossingArcs P ∪ S_cross := by
                ext e
                simp only [crossingArcs, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, S_cross, Finset.mem_image, P']
                constructor
                · intro h
                  by_cases heS : D.tail e ∈ S.1 ∧ D.head e ∈ S.1
                  · right
                    refine ⟨⟨e, heS⟩, ?_, rfl⟩
                    intro B hBQ ⟨htB, hhB⟩
                    exact h (B.image Subtype.val)
                      (Or.inr (Finset.mem_image_of_mem _ hBQ))
                      ⟨Finset.mem_image_of_mem _ htB, Finset.mem_image_of_mem _ hhB⟩
                  · left
                    intro T hTP ⟨htT, hhT⟩
                    have hTS : T ≠ S.1 := fun hEq => heS (hEq ▸ ⟨htT, hhT⟩)
                    exact h T (Or.inl (Finset.mem_erase.mpr ⟨hTS, hTP⟩)) ⟨htT, hhT⟩
                · rintro (hPcr | ⟨a, haQ, rfl⟩)
                  · intro X hX ⟨htX, hhX⟩
                    rcases hX with hXP | hXQ
                    · exact hPcr X (Finset.mem_of_mem_erase hXP) ⟨htX, hhX⟩
                    · exact hPcr S.1 S.2 ⟨hQlift_sub X hXQ htX, hQlift_sub X hXQ hhX⟩
                  · intro X hX ⟨htX, hhX⟩
                    rcases hX with hXP | hXQ
                    · exact Finset.disjoint_left.mp
                        (hP.2.1 (Finset.mem_of_mem_erase hXP) S.2 (Finset.ne_of_mem_erase hXP))
                        htX a.2.1
                    · rcases Finset.mem_image.mp hXQ with ⟨B, hBQ, rfl⟩
                      rcases Finset.mem_image.mp htX with ⟨x₁, hx₁, hx₁e⟩
                      rcases Finset.mem_image.mp hhX with ⟨x₂, hx₂, hx₂e⟩
                      have h1 : (⟨D.tail a.1, a.2.1⟩ : {v : V // v ∈ S.1}) ∈ B :=
                        (Subtype.ext hx₁e : x₁ = ⟨D.tail a.1, a.2.1⟩) ▸ hx₁
                      have h2 : (⟨D.head a.1, a.2.2⟩ : {v : V // v ∈ S.1}) ∈ B :=
                        (Subtype.ext hx₂e : x₂ = ⟨D.head a.1, a.2.2⟩) ▸ hx₂
                      exact haQ B hBQ ⟨h1, h2⟩
              unfold crossingCount
              rw [hunion_c, Finset.card_union_of_disjoint hdisj_c,
                  Finset.card_image_of_injective _ Subtype.val_injective]
            have hcond' := hpart P' hP'
            rw [hP'_card, hcross_eq, hP_tight] at hcond'
            have hQpos : 1 ≤ Q.card := by
              obtain ⟨x₀⟩ := hSne
              have hx : x₀ ∈ Q.biUnion id := by rw [hQ.2.2]; exact Finset.mem_univ x₀
              rcases Finset.mem_biUnion.mp hx with ⟨B, hBQ, _⟩
              exact Finset.card_pos.mpr ⟨B, hBQ⟩
            have hsub_eq : P.card - 1 + Q.card - 1 = (P.card - 1) + (Q.card - 1) := by omega
            rw [hsub_eq, Nat.mul_add] at hcond'
            omega
          exact @ih {v : V // v ∈ S.1} {e : E // D.tail e ∈ S.1 ∧ D.head e ∈ S.1}
            _ _ _ _ hSne (D.induce S.1) k hSL hS_le hS_cond
        -- Combine `Tq i` (crossing arcs) with `Ts S i` (internal arcs of each `S ∈ P`)!
        let Ts : ∀ S : Vq, Fin k → Finset {e : E // D.tail e ∈ S.1 ∧ D.head e ∈ S.1} :=
          fun S => (hpart_trees S).choose
        have hTs_tree : ∀ S i, (D.induce S.1).IsSpanningTree (Ts S i) :=
          fun S => (hpart_trees S).choose_spec.1
        have hTs_disj : ∀ S, Pairwise (fun i j => Disjoint (Ts S i) (Ts S j)) :=
          fun S => (hpart_trees S).choose_spec.2
        let T : Fin k → Finset E := fun i =>
          (Tq i).image Subtype.val ∪ Finset.univ.biUnion (fun S : Vq => (Ts S i).image Subtype.val)
        -- Disjointness between crossing arcs and internal arcs of distinct parts.
        have hdisj_cross_part : ∀ (i : Fin k) (S : Vq),
            Disjoint ((Tq i).image Subtype.val) ((Ts S i).image Subtype.val) := by
          intro i S
          rw [Finset.disjoint_left]
          intro e h1 h2
          rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hEq⟩
          exact (Finset.mem_filter.mp a.2).2 S.1 S.2 (hEq ▸ b.2)
        have hparts_disj : ∀ (i : Fin k) (S₁ S₂ : Vq), S₁ ≠ S₂ →
            Disjoint ((Ts S₁ i).image Subtype.val) ((Ts S₂ i).image Subtype.val) := by
          intro i S₁ S₂ hneS
          rw [Finset.disjoint_left]
          intro e h1 h2
          rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hEq⟩
          exact Finset.disjoint_left.mp (hP.2.1 S₁.2 S₂.2 (fun h => hneS (Subtype.ext h)))
            a.2.1 (hEq ▸ b.2.1)
        refine ⟨T, ?_, ?_⟩
        · intro i
          refine ⟨?_, ?_⟩
          · -- Weak connectivity of `T i`: connect within parts using `Ts S i`, across parts using `Tq i`!
            have hwithin_aux : ∀ (S : Vq) (x y : {w : V // w ∈ S.1}),
                (D.induce S.1).WeakReach (Ts S i) x y → D.WeakReach (T i) x.1 y.1 := by
              intro S x y hr
              induction hr with
              | refl => exact weakReach_refl D (T i) x.1
              | tail _ hstep ih' =>
                refine Relation.ReflTransGen.tail ih' ?_
                rcases hstep with ⟨a, ha, hdir⟩
                refine ⟨a.1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨S, Finset.mem_univ S, Finset.mem_image_of_mem _ ha⟩), ?_⟩
                rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
                · exact Or.inl ⟨congrArg Subtype.val ht, congrArg Subtype.val hh⟩
                · exact Or.inr ⟨congrArg Subtype.val ht, congrArg Subtype.val hh⟩
            have hwithin : ∀ (S : Vq) (u v : V) (hu : u ∈ S.1) (hv : v ∈ S.1),
                D.WeakReach (T i) u v :=
              fun S u v hu hv => hwithin_aux S ⟨u, hu⟩ ⟨v, hv⟩ ((hTs_tree S i).1 ⟨u, hu⟩ ⟨v, hv⟩)
            intro u v
            have hq_reach : Dq.WeakReach (Tq i) (partOf u) (partOf v) :=
              (hTq i).1 (partOf u) (partOf v)
            -- Induct on `hq_reach` to show every vertex in `S₁` reaches every vertex in `S₂`!
            have hpart_reach : ∀ S₁ S₂ : Vq, Dq.WeakReach (Tq i) S₁ S₂ →
                ∀ x ∈ S₁.1, ∀ y ∈ S₂.1, D.WeakReach (T i) x y := by
              intro S₁ S₂ hr
              induction hr with
              | refl => intro x hx y hy; exact hwithin S₁ x y hx hy
              | @tail B C _ hBC ih' =>
                intro x hx y hy
                rcases hBC with ⟨a, ha, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
                · have htB : D.tail a.1 ∈ B.1 := ht ▸ hmem_partOf (D.tail a.1)
                  have hhC : D.head a.1 ∈ C.1 := hh ▸ hmem_partOf (D.head a.1)
                  exact weakReach_trans (ih' x hx (D.tail a.1) htB)
                    (weakReach_trans (weakReach_of_mem (Finset.mem_union_left _
                      (Finset.mem_image_of_mem _ ha))) (hwithin C (D.head a.1) y hhC hy))
                · have hhB : D.head a.1 ∈ B.1 := hh ▸ hmem_partOf (D.head a.1)
                  have htC : D.tail a.1 ∈ C.1 := ht ▸ hmem_partOf (D.tail a.1)
                  exact weakReach_trans (ih' x hx (D.head a.1) hhB)
                    (weakReach_trans (weakReach_symm (weakReach_of_mem (Finset.mem_union_left _
                      (Finset.mem_image_of_mem _ ha)))) (hwithin C (D.tail a.1) y htC hy))
            exact hpart_reach (partOf u) (partOf v) hq_reach u (hmem_partOf u) v (hmem_partOf v)
          · -- Card of `T i`: `(P.card - 1) + ∑_{S ∈ P} (S.card - 1) = Fintype.card V - 1`!
            have hdisj_u : Disjoint ((Tq i).image Subtype.val)
                (Finset.univ.biUnion (fun S : Vq => (Ts S i).image Subtype.val)) := by
              rw [Finset.disjoint_biUnion_right]
              intro S _
              exact hdisj_cross_part i S
            dsimp only [T]
            rw [Finset.card_union_of_disjoint hdisj_u,
                Finset.card_image_of_injective _ Subtype.val_injective,
                Finset.card_biUnion (by intro S₁ _ S₂ _ hne; exact hparts_disj i S₁ S₂ hne)]
            have hsum_ts : ∑ S : Vq, ((Ts S i).image Subtype.val).card + P.card = Fintype.card V := by
              have h1 : ∑ S : Vq, (((Ts S i).image Subtype.val).card + 1) =
                  ∑ S : Vq, S.1.card := by
                apply Finset.sum_congr rfl
                intro S _
                rw [Finset.card_image_of_injective _ Subtype.val_injective]
                have := (hTs_tree S i).2
                rwa [Fintype.card_coe] at this
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_univ, Fintype.card_coe] at h1
              have h2 : ∑ S : Vq, S.1.card = ∑ S ∈ P, S.card :=
                Finset.sum_coe_sort P (fun S => S.card)
              rw [h2, sum_card_partition hP] at h1
              exact h1
            have hTq_card := (hTq i).2
            rw [Fintype.card_coe] at hTq_card
            omega
        · -- Pairwise disjointness of `T i` and `T j` (`i ≠ j`)!
          intro i j hij
          rw [Finset.disjoint_left]
          intro e hi hj
          dsimp only [T] at hi hj
          rcases Finset.mem_union.mp hi with hi1 | hi2 <;>
            rcases Finset.mem_union.mp hj with hj1 | hj2
          · rcases Finset.mem_image.mp hi1 with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hj1 with ⟨b, hb, hEq⟩
            exact Finset.disjoint_left.mp (hTq_disj hij) ha (Subtype.ext hEq.symm ▸ hb)
          · rcases Finset.mem_biUnion.mp hj2 with ⟨S, _, hS⟩
            rcases Finset.mem_image.mp hi1 with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hS with ⟨b, _, hEq⟩
            exact (Finset.mem_filter.mp a.2).2 S.1 S.2 (hEq ▸ b.2)
          · rcases Finset.mem_biUnion.mp hi2 with ⟨S, _, hS⟩
            rcases Finset.mem_image.mp hS with ⟨b, _, rfl⟩
            rcases Finset.mem_image.mp hj1 with ⟨a, _, hEq⟩
            exact (Finset.mem_filter.mp a.2).2 S.1 S.2 (hEq.symm ▸ b.2)
          · rcases Finset.mem_biUnion.mp hi2 with ⟨S₁, _, hS₁⟩
            rcases Finset.mem_biUnion.mp hj2 with ⟨S₂, _, hS₂⟩
            rcases Finset.mem_image.mp hS₁ with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hS₂ with ⟨b, hb, hEq⟩
            have hSS : S₁ = S₂ := by
              apply Subtype.ext
              by_contra hneS
              exact Finset.disjoint_left.mp (hP.2.1 S₁.2 S₂.2 hneS) a.2.1 (hEq ▸ b.2.1)
            subst hSS
            exact Finset.disjoint_left.mp (hTs_disj S₁ hij) ha (Subtype.ext hEq.symm ▸ hb)

/-- Tutte-Nash-Williams theorem: a finite nonempty multigraph `D` packs `k` pairwise
edge-disjoint spanning trees if every partition `P` of `V` has `e_G(P) ≥ k (|P| - 1)`. -/
theorem thm_tutte_nash_williams [Nonempty V] (D : Digraph V E) (k : ℕ)
    (hpart : ∀ P : Finset (Finset V), IsPartition P → k * (P.card - 1) ≤ D.crossingCount P) :
    ∃ T : Fin k → Finset E,
      (∀ i, D.IsSpanningTree (T i)) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) := by
  have hpart' : ∀ P : Finset (Finset V), IsPartition P →
      k * (P.card - 1) ≤ D.delLoops.crossingCount P := by
    intro P hP
    rw [D.crossingCount_delLoops hP]
    exact hpart P hP
  rcases tuttenash_aux (Fintype.card V + Fintype.card {e : E // D.tail e ≠ D.head e})
      D.delLoops k D.delLoops_isLoopless le_rfl hpart' with ⟨T', hT', hdisj'⟩
  refine ⟨fun i => (T' i).image Subtype.val, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · intro u v
      have h := (hT' i).1 u v
      induction h with
      | refl => exact weakReach_refl D _ u
      | tail _ hstep ih' =>
        rcases hstep with ⟨a, ha, hdir⟩
        exact Relation.ReflTransGen.tail ih' ⟨a.1, Finset.mem_image_of_mem _ ha, hdir⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact (hT' i).2
  · intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hdisj' hij) ha (Subtype.ext hEq.symm ▸ hb)

end MultiRootBranchings

end Digraph

end WoodallStrictQuarter
