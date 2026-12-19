module

public import WoodallStrictQuarter.TreePeeling
public import WoodallStrictQuarter.DualityUncrossing

@[expose] public section

namespace WoodallStrictQuarter

open Digraph

/-!
# Cuts, Reductions, and the Asymmetric Local Interface (Sections 2.2-2.4 & 3)

This module formalizes:
- Lemma 2.2 (`lem_mixed2_level_identity`, `lem_mixed2_contraction`): mixed 2-edge-cut
  contraction `z' = z + q * 1_S` and exact level-set color preservation.
- Minimal nontrivial 3-edge shore `Q` and inherited inequalities `(2.1)` and `(2.2)`
  (`lem_minimal_three_shore`).
- Asymmetric local coloring predicate `(2.3)` (`IsAsymColoring`) and Lemma 2.3
  (`lem_asymmetric_extension`): exit naming and fill-and-empty lifting under all coincidences.
- Lemma 2.4 (`lem_local_contract`): persistence and lifting under local mixed-2-edge-cut
  contractions avoiding `h`.
- Local root sets `(3.1)`, Demand Table `(3.2)`, local bipartition-to-coloring reduction
  (`lem_local_split_to_asymColoring`), and Proposition 3.3 (`prop_row_facts`).
-/

section MixedTwoCut

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Concrete contraction map identifying `head e` with `tail e` (so vertex count drops by 1). -/
def contractEdgeMap {D : Digraph V E} {e : E} (hne : D.tail e ≠ D.head e) (v : V) :
    {w : V // w ≠ D.head e} :=
  if h : v = D.head e then ⟨D.tail e, hne⟩ else ⟨v, h⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma contractEdgeMap_surjective {D : Digraph V E} {e : E} (hne : D.tail e ≠ D.head e) :
    Function.Surjective (contractEdgeMap (D := D) hne) := by
  intro w
  refine ⟨w.1, ?_⟩
  simp [contractEdgeMap, w.2]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma contractEdgeMap_eq_iff {D : Digraph V E} {e : E} (hne : D.tail e ≠ D.head e) (u v : V) :
    contractEdgeMap (D := D) hne u = contractEdgeMap (D := D) hne v ↔
      u = v ∨ (u = D.tail e ∧ v = D.head e) ∨ (u = D.head e ∧ v = D.tail e) := by
  unfold contractEdgeMap
  by_cases hu : u = D.head e <;> by_cases hv : v = D.head e
  · subst hu; subst hv; simp
  · subst hu; simp [hv, Ne.symm hv, hne.symm, eq_comm]
  · subst hv; simp [hu, hne, eq_comm]
  · simp [hu, hv, Subtype.mk.injEq]

/-- Lemma 2.2 (Core level-set color identity for mixed 2-edge-cut contraction):
if `S` is a shore with `inArcs S = {e}` and `outArcs S = {f}`, and `D' = (D/e).delLoops`
carries an arc coloring `col' : E' → Fin k` (`k ≥ 1`), extending `col'` to `col : E → Fin k`
by giving `e` the color of `f` (when `f` survives) yields, for every ideal shore `I` of `D`,
a potential `z̄ : V' → ℕ` with values in `{0, 1, 2}` such that:
- `z̄ (q v) = (if v ∈ I then 1 else 0) + (if e ∈ D.outArcs I ∧ v ∈ S then 1 else 0)` for all `v`,
- the upper level sets `L₁ = {z̄ ≥ 1}` and `L₂ = {z̄ ≥ 2}` have `D'.inDeg = 0`,
- for every color `c : Fin k`, the number of `c`-colored arcs in `D.outArcs I` equals the sum
  of the numbers of `c`-colored arcs in `D'.outArcs L₁` and `D'.outArcs L₂`. -/
theorem lem_mixed2_level_identity {D : Digraph V E} {S : Finset V} {e f : E}
    (hin : D.inArcs S = {e}) (hout : D.outArcs S = {f})
    {k : ℕ} (hk : 1 ≤ k)
    (hne : D.tail e ≠ D.head e)
    (col' : {a : E // contractEdgeMap (D := D) hne (D.tail a) ≠
      contractEdgeMap (D := D) hne (D.head a)} → Fin k) :
    let q := contractEdgeMap (D := D) hne
    let D' := (D.contractMap q).delLoops
    ∃ col : E → Fin k,
      ∀ I : Finset V, D.IsIdealShore I →
        let qv : ℕ := if e ∈ D.outArcs I then 1 else 0
        ∃ zbar : {w : V // w ≠ D.head e} → ℕ,
          (∀ v : V, zbar (q v) = (if v ∈ I then 1 else 0) + (if v ∈ S then qv else 0)) ∧
          let L₁ := Finset.univ.filter fun w => 1 ≤ zbar w
          let L₂ := Finset.univ.filter fun w => 2 ≤ zbar w
          D'.inDeg L₁ = 0 ∧ D'.inDeg L₂ = 0 ∧
          (∀ c : Fin k,
            ((D.outArcs I).filter fun a => col a = c).card =
            ((D'.outArcs L₁).filter fun a => col' a = c).card +
            ((D'.outArcs L₂).filter fun a => col' a = c).card) := by
  classical
  let q := contractEdgeMap (D := D) hne
  let D' := (D.contractMap q).delLoops
  have he_in : e ∈ D.inArcs S := by rw [hin]; exact Finset.mem_singleton_self e
  have hf_out : f ∈ D.outArcs S := by rw [hout]; exact Finset.mem_singleton_self f
  have he_t : D.tail e ∉ S := (Finset.mem_filter.mp he_in).2.1
  have he_h : D.head e ∈ S := (Finset.mem_filter.mp he_in).2.2
  have hf_t : D.tail f ∈ S := (Finset.mem_filter.mp hf_out).2.1
  have hf_h : D.head f ∉ S := (Finset.mem_filter.mp hf_out).2.2
  have hef_ne : e ≠ f := fun h => he_t (h ▸ hf_t)
  -- Define the extended coloring `col : E → Fin k`.
  let col : E → Fin k := fun a =>
    if ha : q (D.tail a) ≠ q (D.head a) then col' ⟨a, ha⟩
    else if a = e then
      if hf : q (D.tail f) ≠ q (D.head f) then col' ⟨f, hf⟩ else ⟨0, hk⟩
    else ⟨0, hk⟩
  refine ⟨col, ?_⟩
  intro I hI
  let qv : ℕ := if e ∈ D.outArcs I then 1 else 0
  let z : V → ℕ := fun v => if v ∈ I then 1 else 0
  let z' : V → ℕ := fun v => z v + if v ∈ S then qv else 0
  -- Verify `z' (D.tail e) = z' (D.head e)` so `z'` descends along `q`.
  have hze : z' (D.tail e) = z' (D.head e) := by
    dsimp only [z', z, qv]
    by_cases heout : e ∈ D.outArcs I
    · have htI : D.tail e ∈ I := (Finset.mem_filter.mp heout).2.1
      have hhI : D.head e ∉ I := (Finset.mem_filter.mp heout).2.2
      simp [heout, htI, hhI, he_t, he_h]
    · have hsame : D.tail e ∈ I ↔ D.head e ∈ I := by
        constructor <;> intro h
        · by_contra hnh; exact heout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hnh⟩)
        · by_contra hnt
          have : e ∈ D.inArcs I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt, h⟩
          have hpos : 0 < D.inDeg I := Finset.card_pos.mpr ⟨e, this⟩
          have := hI.2; omega
      simp only [heout, ↓reduceIte, he_t, he_h]
      by_cases htI : D.tail e ∈ I <;> simp [htI, hsame.mp, mt hsame.mpr]
  let zbar : {w : V // w ≠ D.head e} → ℕ := fun w => z' w.1
  have hzbar_eq : ∀ v : V, zbar (q v) = (if v ∈ I then 1 else 0) + (if v ∈ S then qv else 0) := by
    intro v
    by_cases hv : v = D.head e
    · subst hv
      simp only [zbar, q, contractEdgeMap, ↓reduceDIte]
      exact hze
    · simp only [zbar, q, contractEdgeMap, hv, ↓reduceDIte]
      rfl
  refine ⟨zbar, hzbar_eq, ?_⟩
  -- For every arc `a : E`, `z (D.head a) ≤ z (D.tail a)` since `I` is an ideal.
  have hz_mono : ∀ a : E, z (D.head a) ≤ z (D.tail a) := by
    intro a
    dsimp only [z]
    by_cases ht : D.tail a ∈ I <;> by_cases hh : D.head a ∈ I
    · simp [ht, hh]
    · simp [ht, hh]
    · exfalso
      have : a ∈ D.inArcs I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩
      have hpos : 0 < D.inDeg I := Finset.card_pos.mpr ⟨a, this⟩
      have := hI.2; omega
    · simp [ht, hh]
  -- Exact arc difference relation for `z'`:
  -- `a = e`: `z' (tail e) = z' (head e)`,
  -- `a = f`: `z' (tail f) - z' (head f) = (z (tail f) - z (head f)) + qv`,
  -- `a ∉ {e, f}`: `z' (tail a) - z' (head a) = z (tail a) - z (head a)`.
  have hz'_mono : ∀ a : E, z' (D.head a) ≤ z' (D.tail a) := by
    intro a
    by_cases hae : a = e
    · subst hae; exact le_of_eq hze.symm
    · by_cases haf : a = f
      · subst haf; dsimp only [z']; simp only [hf_t, hf_h, ↓reduceIte]; have := hz_mono a; omega
      · have hsameS : D.tail a ∈ S ↔ D.head a ∈ S := by
          constructor <;> intro h
          · by_contra hnh
            have : a ∈ D.outArcs S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hnh⟩
            rw [hout, Finset.mem_singleton] at this; exact haf this
          · by_contra hnt
            have : a ∈ D.inArcs S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt, h⟩
            rw [hin, Finset.mem_singleton] at this; exact hae this
        dsimp only [z']
        have := hz_mono a
        by_cases htS : D.tail a ∈ S
        · simp [htS, hsameS.mp htS]; omega
        · simp [htS, mt hsameS.mpr htS]; omega
  -- Hence `L₁` and `L₂` both have `D'.inDeg = 0`.
  let L₁ := Finset.univ.filter fun w : {w : V // w ≠ D.head e} => 1 ≤ zbar w
  let L₂ := Finset.univ.filter fun w : {w : V // w ≠ D.head e} => 2 ≤ zbar w
  have hin_level : ∀ m : ℕ, D'.inDeg (Finset.univ.filter fun w => m ≤ zbar w) = 0 := by
    intro m
    rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [Digraph.inArcs, Finset.mem_filter] at ha
    have hnt : ¬ m ≤ zbar (q (D.tail a.1)) := fun h =>
      ha.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hh : m ≤ zbar (q (D.head a.1)) := (Finset.mem_filter.mp ha.2.2).2
    rw [hzbar_eq (D.tail a.1)] at hnt
    rw [hzbar_eq (D.head a.1)] at hh
    have hmono := hz'_mono a.1
    dsimp only [z', z] at hmono
    omega
  refine ⟨hin_level 1, hin_level 2, ?_⟩
  -- For any arc `a : E` with `q (D.tail a) = q (D.head a)` (a deleted loop), either `a = e`
  -- or `z (D.tail a) = z (D.head a)` (so `a ∉ D.outArcs I`!), and if `f` is deleted then `qv = 0`!
  have hloop_not_out : ∀ a : E, q (D.tail a) = q (D.head a) → a ≠ e → a ∉ D.outArcs I := by
    intro a hloop hne_e houtI
    have htI : D.tail a ∈ I := (Finset.mem_filter.mp houtI).2.1
    have hhI : D.head a ∉ I := (Finset.mem_filter.mp houtI).2.2
    rw [contractEdgeMap_eq_iff] at hloop
    rcases hloop with hth | ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact hhI (hth ▸ htI)
    · -- `tail a = tail e ∉ S` and `head a = head e ∈ S`, so `a ∈ D.inArcs S = {e}`!
      have : a ∈ D.inArcs S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ he_t, hh ▸ he_h⟩
      rw [hin, Finset.mem_singleton] at this; exact hne_e this
    · -- `tail a = head e` and `head a = tail e`: then `head e ∈ I` and `tail e ∉ I`, so `e ∈ D.inArcs I`, impossible!
      have : e ∈ D.inArcs I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh ▸ hhI, ht ▸ htI⟩
      have hpos : 0 < D.inDeg I := Finset.card_pos.mpr ⟨e, this⟩
      have := hI.2; omega
  have hf_del_qv0 : q (D.tail f) = q (D.head f) → e ∉ D.outArcs I := by
    intro hf_loop he_out
    have htI : D.tail e ∈ I := (Finset.mem_filter.mp he_out).2.1
    have hhI : D.head e ∉ I := (Finset.mem_filter.mp he_out).2.2
    rw [contractEdgeMap_eq_iff] at hf_loop
    rcases hf_loop with hth | ⟨ht, _⟩ | ⟨ht, hh⟩
    · exact hf_h (hth ▸ hf_t)
    · exact he_t (ht ▸ hf_t)
    · -- `tail f = head e ∉ I` and `head f = tail e ∈ I`, so `f ∈ D.inArcs I`, contradiction!
      have : f ∈ D.inArcs I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ hhI, hh ▸ htI⟩
      have hpos : 0 < D.inDeg I := Finset.card_pos.mpr ⟨f, this⟩
      have := hI.2; omega
  -- Exact color-count identity for every `c : Fin k` via indicator sums over `E`!
  intro c
  have h_lhs : ((D.outArcs I).filter fun a => col a = c).card =
      ∑ a : E, if a ∈ D.outArcs I ∧ col a = c then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    symm
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun a : E => a ∈ D.outArcs I ∧ col a = c) =
        (D.outArcs I).filter (fun a => col a = c) := by
      ext a; simp
    rw [hflt, Finset.sum_filter]
  have h_level_sum : ∀ L : Finset {w : V // w ≠ D.head e},
      ((D'.outArcs L).filter fun a => col' a = c).card =
      ∑ a : E, if h : q (D.tail a) ≠ q (D.head a) then
        if (q (D.tail a) ∈ L ∧ q (D.head a) ∉ L) ∧ col' ⟨a, h⟩ = c then 1 else 0 else 0 := by
    intro L
    have hflt : (D'.outArcs L).filter (fun a => col' a = c) =
        Finset.univ.filter (fun a : {a : E // q (D.tail a) ≠ q (D.head a)} =>
          (q (D.tail a.1) ∈ L ∧ q (D.head a.1) ∉ L) ∧ col' a = c) := by
      ext a
      simp [D', Digraph.outArcs, Digraph.delLoops, Digraph.contractMap]
      intro _ _ _; exact Finset.mem_univ a
    rw [hflt, Finset.card_eq_sum_ones, Finset.sum_filter]
    symm
    calc ∑ a : E, (if h : q (D.tail a) ≠ q (D.head a) then
            if (q (D.tail a) ∈ L ∧ q (D.head a) ∉ L) ∧ col' ⟨a, h⟩ = c then 1 else 0 else 0)
        = ∑ a ∈ Finset.univ.filter (fun a : E => q (D.tail a) ≠ q (D.head a)),
            (if h : q (D.tail a) ≠ q (D.head a) then
              if (q (D.tail a) ∈ L ∧ q (D.head a) ∉ L) ∧ col' ⟨a, h⟩ = c then 1 else 0 else 0) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
          have hq : ¬ q (D.tail a) ≠ q (D.head a) := fun h =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hq]
      _ = ∑ a : {a : E // q (D.tail a) ≠ q (D.head a)},
            if (q (D.tail a.1) ∈ L ∧ q (D.head a.1) ∉ L) ∧ col' a = c then 1 else 0 := by
          refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro a _; exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
          · intro a ha
            have h := (Finset.mem_filter.mp ha).2
            simp [h]
  have hlevel_step : ∀ x y s : ℕ, x ≤ 1 → y ≤ x → s ≤ 1 →
      (if x = 1 ∧ y = 0 then 1 else 0) =
      (if 1 ≤ x + s ∧ ¬ 1 ≤ y + s then 1 else 0) +
      (if 2 ≤ x + s ∧ ¬ 2 ≤ y + s then 1 else 0) := by
    intro x y s hx hy hs; split_ifs <;> omega
  have hlevel_ef : ∀ x y q' : ℕ, x ≤ 1 → y ≤ x → q' ≤ 1 →
      q' + (if x = 1 ∧ y = 0 then 1 else 0) =
      (if 1 ≤ x + q' ∧ ¬ 1 ≤ y then 1 else 0) +
      (if 2 ≤ x + q' ∧ ¬ 2 ≤ y then 1 else 0) := by
    intro x y q' hx hy hq'; split_ifs <;> omega
  rw [h_lhs, h_level_sum L₁, h_level_sum L₂, ← Finset.sum_add_distrib]
  -- Split the sum over `E` into `{e, f}` and `E \ {e, f}`!
  have hpair_sub : ({e, f} : Finset E) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hpair_sub, ← Finset.sum_sdiff hpair_sub]
  congr 1
  · -- For `a ∉ {e, f}`, the LHS and RHS terms match pointwise!
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_ne_e : a ≠ e := fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ Finset.mem_insert_self _ _)
    have ha_ne_f : a ≠ f := fun h =>
      (Finset.mem_sdiff.mp ha).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsameS : D.tail a ∈ S ↔ D.head a ∈ S := by
      constructor <;> intro h
      · by_contra hnh
        have : a ∈ D.outArcs S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hnh⟩
        rw [hout, Finset.mem_singleton] at this; exact ha_ne_f this
      · by_contra hnt
        have : a ∈ D.inArcs S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt, h⟩
        rw [hin, Finset.mem_singleton] at this; exact ha_ne_e this
    by_cases hqa : q (D.tail a) ≠ q (D.head a)
    · have hcol_a : col a = col' ⟨a, hqa⟩ := by dsimp only [col]; simp [hqa]
      by_cases hc : col' ⟨a, hqa⟩ = c
      · have hzt := hzbar_eq (D.tail a)
        have hzh := hzbar_eq (D.head a)
        have hs_eq : (if D.head a ∈ S then qv else 0) = (if D.tail a ∈ S then qv else 0) :=
          if_congr hsameS.symm rfl rfl
        have hx1 : z (D.tail a) ≤ 1 := by dsimp only [z]; split_ifs <;> omega
        have hyx : z (D.head a) ≤ z (D.tail a) := hz_mono a
        have hs1 : (if D.tail a ∈ S then qv else 0) ≤ 1 := by dsimp only [qv]; split_ifs <;> omega
        have hstep := hlevel_step (z (D.tail a)) (z (D.head a)) (if D.tail a ∈ S then qv else 0) hx1 hyx hs1
        have hout_iff : a ∈ D.outArcs I ↔ z (D.tail a) = 1 ∧ z (D.head a) = 0 := by
          simp only [Digraph.outArcs, Finset.mem_filter, Finset.mem_univ, true_and, z]
          by_cases ht : D.tail a ∈ I <;> by_cases hh : D.head a ∈ I <;> simp [ht, hh]
        dsimp only [L₁, L₂]
        simp only [hcol_a, hc, and_true, Finset.mem_filter, Finset.mem_univ,
          true_and, hzt, hzh, hs_eq, hout_iff]
        rw [dite_eq_left hqa, dite_eq_left hqa]
        exact hstep
      · simp only [hcol_a, hc, and_false, ↓reduceIte]
        rw [dite_eq_left hqa]
    · push Not at hqa
      have hnot_out := hloop_not_out a hqa ha_ne_e
      simp [hqa, hnot_out]
  · -- On `{e, f}`, `e` and `f` together match `f` across `L₁` and `L₂`!
    rw [Finset.sum_pair hef_ne, Finset.sum_pair hef_ne]
    have hqe : q (D.tail e) = q (D.head e) := by
      rw [contractEdgeMap_eq_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hne_qe : ¬ q (D.tail e) ≠ q (D.head e) := not_not.mpr hqe
    simp only [hne_qe, ↓reduceDIte, zero_add]
    by_cases hqf : q (D.tail f) ≠ q (D.head f)
    · have hcol_e : col e = col' ⟨f, hqf⟩ := by dsimp only [col]; simp [hne_qe, hqf]
      have hcol_f : col f = col' ⟨f, hqf⟩ := by dsimp only [col]; simp [hqf]
      by_cases hc : col' ⟨f, hqf⟩ = c
      · have hzt := hzbar_eq (D.tail f)
        have hzh := hzbar_eq (D.head f)
        have hx1 : z (D.tail f) ≤ 1 := by dsimp only [z]; split_ifs <;> omega
        have hyx : z (D.head f) ≤ z (D.tail f) := hz_mono f
        have hqv1 : qv ≤ 1 := by dsimp only [qv]; split_ifs <;> omega
        have hstep := hlevel_ef (z (D.tail f)) (z (D.head f)) qv hx1 hyx hqv1
        have hout_f : f ∈ D.outArcs I ↔ z (D.tail f) = 1 ∧ z (D.head f) = 0 := by
          simp only [Digraph.outArcs, Finset.mem_filter, Finset.mem_univ, true_and, z]
          by_cases ht : D.tail f ∈ I <;> by_cases hh : D.head f ∈ I <;> simp [ht, hh]
        dsimp only [L₁, L₂]
        simp only [hcol_e, hcol_f, hc, and_true, Finset.mem_filter,
          Finset.mem_univ, true_and, hzt, hzh, hf_t, hf_h, ↓reduceIte, add_zero, hout_f]
        rw [dite_eq_left hqf, dite_eq_left hqf]
        simpa only [qv, z] using hstep
      · simp only [hcol_e, hcol_f, hc, and_false, ↓reduceIte, add_zero]
        rw [dite_eq_left hqf]
    · push Not at hqf
      have hne_qf : ¬ q (D.tail f) ≠ q (D.head f) := not_not.mpr hqf
      have he_not := hf_del_qv0 hqf
      have hf_not := hloop_not_out f hqf hef_ne.symm
      simp [hne_qf, he_not, hf_not]

/-- Lemma 2.2 (Global consequence): if `D` has a mixed 2-edge cut `S` (`inDeg S = 1, outDeg S = 1`)
and the contracted digraph `D' = (D/e).delLoops` admits a valid `k`-dijoin coloring (`k ≥ 1`),
then `D` admits a valid `k`-dijoin coloring. -/
theorem lem_mixed2_contraction {D : Digraph V E} {S : Finset V} {e f : E}
    (hin : D.inArcs S = {e}) (hout : D.outArcs S = {f})
    {k : ℕ} (hk : 1 ≤ k) (hne : D.tail e ≠ D.head e)
    (col' : {a : E // contractEdgeMap (D := D) hne (D.tail a) ≠
      contractEdgeMap (D := D) hne (D.head a)} → Fin k)
    (hcol' : ((D.contractMap (contractEdgeMap (D := D) hne)).delLoops).IsDijoinColoring k col') :
    ∃ col : E → Fin k, D.IsDijoinColoring k col := by
  rcases lem_mixed2_level_identity hin hout hk hne col' with ⟨col, hId⟩
  refine ⟨col, ?_⟩
  intro I hI c
  rcases hId I hI.1 with ⟨zbar, _, hL1_in, hL2_in, hcounts⟩
  let q := contractEdgeMap (D := D) hne
  let D' := (D.contractMap q).delLoops
  let L₁ := Finset.univ.filter fun w => 1 ≤ zbar w
  let L₂ := Finset.univ.filter fun w => 2 ≤ zbar w
  -- Since `I` is a dicut shore, `D.outArcs I` is nonempty, so summing over all colors `c'` shows
  -- at least one of `D'.outArcs L₁` or `D'.outArcs L₂` is nonempty!
  have hne_L : (D'.outArcs L₁).Nonempty ∨ (D'.outArcs L₂).Nonempty := by
    rcases Finset.card_pos.mp hI.2 with ⟨a₀, ha₀⟩
    have hpos : 0 < ((D.outArcs I).filter fun a => col a = col a₀).card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
    rw [hcounts (col a₀)] at hpos
    change 0 < ((D'.outArcs L₁).filter fun a => col' a = col a₀).card +
        ((D'.outArcs L₂).filter fun a => col' a = col a₀).card at hpos
    by_cases h1 : 0 < ((D'.outArcs L₁).filter fun a => col' a = col a₀).card
    · left; rcases Finset.card_pos.mp h1 with ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).1⟩
    · right
      have h2 : 0 < ((D'.outArcs L₂).filter fun a => col' a = col a₀).card := by omega
      rcases Finset.card_pos.mp h2 with ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).1⟩
  have hshore_of_out : ∀ L : Finset {w : V // w ≠ D.head e},
      (D'.outArcs L).Nonempty → D'.inDeg L = 0 → D'.IsDicutShore L := by
    intro L ⟨a, ha⟩ hin0
    have ha' := Finset.mem_filter.mp ha
    refine ⟨⟨isShore_iff.mpr ⟨⟨D'.tail a, ha'.2.1⟩, ⟨D'.head a, Finset.mem_compl.mpr ha'.2.2⟩⟩, hin0⟩,
      Finset.card_pos.mpr ⟨a, ha⟩⟩
  have hpos_c : 0 < ((D.outArcs I).filter fun a => col a = c).card := by
    rw [hcounts c]
    change 0 < ((D'.outArcs L₁).filter fun a => col' a = c).card +
        ((D'.outArcs L₂).filter fun a => col' a = c).card
    rcases hne_L with h1 | h2
    · rcases hcol' L₁ (hshore_of_out L₁ h1 hL1_in) c with ⟨a, ha, hac⟩
      rw [D'.cut_eq_outArcs_of_inDeg_zero hL1_in] at ha
      have : 0 < ((D'.outArcs L₁).filter fun a => col' a = c).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hac⟩⟩
      omega
    · rcases hcol' L₂ (hshore_of_out L₂ h2 hL2_in) c with ⟨a, ha, hac⟩
      rw [D'.cut_eq_outArcs_of_inDeg_zero hL2_in] at ha
      have : 0 < ((D'.outArcs L₂).filter fun a => col' a = c).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hac⟩⟩
      omega
  rcases Finset.card_pos.mp hpos_c with ⟨a, ha⟩
  rcases Finset.mem_filter.mp ha with ⟨ha_out, hac⟩
  exact ⟨a, by rw [D.cut_eq_outArcs_of_inDeg_zero hI.1.2]; exact ha_out, hac⟩

end MixedTwoCut

/-! ### Minimal three-edge shore and inherited inequalities `(2.1)` and `(2.2)` -/

section MinimalShore

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Inherited inequalities `(2.1)` and `(2.2)` on an inclusion-minimal nontrivial 3-edge shore `Q`
with 1 entering arc `e_h` (`h = head e_h`) and 2 leaving arcs `e_x, e_y` (`x = tail e_x, y = tail e_y`). -/
theorem lem_minimal_three_shore {D : Digraph V E} {t : ℕ}
    (h3ec : D.IsEdgeConnected 3)
    (htau : ∀ U : Finset V, D.IsDicutShore U → t ≤ D.cutDeg U)
    {Q : Finset V} (hQ_nontriv : IsNontrivialShore Q)
    (hQ_min : ∀ Z : Finset V, IsNontrivialShore Z → Z ⊂ Q → 4 ≤ D.cutDeg Z)
    {e_h e_x e_y : E} (hne_xy : e_x ≠ e_y)
    (hinQ : D.inArcs Q = {e_h}) (houtQ : D.outArcs Q = {e_x, e_y}) :
    let hQ : D.head e_h ∈ Q := (Finset.mem_filter.mp (hinQ ▸ Finset.mem_singleton_self e_h)).2.2
    let xQ : D.tail e_x ∈ Q := (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_self e_x {e_y})).2.1
    let yQ : D.tail e_y ∈ Q := (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e_y))).2.1
    IsLocalShore (D.induce Q) ⟨D.head e_h, hQ⟩ ⟨D.tail e_x, xQ⟩ ⟨D.tail e_y, yQ⟩ t := by
  intro hQ xQ yQ
  let L := D.induce Q
  let h : ↥Q := ⟨D.head e_h, hQ⟩
  let x : ↥Q := ⟨D.tail e_x, xQ⟩
  let y : ↥Q := ⟨D.tail e_y, yQ⟩
  have he_h_t : D.tail e_h ∉ Q := (Finset.mem_filter.mp (hinQ ▸ Finset.mem_singleton_self e_h)).2.1
  have he_x_h : D.head e_x ∉ Q :=
    (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_self e_x {e_y})).2.2
  have he_y_h : D.head e_y ∉ Q :=
    (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e_y))).2.2
  have hne_hx : e_h ≠ e_x := fun hEq => he_h_t (hEq ▸ xQ)
  have hne_hy : e_h ≠ e_y := fun hEq => he_h_t (hEq ▸ yQ)
  -- Lift a subset `Z ⊆ ↥Q` to `Z_V = Z.image Subtype.val ⊆ Q`.
  let liftZ : Finset ↥Q → Finset V := fun Z => Z.image Subtype.val
  have hlift_sub : ∀ Z : Finset ↥Q, liftZ Z ⊆ Q := by
    intro Z v hv; rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩; exact a.2
  have hlift_mem : ∀ (Z : Finset ↥Q) (a : ↥Q), a.1 ∈ liftZ Z ↔ a ∈ Z := by
    intro Z a
    simp only [liftZ, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, hEq⟩; exact Subtype.ext hEq ▸ hb
    · intro ha; exact ⟨a, ha, rfl⟩
  have hlift_card : ∀ Z : Finset ↥Q, (liftZ Z).card = Z.card :=
    fun Z => Finset.card_image_of_injective Z Subtype.val_injective
  -- Decompose `D.cut (liftZ Z)` into internal cut arcs (bijective with `L.cut Z`) and external arcs ⊆ `{e_h, e_x, e_y}`.
  have hcut_eq : ∀ Z : Finset ↥Q, D.cutDeg (liftZ Z) = L.cutDeg Z + extInc h x y Z := by
    intro Z
    let cutInt : Finset E := (L.cut Z).image Subtype.val
    let cutExt : Finset E := (D.cut (liftZ Z)).filter (fun e => ¬ (D.tail e ∈ Q ∧ D.head e ∈ Q))
    have hsplit : D.cut (liftZ Z) = cutInt ∪ cutExt := by
      ext e
      simp only [cutInt, cutExt, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro he
        by_cases hboth : D.tail e ∈ Q ∧ D.head e ∈ Q
        · left
          refine ⟨⟨e, hboth⟩, ?_, rfl⟩
          rw [Digraph.mem_cut] at he ⊢
          rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inl ⟨(hlift_mem Z ⟨D.tail e, hboth.1⟩).mp ht,
              fun h' => hh ((hlift_mem Z ⟨D.head e, hboth.2⟩).mpr h')⟩
          · exact Or.inr ⟨fun h' => ht ((hlift_mem Z ⟨D.tail e, hboth.1⟩).mpr h'),
              (hlift_mem Z ⟨D.head e, hboth.2⟩).mp hh⟩
        · exact Or.inr ⟨he, hboth⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨he, _⟩)
        · rw [Digraph.mem_cut] at ha ⊢
          rcases ha with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inl ⟨(hlift_mem Z _).mpr ht, fun h' => hh ((hlift_mem Z _).mp h')⟩
          · exact Or.inr ⟨fun h' => ht ((hlift_mem Z _).mp h'), (hlift_mem Z _).mpr hh⟩
        · exact he
    have hdisj : Disjoint cutInt cutExt := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp h2).2 a.2
    have hcard_int : cutInt.card = L.cutDeg Z :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hcutExt_eq : cutExt =
        (if h ∈ Z then {e_h} else ∅) ∪ (if x ∈ Z then {e_x} else ∅) ∪ (if y ∈ Z then {e_y} else ∅) := by
      ext e
      simp only [cutExt, Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hecut, hnotboth⟩
        rw [Digraph.mem_cut] at hecut
        rcases hecut with ⟨htZ, hhZ⟩ | ⟨htZ, hhZ⟩
        · have htQ : D.tail e ∈ Q := hlift_sub Z htZ
          have hhQ : D.head e ∉ Q := fun h' => hnotboth ⟨htQ, h'⟩
          have heout : e ∈ D.outArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htQ, hhQ⟩
          rw [houtQ, Finset.mem_insert, Finset.mem_singleton] at heout
          rcases heout with rfl | rfl
          · have hxZ : x ∈ Z := (hlift_mem Z x).mp htZ
            exact Or.inl (Or.inr (by simp [hxZ]))
          · have hyZ : y ∈ Z := (hlift_mem Z y).mp htZ
            exact Or.inr (by simp [hyZ])
        · have hhQ : D.head e ∈ Q := hlift_sub Z hhZ
          have htQ : D.tail e ∉ Q := fun h' => hnotboth ⟨h', hhQ⟩
          have hein : e ∈ D.inArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htQ, hhQ⟩
          rw [hinQ, Finset.mem_singleton] at hein
          subst hein
          have hhZ' : h ∈ Z := (hlift_mem Z h).mp hhZ
          exact Or.inl (Or.inl (by simp [hhZ']))
      · rintro ((he1 | he2) | he3)
        · split_ifs at he1 with hhZ
          · rw [Finset.mem_singleton.mp he1]
            exact ⟨Digraph.mem_cut.mpr (Or.inr ⟨fun ht => he_h_t (hlift_sub Z ht), (hlift_mem Z h).mpr hhZ⟩),
              fun hb => he_h_t hb.1⟩
          · exact (Finset.notMem_empty e he1).elim
        · split_ifs at he2 with hxZ
          · rw [Finset.mem_singleton.mp he2]
            exact ⟨Digraph.mem_cut.mpr (Or.inl ⟨(hlift_mem Z x).mpr hxZ, fun hh => he_x_h (hlift_sub Z hh)⟩),
              fun hb => he_x_h hb.2⟩
          · exact (Finset.notMem_empty e he2).elim
        · split_ifs at he3 with hyZ
          · rw [Finset.mem_singleton.mp he3]
            exact ⟨Digraph.mem_cut.mpr (Or.inl ⟨(hlift_mem Z y).mpr hyZ, fun hh => he_y_h (hlift_sub Z hh)⟩),
              fun hb => he_y_h hb.2⟩
          · exact (Finset.notMem_empty e he3).elim
    have hcard_ext : cutExt.card = extInc h x y Z := by
      rw [hcutExt_eq]
      unfold extInc
      have hd12 : Disjoint (if h ∈ Z then ({e_h} : Finset E) else ∅) (if x ∈ Z then {e_x} else ∅) := by
        split_ifs <;> simp [hne_hx]
      have hd12_3 : Disjoint ((if h ∈ Z then ({e_h} : Finset E) else ∅) ∪ (if x ∈ Z then {e_x} else ∅))
          (if y ∈ Z then {e_y} else ∅) := by
        rw [Finset.disjoint_union_left]
        constructor <;> split_ifs <;> simp [hne_hy, hne_xy]
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
      have hc1 : (if h ∈ Z then ({e_h} : Finset E) else ∅).card = if h ∈ Z then 1 else 0 := by
        split_ifs <;> simp
      have hc2 : (if x ∈ Z then ({e_x} : Finset E) else ∅).card = if x ∈ Z then 1 else 0 := by
        split_ifs <;> simp
      have hc3 : (if y ∈ Z then ({e_y} : Finset E) else ∅).card = if y ∈ Z then 1 else 0 := by
        split_ifs <;> simp
      rw [hc1, hc2, hc3]
    rw [Digraph.cutDeg, hsplit, Finset.card_union_of_disjoint hdisj, hcard_int, hcard_ext]
  -- Prove `(2.1)` (`conn`) and `(2.2)` (`dicut`).
  change IsLocalShore L h x y t
  refine ⟨?_, ?_⟩
  · intro Z hZ
    have hZ_shore_D : IsShore (liftZ Z) := by
      refine isShore_iff.mpr ⟨?_, ?_⟩
      · rcases hZ.1 with ⟨a, ha⟩; exact ⟨a.1, (hlift_mem Z a).mpr ha⟩
      · rcases (isShore_iff.mp hZ).2 with ⟨a, ha⟩
        exact ⟨a.1, Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp ha ((hlift_mem Z a).mp hm)⟩
    have hZc_shore_D : IsShore (liftZ Zᶜ) := by
      refine isShore_iff.mpr ⟨?_, ?_⟩
      · rcases (isShore_iff.mp hZ).2 with ⟨a, ha⟩; exact ⟨a.1, (hlift_mem Zᶜ a).mpr ha⟩
      · rcases hZ.1 with ⟨a, ha⟩
        exact ⟨a.1, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp ((hlift_mem Zᶜ a).mp hm)) ha⟩
    have h3Z : 3 ≤ L.cutDeg Z + extInc h x y Z := by rw [← hcut_eq Z]; exact h3ec (liftZ Z) hZ_shore_D
    have h3Zc : 3 ≤ L.cutDeg Z + extInc h x y Zᶜ := by
      have hsym : L.cutDeg Zᶜ = L.cutDeg Z := by simp [Digraph.cutDeg]
      rw [← hsym, ← hcut_eq Zᶜ]; exact h3ec (liftZ Zᶜ) hZc_shore_D
    have ha_sum := extInc_add_compl h x y Z
    constructor
    · omega
    · split_ifs with hgt1
      · have hnt : IsNontrivialShore (liftZ Z) := by
          refine ⟨by rw [hlift_card]; omega, ?_⟩
          have hsub_compl : Qᶜ ⊆ (liftZ Z)ᶜ := Finset.compl_subset_compl.mpr (hlift_sub Z)
          exact le_trans hQ_nontriv.2 (Finset.card_le_card hsub_compl)
        have hssub : liftZ Z ⊂ Q := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hlift_sub Z, fun hEq => ?_⟩
          rcases (isShore_iff.mp hZ).2 with ⟨a, ha⟩
          have ha' : a.1 ∈ liftZ Z := hEq.symm ▸ a.2
          exact (Finset.mem_compl.mp ha) ((hlift_mem Z a).mp ha')
        have h4 := hQ_min (liftZ Z) hnt hssub
        rw [hcut_eq Z] at h4
        exact h4
      · exact h3Z
  · intro I hI
    have hI_in : D.inDeg (liftZ I) = if h ∈ I then 1 else 0 := by
      -- Only arc entering `liftZ I` from outside `Q` can be `e_h` (when `h ∈ I`), and no arc enters `liftZ I` from `Q`.
      have hEq : D.inArcs (liftZ I) = if h ∈ I then {e_h} else ∅ := by
        ext e
        simp only [Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨htI, hhI⟩
          have hhQ : D.head e ∈ Q := hlift_sub I hhI
          by_cases htQ : D.tail e ∈ Q
          · exfalso
            have he_inL : (⟨e, ⟨htQ, hhQ⟩⟩ : {a : E // D.tail a ∈ Q ∧ D.head a ∈ Q}) ∈ L.inArcs I :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun ht => htI ((hlift_mem I ⟨D.tail e, htQ⟩).mpr ht),
                (hlift_mem I ⟨D.head e, hhQ⟩).mp hhI⟩
            have hpos : 0 < L.inDeg I := Finset.card_pos.mpr ⟨_, he_inL⟩
            have := hI.2; omega
          · have heinQ : e ∈ D.inArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htQ, hhQ⟩
            rw [hinQ, Finset.mem_singleton] at heinQ
            subst heinQ
            have hhI' : h ∈ I := (hlift_mem I h).mp hhI
            simp [hhI']
        · intro he
          split_ifs at he with hhI
          · rcases Finset.mem_singleton.mp he with rfl
            exact ⟨fun ht => he_h_t (hlift_sub I ht), (hlift_mem I h).mpr hhI⟩
          · exact (Finset.notMem_empty e he).elim
      unfold Digraph.inDeg
      rw [hEq]; split_ifs <;> simp
    have hIc_out : D.outDeg (liftZ Iᶜ) = (if x ∉ I then 1 else 0) + (if y ∉ I then 1 else 0) := by
      -- Only arcs leaving `liftZ Iᶜ` to outside `Q` are `e_x` (if `x ∉ I`) and `e_y` (if `y ∉ I`), and none into `liftZ I`.
      have hEq : D.outArcs (liftZ Iᶜ) = (if x ∉ I then {e_x} else ∅) ∪ (if y ∉ I then {e_y} else ∅) := by
        ext e
        simp only [Digraph.outArcs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro ⟨htIc, hhIc⟩
          have htQ : D.tail e ∈ Q := hlift_sub Iᶜ htIc
          by_cases hhQ : D.head e ∈ Q
          · exfalso
            have hhI : ⟨D.head e, hhQ⟩ ∈ I := by
              by_contra hni; exact hhIc ((hlift_mem Iᶜ ⟨D.head e, hhQ⟩).mpr (Finset.mem_compl.mpr hni))
            have htI : ⟨D.tail e, htQ⟩ ∉ I := Finset.mem_compl.mp ((hlift_mem Iᶜ ⟨D.tail e, htQ⟩).mp htIc)
            have he_inL : (⟨e, ⟨htQ, hhQ⟩⟩ : {a : E // D.tail a ∈ Q ∧ D.head a ∈ Q}) ∈ L.inArcs I :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htI, hhI⟩
            have hpos : 0 < L.inDeg I := Finset.card_pos.mpr ⟨_, he_inL⟩
            have := hI.2; omega
          · have heoutQ : e ∈ D.outArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htQ, hhQ⟩
            rw [houtQ, Finset.mem_insert, Finset.mem_singleton] at heoutQ
            rcases heoutQ with rfl | rfl
            · have hx_ni : x ∉ I := Finset.mem_compl.mp ((hlift_mem Iᶜ x).mp htIc)
              exact Or.inl (by simp [hx_ni])
            · have hy_ni : y ∉ I := Finset.mem_compl.mp ((hlift_mem Iᶜ y).mp htIc)
              exact Or.inr (by simp [hy_ni])
        · rintro (he1 | he2)
          · by_cases hxI : x ∈ I
            · simp only [hxI, not_true_eq_false, ↓reduceIte] at he1
              exact (Finset.notMem_empty e he1).elim
            · simp only [hxI, not_false_eq_true, ↓reduceIte] at he1
              rcases Finset.mem_singleton.mp he1 with rfl
              exact ⟨(hlift_mem Iᶜ x).mpr (Finset.mem_compl.mpr hxI), fun hh => he_x_h (hlift_sub Iᶜ hh)⟩
          · by_cases hyI : y ∈ I
            · simp only [hyI, not_true_eq_false, ↓reduceIte] at he2
              exact (Finset.notMem_empty e he2).elim
            · simp only [hyI, not_false_eq_true, ↓reduceIte] at he2
              rcases Finset.mem_singleton.mp he2 with rfl
              exact ⟨(hlift_mem Iᶜ y).mpr (Finset.mem_compl.mpr hyI), fun hh => he_y_h (hlift_sub Iᶜ hh)⟩
      unfold Digraph.outDeg
      rw [hEq]
      have hdxy : Disjoint (if x ∉ I then ({e_x} : Finset E) else ∅) (if y ∉ I then {e_y} else ∅) := by
        split_ifs <;> simp [hne_xy]
      rw [Finset.card_union_of_disjoint hdxy]
      have hc1 : (if x ∉ I then ({e_x} : Finset E) else ∅).card = if x ∉ I then 1 else 0 := by
        split_ifs <;> simp
      have hc2 : (if y ∉ I then ({e_y} : Finset E) else ∅).card = if y ∉ I then 1 else 0 := by
        split_ifs <;> simp
      rw [hc1, hc2]
    have hI_shore_D : IsShore (liftZ I) := by
      refine isShore_iff.mpr ⟨?_, ?_⟩
      · rcases hI.1.1 with ⟨a, ha⟩; exact ⟨a.1, (hlift_mem I a).mpr ha⟩
      · rcases (isShore_iff.mp hI.1).2 with ⟨a, ha⟩
        exact ⟨a.1, Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp ha ((hlift_mem I a).mp hm)⟩
    have hIc_shore_D : IsShore (liftZ Iᶜ) := by
      refine isShore_iff.mpr ⟨?_, ?_⟩
      · rcases (isShore_iff.mp hI.1).2 with ⟨a, ha⟩; exact ⟨a.1, (hlift_mem Iᶜ a).mpr ha⟩
      · rcases hI.1.1 with ⟨a, ha⟩
        exact ⟨a.1, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp ((hlift_mem Iᶜ a).mp hm)) ha⟩
    have hd_I_eq : L.cutDeg I = L.outDeg I := L.cutDeg_eq_outDeg_of_inDeg_zero hI.2
    have hd_Ic_eq : L.cutDeg Iᶜ = L.outDeg I := by rw [Digraph.cutDeg_compl, hd_I_eq]
    constructor
    · intro hnh
      by_cases hxy : x ∈ I ∧ y ∈ I
      · -- `H = 0, X = Y = 1`: `liftZ Iᶜ` is a global filter with `extInc h x y Iᶜ = 1`!
        have hF_out0 : D.outDeg (liftZ Iᶜ) = 0 := by rw [hIc_out]; simp [hxy.1, hxy.2]
        have hF_dicut : D.IsDicutShore (liftZ Iᶜ)ᶜ := by
          have hIs : D.IsIdealShore (liftZ Iᶜ)ᶜ :=
            Digraph.isFilterShore_iff_isIdealShore_compl.mp ⟨hIc_shore_D, hF_out0⟩
          refine ⟨hIs, ?_⟩
          rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hIs.2]
          exact lt_of_lt_of_le (by omega) (h3ec _ hIs.1)
        have ht_ge := htau (liftZ Iᶜ)ᶜ hF_dicut
        rw [Digraph.cutDeg_compl, hcut_eq Iᶜ, hd_Ic_eq] at ht_ge
        have ha_Ic : extInc h x y Iᶜ = 1 := by simp [extInc, Finset.mem_compl, hnh, hxy.1, hxy.2]
        rw [ha_Ic] at ht_ge
        simp only [hxy.1, true_or, ↓reduceIte]
        omega
      · -- `H = 0` and `¬ (X = 1 ∧ Y = 1)`: `liftZ I` is a global ideal with `extInc h x y I ≤ 1`!
        have hI_in0 : D.inDeg (liftZ I) = 0 := by rw [hI_in]; simp [hnh]
        have hI_dicut : D.IsDicutShore (liftZ I) := by
          refine ⟨⟨hI_shore_D, hI_in0⟩, ?_⟩
          rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hI_in0]
          exact lt_of_lt_of_le (by omega) (h3ec _ hI_shore_D)
        have ht_ge := htau (liftZ I) hI_dicut
        rw [hcut_eq I, hd_I_eq] at ht_ge
        unfold extInc at ht_ge
        by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
        · exact (hxy ⟨hxI, hyI⟩).elim
        · simp only [hnh, hxI, hyI, ↓reduceIte, true_or] at ht_ge ⊢; omega
        · simp only [hnh, hxI, hyI, ↓reduceIte, or_true] at ht_ge ⊢; omega
        · simp only [hnh, hxI, hyI, ↓reduceIte, or_self] at ht_ge ⊢; omega
    · rintro ⟨hhI, hxI, hyI⟩
      -- `H = X = Y = 1`: `liftZ Iᶜ` is a global filter with `extInc h x y Iᶜ = 0`!
      have hF_out0 : D.outDeg (liftZ Iᶜ) = 0 := by rw [hIc_out]; simp [hxI, hyI]
      have hF_dicut : D.IsDicutShore (liftZ Iᶜ)ᶜ := by
        have hIs : D.IsIdealShore (liftZ Iᶜ)ᶜ :=
          Digraph.isFilterShore_iff_isIdealShore_compl.mp ⟨hIc_shore_D, hF_out0⟩
        refine ⟨hIs, ?_⟩
        rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hIs.2]
        exact lt_of_lt_of_le (by omega) (h3ec _ hIs.1)
      have ht_ge := htau (liftZ Iᶜ)ᶜ hF_dicut
      rw [Digraph.cutDeg_compl, hcut_eq Iᶜ, hd_Ic_eq] at ht_ge
      have ha_Ic : extInc h x y Iᶜ = 0 := by simp [extInc, Finset.mem_compl, hhI, hxI, hyI]
      rw [ha_Ic, add_zero] at ht_ge
      exact ht_ge

end MinimalShore

/-! ### Lemma 2.3: Asymmetric local extension via filling and emptying -/

section AsymmetricExtension

variable {V Q E : Type*} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
  [Fintype E] [DecidableEq E]

/-- Asymmetric local coloring requirement `(2.3)` (with 0-indexed colors `0, 1 : Fin k`
corresponding to colors `1, 2` in `paper.tex`). -/
def IsAsymColoring (L : Digraph Q E) (h x y : Q) (k : ℕ) (hk : 2 ≤ k) (col : E → Fin k) : Prop :=
  ∀ I : Finset Q, L.IsIdealShore I →
    (IsHighIdeal h x y I → ∀ c : Fin k, ∃ e ∈ L.outArcs I, col e = c) ∧
    (h ∈ I → y ∉ I → ∃ e ∈ L.outArcs I, col e = ⟨0, by omega⟩) ∧
    (h ∈ I → y ∈ I → x ∉ I →
      (∃ e ∈ L.outArcs I, col e = ⟨0, by omega⟩) ∧
      (∃ e ∈ L.outArcs I, col e = ⟨1, by omega⟩))

/-- Contraction map `D → D/Q` sending `Q ↦ none` and `v ∉ Q ↦ some ⟨v, _⟩`. -/
def contractShoreMap (Q : Finset V) (v : V) : Option {w : V // w ∉ Q} :=
  if h : v ∈ Q then none else some ⟨v, h⟩

omit [Fintype V] in
lemma contractShoreMap_surjective (Q : Finset V) (hQne : Q.Nonempty) :
    Function.Surjective (contractShoreMap Q) := by
  intro w
  cases w with
  | none => rcases hQne with ⟨v, hv⟩; exact ⟨v, by simp [contractShoreMap, hv]⟩
  | some u => exact ⟨u.1, by simp [contractShoreMap, u.2]⟩

/-- Lemma 2.3 (Asymmetric local extension): given a nontrivial 3-edge shore `Q` with
`inArcs Q = {e_h}` and `outArcs Q = {e_x, e_y}` (`e_x ≠ e_y`), and a valid `k`-dijoin coloring
`colOut` of `D/Q` (`k ≥ 2`), there exists an exit orientation `(e_x', e_y')` (either `(e_x, e_y)`
or `(e_y, e_x)`) such that any `IsAsymColoring` of `D[Q]` with respect to `(h, tail e_x', tail e_y')`
combines with a color permutation of `colOut` to produce a valid `k`-dijoin coloring of `D`. -/
theorem lem_asymmetric_extension {D : Digraph V E} {Q : Finset V}
    (_hQ : IsNontrivialShore Q)
    {e_h e_x e_y : E} (hne_xy : e_x ≠ e_y)
    (hinQ : D.inArcs Q = {e_h}) (houtQ : D.outArcs Q = {e_x, e_y})
    {k : ℕ} (hk : 2 ≤ k)
    (colOut : {e : E // contractShoreMap Q (D.tail e) ≠ contractShoreMap Q (D.head e)} → Fin k)
    (hcolOut : ((D.contractMap (contractShoreMap Q)).delLoops).IsDijoinColoring k colOut) :
    let hQ_mem : D.head e_h ∈ Q := (Finset.mem_filter.mp (hinQ ▸ Finset.mem_singleton_self e_h)).2.2
    let _xQ_mem : D.tail e_x ∈ Q := (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_self e_x {e_y})).2.1
    let _yQ_mem : D.tail e_y ∈ Q := (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e_y))).2.1
    ∃ (ex' ey' : E) (hx' : D.tail ex' ∈ Q) (hy' : D.tail ey' ∈ Q),
      ({ex', ey'} : Finset E) = {e_x, e_y} ∧ ex' ≠ ey' ∧
      (∀ colL : {e : E // D.tail e ∈ Q ∧ D.head e ∈ Q} → Fin k,
        IsAsymColoring (D.induce Q) ⟨D.head e_h, hQ_mem⟩ ⟨D.tail ex', hx'⟩ ⟨D.tail ey', hy'⟩ k hk colL →
        ∃ col : E → Fin k, D.IsDijoinColoring k col) := by
  classical
  intro hQ_mem xQ_mem yQ_mem
  let q := contractShoreMap Q
  let Dq := (D.contractMap q).delLoops
  have he_h_t : D.tail e_h ∉ Q := (Finset.mem_filter.mp (hinQ ▸ Finset.mem_singleton_self e_h)).2.1
  have he_x_h : D.head e_x ∉ Q :=
    (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_self e_x {e_y})).2.2
  have he_y_h : D.head e_y ∉ Q :=
    (Finset.mem_filter.mp (houtQ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e_y))).2.2
  have hq_eh : q (D.tail e_h) ≠ q (D.head e_h) := by simp [q, contractShoreMap, he_h_t, hQ_mem]
  have hq_ex : q (D.tail e_x) ≠ q (D.head e_x) := by simp [q, contractShoreMap, xQ_mem, he_x_h]
  have hq_ey : q (D.tail e_y) ≠ q (D.head e_y) := by simp [q, contractShoreMap, yQ_mem, he_y_h]
  let ch : Fin k := colOut ⟨e_h, hq_eh⟩
  let cx : Fin k := colOut ⟨e_x, hq_ex⟩
  let cy : Fin k := colOut ⟨e_y, hq_ey⟩
  -- Choose exit naming `(ex', ey')` so that if `cx ≠ cy` and `ch ∈ {cx, cy}` then `ch = col(ey')`!
  let swap : Bool := decide (cx ≠ cy ∧ ch = cx)
  let ex' : E := if swap then e_y else e_x
  let ey' : E := if swap then e_x else e_y
  have hx' : D.tail ex' ∈ Q := by dsimp only [ex']; split_ifs <;> assumption
  have hy' : D.tail ey' ∈ Q := by dsimp only [ey']; split_ifs <;> assumption
  have hpair_eq : ({ex', ey'} : Finset E) = {e_x, e_y} := by
    dsimp only [ex', ey']; split_ifs; exact Finset.pair_comm _ _; rfl
  have hne' : ex' ≠ ey' := by
    dsimp only [ex', ey']; split_ifs; exact hne_xy.symm; exact hne_xy
  have hq_ex' : q (D.tail ex') ≠ q (D.head ex') := by dsimp only [ex']; split_ifs <;> assumption
  have hq_ey' : q (D.tail ey') ≠ q (D.head ey') := by dsimp only [ey']; split_ifs <;> assumption
  have hex'_h : D.head ex' ∉ Q := by dsimp only [ex']; split_ifs <;> assumption
  have hey'_h : D.head ey' ∉ Q := by dsimp only [ey']; split_ifs <;> assumption
  have houtQ' : D.outArcs Q = {ex', ey'} := houtQ.trans hpair_eq.symm
  -- Build permutation `π : Equiv.Perm (Fin k)` mapping `colOut ey' ↦ 0` and `colOut ex' ↦ 0 or 1`.
  let c_y' : Fin k := colOut ⟨ey', hq_ey'⟩
  let c_x' : Fin k := colOut ⟨ex', hq_ex'⟩
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
  let π₁ : Equiv.Perm (Fin k) := Equiv.swap c_y' c0
  let π₂ : Equiv.Perm (Fin k) := if π₁ c_x' = c0 then Equiv.refl _ else Equiv.swap (π₁ c_x') c1
  let π : Equiv.Perm (Fin k) := π₁.trans π₂
  have hπ_y : π c_y' = c0 := by
    dsimp only [π, π₂, Equiv.trans_apply]
    have h1 : π₁ c_y' = c0 := Equiv.swap_apply_left c_y' c0
    rw [h1]
    split_ifs with hx0
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hx0) hc01
  have hπ_x : π c_x' = c0 ∨ π c_x' = c1 := by
    dsimp only [π, π₂, Equiv.trans_apply]
    split_ifs with hx0
    · exact Or.inl hx0
    · exact Or.inr (Equiv.swap_apply_left _ _)
  have hπ_match : π ch = π c_x' ∨ π ch = π c_y' → π ch = c0 := by
    intro h
    have hm : ch = c_x' ∨ ch = c_y' := h.imp (fun h' => π.injective h') (fun h' => π.injective h')
    have hcy_eq : ch = c_y' := by
      by_cases hcond : cx ≠ cy ∧ ch = cx
      · have hsw : swap = true := decide_eq_true hcond
        have hey : (⟨ey', hq_ey'⟩ : {e : E // q (D.tail e) ≠ q (D.head e)}) = ⟨e_x, hq_ex⟩ :=
          Subtype.ext (by simp [ey', hsw])
        calc ch = cx := hcond.2
          _ = colOut ⟨ey', hq_ey'⟩ := by rw [hey]
      · have hsw : swap = false := decide_eq_false hcond
        have hex : (⟨ex', hq_ex'⟩ : {e : E // q (D.tail e) ≠ q (D.head e)}) = ⟨e_x, hq_ex⟩ :=
          Subtype.ext (by simp [ex', hsw])
        have hey : (⟨ey', hq_ey'⟩ : {e : E // q (D.tail e) ≠ q (D.head e)}) = ⟨e_y, hq_ey⟩ :=
          Subtype.ext (by simp [ey', hsw])
        have hcx' : c_x' = cx := by dsimp only [c_x']; rw [hex]
        have hcy' : c_y' = cy := by dsimp only [c_y']; rw [hey]
        rw [hcx'] at hm
        rw [hcy'] at hm ⊢
        rcases hm with h1 | h2
        · by_cases hxyc : cx = cy
          · exact h1.trans hxyc
          · exact (hcond ⟨hxyc, h1⟩).elim
        · exact h2
    rw [hcy_eq, hπ_y]
  refine ⟨ex', ey', hx', hy', hpair_eq, hne', ?_⟩
  intro colL hcolL
  -- Combine `colL` on internal arcs of `Q` and `π ∘ colOut` on external arcs!
  let col : E → Fin k := fun e =>
    if h1 : D.tail e ∈ Q ∧ D.head e ∈ Q then colL ⟨e, h1⟩
    else if h2 : q (D.tail e) ≠ q (D.head e) then π (colOut ⟨e, h2⟩)
    else c0
  have hcol_int : ∀ (e : E) (h1 : D.tail e ∈ Q ∧ D.head e ∈ Q), col e = colL ⟨e, h1⟩ := by
    intro e h1; dsimp only [col]; simp [h1]
  have hcol_ext : ∀ (e : E) (h2 : q (D.tail e) ≠ q (D.head e)), col e = π (colOut ⟨e, h2⟩) := by
    intro e h2
    have hn1 : ¬ (D.tail e ∈ Q ∧ D.head e ∈ Q) := by
      rintro ⟨ht, hh⟩; exact h2 (by simp [q, contractShoreMap, ht, hh])
    dsimp only [col]; simp [hn1, h2]
  have hcol_ey' : col ey' = c0 := (hcol_ext ey' hq_ey').trans hπ_y
  have hcol_ex' : col ex' = c0 ∨ col ex' = c1 := by rw [hcol_ext ex' hq_ex']; exact hπ_x
  have hcol_eh_match : col e_h = col ex' ∨ col e_h = col ey' → col e_h = c0 := by
    rw [hcol_ext e_h hq_eh, hcol_ext ex' hq_ex', hcol_ext ey' hq_ey']
    exact hπ_match
  -- Helper: any global dicut shore `W` of `D` with `Q ⊆ W` or `Disjoint W Q` descends to `Dq` and sees all `k` colors!
  have hdescend' : ∀ (W : Finset V), D.IsDicutShore W → (Q ⊆ W ∨ Disjoint W Q) →
      ∀ c : Fin k, ∃ e ∈ D.outArcs W, col e = c := by
    intro W hW hWQ c
    let Wq : Finset (Option {w : V // w ∉ Q}) := W.image q
    have hpre : preimageFinset q Wq = W := by
      ext v
      simp only [preimageFinset, Wq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨u, huW, hquv⟩
        dsimp only [q, contractShoreMap] at hquv
        by_cases huQ : u ∈ Q <;> by_cases hvQ : v ∈ Q
        · rcases hWQ with hsub | hdisj
          · exact hsub hvQ
          · exact (Finset.disjoint_left.mp hdisj huW huQ).elim
        · simp [huQ, hvQ] at hquv
        · simp [huQ, hvQ] at hquv
        · simp only [huQ, hvQ, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hquv
          exact hquv ▸ huW
      · intro hvW; exact ⟨v, hvW, rfl⟩
    have hWq_shore : IsShore Wq := by
      refine isShore_iff.mpr ⟨?_, ?_⟩
      · rcases hW.1.1.1 with ⟨v, hv⟩; exact ⟨q v, Finset.mem_image_of_mem q hv⟩
      · rcases (isShore_iff.mp hW.1.1).2 with ⟨v, hv⟩
        refine ⟨q v, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp hv) ?_⟩
        rw [← hpre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    have hWq_in0 : Dq.inDeg Wq = 0 := by
      rw [Digraph.delLoops_inArcs_card, Digraph.inDeg_contractMap, hpre, hW.1.2]
    have hWq_out_pos : 0 < Dq.outDeg Wq := by
      rw [Digraph.delLoops_outArcs_card, Digraph.outDeg_contractMap, hpre]
      exact hW.2
    rcases hcolOut Wq ⟨⟨hWq_shore, hWq_in0⟩, hWq_out_pos⟩ (π.symm c) with ⟨a, ha, hac⟩
    rw [Dq.cut_eq_outArcs_of_inDeg_zero hWq_in0] at ha
    have ha_outW : a.1 ∈ D.outArcs W := by
      have h1 : a.1 ∈ (D.contractMap q).outArcs Wq := by
        rw [Digraph.outArcs, Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ _, ha.2.1, ha.2.2⟩
      rwa [Digraph.outArcs_contractMap, hpre] at h1
    exact ⟨a.1, ha_outW, by
      rw [hcol_ext a.1 a.2]
      change π (colOut a) = c
      rw [hac, Equiv.apply_symm_apply]⟩
  -- Now verify `D.IsDijoinColoring k col`!
  refine ⟨col, ?_⟩
  intro U hU c
  rw [D.cut_eq_outArcs_of_inDeg_zero hU.1.2]
  by_cases hsub : Q ⊆ U
  · exact hdescend' U hU (Or.inl hsub) c
  · by_cases hdisj : Disjoint U Q
    · exact hdescend' U hU (Or.inr hdisj) c
    · -- `I := U ∩ Q` (viewed in `↥Q`) is a nonempty proper ideal shore of `D.induce Q`!
      let I : Finset ↥Q := Finset.univ.filter fun v : ↥Q => v.1 ∈ U
      have hI_shore : IsShore I := by
        refine isShore_iff.mpr ⟨?_, ?_⟩
        · rw [Finset.not_disjoint_iff] at hdisj
          rcases hdisj with ⟨v, hvU, hvQ⟩
          exact ⟨⟨v, hvQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩⟩
        · rw [Finset.not_subset] at hsub
          rcases hsub with ⟨v, hvQ, hvU⟩
          exact ⟨⟨v, hvQ⟩, Finset.mem_compl.mpr fun hm => hvU (Finset.mem_filter.mp hm).2⟩
      have hI_in0 : (D.induce Q).inDeg I = 0 := by
        rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rw [Digraph.inArcs, Finset.mem_filter] at ha
        have hnt : D.tail a.1 ∉ U := fun h => ha.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hh : D.head a.1 ∈ U := (Finset.mem_filter.mp ha.2.2).2
        have : a.1 ∈ D.inArcs U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt, hh⟩
        have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨a.1, this⟩
        have := hU.1.2; omega
      have hI_ideal : (D.induce Q).IsIdealShore I := ⟨hI_shore, hI_in0⟩
      have hlift_col : ∀ {c' : Fin k},
          (∃ a ∈ (D.induce Q).outArcs I, colL a = c') → ∃ e ∈ D.outArcs U, col e = c' := by
        rintro c' ⟨a, ha, hac⟩
        rw [Digraph.outArcs, Finset.mem_filter] at ha
        refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp ha.2.1).2,
          fun hh => ha.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)⟩, ?_⟩
        rw [hcol_int a.1 a.2, hac]
      let h_q : ↥Q := ⟨D.head e_h, hQ_mem⟩
      let x_q : ↥Q := ⟨D.tail ex', hx'⟩
      let y_q : ↥Q := ⟨D.tail ey', hy'⟩
      have hloc_req := hcolL I hI_ideal
      by_cases hhi : IsHighIdeal h_q x_q y_q I
      · exact hlift_col (hloc_req.1 hhi c)
      · -- Low pattern: `h_q ∈ I` and at least one of `x_q, y_q ∉ I`.
        have hhI : h_q ∈ I := by by_contra hnh; exact hhi (Or.inl hnh)
        have hhU : D.head e_h ∈ U := (Finset.mem_filter.mp hhI).2
        have hnotxy : ¬ (x_q ∈ I ∧ y_q ∈ I) := fun hxy => hhi (Or.inr ⟨hhI, hxy.1, hxy.2⟩)
        -- Since `U` is a global ideal and `head e_h ∈ U`, `tail e_h ∈ U`!
        have hbU : D.tail e_h ∈ U := by
          by_contra hnt
          have : e_h ∈ D.inArcs U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt, hhU⟩
          have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨e_h, this⟩
          have := hU.1.2; omega
        -- For any exit whose tail is outside `U`, its head is also outside `U`.
        have hx_head_out : x_q ∉ I → D.head ex' ∉ U := by
          intro hnx hhx
          have htx : D.tail ex' ∉ U := fun h => hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have : ex' ∈ D.inArcs U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx, hhx⟩
          have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨ex', this⟩
          have := hU.1.2; omega
        have hy_head_out : y_q ∉ I → D.head ey' ∉ U := by
          intro hny hhy
          have hty : D.tail ey' ∉ U := fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have : ey' ∈ D.inArcs U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty, hhy⟩
          have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨ey', this⟩
          have := hU.1.2; omega
        -- First, fill `Q`: `U_fill := U ∪ Q` is a proper dicut shore containing `Q`!
        let Ufill : Finset V := U ∪ Q
        have hUfill_dicut : D.IsDicutShore Ufill := by
          have hcompl : Ufillᶜ.Nonempty := by
            by_cases hnx : x_q ∉ I
            · exact ⟨D.head ex', Finset.mem_compl.mpr fun hm =>
                (Finset.mem_union.mp hm).elim (hx_head_out hnx) hex'_h⟩
            · push Not at hnx
              have hny : y_q ∉ I := fun hy => hnotxy ⟨hnx, hy⟩
              exact ⟨D.head ey', Finset.mem_compl.mpr fun hm =>
                (Finset.mem_union.mp hm).elim (hy_head_out hny) hey'_h⟩
          have hin0 : D.inDeg Ufill = 0 := by
            rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro a ha
            rw [Digraph.inArcs, Finset.mem_filter] at ha
            have hntU : D.tail a ∉ U := fun h => ha.2.1 (Finset.mem_union_left _ h)
            have hntQ : D.tail a ∉ Q := fun h => ha.2.1 (Finset.mem_union_right _ h)
            rcases Finset.mem_union.mp ha.2.2 with hhU' | hhQ'
            · have : a ∈ D.inArcs U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hntU, hhU'⟩
              have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨a, this⟩
              have := hU.1.2; omega
            · have : a ∈ D.inArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hntQ, hhQ'⟩
              rw [hinQ, Finset.mem_singleton] at this
              exact hntU (this ▸ hbU)
          have hout_pos : 0 < D.outDeg Ufill := by
            by_cases hnx : x_q ∉ I
            · refine Finset.card_pos.mpr ⟨ex', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_union_right _ hx',
                fun hm => (Finset.mem_union.mp hm).elim (hx_head_out hnx) hex'_h⟩⟩
            · push Not at hnx
              have hny : y_q ∉ I := fun hy => hnotxy ⟨hnx, hy⟩
              refine Finset.card_pos.mpr ⟨ey', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_union_right _ hy',
                fun hm => (Finset.mem_union.mp hm).elim (hy_head_out hny) hey'_h⟩⟩
          exact ⟨⟨isShore_iff.mpr ⟨hU.1.1.1.mono Finset.subset_union_left, hcompl⟩, hin0⟩, hout_pos⟩
        rcases hdescend' Ufill hUfill_dicut (Or.inl Finset.subset_union_right) c with ⟨ef, hef_out, hef_col⟩
        by_cases hef_U : ef ∈ D.outArcs U
        · exact ⟨ef, hef_U, hef_col⟩
        · -- `ef ∈ outArcs Ufill \ outArcs U` must leave `Q \ U` into `V \ (U ∪ Q)`, so `ef ∈ {ex', ey'}`!
          have hef' := Finset.mem_filter.mp hef_out
          have htf_notU : D.tail ef ∉ U := fun ht =>
            hef_U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, fun hh => hef'.2.2 (Finset.mem_union_left _ hh)⟩)
          have htf_Q : D.tail ef ∈ Q := (Finset.mem_union.mp hef'.2.1).elim (fun h => (htf_notU h).elim) id
          have hhf_notQ : D.head ef ∉ Q := fun hh => hef'.2.2 (Finset.mem_union_right _ hh)
          have hef_outQ : ef ∈ D.outArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htf_Q, hhf_notQ⟩
          rw [houtQ', Finset.mem_insert, Finset.mem_singleton] at hef_outQ
          by_cases hxI : x_q ∈ I
          · -- Case `X = 1, Y = 0`: `ef` cannot be `ex'`, so `ef = ey'`, hence `c = c0`, covered by `hloc_req.2.1`!
            have hny : y_q ∉ I := fun hy => hnotxy ⟨hxI, hy⟩
            have hef_eq : ef = ey' := hef_outQ.elim
              (fun h => (htf_notU (h ▸ (Finset.mem_filter.mp hxI).2)).elim) id
            have hc0 : c = c0 := by rw [← hef_col, hef_eq, hcol_ey']
            rw [hc0]
            exact hlift_col (hloc_req.2.1 hhI hny)
          · by_cases hyI : y_q ∈ I
            · -- Case `X = 0, Y = 1`: `ef` cannot be `ey'`, so `ef = ex'`, hence `c ∈ {c0, c1}`, covered by `hloc_req.2.2`!
              have hef_eq : ef = ex' := hef_outQ.elim id
                (fun h => (htf_notU (h ▸ (Finset.mem_filter.mp hyI).2)).elim)
              have hc01' : c = c0 ∨ c = c1 := by rw [← hef_col, hef_eq]; exact hcol_ex'
              rcases hc01' with rfl | rfl
              · exact hlift_col (hloc_req.2.2 hhI hyI hxI).1
              · exact hlift_col (hloc_req.2.2 hhI hyI hxI).2
            · -- Case `X = Y = 0`: ALSO empty `Q` (`U_emp := U \ Q`), forcing `c = col e_h` as well as `c ∈ {col ex', col ey'}`, hence `c = c0`!
              let Uemp : Finset V := U \ Q
              have hUemp_dicut : D.IsDicutShore Uemp := by
                have hne_emp : Uemp.Nonempty := ⟨D.tail e_h, Finset.mem_sdiff.mpr ⟨hbU, he_h_t⟩⟩
                have hcompl_emp : Uempᶜ.Nonempty :=
                  ⟨D.head e_h, Finset.mem_compl.mpr fun hm => (Finset.mem_sdiff.mp hm).2 hQ_mem⟩
                have hin0 : D.inDeg Uemp = 0 := by
                  rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro a ha
                  rw [Digraph.inArcs, Finset.mem_filter] at ha
                  have hhU' : D.head a ∈ U := (Finset.mem_sdiff.mp ha.2.2).1
                  have hhQ' : D.head a ∉ Q := (Finset.mem_sdiff.mp ha.2.2).2
                  by_cases htQ : D.tail a ∈ Q
                  · have haoutQ : a ∈ D.outArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htQ, hhQ'⟩
                    rw [houtQ', Finset.mem_insert, Finset.mem_singleton] at haoutQ
                    rcases haoutQ with rfl | rfl
                    · exact hx_head_out hxI hhU'
                    · exact hy_head_out hyI hhU'
                  · have hntU : D.tail a ∉ U := fun ht => ha.2.1 (Finset.mem_sdiff.mpr ⟨ht, htQ⟩)
                    have : a ∈ D.inArcs U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hntU, hhU'⟩
                    have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨a, this⟩
                    have := hU.1.2; omega
                have hout_pos : 0 < D.outDeg Uemp :=
                  Finset.card_pos.mpr ⟨e_h, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.mem_sdiff.mpr ⟨hbU, he_h_t⟩, fun hm => (Finset.mem_sdiff.mp hm).2 hQ_mem⟩⟩
                exact ⟨⟨isShore_iff.mpr ⟨hne_emp, hcompl_emp⟩, hin0⟩, hout_pos⟩
              rcases hdescend' Uemp hUemp_dicut (Or.inr disjoint_sdiff_self_left) c with
                ⟨ee, hee_out, hee_col⟩
              by_cases hee_U : ee ∈ D.outArcs U
              · exact ⟨ee, hee_U, hee_col⟩
              · -- `ee ∈ outArcs Uemp \ outArcs U` must enter `Q` from `U \ Q`, so `ee = e_h`!
                have hee' := Finset.mem_filter.mp hee_out
                have hte_U : D.tail ee ∈ U := (Finset.mem_sdiff.mp hee'.2.1).1
                have hte_notQ : D.tail ee ∉ Q := (Finset.mem_sdiff.mp hee'.2.1).2
                have hhe_U : D.head ee ∈ U := by
                  by_contra hnh; exact hee_U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hte_U, hnh⟩)
                have hhe_Q : D.head ee ∈ Q := by
                  by_contra hnq; exact hee'.2.2 (Finset.mem_sdiff.mpr ⟨hhe_U, hnq⟩)
                have hee_inQ : ee ∈ D.inArcs Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hte_notQ, hhe_Q⟩
                rw [hinQ, Finset.mem_singleton] at hee_inQ
                have hch_eq : col e_h = c := hee_inQ ▸ hee_col
                have hmatch : col e_h = col ex' ∨ col e_h = col ey' := by
                  rcases hef_outQ with rfl | rfl
                  · exact Or.inl (hch_eq.trans hef_col.symm)
                  · exact Or.inr (hch_eq.trans hef_col.symm)
                have hc0 : c = c0 := hch_eq.symm.trans (hcol_eh_match hmatch)
                rw [hc0]
                exact hlift_col (hloc_req.2.1 hhI hyI)

end AsymmetricExtension

/-! ### Lemma 2.4: Local mixed two-edge-cut contractions avoiding `h` -/

section LocalContractions

variable {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E]

/-- A reduced local shore: loopless, `|Q| ≥ 2`, satisfying `(2.1)` and `(2.2)`, and having every
degree-2 vertex be a source or a sink with external incidence `a(v) ≥ 1`. -/
structure IsReducedLocalShore (L : Digraph Q E) (h x y : Q) (t : ℕ) : Prop where
  card_ge_two : 2 ≤ Fintype.card Q
  loopless : L.IsLoopless
  localShore : IsLocalShore L h x y t
  deg_two_ext : ∀ v : Q, L.cutDeg {v} = 2 →
    (L.inDeg {v} = 0 ∨ L.outDeg {v} = 0) ∧ 1 ≤ extInc h x y {v}

/-- Lemma 2.4 (Persistence and lifting under local contractions):
repeatedly contracting mixed 2-edge cuts avoiding `h` inside a local shore `(L, h, x, y, t)`
either directly yields an `IsAsymColoring` of `L` (when the quotient collapses to 1 vertex and `L`
has no ideal shores), or produces a reduced local shore `(L', h', x', y', t)` whose `IsAsymColoring`
lifts back to `L`. -/
theorem lem_local_contract.{u, v} :
    ∀ n : ℕ, ∀ {Q : Type u} {E : Type v} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E]
      (L : Digraph Q E) (h x y : Q) (t k : ℕ) (hk : 2 ≤ k),
      Fintype.card Q ≤ n →
      IsLocalShore L h x y t →
      (∃ col : E → Fin k, IsAsymColoring L h x y k hk col) ∨
      ∃ (Q' : Type u) (E' : Type v) (_ : Fintype Q') (_ : DecidableEq Q')
        (_ : Fintype E') (_ : DecidableEq E') (L' : Digraph Q' E') (h' x' y' : Q'),
        IsReducedLocalShore L' h' x' y' t ∧
        (∀ col' : E' → Fin k, IsAsymColoring L' h' x' y' k hk col' →
          ∃ col : E → Fin k, IsAsymColoring L h x y k hk col) := by
  intro n
  induction n with
  | zero =>
    intro Q _ _ _ _ _ _ h _ _ _ _ _ hcard _
    have := Fintype.card_pos_iff.mpr ⟨h⟩; omega
  | succ m ih =>
    intro Q E _ _ _ _ L h x y t k hk hcard hloc
    classical
    -- If `|Q| ≤ 1`, `L` has no shores at all, so any coloring satisfies `IsAsymColoring` vacuously!
    by_cases hQ1 : Fintype.card Q ≤ 1
    · left
      refine ⟨fun _ => ⟨0, by omega⟩, fun I hI => ?_⟩
      exfalso
      rcases hI.1.1 with ⟨u, hu⟩
      rcases (isShore_iff.mp hI.1).2 with ⟨v, hv⟩
      have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hQ1
      exact (Finset.mem_compl.mp hv) (Subsingleton.elim v u ▸ hu)
    have hQ2 : 2 ≤ Fintype.card Q := by omega
    -- Helper: passing to `L.delLoops` preserves `IsLocalShore` and lifts `IsAsymColoring`.
    let L₀ := L.delLoops
    have hL₀_loc : IsLocalShore L₀ h x y t := by
      refine ⟨fun Z hZ => ?_, fun I hI => ?_⟩
      · have := hloc.conn Z hZ; simpa [L₀, Digraph.delLoops_cutDeg] using this
      · have hI' : L.IsIdealShore I := (L.delLoops_isIdealShore_iff I).mp hI
        have := hloc.dicut I hI'
        simpa [L₀, Digraph.delLoops_outArcs_card] using this
    have hL₀_lift : ∀ col₀ : {e : E // L.tail e ≠ L.head e} → Fin k,
        IsAsymColoring L₀ h x y k hk col₀ → ∃ col : E → Fin k, IsAsymColoring L h x y k hk col := by
      intro col₀ hcol₀
      let col : E → Fin k := fun e => if he : L.tail e ≠ L.head e then col₀ ⟨e, he⟩ else ⟨0, by omega⟩
      have hlift_ex : ∀ {I : Finset Q} {c : Fin k},
          (∃ a ∈ L₀.outArcs I, col₀ a = c) → ∃ e ∈ L.outArcs I, col e = c := by
        rintro I c ⟨a, ha, hac⟩
        rw [Digraph.outArcs, Finset.mem_filter] at ha
        refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2.1, ha.2.2⟩, ?_⟩
        dsimp only [col]; simp [a.2, hac]
      refine ⟨col, fun I hI => ?_⟩
      have hI₀ : L₀.IsIdealShore I := (L.delLoops_isIdealShore_iff I).mpr hI
      have hreq := hcol₀ I hI₀
      exact ⟨fun hhi c => hlift_ex (hreq.1 hhi c),
        fun hh hny => hlift_ex (hreq.2.1 hh hny),
        fun hh hy hnx => ⟨hlift_ex (hreq.2.2 hh hy hnx).1, hlift_ex (hreq.2.2 hh hy hnx).2⟩⟩
    -- Check whether `L₀` has any mixed 2-edge cut `S`.
    by_cases hmix : ∃ S : Finset Q, IsShore S ∧ L₀.inDeg S = 1 ∧ L₀.outDeg S = 1
    · rcases hmix with ⟨S₀, hS₀_shore, hS₀_in, hS₀_out⟩
      -- Choose the side `S ∈ {S₀, S₀ᶜ}` avoiding `h`!
      let S : Finset Q := if h ∈ S₀ then S₀ᶜ else S₀
      have hh_notS : h ∉ S := by dsimp only [S]; split_ifs with hh <;> simp [hh]
      have hS_in : L₀.inDeg S = 1 := by
        dsimp only [S]; split_ifs
        · rw [Digraph.inDeg_compl]; exact hS₀_out
        · exact hS₀_in
      have hS_out : L₀.outDeg S = 1 := by
        dsimp only [S]; split_ifs
        · rw [Digraph.outDeg_compl]; exact hS₀_in
        · exact hS₀_out
      rcases Finset.card_eq_one.mp hS_in with ⟨e, hinS⟩
      rcases Finset.card_eq_one.mp hS_out with ⟨f, houtS⟩
      have hne_e : L₀.tail e ≠ L₀.head e := L.delLoops_isLoopless e
      let q := contractEdgeMap (D := L₀) hne_e
      let L₁ := (L₀.contractMap q).delLoops
      have hcard₁ : Fintype.card {w : Q // w ≠ L₀.head e} ≤ m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      -- Verify `IsLocalShore L₁ (q h) (q x) (q y) t` via preimage expansion!
      have hL₁_loc : IsLocalShore L₁ (q h) (q x) (q y) t := by
        have hsurj := contractEdgeMap_surjective (D := L₀) hne_e
        have hpre_mem : ∀ (Z : Finset {w : Q // w ≠ L₀.head e}) (v : Q),
            v ∈ preimageFinset q Z ↔ q v ∈ Z := by
          intro Z v; simp [preimageFinset]
        have hpre_ext : ∀ Z : Finset {w : Q // w ≠ L₀.head e},
            extInc (q h) (q x) (q y) Z = extInc h x y (preimageFinset q Z) := by
          intro Z; simp [extInc, hpre_mem]
        have hpre_card : ∀ Z : Finset {w : Q // w ≠ L₀.head e}, Z.card ≤ (preimageFinset q Z).card := by
          intro Z
          refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
          · intro w hw
            rw [Finset.mem_coe, hpre_mem]
            have hqw : q w.1 = w := by simp [q, contractEdgeMap, w.2]
            rwa [hqw]
          · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
        refine ⟨?_, ?_⟩
        · intro Z hZ
          have hZ' : IsShore (preimageFinset q Z) := isShore_preimageFinset_of_surjective hsurj hZ
          have hconn' := hL₀_loc.conn (preimageFinset q Z) hZ'
          rw [Digraph.delLoops_cutDeg, Digraph.cutDeg_contractMap, hpre_ext]
          refine ⟨hconn'.1, ?_⟩
          have hle := hpre_card Z
          split_ifs at hconn' ⊢ <;> omega
        · intro I hI
          have hI' : L₀.IsIdealShore (preimageFinset q I) :=
            isIdealShore_preimageFinset_of_surjective hsurj ((L₀.contractMap q).delLoops_isIdealShore_iff I |>.mp hI)
          have hdic' := hL₀_loc.dicut (preimageFinset q I) hI'
          rw [Digraph.delLoops_outArcs_card, Digraph.outDeg_contractMap]
          simp only [hpre_mem] at hdic'
          exact hdic'
      -- Lifting an `IsAsymColoring` of `L₁` back to `L₀` (and hence `L`) via Lemma 2.2!
      have hL₁_lift : ∀ col₁ : _ → Fin k, IsAsymColoring L₁ (q h) (q x) (q y) k hk col₁ →
          ∃ col : E → Fin k, IsAsymColoring L h x y k hk col := by
        intro col₁ hcol₁
        rcases lem_mixed2_level_identity hinS houtS (by omega) hne_e col₁ with ⟨col₀, hId⟩
        refine hL₀_lift col₀ fun I hI => ?_
        rcases hId I hI with ⟨zbar, hzbar_eq, hL1_in, hL2_in, hcounts⟩
        let L₁s := Finset.univ.filter fun w => 1 ≤ zbar w
        let L₂s := Finset.univ.filter fun w => 2 ≤ zbar w
        have hzh : zbar (q h) = if h ∈ I then 1 else 0 := by
          rw [hzbar_eq h]; simp [hh_notS]
        have hshore_of_out : ∀ M : Finset {w : Q // w ≠ L₀.head e},
            (L₁.outArcs M).Nonempty → L₁.inDeg M = 0 → L₁.IsIdealShore M := by
          intro M ⟨a, ha⟩ hin0
          have ha' := Finset.mem_filter.mp ha
          exact ⟨isShore_iff.mpr ⟨⟨L₁.tail a, ha'.2.1⟩, ⟨L₁.head a, Finset.mem_compl.mpr ha'.2.2⟩⟩, hin0⟩
        have hne_L : (L₁.outArcs L₁s).Nonempty ∨ (L₁.outArcs L₂s).Nonempty := by
          have hout_pos : 0 < (L₀.outArcs I).card := by
            have h2 := (hL₀_loc.conn I hI.1).1
            rw [L₀.cutDeg_eq_outDeg_of_inDeg_zero hI.2] at h2
            exact lt_of_lt_of_le (by omega) h2
          rcases Finset.card_pos.mp hout_pos with ⟨a₀, ha₀⟩
          have hpos : 0 < ((L₀.outArcs I).filter fun a => col₀ a = col₀ a₀).card :=
            Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
          rw [hcounts (col₀ a₀)] at hpos
          change 0 < ((L₁.outArcs L₁s).filter fun a => col₁ a = col₀ a₀).card +
              ((L₁.outArcs L₂s).filter fun a => col₁ a = col₀ a₀).card at hpos
          by_cases h1 : 0 < ((L₁.outArcs L₁s).filter fun a => col₁ a = col₀ a₀).card
          · left; rcases Finset.card_pos.mp h1 with ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).1⟩
          · right
            have h2 : 0 < ((L₁.outArcs L₂s).filter fun a => col₁ a = col₀ a₀).card := by omega
            rcases Finset.card_pos.mp h2 with ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).1⟩
        have hfrom_L1 : ∀ {c : Fin k}, (∃ a ∈ L₁.outArcs L₁s, col₁ a = c) →
            ∃ a ∈ L₀.outArcs I, col₀ a = c := by
          rintro c ⟨a, ha, hac⟩
          have hpos : 0 < ((L₀.outArcs I).filter fun a => col₀ a = c).card := by
            rw [hcounts c]
            change 0 < ((L₁.outArcs L₁s).filter fun a => col₁ a = c).card +
                ((L₁.outArcs L₂s).filter fun a => col₁ a = c).card
            have : 0 < ((L₁.outArcs L₁s).filter fun a => col₁ a = c).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hac⟩⟩
            omega
          rcases Finset.card_pos.mp hpos with ⟨a', ha'⟩
          exact ⟨a', (Finset.mem_filter.mp ha').1, (Finset.mem_filter.mp ha').2⟩
        have hfrom_L2 : ∀ {c : Fin k}, (∃ a ∈ L₁.outArcs L₂s, col₁ a = c) →
            ∃ a ∈ L₀.outArcs I, col₀ a = c := by
          rintro c ⟨a, ha, hac⟩
          have hpos : 0 < ((L₀.outArcs I).filter fun a => col₀ a = c).card := by
            rw [hcounts c]
            change 0 < ((L₁.outArcs L₁s).filter fun a => col₁ a = c).card +
                ((L₁.outArcs L₂s).filter fun a => col₁ a = c).card
            have : 0 < ((L₁.outArcs L₂s).filter fun a => col₁ a = c).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hac⟩⟩
            omega
          rcases Finset.card_pos.mp hpos with ⟨a', ha'⟩
          exact ⟨a', (Finset.mem_filter.mp ha').1, (Finset.mem_filter.mp ha').2⟩
        -- Helper: if `L₂s` has any outgoing arc, `L₂s` is an ideal avoiding `q h` (since `zbar (q h) ≤ 1 < 2`)!
        have hall_if_L2 : (L₁.outArcs L₂s).Nonempty → ∀ c : Fin k, ∃ a ∈ L₀.outArcs I, col₀ a = c := by
          intro h2ne c
          have hL2_id := hshore_of_out L₂s h2ne hL2_in
          have hqh_not2 : q h ∉ L₂s := by
            simp only [L₂s, Finset.mem_filter, Finset.mem_univ, true_and, hzh]
            split_ifs <;> omega
          exact hfrom_L2 ((hcol₁ L₂s hL2_id).1 (Or.inl hqh_not2) c)
        have hall_if_nh : h ∉ I → ∀ c : Fin k, ∃ a ∈ L₀.outArcs I, col₀ a = c := by
          intro hnh c
          rcases hne_L with h1ne | h2ne
          · have hL1_id := hshore_of_out L₁s h1ne hL1_in
            have hqh_not1 : q h ∉ L₁s := by
              simp only [L₁s, Finset.mem_filter, Finset.mem_univ, true_and, hzh, hnh, ↓reduceIte]; omega
            exact hfrom_L1 ((hcol₁ L₁s hL1_id).1 (Or.inl hqh_not1) c)
          · exact hall_if_L2 h2ne c
        have hmem_L1_of_mem : ∀ v ∈ I, q v ∈ L₁s := by
          intro v hv
          dsimp only [L₁s]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hzbar_eq v]
          simp [hv]
        refine ⟨?_, ?_, ?_⟩
        · rintro (hnh | ⟨hhI, hxI, hyI⟩) c
          · exact hall_if_nh hnh c
          · by_cases h2ne : (L₁.outArcs L₂s).Nonempty
            · exact hall_if_L2 h2ne c
            · have h1ne : (L₁.outArcs L₁s).Nonempty := hne_L.resolve_right h2ne
              have hL1_id := hshore_of_out L₁s h1ne hL1_in
              exact hfrom_L1 ((hcol₁ L₁s hL1_id).1
                (Or.inr ⟨hmem_L1_of_mem h hhI, hmem_L1_of_mem x hxI, hmem_L1_of_mem y hyI⟩) c)
        · intro hhI _
          by_cases h2ne : (L₁.outArcs L₂s).Nonempty
          · exact hall_if_L2 h2ne ⟨0, by omega⟩
          · have h1ne : (L₁.outArcs L₁s).Nonempty := hne_L.resolve_right h2ne
            have hL1_id := hshore_of_out L₁s h1ne hL1_in
            have hqh1 : q h ∈ L₁s := hmem_L1_of_mem h hhI
            by_cases hqy1 : q y ∈ L₁s
            · by_cases hqx1 : q x ∈ L₁s
              · exact hfrom_L1 ((hcol₁ L₁s hL1_id).1 (Or.inr ⟨hqh1, hqx1, hqy1⟩) ⟨0, by omega⟩)
              · exact hfrom_L1 ((hcol₁ L₁s hL1_id).2.2 hqh1 hqy1 hqx1).1
            · exact hfrom_L1 ((hcol₁ L₁s hL1_id).2.1 hqh1 hqy1)
        · intro hhI hyI _
          by_cases h2ne : (L₁.outArcs L₂s).Nonempty
          · exact ⟨hall_if_L2 h2ne ⟨0, by omega⟩, hall_if_L2 h2ne ⟨1, by omega⟩⟩
          · have h1ne : (L₁.outArcs L₁s).Nonempty := hne_L.resolve_right h2ne
            have hL1_id := hshore_of_out L₁s h1ne hL1_in
            have hqh1 : q h ∈ L₁s := hmem_L1_of_mem h hhI
            have hqy1 : q y ∈ L₁s := hmem_L1_of_mem y hyI
            by_cases hqx1 : q x ∈ L₁s
            · exact ⟨hfrom_L1 ((hcol₁ L₁s hL1_id).1 (Or.inr ⟨hqh1, hqx1, hqy1⟩) ⟨0, by omega⟩),
                hfrom_L1 ((hcol₁ L₁s hL1_id).1 (Or.inr ⟨hqh1, hqx1, hqy1⟩) ⟨1, by omega⟩)⟩
            · exact ⟨hfrom_L1 ((hcol₁ L₁s hL1_id).2.2 hqh1 hqy1 hqx1).1,
                hfrom_L1 ((hcol₁ L₁s hL1_id).2.2 hqh1 hqy1 hqx1).2⟩
      -- Recurse on `L₁`!
      rcases ih L₁ (q h) (q x) (q y) t k hk hcard₁ hL₁_loc with
        ⟨col₁, hcol₁⟩ | ⟨Q', E', _, _, _, _, L', h', x', y', hred', hlift'⟩
      · exact Or.inl (hL₁_lift col₁ hcol₁)
      · exact Or.inr ⟨Q', E', inferInstance, inferInstance, inferInstance, inferInstance,
          L', h', x', y', hred', fun col' hcol' =>
            let ⟨col₁, hcol₁⟩ := hlift' col' hcol'
            hL₁_lift col₁ hcol₁⟩
    · -- No mixed 2-edge cut remains in `L₀`! `L₀` is a reduced local shore!
      push Not at hmix
      refine Or.inr ⟨Q, {e : E // L.tail e ≠ L.head e}, inferInstance, inferInstance,
        inferInstance, inferInstance, L₀, h, x, y, ?_, hL₀_lift⟩
      refine ⟨hQ2, L.delLoops_isLoopless, hL₀_loc, ?_⟩
      intro v hv2
      have hv_shore : IsShore ({v} : Finset Q) := by
        refine isShore_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
        have hcard_gt1 : 1 < (Finset.univ : Finset Q).card := by
          rw [Finset.card_univ]; omega
        rcases Finset.exists_mem_ne hcard_gt1 v with ⟨w, _, hne⟩
        exact ⟨w, Finset.mem_compl.mpr (by simp [hne])⟩
      have hconn_v := (hL₀_loc.conn {v} hv_shore).2
      have hsum_deg := L₀.cutDeg_eq_outDeg_add_inDeg {v}
      constructor
      · by_contra hboth
        push Not at hboth
        have hin1 : L₀.inDeg {v} = 1 := by omega
        have hout1 : L₀.outDeg {v} = 1 := by omega
        exact hmix {v} hv_shore hin1 hout1
      · simp only [Finset.card_singleton, lt_self_iff_false, ↓reduceIte, add_zero] at hconn_v
        omega

end LocalContractions

/-! ### Local root sets `(3.1)`, Demand Table `(3.2)`, and Proposition 3.3 -/

section LocalRootSets

variable {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E]

/-- Outward root sets `(3.1)`: `A_0 = {x}`, `A_1 = {h, y}`, `A_i = {h}` for `i ≥ 2`. -/
def localA (h x y : Q) (k : ℕ) (i : Fin k) : Finset Q :=
  if i.1 = 0 then {x} else if i.1 = 1 then {h, y} else {h}

/-- Inward destination sets `(3.1)`: `B_0 = {x}`, `B_1 = {y}`, `B_i = {h, x, y}` for `i ≥ 2`. -/
def localB (h x y : Q) (k : ℕ) (i : Fin k) : Finset Q :=
  if i.1 = 0 then {x} else if i.1 = 1 then {y} else {h, x, y}

/-- Red demand `j_R(I) = #{i : I ∩ A_i = ∅}` on subsets `I ⊆ Q`. -/
def localJR (h x y : Q) (k : ℕ) (I : Finset Q) : ℕ :=
  countMissing (localA h x y k) I

/-- Blue demand `j_B(F) = #{i : F ∩ B_i = ∅}` on subsets `F ⊆ Q`. -/
def localJB (h x y : Q) (k : ℕ) (F : Finset Q) : ℕ :=
  countMissing (localB h x y k) F

omit [Fintype Q] in
lemma localA_nonempty (h x y : Q) (k : ℕ) (i : Fin k) : (localA h x y k i).Nonempty := by
  unfold localA; split_ifs <;> simp

omit [Fintype Q] in
lemma localB_nonempty (h x y : Q) (k : ℕ) (i : Fin k) : (localB h x y k i).Nonempty := by
  unfold localB; split_ifs <;> simp

lemma localJR_decreasingSupermodular (h x y : Q) (k : ℕ) :
    IsDecreasingSupermodular (localJR h x y k) :=
  countMissing_isDecreasingSupermodular (localA h x y k) (localA_nonempty h x y k)

lemma localJB_decreasingSupermodular (h x y : Q) (k : ℕ) :
    IsDecreasingSupermodular (localJB h x y k) :=
  countMissing_isDecreasingSupermodular (localB h x y k) (localB_nonempty h x y k)

omit [Fintype Q] in
/-- Exact closed-form evaluation of `localJR` (Table `(3.2)`). -/
lemma localJR_eq (h x y : Q) {k : ℕ} (hk : 2 ≤ k) (I : Finset Q) :
    localJR h x y k I =
      (if x ∉ I then 1 else 0) +
      (if h ∉ I ∧ y ∉ I then 1 else 0) +
      (if h ∉ I then k - 2 else 0) := by
  unfold localJR countMissing
  have hsum : (Finset.univ.filter fun i : Fin k => Disjoint I (localA h x y k i)).card =
      ∑ i : Fin k, if Disjoint I (localA h x y k i) then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [hsum]
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro he; have := congrArg Fin.val he; dsimp [i0, i1] at this; omega
  have hrest_card : ((Finset.univ.erase i0).erase i1).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩)]
  have h0 : (if Disjoint I (localA h x y k i0) then 1 else 0) = if x ∉ I then 1 else 0 := by
    simp [localA, i0]
  have h1 : (if Disjoint I (localA h x y k i1) then 1 else 0) = if h ∉ I ∧ y ∉ I then 1 else 0 := by
    simp [localA, i1]
  have h2 : ∑ i ∈ (Finset.univ.erase i0).erase i1,
        (if Disjoint I (localA h x y k i) then 1 else 0) = if h ∉ I then k - 2 else 0 := by
    have hconst : ∀ i ∈ (Finset.univ.erase i0).erase i1,
        (if Disjoint I (localA h x y k i) then 1 else 0) = if h ∉ I then 1 else 0 := by
      intro i hi
      have hne1 : i.1 ≠ 1 := fun h1' => Finset.ne_of_mem_erase hi (Fin.ext h1')
      have hne0 : i.1 ≠ 0 := fun h0' =>
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi) (Fin.ext h0')
      simp [localA, hne0, hne1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hrest_card]
    split_ifs <;> simp
  rw [h0, h1, h2]; omega

omit [Fintype Q] in
/-- Exact closed-form evaluation of `localJB` on a filter `F` (Table `(3.2)`). -/
lemma localJB_eq (h x y : Q) {k : ℕ} (hk : 2 ≤ k) (F : Finset Q) :
    localJB h x y k F =
      (if x ∉ F then 1 else 0) +
      (if y ∉ F then 1 else 0) +
      (if h ∉ F ∧ x ∉ F ∧ y ∉ F then k - 2 else 0) := by
  unfold localJB countMissing
  have hsum : (Finset.univ.filter fun i : Fin k => Disjoint F (localB h x y k i)).card =
      ∑ i : Fin k, if Disjoint F (localB h x y k i) then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [hsum]
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro he; have := congrArg Fin.val he; dsimp [i0, i1] at this; omega
  have hrest_card : ((Finset.univ.erase i0).erase i1).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩)]
  have h0 : (if Disjoint F (localB h x y k i0) then 1 else 0) = if x ∉ F then 1 else 0 := by
    simp [localB, i0]
  have h1 : (if Disjoint F (localB h x y k i1) then 1 else 0) = if y ∉ F then 1 else 0 := by
    simp [localB, i1]
  have h2 : ∑ i ∈ (Finset.univ.erase i0).erase i1,
        (if Disjoint F (localB h x y k i) then 1 else 0) = if h ∉ F ∧ x ∉ F ∧ y ∉ F then k - 2 else 0 := by
    have hconst : ∀ i ∈ (Finset.univ.erase i0).erase i1,
        (if Disjoint F (localB h x y k i) then 1 else 0) = if h ∉ F ∧ x ∉ F ∧ y ∉ F then 1 else 0 := by
      intro i hi
      have hne1 : i.1 ≠ 1 := fun h1' => Finset.ne_of_mem_erase hi (Fin.ext h1')
      have hne0 : i.1 ≠ 0 := fun h0' =>
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi) (Fin.ext h0')
      simp [localB, hne0, hne1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hrest_card]
    split_ifs <;> simp
  rw [h0, h1, h2]; omega

/-- Lemma 3.2 applied to the local root sets `(3.1)`: any red-blue bipartition `(R, E \ R)`
meeting `localJR` on ideals and `localJB` on filters yields an `IsAsymColoring` of `L`. -/
theorem lem_local_split_to_asymColoring (L : Digraph Q E) (h x y : Q) (k : ℕ) (hk : 2 ≤ k)
    (R : Finset E)
    (hR : ∀ I : Finset Q, L.IsIdealShore I → localJR h x y k I ≤ (L.outArcs I ∩ R).card)
    (hB : ∀ F : Finset Q, L.IsFilterShore F →
      localJB h x y k F ≤ (L.inArcs F ∩ (Finset.univ \ R)).card) :
    ∃ col : E → Fin k, IsAsymColoring L h x y k hk col := by
  have hR' : ∀ I : Finset Q, L.IsIdealShore I →
      (Finset.univ.filter fun i : Fin k => Disjoint (localA h x y k i) I).card ≤
      (L.cut I ∩ R).card := by
    intro I hI
    rw [L.cut_eq_outArcs_of_inDeg_zero hI.2]
    simpa only [localJR, countMissing, disjoint_comm] using hR I hI
  have hB' : ∀ F : Finset Q, L.IsFilterShore F →
      (Finset.univ.filter fun i : Fin k => Disjoint (localB h x y k i) F).card ≤
      (L.cut F ∩ Rᶜ).card := by
    intro F hF
    rw [L.cut_eq_inArcs_of_outDeg_zero hF.2, Finset.compl_eq_univ_sdiff]
    simpa only [localJB, countMissing, disjoint_comm] using hB F hF
  rcases lem_split_to_coloring L (by omega : 1 ≤ k) (localA h x y k) (localB h x y k)
      (localA_nonempty h x y k) (localB_nonempty h x y k) R hR' hB' with ⟨col, hcol⟩
  refine ⟨col, fun I hI => ?_⟩
  have hcov := hcol I hI
  have hcov_out : ∀ i : Fin k, Disjoint (localA h x y k i) I ∨ Disjoint (localB h x y k i) Iᶜ →
      ∃ e ∈ L.outArcs I, col e = i := by
    intro i hi
    rcases hcov i hi with ⟨e, he, hec⟩
    rw [L.cut_eq_outArcs_of_inDeg_zero hI.2] at he
    exact ⟨e, he, hec⟩
  refine ⟨?_, ?_, ?_⟩
  · -- High ideal (`h ∉ I` or `h, x, y ∈ I`): every `i : Fin k` is covered!
    rintro (hnh | ⟨hhI, hxI, hyI⟩) i
    · apply hcov_out i
      by_cases hi0 : i.1 = 0
      · by_cases hxI : x ∈ I
        · right; simp [localB, hi0, hxI]
        · left; simp [localA, hi0, hxI]
      · by_cases hi1 : i.1 = 1
        · by_cases hyI : y ∈ I
          · right; simp [localB, hi1, hyI]
          · left; simp [localA, hi1, hnh, hyI]
        · left; simp [localA, hi0, hi1, hnh]
    · apply hcov_out i
      right
      unfold localB
      split_ifs <;> simp [hhI, hxI, hyI]
  · -- `h ∈ I, y ∉ I`: color `0` (`{x}` in `A_0` and `B_0`) is always covered!
    intro _ _
    apply hcov_out ⟨0, by omega⟩
    by_cases hxI : x ∈ I
    · right; simp [localB, hxI]
    · left; simp [localA, hxI]
  · -- `h ∈ I, y ∈ I, x ∉ I`: colors `0` (via `A_0 = {x}`) and `1` (via `B_1 = {y}`) are covered!
    intro _ hyI hnx
    exact ⟨hcov_out ⟨0, by omega⟩ (Or.inl (by simp [localA, hnx])),
      hcov_out ⟨1, by omega⟩ (Or.inr (by simp [localB, hyI]))⟩

/-- Proposition 3.3 (Positive-cost row bounds and degree-2 terminals):
on a reduced local shore `(L, h, x, y)` with `k ≥ 3` and `t = 4 * (k - 1)`:
(i) Every positive-cost red ideal (`2 ≤ localJR I`) satisfies `4 * (localJR I - 1) ≤ L.outDeg I`
    and every positive-cost blue filter (`2 ≤ localJB F`) satisfies `4 * (localJB F - 1) ≤ L.inDeg F`.
(ii) Every positive-cost red ideal avoids `h` (`h ∉ I`) and every positive-cost blue filter avoids
     both `x` and `y` (`x ∉ F ∧ y ∉ F`).
(iii) Every degree-2 vertex of `L` is either a source equal to `h` or a sink belonging to `{x, y}`. -/
theorem prop_row_facts {L : Digraph Q E} {h x y : Q} {k : ℕ} (hk : 3 ≤ k)
    (hred : IsReducedLocalShore L h x y (4 * (k - 1))) :
    (∀ I : Finset Q, L.IsIdealShore I → 2 ≤ localJR h x y k I →
      4 * (localJR h x y k I - 1) ≤ L.outDeg I ∧ h ∉ I) ∧
    (∀ F : Finset Q, L.IsFilterShore F → 2 ≤ localJB h x y k F →
      4 * (localJB h x y k F - 1) ≤ L.inDeg F ∧ x ∉ F ∧ y ∉ F) ∧
    (∀ v : Q, L.cutDeg {v} = 2 →
      (L.inDeg {v} = 0 ∧ v = h) ∨ (L.outDeg {v} = 0 ∧ (v = x ∨ v = y))) := by
  have hk2 : 2 ≤ k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro I hI hj
    rw [localJR_eq h x y hk2 I] at hj ⊢
    have hnh : h ∉ I := by
      by_contra hhI; simp only [hhI, not_true_eq_false, false_and, ↓reduceIte] at hj
      split_ifs at hj <;> omega
    refine ⟨?_, hnh⟩
    have hd := (hred.localShore.dicut I hI).1 hnh
    by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I <;>
      simp only [hnh, hxI, hyI, not_true_eq_false, not_false_eq_true, and_self, and_false,
        or_self, true_or, or_true, ↓reduceIte] at hd hj ⊢ <;> omega
  · intro F hF hj
    rw [localJB_eq h x y hk2 F] at hj ⊢
    have hI : L.IsIdealShore Fᶜ := Digraph.isFilterShore_iff_isIdealShore_compl.mp hF
    have hin_eq : L.inDeg F = L.outDeg Fᶜ := by rw [Digraph.outDeg_compl]
    rw [hin_eq]
    have hxy : x ∉ F ∧ y ∉ F := by
      by_cases hxF : x ∈ F <;> by_cases hyF : y ∈ F
      · simp [hxF, hyF] at hj
      · simp [hxF, hyF] at hj
      · simp [hxF, hyF] at hj
      · exact ⟨hxF, hyF⟩
    refine ⟨?_, hxy⟩
    have hxI : x ∈ Fᶜ := Finset.mem_compl.mpr hxy.1
    have hyI : y ∈ Fᶜ := Finset.mem_compl.mpr hxy.2
    by_cases hhF : h ∈ F
    · have hnhI : h ∉ Fᶜ := fun hm => (Finset.mem_compl.mp hm) hhF
      have hd := (hred.localShore.dicut Fᶜ hI).1 hnhI
      simp only [hxI, true_or, ↓reduceIte] at hd
      simp only [hhF, hxy.1, hxy.2, not_true_eq_false, not_false_eq_true, false_and, ↓reduceIte]
      omega
    · have hhI : h ∈ Fᶜ := Finset.mem_compl.mpr hhF
      have hd := (hred.localShore.dicut Fᶜ hI).2 ⟨hhI, hxI, hyI⟩
      simp only [hhF, hxy.1, hxy.2, not_false_eq_true, and_self, ↓reduceIte]
      omega
  · intro v hv2
    have hv_shore : IsShore ({v} : Finset Q) := by
      refine isShore_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
      have hcard_gt1 : 1 < (Finset.univ : Finset Q).card := by
        rw [Finset.card_univ]; have := hred.card_ge_two; omega
      rcases Finset.exists_mem_ne hcard_gt1 v with ⟨w, _, hne⟩
      exact ⟨w, Finset.mem_compl.mpr (by simp [hne])⟩
    rcases (hred.deg_two_ext v hv2).1 with hin0 | hout0
    · left
      refine ⟨hin0, ?_⟩
      have hI : L.IsIdealShore {v} := ⟨hv_shore, hin0⟩
      have hout2 : L.outDeg {v} = 2 := by rw [← L.cutDeg_eq_outDeg_of_inDeg_zero hin0, hv2]
      by_contra hne
      have hnh : h ∉ ({v} : Finset Q) := by simp [Ne.symm hne]
      have hd := (hred.localShore.dicut {v} hI).1 hnh
      split_ifs at hd <;> omega
    · right
      refine ⟨hout0, ?_⟩
      have hI : L.IsIdealShore ({v}ᶜ) :=
        Digraph.isFilterShore_iff_isIdealShore_compl.mp ⟨hv_shore, hout0⟩
      have hout2 : L.outDeg ({v}ᶜ) = 2 := by
        rw [← L.cutDeg_eq_outDeg_of_inDeg_zero hI.2, Digraph.cutDeg_compl, hv2]
      by_contra hne
      push Not at hne
      have hxI : x ∈ ({v}ᶜ : Finset Q) := Finset.mem_compl.mpr (by simp [Ne.symm hne.1])
      have hyI : y ∈ ({v}ᶜ : Finset Q) := Finset.mem_compl.mpr (by simp [Ne.symm hne.2])
      by_cases hhI : h ∈ ({v}ᶜ : Finset Q)
      · have hd := (hred.localShore.dicut ({v}ᶜ) hI).2 ⟨hhI, hxI, hyI⟩; omega
      · have hd := (hred.localShore.dicut ({v}ᶜ) hI).1 hhI
        simp only [hxI, true_or, ↓reduceIte] at hd; omega

end LocalRootSets

end WoodallStrictQuarter
