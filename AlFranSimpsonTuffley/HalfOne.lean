module

public import AlFranSimpsonTuffley.ReachSplit

@[expose] public section

/-!
# Half 1 (`reach_irreducible_lower_face`) and AST19 Theorem 8.2 (`ast19_theorem_8_2`)

This module completes the inductive proof of Al Fran, Simpson & Tuffley (2019),
Theorem 8.2:
1. `uRoot`: upright upper-forest root map and its subset / reachability / cut properties.
2. `minRedCard`: minimal proper nonempty reducible subset size of a lower signature,
   with strict-increase lemmas under `(a ∈ A₁, b ∉ A₁)` exchanges.
3. `upright_reducible_props`: structural localization of upright lower trees with a
   reducible subset `A` (`f_L v ∉ A` outside `Q_A`, `hA_in_QA`, and `f_L V = b` on `V \ A = {b}`).
4. `replaceSubcubeTree_lower_connected_and_sig`: lifting a lower-signature-preserving
   subcube tree replacement `Q_{A ∪ {last}}` back to `Q_{m+1}` while preserving lower
   connectivity, lower signature, `hA_in_QA`, outside `B`-edges, and upper non-reachability
   to any outside vacancy `V`.
5. `slide_edge_to_target_in_irred_cube`: sliding an existing upper edge inside an
   irreducible lower subcube `Q_{k+1}` to be incident to any target vertex `u*`.
6. `three_line_boundary_or_QA_and_vac`: either there is an upper `A`-edge inside `Q_A`
   together with an outside vacancy `V ⊈ A`, OR there is an outside upper `A`-edge
   `(W, W.erase a)` separated in `U` from `W.erase (f_L W)`.
7. `break_reducible_size_two_12`: unified resolution of the `L a₀ = 1, L b₀ = 2` case
   via `vacancy_descent_step`, `Q_3` subcube lifting (`hIH 3`), and `exchange_of_reducible_split`.
8. `reach_irreducible_lower_face`: strong induction on `m - minRedCard L` sliding any
   upright tree of ordered irreducible signature `I` to an upright tree with irreducible
   lower face `L`.
9. `ast19_theorem_8_2`: full inductive step combining `exists_upright_slideReachable`,
   `reach_irreducible_lower_face`, `reach_water_split_of_irreducible`, and basin-class
   connectivity.
-/

namespace AlFranSimpsonTuffley

open Finset

/-! ### Section 1: Face-preserving upright conversion & upper-forest root `uRoot` -/

private theorem isSignature_of_spanningTree {n : ℕ} (T : SpanningTree n) :
    IsSignature (signature T) := ⟨T, rfl⟩

private theorem flip_ne_self {n : ℕ} (v : Vertex n) (d : Fin n) : flip v d ≠ v := fun h => by
  have h1 := congrArg (fun s => d ∈ s) h
  by_cases hdv : d ∈ v <;> simp [hdv] at h1

private theorem lowerPart_combineUpright {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m) :
    lowerPart (combineUpright f_L g) = f_L := by
  apply Subtype.ext; funext ⟨v, hv⟩
  dsimp only [lowerPart, combineUpright]
  apply Fin.castSucc_injective m
  rw [Fin.castSucc_castPred, dite_eq_right (last_notMem_castLower v)]
  exact congrArg (fun x => (f_L.1 x).castSucc) (Subtype.ext (projLower_castLower v))

private theorem vacancy_descent_step_exists {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    {V : Vertex m} (hVne : V.Nonempty) (hgV : g.1 ⟨V, hVne⟩ = none)
    {W : Vertex m} (hWne : W.Nonempty) (hW_eq : W = V.erase (f_L.1 ⟨V, hVne⟩))
    (c : Fin m) (hgW : g.1 ⟨W, hWne⟩ = some c) :
    ∃ (f_L' : UprightSection m) (g' : UpperAssign m),
      SlideReachable (uprightTree (combineUpright f_L g)) (uprightTree (combineUpright f_L' g')) ∧
      (∀ (w : Vertex m) (hw : w.Nonempty), w ≠ W → f_L'.1 ⟨w, hw⟩ = f_L.1 ⟨w, hw⟩) ∧
      g'.1 ⟨W, hWne⟩ = none ∧
      g'.1 ⟨V, hVne⟩ = some (f_L.1 ⟨W, hWne⟩) ∧
      (∀ (w : Vertex m) (hw : w.Nonempty), w ≠ W → w ≠ V → g'.1 ⟨w, hw⟩ = g.1 ⟨w, hw⟩) ∧
      (∀ d : Fin m, signature (uprightTree f_L') d =
        if d = c ∧ d ≠ f_L.1 ⟨W, hWne⟩ then signature (uprightTree f_L) d + 1
        else if d = f_L.1 ⟨W, hWne⟩ ∧ d ≠ c then signature (uprightTree f_L) d - 1
        else signature (uprightTree f_L) d) := by
  classical
  have hslide := vacancy_descent_step f_L g hVne hgV hWne hW_eq hgW
  dsimp only at hslide
  set b' := f_L.1 ⟨W, hWne⟩
  let f_L' : UprightSection m :=
    ⟨fun v => if v.1 = W then c else f_L.1 v, by
      intro v
      by_cases hv : v.1 = W
      · simp only [hv, ↓reduceIte]; exact g.2 ⟨W, hWne⟩ c hgW
      · simp only [hv, ↓reduceIte]; exact f_L.2 v⟩
  let g' : UpperAssign m :=
    ⟨fun v => if v.1 = W then none else if v.1 = V then some b' else g.1 v, by
      intro v d hd
      dsimp only at hd
      by_cases hvW : v.1 = W
      · simp [hvW] at hd
      · rw [ite_eq_right hvW] at hd
        by_cases hvV : v.1 = V
        · rw [ite_eq_left hvV] at hd
          have := Option.some.inj hd; subst this
          rw [hvV]
          have hmemW : b' ∈ W := f_L.2 ⟨W, hWne⟩
          rw [hW_eq] at hmemW
          exact Finset.erase_subset _ V hmemW
        · rw [ite_eq_right hvV] at hd; exact g.2 v d hd⟩
  have hWV : W ≠ V := by
    intro hEq
    have hlt := Finset.card_erase_lt_of_mem (f_L.2 ⟨V, hVne⟩)
    dsimp only at hlt
    rw [← hW_eq, hEq] at hlt; omega
  refine ⟨f_L', g', hslide, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw hne; simp [f_L', hne]
  · simp [g']
  · simp [g', hWV.symm]
  · intro w hw h1 h2; simp [g', h1, h2]
  · intro d
    rw [uprightTree_signature, uprightTree_signature]
    let Wsub : { v : Vertex m // v.Nonempty } := ⟨W, hWne⟩
    let S := Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f_L.1 v = d
    let S' := Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f_L'.1 v = d
    change S'.card = if d = c ∧ d ≠ b' then S.card + 1 else if d = b' ∧ d ≠ c then S.card - 1 else S.card
    by_cases h1 : d = c ∧ d ≠ b'
    · rw [ite_eq_left h1]
      have hEq : S' = insert Wsub S := by
        ext v; simp only [S, S', Wsub, f_L', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        by_cases hv : v.1 = W
        · have hvEq : v = ⟨W, hWne⟩ := Subtype.ext hv
          subst hvEq; simp [h1.1]
        · have hvNe : v ≠ ⟨W, hWne⟩ := fun h => hv (congrArg Subtype.val h)
          simp [hv, hvNe]
      have hnot : Wsub ∉ S := by
        simp only [S, Wsub, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h1.2.symm
      rw [hEq, Finset.card_insert_of_notMem hnot]
    · rw [ite_eq_right h1]
      by_cases h2 : d = b' ∧ d ≠ c
      · rw [ite_eq_left h2]
        have hEq : S' = S.erase Wsub := by
          ext v; simp only [S, S', Wsub, f_L', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          by_cases hv : v.1 = W
          · have hvEq : v = ⟨W, hWne⟩ := Subtype.ext hv
            subst hvEq; simp [h2.2.symm]
          · have hvNe : v ≠ ⟨W, hWne⟩ := fun h => hv (congrArg Subtype.val h)
            simp [hv, hvNe]
        have hmem : Wsub ∈ S := by
          simp only [S, Wsub, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h2.1.symm
        rw [hEq, Finset.card_erase_of_mem hmem]
      · rw [ite_eq_right h2]
        congr 1; ext v
        simp only [S, S', f_L', Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hv : v.1 = W
        · have hvEq : v = ⟨W, hWne⟩ := Subtype.ext hv
          subst hvEq; simp only [↓reduceIte]
          change c = d ↔ b' = d
          constructor
          · intro hcd; by_contra hbd; exact h1 ⟨hcd.symm, fun h => hbd h.symm⟩
          · intro hbd; by_contra hcd; exact h2 ⟨hbd.symm, fun h => hcd h.symm⟩
        · simp [hv]

/-- Turn any lower-connected spanning tree `T` of `Q_{m+1}` into an upright tree with
the EXACT same lower-face signature. -/
theorem upright_of_lower_connected {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) :
    ∃ f : UprightSection (m + 1),
      SlideReachable T (uprightTree f) ∧
      signature (uprightTree (lowerPart f)) = signature (lowerFaceTree T hconn) := by
  obtain ⟨f', hup_reach, hdir_eq⟩ := exists_upright_preserving_face T (Fin.last m) hconn
  refine ⟨f', hup_reach, ?_⟩
  funext i
  have hconn' : (faceGraph (uprightTree f').1 (Fin.last m)).Connected := by
    rw [← combineUpright_eta f']
    exact combineUpright_lower_connected (lowerPart f') (upperPart f')
  have h1 := lowerFaceTree_signature (uprightTree f') hconn' i
  have h2 := lowerFaceTree_signature T hconn i
  have h3 : lowerFaceTree (uprightTree f') hconn' = uprightTree (lowerPart f') := by
    have hc := combineUpright_lowerFaceTree (lowerPart f') (upperPart f')
    convert hc using 2
    exact congrArg uprightTree (combineUpright_eta f').symm
  rw [h3] at h1
  rw [h1, hdir_eq i.castSucc, ← h2]

/-- Root of a vertex `w : Vertex m` in the upright upper forest `upperFaceGraph (uprightTree (combineUpright f_L g))`:
follows `g`-edges down until reaching `∅` or a vacancy `g r = none`. -/
def uRoot {m : ℕ} (g : UpperAssign m) (w : Vertex m) : Vertex m :=
  if hw : w.Nonempty then
    match hg : g.1 ⟨w, hw⟩ with
    | none => w
    | some d =>
      have _ : (w.erase d).card < w.card := Finset.card_erase_lt_of_mem (g.2 ⟨w, hw⟩ d hg)
      uRoot g (w.erase d)
  else w
termination_by w.card

theorem uRoot_empty {m : ℕ} (g : UpperAssign m) : uRoot g ∅ = ∅ := by
  unfold uRoot; simp

theorem uRoot_of_none {m : ℕ} (g : UpperAssign m) {w : Vertex m} (hw : w.Nonempty)
    (hg : g.1 ⟨w, hw⟩ = none) : uRoot g w = w := by
  unfold uRoot; rw [dite_eq_left hw]; split <;> simp_all

theorem uRoot_of_some {m : ℕ} (g : UpperAssign m) {w : Vertex m} (hw : w.Nonempty)
    {d : Fin m} (hg : g.1 ⟨w, hw⟩ = some d) : uRoot g w = uRoot g (w.erase d) := by
  conv_lhs => unfold uRoot
  rw [dite_eq_left hw]; split <;> simp_all

theorem uRoot_subset {m : ℕ} (g : UpperAssign m) (w : Vertex m) : uRoot g w ⊆ w := by
  induction hn : w.card using Nat.strong_induction_on generalizing w with
  | ind c ih =>
    by_cases hw : w.Nonempty
    · cases hg : g.1 ⟨w, hw⟩ with
      | none => rw [uRoot_of_none g hw hg]
      | some d =>
        rw [uRoot_of_some g hw hg]
        have hlt : (w.erase d).card < c := by rw [← hn]; exact Finset.card_erase_lt_of_mem (g.2 ⟨w, hw⟩ d hg)
        exact (ih _ hlt (w.erase d) rfl).trans (Finset.erase_subset d w)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hw, uRoot_empty]

theorem upperFaceGraph_reachable_uRoot {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    (w : Vertex m) :
    (upperFaceGraph (uprightTree (combineUpright f_L g))).Reachable w (uRoot g w) := by
  induction hn : w.card using Nat.strong_induction_on generalizing w with
  | ind c ih =>
    by_cases hw : w.Nonempty
    · cases hg : g.1 ⟨w, hw⟩ with
      | none => rw [uRoot_of_none g hw hg]
      | some d =>
        rw [uRoot_of_some g hw hg]
        have hadj : (upperFaceGraph (uprightTree (combineUpright f_L g))).Adj w (w.erase d) := by
          rw [combineUpright_upperFaceGraph_adj]; exact Or.inl ⟨hw, d, hg, rfl⟩
        have hlt : (w.erase d).card < c := by rw [← hn]; exact Finset.card_erase_lt_of_mem (g.2 ⟨w, hw⟩ d hg)
        exact hadj.reachable.trans (ih _ hlt (w.erase d) rfl)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hw, uRoot_empty]

theorem uRoot_eq_of_upperFaceGraph_adj {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    {u v : Vertex m}
    (huv : (upperFaceGraph (uprightTree (combineUpright f_L g))).Adj u v) :
    uRoot g u = uRoot g v := by
  rw [combineUpright_upperFaceGraph_adj] at huv
  rcases huv with ⟨hu, d, hgd, rfl⟩ | ⟨hv, d, hgd, rfl⟩
  · exact uRoot_of_some g hu hgd
  · exact (uRoot_of_some g hv hgd).symm

theorem upperFaceGraph_reachable_iff_uRoot_eq {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    {u v : Vertex m} :
    (upperFaceGraph (uprightTree (combineUpright f_L g))).Reachable u v ↔
      uRoot g u = uRoot g v := by
  constructor
  · intro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (uRoot_eq_of_upperFaceGraph_adj f_L g h).trans ih
  · intro hEq
    exact (upperFaceGraph_reachable_uRoot f_L g u).trans
      (hEq ▸ (upperFaceGraph_reachable_uRoot f_L g v).symm)

theorem uRoot_eq_of_subset_agree {m : ℕ} (g g' : UpperAssign m) {w : Vertex m}
    (hagree : ∀ x : Vertex m, x ⊆ w → ∀ hx : x.Nonempty, g'.1 ⟨x, hx⟩ = g.1 ⟨x, hx⟩) :
    uRoot g' w = uRoot g w := by
  induction hn : w.card using Nat.strong_induction_on generalizing w with
  | ind c ih =>
    by_cases hw : w.Nonempty
    · have heq := hagree w (Finset.Subset.refl w) hw
      cases hg : g.1 ⟨w, hw⟩ with
      | none =>
        rw [uRoot_of_none g hw hg, uRoot_of_none g' hw (heq.trans hg)]
      | some d =>
        rw [uRoot_of_some g hw hg, uRoot_of_some g' hw (heq.trans hg)]
        have hlt : (w.erase d).card < c := by rw [← hn]; exact Finset.card_erase_lt_of_mem (g.2 ⟨w, hw⟩ d hg)
        exact ih _ hlt (w := w.erase d)
          (fun x hx hxne => hagree x (hx.trans (Finset.erase_subset d w)) hxne) rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hw, uRoot_empty, uRoot_empty]

theorem exists_some_of_mem_not_mem_uRoot {m : ℕ} (g : UpperAssign m) {w : Vertex m} {a : Fin m}
    (haw : a ∈ w) (hanot : a ∉ uRoot g w) :
    ∃ y : { v : Vertex m // v.Nonempty }, y.1 ⊆ w ∧ g.1 y = some a := by
  induction hn : w.card using Nat.strong_induction_on generalizing w with
  | ind c ih =>
    have hw : w.Nonempty := ⟨a, haw⟩
    cases hg : g.1 ⟨w, hw⟩ with
    | none =>
      rw [uRoot_of_none g hw hg] at hanot
      exact (hanot haw).elim
    | some d =>
      by_cases hda : d = a
      · subst hda; exact ⟨⟨w, hw⟩, Finset.Subset.refl w, hg⟩
      · rw [uRoot_of_some g hw hg] at hanot
        have hlt : (w.erase d).card < c := by rw [← hn]; exact Finset.card_erase_lt_of_mem (g.2 ⟨w, hw⟩ d hg)
        have ha_er : a ∈ w.erase d := Finset.mem_erase.mpr ⟨Ne.symm hda, haw⟩
        obtain ⟨y, hy_sub, hyg⟩ := ih _ hlt ha_er hanot rfl
        exact ⟨y, hy_sub.trans (Finset.erase_subset d w), hyg⟩

/-! ### Section 2: `minRedCard` and strict-increase lemmas -/

/-- Minimal cardinality of a proper nonempty reducible subset of `L` (`m` if `L` has none). -/
noncomputable def minRedCard {m : ℕ} (L : Fin m → ℕ) : ℕ := by
  classical
  let R := Finset.univ.filter fun A : Finset (Fin m) =>
    A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, L d = 2 ^ A.card - 1
  exact if hR : R.Nonempty then (R.image Finset.card).min' (hR.image _) else m

theorem minRedCard_le {m : ℕ} (L : Fin m → ℕ) : minRedCard L ≤ m := by
  classical
  unfold minRedCard
  dsimp only
  split_ifs with hR
  · obtain ⟨A, _, hcard⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hR.image Finset.card))
    rw [← hcard]
    have := Finset.card_le_univ A
    simpa using this
  · exact le_rfl

theorem minRedCard_eq_iff_isIrreducible {m : ℕ} {L : Fin m → ℕ} (hL : IsSignature L) :
    minRedCard L = m ↔ IsIrreducible L := by
  classical
  let R := Finset.univ.filter fun A : Finset (Fin m) =>
    A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, L d = 2 ^ A.card - 1
  have hR_iff : R.Nonempty ↔ IsReducible L := by
    constructor
    · rintro ⟨A, hA⟩; exact ⟨A, (Finset.mem_filter.mp hA).2⟩
    · rintro ⟨A, h1, h2, h3⟩; exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  unfold minRedCard
  change (if hR : R.Nonempty then (R.image Finset.card).min' (hR.image _) else m) = m ↔
    IsIrreducible L
  by_cases hR : R.Nonempty
  · rw [dite_eq_left hR]
    have hlt : (R.image Finset.card).min' (hR.image _) < m := by
      obtain ⟨A, hAR, hcard⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hR.image Finset.card))
      rw [← hcard]
      have hneU : A ≠ Finset.univ := (Finset.mem_filter.mp hAR).2.2.1
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hneU)
      simpa using this
    have hred : IsReducible L := hR_iff.mp hR
    constructor
    · intro hEq; omega
    · intro hirr; exact (hirr.2 hred).elim
  · rw [dite_eq_right hR]
    exact ⟨fun _ => ⟨hL, fun hred => hR (hR_iff.mpr hred)⟩, fun _ => rfl⟩

theorem minRedCard_eq_of_min_reducible {m : ℕ} {L : Fin m → ℕ}
    {A : Finset (Fin m)} (hAne : A.Nonempty) (hAneU : A ≠ Finset.univ)
    (hAsum : ∑ d ∈ A, L d = 2 ^ A.card - 1)
    (hAmin : ∀ B : Finset (Fin m), B.Nonempty → ∑ d ∈ B, L d = 2 ^ B.card - 1 → A ⊆ B) :
    minRedCard L = A.card := by
  classical
  let R := Finset.univ.filter fun S : Finset (Fin m) =>
    S.Nonempty ∧ S ≠ Finset.univ ∧ ∑ d ∈ S, L d = 2 ^ S.card - 1
  have hAR : A ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAne, hAneU, hAsum⟩
  have hRne : R.Nonempty := ⟨A, hAR⟩
  unfold minRedCard
  change (if hR : R.Nonempty then (R.image Finset.card).min' (hR.image _) else m) = A.card
  rw [dite_eq_left hRne]
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A, hAR, rfl⟩)
  · apply Finset.le_min'
    intro k hk
    obtain ⟨B, hBR, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hBne, _, hBsum⟩ := (Finset.mem_filter.mp hBR).2
    exact Finset.card_le_card (hAmin B hBne hBsum)

theorem minRedCard_ge_of_forall_reducible {m : ℕ} {L : Fin m → ℕ} {k : ℕ} (hkm : k ≤ m)
    (h : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ →
      ∑ d ∈ S, L d = 2 ^ S.card - 1 → k ≤ S.card) :
    k ≤ minRedCard L := by
  classical
  let R := Finset.univ.filter fun S : Finset (Fin m) =>
    S.Nonempty ∧ S ≠ Finset.univ ∧ ∑ d ∈ S, L d = 2 ^ S.card - 1
  unfold minRedCard
  change k ≤ if hR : R.Nonempty then (R.image Finset.card).min' (hR.image _) else m
  by_cases hR : R.Nonempty
  · rw [dite_eq_left hR]
    apply Finset.le_min'
    intro c hc
    obtain ⟨S, hSR, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hSR).2
    exact h S h1 h2 h3
  · rw [dite_eq_right hR]; exact hkm

/-- Exchanging `b ∉ A₁` for `a ∈ A₁` when `A₁` is the minimal reducible set of `L` with
`2 ≤ |A₁| < m` strictly increases `minRedCard`: `|A₁| + 1 ≤ minRedCard L'`. -/
theorem minRedCard_gt_of_exchange_ge_two {m : ℕ} {L L' : Fin m → ℕ} (hL : IsSignature L)
    {A₁ : Finset (Fin m)} (_hA₁ne : A₁.Nonempty) (hA₁neU : A₁ ≠ Finset.univ)
    (hA₁sum : ∑ d ∈ A₁, L d = 2 ^ A₁.card - 1)
    (hA₁min : ∀ B : Finset (Fin m), B.Nonempty → ∑ d ∈ B, L d = 2 ^ B.card - 1 → A₁ ⊆ B)
    (hA₁ge2 : 2 ≤ A₁.card)
    {a b : Fin m} (ha : a ∈ A₁) (hb : b ∉ A₁)
    (hsa : L' a = L a + 1) (hsb : L' b + 1 = L b)
    (hsother : ∀ j : Fin m, j ≠ a → j ≠ b → L' j = L j) :
    A₁.card + 1 ≤ minRedCard L' := by
  have hA₁lt : A₁.card < m := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hA₁neU); simpa using this
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hLb_ge : 2 ^ A₁.card ≤ L b := reducible_val_ge hL hA₁sum hb
  obtain ⟨_, hineqL⟩ := (isSignature_iff L).mp hL
  refine minRedCard_ge_of_forall_reducible (by omega) fun S hSne _ hSsum => ?_
  by_contra hlt
  push Not at hlt
  have hS_le : S.card ≤ A₁.card := by omega
  have hSL_ge : 2 ^ S.card - 1 ≤ ∑ d ∈ S, L d := hineqL S
  by_cases hbS : b ∈ S
  · by_cases haS : a ∈ S
    · have hsum_eq : ∑ d ∈ S, L' d = ∑ d ∈ S, L d := by
        have h1 : ∑ d ∈ S, L' d = L' a + L' b + ∑ d ∈ (S.erase b).erase a, L' d := by
          rw [← Finset.add_sum_erase S L' hbS]
          rw [← Finset.add_sum_erase (S.erase b) L' (Finset.mem_erase.mpr ⟨hab, haS⟩)]
          ring
        have h2 : ∑ d ∈ S, L d = L a + L b + ∑ d ∈ (S.erase b).erase a, L d := by
          rw [← Finset.add_sum_erase S L hbS]
          rw [← Finset.add_sum_erase (S.erase b) L (Finset.mem_erase.mpr ⟨hab, haS⟩)]
          ring
        have hrest : ∑ d ∈ (S.erase b).erase a, L' d = ∑ d ∈ (S.erase b).erase a, L d :=
          Finset.sum_congr rfl fun j hj =>
            hsother j (Finset.mem_erase.mp hj).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [h1, h2, hsa, hrest]; omega
      have hA₁sub : A₁ ⊆ S := hA₁min S hSne (hsum_eq.symm.trans hSsum)
      have hlt_card : A₁.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA₁sub, fun hEq => hb (hEq ▸ hbS)⟩)
      omega
    · -- b ∈ S, a ∉ S -> ∑_{d ∈ S} L d = 2 ^ S.card
      have hsum_diff : ∑ d ∈ S, L' d + 1 = ∑ d ∈ S, L d := by
        rw [← Finset.add_sum_erase S L' hbS, ← Finset.add_sum_erase S L hbS]
        have hrest : ∑ d ∈ S.erase b, L' d = ∑ d ∈ S.erase b, L d :=
          Finset.sum_congr rfl fun j hj =>
            hsother j (fun h => haS (h ▸ (Finset.mem_erase.mp hj).2)) (Finset.mem_erase.mp hj).1
        rw [hrest]; omega
      have hSL_eq : ∑ d ∈ S, L d = 2 ^ S.card := by
        have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow; omega
      have hpow_le : 2 ^ S.card ≤ 2 ^ A₁.card := Nat.pow_le_pow_right (by norm_num) hS_le
      by_cases hS1 : S.card = 1
      · have hSeq : S = {b} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hbS, fun x hx => Finset.card_le_one.mp (by omega) x hx b hbS⟩
        subst hSeq; simp at hSL_eq
        have h4 : 4 ≤ 2 ^ A₁.card := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ A₁.card := Nat.pow_le_pow_right (by norm_num) hA₁ge2
        omega
      · have hS2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
        have hSb_ge : 2 ^ (S.card - 1) - 1 ≤ ∑ d ∈ S.erase b, L d := by
          have := hineqL (S.erase b); rwa [Finset.card_erase_of_mem hbS] at this
        have hsplit : L b + ∑ d ∈ S.erase b, L d = ∑ d ∈ S, L d := Finset.add_sum_erase S L hbS
        have h2s1 : 2 ≤ 2 ^ (S.card - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (S.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  · -- b ∉ S -> ∑_{d ∈ S} L' d ≥ ∑_{d ∈ S} L d ≥ 2^|S| - 1
    by_cases haS : a ∈ S
    · have hsum_gt : ∑ d ∈ S, L' d = ∑ d ∈ S, L d + 1 := by
        rw [← Finset.add_sum_erase S L' haS, ← Finset.add_sum_erase S L haS, hsa]
        have hrest : ∑ d ∈ S.erase a, L' d = ∑ d ∈ S.erase a, L d :=
          Finset.sum_congr rfl fun j hj =>
            hsother j (Finset.mem_erase.mp hj).1 (fun h => hbS (h ▸ (Finset.mem_erase.mp hj).2))
        rw [hrest]; ring
      omega
    · have hsum_eq : ∑ d ∈ S, L' d = ∑ d ∈ S, L d :=
        Finset.sum_congr rfl fun j hj =>
          hsother j (fun h => haS (h ▸ hj)) (fun h => hbS (h ▸ hj))
      have hA₁sub : A₁ ⊆ S := hA₁min S hSne (hsum_eq.symm.trans hSsum)
      exact haS (hA₁sub ha)

/-- If every coordinate of `L'` is at least `2`, then `2 ≤ minRedCard L'` (for `m ≥ 2`). -/
theorem minRedCard_ge_two_of_all_ge_two {m : ℕ} (hm : 2 ≤ m) {L' : Fin m → ℕ}
    (hall : ∀ i : Fin m, 2 ≤ L' i) :
    2 ≤ minRedCard L' := by
  refine minRedCard_ge_of_forall_reducible hm fun S hSne _ hSsum => ?_
  by_contra hlt
  push Not at hlt
  have hS1 : S.card = 1 := by have := Finset.card_pos.mpr hSne; omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
  simp at hSsum
  have := hall x
  omega

/-- Updating a signature `L` with `L a₀ = 1` by incrementing `a₀` and decrementing `b ≠ a₀`
with `3 ≤ L b` makes every coordinate `≥ 2`. -/
theorem all_ge_two_of_exchange_size_one {m : ℕ} {L L' : Fin m → ℕ} (hL : IsSignature L)
    {a₀ b : Fin m} (ha₀ : L a₀ = 1) (hab : a₀ ≠ b) (hLb3 : 3 ≤ L b)
    (hsa : L' a₀ = L a₀ + 1) (hsb : L' b + 1 = L b)
    (hsother : ∀ j : Fin m, j ≠ a₀ → j ≠ b → L' j = L j) :
    ∀ i : Fin m, 2 ≤ L' i := by
  have hAsum : ∑ d ∈ ({a₀} : Finset (Fin m)), L d = 2 ^ ({a₀} : Finset (Fin m)).card - 1 := by
    simp [ha₀]
  intro i
  by_cases hi1 : i = a₀
  · subst hi1; omega
  · by_cases hi2 : i = b
    · subst hi2; omega
    · rw [hsother i hi1 hi2]
      have hge := reducible_val_ge hL hAsum (by simpa using hi1 : i ∉ ({a₀} : Finset (Fin m)))
      simpa using hge

/-! ### Section 3: Upright localization on reducible subsets (`upright_reducible_props`) -/

/-- For an upright tree `T_L = uprightTree f_L` with reducible subset `A`:
1. Every nonempty vertex `v ⊈ A` has `f_L v ∉ A`.
2. Every `A`-edge of `T_L` has both endpoints in `Q_A`.
3. Every vertex `V` with `V \ A = {b}` has `f_L V = b`. -/
theorem upright_reducible_props {m : ℕ} (f_L : UprightSection m)
    {A : Finset (Fin m)} (hA : ∑ d ∈ A, signature (uprightTree f_L) d = 2 ^ A.card - 1) :
    (∀ v : { v : Vertex m // v.Nonempty }, ¬ v.1 ⊆ A → f_L.1 v ∉ A) ∧
    (∀ u : Vertex m, ∀ c ∈ A, (uprightTree f_L).1.Adj u (flip u c) → u ⊆ A) ∧
    (∀ V : { v : Vertex m // v.Nonempty }, ∀ b : Fin m, V.1 \ A = {b} → f_L.1 V = b) := by
  classical
  -- Count vertices v with f_L v ∈ A: the 2^|A| - 1 nonempty subsets of A already saturate the total!
  let S_all : Finset { v : Vertex m // v.Nonempty } :=
    Finset.univ.filter fun v => f_L.1 v ∈ A
  let S_in : Finset { v : Vertex m // v.Nonempty } :=
    Finset.univ.filter fun v => v.1 ⊆ A
  have hsub : S_in ⊆ S_all := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2 (f_L.2 v)⟩
  have hcard_in : S_in.card = 2 ^ A.card - 1 := by
    have hbij : S_in.card = (A.powerset.erase ∅).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr v.2,
          Finset.mem_powerset.mpr (Finset.mem_filter.mp hv).2⟩
      · intro v1 _ v2 _ hEq; exact Subtype.ext hEq
      · intro w hw
        have hwne : w.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hw).1
        have hwA : w ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hw).2
        exact ⟨⟨w, hwne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset]
  have hcard_all : S_all.card = 2 ^ A.card - 1 := by
    rw [← hA]
    have hbi : S_all = A.biUnion fun d =>
        Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f_L.1 v = d := by
      ext v; simp [S_all, Finset.mem_biUnion]
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      exact (uprightTree_signature f_L d).symm
    · intro d1 _ d2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hEq_sets : S_in = S_all := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h1 : ∀ v : { v : Vertex m // v.Nonempty }, ¬ v.1 ⊆ A → f_L.1 v ∉ A := by
    intro v hnot hmem
    have hv : v ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
    rw [← hEq_sets] at hv
    exact hnot (Finset.mem_filter.mp hv).2
  have h2 : ∀ u : Vertex m, ∀ c ∈ A, (uprightTree f_L).1.Adj u (flip u c) → u ⊆ A := by
    intro u c hcA hadj
    rcases hadj with ⟨hu, hEq⟩ | ⟨hf, hEq⟩
    · have hfc : f_L.1 ⟨u, hu⟩ = c := by
        have hnot1 : f_L.1 ⟨u, hu⟩ ∉ flip u c := hEq ▸ Finset.notMem_erase _ _
        by_contra hne
        exact hnot1 ((mem_flip_of_ne u hne).mpr (f_L.2 ⟨u, hu⟩))
      by_contra hnot
      exact h1 ⟨u, hu⟩ hnot (hfc ▸ hcA)
    · have hfc : f_L.1 ⟨flip u c, hf⟩ = c := by
        have hnot1 : f_L.1 ⟨flip u c, hf⟩ ∉ u := fun hmem =>
          Finset.notMem_erase (f_L.1 ⟨flip u c, hf⟩) (flip u c)
            ((Finset.ext_iff.mp hEq (f_L.1 ⟨flip u c, hf⟩)).mp hmem)
        by_contra hne
        have hmem := f_L.2 ⟨flip u c, hf⟩
        rw [mem_flip_of_ne u hne] at hmem
        exact hnot1 hmem
      have hflip_sub : flip u c ⊆ A := by
        by_contra hnot
        exact h1 ⟨flip u c, hf⟩ hnot (by rw [hfc]; exact hcA)
      rw [hEq]
      exact (Finset.erase_subset _ _).trans hflip_sub
  have h3 : ∀ V : { v : Vertex m // v.Nonempty }, ∀ b : Fin m, V.1 \ A = {b} → f_L.1 V = b := by
    intro V b hsdiff
    have hnotA : ¬ V.1 ⊆ A := by
      intro hsubV
      have hmem : b ∈ V.1 \ A := hsdiff.symm ▸ Finset.mem_singleton_self b
      exact (Finset.mem_sdiff.mp hmem).2 (hsubV (Finset.mem_sdiff.mp hmem).1)
    have hf_notA : f_L.1 V ∉ A := h1 V hnotA
    have hf_in : f_L.1 V ∈ V.1 \ A := Finset.mem_sdiff.mpr ⟨f_L.2 V, hf_notA⟩
    rw [hsdiff, Finset.mem_singleton] at hf_in
    exact hf_in
  exact ⟨h1, h2, h3⟩

/-! ### Section 4: Subcube replacement preserving lower connectivity, signature, and outside cuts -/

/-- Build the subcube coordinate embedding `Fin (k + 1) ↪ Fin (m + 1)` from a lower coordinate
embedding `e_lo : Fin k ↪ Fin m`, sending `Fin.last k ↦ Fin.last m`. -/
def liftSubcubeEmb {k m : ℕ} (e_lo : Fin k ↪ Fin m) : Fin (k + 1) ↪ Fin (m + 1) :=
  ⟨Fin.lastCases (Fin.last m) (fun i => (e_lo i).castSucc), by
    intro x y
    refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;> intro hxy
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
      exact (Fin.castSucc_ne_last (e_lo j) hxy.symm).elim
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
      exact (Fin.castSucc_ne_last (e_lo i) hxy).elim
    · simp only [Fin.lastCases_castSucc] at hxy
      exact congrArg Fin.castSucc (e_lo.injective (Fin.castSucc_injective m hxy))⟩

theorem liftSubcubeEmb_castSucc {k m : ℕ} (e_lo : Fin k ↪ Fin m) (i : Fin k) :
    liftSubcubeEmb e_lo i.castSucc = (e_lo i).castSucc := by
  change Fin.lastCases (Fin.last m) (fun j => (e_lo j).castSucc) i.castSucc = (e_lo i).castSucc
  exact Fin.lastCases_castSucc i

theorem liftSubcubeEmb_last {k m : ℕ} (e_lo : Fin k ↪ Fin m) :
    liftSubcubeEmb e_lo (Fin.last k) = Fin.last m := by
  change Fin.lastCases (Fin.last m) (fun j => (e_lo j).castSucc) (Fin.last k) = Fin.last m
  exact Fin.lastCases_last

theorem embedSubcube_lift_castLower {k m : ℕ} (e_lo : Fin k ↪ Fin m) (u : Vertex k) :
    embedSubcube (liftSubcubeEmb e_lo) (castLower u) = castLower (embedSubcube e_lo u) := by
  ext x
  simp only [embedSubcube, castLower, Finset.mem_map]
  constructor
  · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨e_lo i, ⟨i, hi, rfl⟩, (liftSubcubeEmb_castSucc e_lo i).symm⟩
  · rintro ⟨b, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i.castSucc, ⟨i, hi, rfl⟩, liftSubcubeEmb_castSucc e_lo i⟩

theorem embedSubcube_lift_castUpper {k m : ℕ} (e_lo : Fin k ↪ Fin m) (u : Vertex k) :
    embedSubcube (liftSubcubeEmb e_lo) (castUpper u) = castUpper (embedSubcube e_lo u) := by
  ext x
  simp only [embedSubcube, castUpper, Finset.mem_map, Finset.mem_insert]
  constructor
  · rintro ⟨a, (rfl | ha), rfl⟩
    · left; exact liftSubcubeEmb_last e_lo
    · right
      have hmem : liftSubcubeEmb e_lo a ∈ embedSubcube (liftSubcubeEmb e_lo) (castLower u) :=
        Finset.mem_map.mpr ⟨a, ha, rfl⟩
      rwa [embedSubcube_lift_castLower] at hmem
  · rintro (rfl | hx)
    · exact ⟨Fin.last k, Or.inl rfl, liftSubcubeEmb_last e_lo⟩
    · change x ∈ castLower (embedSubcube e_lo u) at hx
      rw [← embedSubcube_lift_castLower] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨a, Or.inr ha, rfl⟩

theorem mem_liftSubcube_range_castLower_iff {k m : ℕ} (e_lo : Fin k ↪ Fin m) (u : Vertex m) :
    castLower u ⊆ Finset.univ.map (liftSubcubeEmb e_lo) ↔ u ⊆ Finset.univ.map e_lo := by
  constructor
  · intro hsub x hx
    have hmem : x.castSucc ∈ castLower u := Finset.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hsub hmem)
    revert ha
    refine Fin.lastCases ?_ (fun i => ?_) a
    · intro hEq; rw [liftSubcubeEmb_last] at hEq
      exact (Fin.castSucc_ne_last x hEq.symm).elim
    · intro hEq; rw [liftSubcubeEmb_castSucc] at hEq
      have hxi : e_lo i = x := Fin.castSucc_injective m hEq
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hxi⟩
  · intro hsub y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hsub hx)
    exact Finset.mem_map.mpr ⟨i.castSucc, Finset.mem_univ _, liftSubcubeEmb_castSucc e_lo i⟩

theorem mem_liftSubcube_range_castUpper_iff {k m : ℕ} (e_lo : Fin k ↪ Fin m) (u : Vertex m) :
    castUpper u ⊆ Finset.univ.map (liftSubcubeEmb e_lo) ↔ u ⊆ Finset.univ.map e_lo := by
  constructor
  · intro hsub
    rw [← mem_liftSubcube_range_castLower_iff e_lo u]
    exact (Finset.subset_insert (Fin.last m) (castLower u)).trans hsub
  · intro hsub y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Finset.mem_map.mpr ⟨Fin.last k, Finset.mem_univ _, liftSubcubeEmb_last e_lo⟩
    · exact (mem_liftSubcube_range_castLower_iff e_lo u).mpr hsub hy'

/-- Key subcube-replacement invariant: replacing the subcube `Q_{A ∪ {last}}` inside an
upright tree `T = uprightTree (combineUpright f_L g)` (where `A = Finset.univ.map e_lo` is
reducible in `L`) by a lower-connected spanning tree `T_S'` of `Q_{k+1}` having the SAME
lower signature preserves lower connectivity, lower signature, `hA_in_QA`, all outside `B`-edges,
lifts upper edges of `T_S'`, and keeps every outside vacancy `V` separated from `Q_A` in `U'`. -/
theorem replaceSubcubeTree_lower_connected_and_sig {k m : ℕ}
    (f_L : UprightSection m) (g : UpperAssign m) (e_lo : Fin k ↪ Fin m)
    (hA : ∑ d ∈ Finset.univ.map e_lo, signature (uprightTree f_L) d = 2 ^ k - 1)
    (T_S' : SpanningTree (k + 1))
    (hconn_S' : (faceGraph T_S'.1 (Fin.last k)).Connected)
    (hsig_lo' : ∀ i : Fin k,
      signature (lowerFaceTree T_S' hconn_S') i = signature (uprightTree f_L) (e_lo i)) :
    let e := liftSubcubeEmb e_lo
    let f := combineUpright f_L g
    let A := Finset.univ.map e_lo
    let T' := replaceSubcubeTree f e T_S'
    ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
      signature (lowerFaceTree T' hconn') = signature (uprightTree f_L) ∧
      (∀ u : Vertex m, ∀ c ∈ A, (lowerFaceTree T' hconn').1.Adj u (flip u c) → u ⊆ A) ∧
      (∀ u : Vertex m, ∀ b : Fin m, b ∉ A →
        ((lowerFaceTree T' hconn').1.Adj u (flip u b) ↔ (uprightTree f_L).1.Adj u (flip u b))) ∧
      (∀ u : Vertex k, ∀ a : Fin k, (upperFaceGraph T_S').Adj u (flip u a) →
        (upperFaceGraph T').Adj (embedSubcube e_lo u) (flip (embedSubcube e_lo u) (e_lo a))) ∧
      (∀ (V : Vertex m) (hVne : V.Nonempty), ¬ V ⊆ A → g.1 ⟨V, hVne⟩ = none →
        ∀ u : Vertex m, u ⊆ A → ¬ (upperFaceGraph T').Reachable u V) := by
  classical
  intro e f A T'
  have hAcard : A.card = k := by simp [A]
  have hA' : ∑ d ∈ A, signature (uprightTree f_L) d = 2 ^ A.card - 1 := by rwa [hAcard]
  obtain ⟨hf_notA, hA_in_QA, _⟩ := upright_reducible_props f_L hA'
  have hS_eq : ∀ u : Vertex m, castLower u ⊆ Finset.univ.map e ↔ u ⊆ A :=
    mem_liftSubcube_range_castLower_iff e_lo
  have hSu_eq : ∀ u : Vertex m, castUpper u ⊆ Finset.univ.map e ↔ u ⊆ A :=
    mem_liftSubcube_range_castUpper_iff e_lo
  -- Lower-face adjacency characterization of T':
  have hlo_inside : ∀ u v : Vertex k,
      T'.1.Adj (castLower (embedSubcube e_lo u)) (castLower (embedSubcube e_lo v)) ↔
        (lowerFaceTree T_S' hconn_S').1.Adj u v := by
    intro u v
    rw [← embedSubcube_lift_castLower, ← embedSubcube_lift_castLower,
      replaceSubcubeTree_adj_inside]
    rfl
  have hlo_outside : ∀ u v : Vertex m, ¬ (u ⊆ A ∧ v ⊆ A) →
      (T'.1.Adj (castLower u) (castLower v) ↔ (uprightTree f_L).1.Adj u v) := by
    intro u v hout
    have hout' : ¬ (castLower u ⊆ Finset.univ.map e ∧ castLower v ⊆ Finset.univ.map e) := by
      rwa [hS_eq, hS_eq]
    rw [replaceSubcubeTree_adj_outside f e T_S' hout']
    change (lowerFaceTree (uprightTree f) (combineUpright_lower_connected f_L g)).1.Adj u v ↔ _
    rw [combineUpright_lowerFaceTree]
  -- 1. Lower-face connectivity of T':
  have hconn' : (faceGraph T'.1 (Fin.last m)).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨castLower ∅, last_notMem_castLower ∅⟩, ?_⟩
    -- Every lower vertex u reaches some w ⊆ A inside faceGraph T' by following f_L down!
    have hreach_A : ∀ u : Vertex m, ∃ w : Vertex m, w ⊆ A ∧
        (faceGraph T'.1 (Fin.last m)).Reachable
          ⟨castLower u, last_notMem_castLower u⟩ ⟨castLower w, last_notMem_castLower w⟩ := by
      intro u
      induction hn : u.card using Nat.strong_induction_on generalizing u with
      | ind c ih =>
        by_cases huA : u ⊆ A
        · exact ⟨u, huA, SimpleGraph.Reachable.refl _⟩
        · have hune : u.Nonempty := by
            rw [← Finset.ne_empty_iff_nonempty]; rintro rfl; exact huA (Finset.empty_subset A)
          let u' := u.erase (f_L.1 ⟨u, hune⟩)
          have hlt : u'.card < c := by rw [← hn]; exact Finset.card_erase_lt_of_mem (f_L.2 ⟨u, hune⟩)
          have hadj_lo : (uprightTree f_L).1.Adj u u' := uprightGraph_adj_erase f_L hune
          have hadj_T' : T'.1.Adj (castLower u) (castLower u') :=
            (hlo_outside u u' (fun h => huA h.1)).mpr hadj_lo
          have hadj_fg : (faceGraph T'.1 (Fin.last m)).Adj
              ⟨castLower u, last_notMem_castLower u⟩ ⟨castLower u', last_notMem_castLower u'⟩ :=
            hadj_T'
          obtain ⟨w, hwA, hr⟩ := ih u'.card hlt u' rfl
          exact ⟨w, hwA, hadj_fg.reachable.trans hr⟩
    rintro ⟨x, hx⟩
    have hx_eq : x = castLower (projLower x) := (castLower_projLower hx).symm
    have hsub_eq : (⟨x, hx⟩ : { v : Vertex (m + 1) // Fin.last m ∉ v }) =
        ⟨castLower (projLower x), last_notMem_castLower (projLower x)⟩ := Subtype.ext hx_eq
    rw [hsub_eq]
    obtain ⟨w, hwA, hruw⟩ := hreach_A (projLower x)
    obtain ⟨p⟩ := (lowerFaceTree T_S' hconn_S').2.2.connected ∅ (projSubcube e_lo w)
    have h0w : (faceGraph T'.1 (Fin.last m)).Reachable
        ⟨castLower ∅, last_notMem_castLower ∅⟩ ⟨castLower w, last_notMem_castLower w⟩ := by
      have hp : (faceGraph T'.1 (Fin.last m)).Walk
          ⟨castLower (embedSubcube e_lo ∅), last_notMem_castLower _⟩
          ⟨castLower (embedSubcube e_lo (projSubcube e_lo w)), last_notMem_castLower _⟩ :=
        p.map (⟨fun z => ⟨castLower (embedSubcube e_lo z), last_notMem_castLower _⟩,
          fun {a b} hab => (hlo_inside a b).mpr hab⟩ :
          (lowerFaceTree T_S' hconn_S').1 →g faceGraph T'.1 (Fin.last m))
      have h0 : embedSubcube e_lo ∅ = (∅ : Vertex m) := by simp [embedSubcube]
      have hw' : embedSubcube e_lo (projSubcube e_lo w) = w := embedSubcube_projSubcube e_lo hwA
      refine ⟨?_⟩
      convert hp using 2 <;> [exact congrArg castLower h0.symm; exact congrArg castLower hw'.symm]
    exact h0w.trans hruw.symm
  -- Helper: adjacency in lowerFaceTree T' hconn'
  have hloT'_adj : ∀ u v : Vertex m,
      (lowerFaceTree T' hconn').1.Adj u v ↔ T'.1.Adj (castLower u) (castLower v) :=
    fun _ _ => Iff.rfl
  -- 3. Outside B-edges are untouched:
  have hB_iff : ∀ u : Vertex m, ∀ b : Fin m, b ∉ A →
      ((lowerFaceTree T' hconn').1.Adj u (flip u b) ↔ (uprightTree f_L).1.Adj u (flip u b)) := by
    intro u b hbA
    rw [hloT'_adj]
    apply hlo_outside
    intro ⟨huA, hfuA⟩
    by_cases hbu : b ∈ u
    · exact hbA (huA hbu)
    · exact hbA (hfuA ((mem_flip_self u b).mpr hbu))
  -- 2. hA_in_QA for lowerFaceTree T' hconn':
  have hA_in_QA' : ∀ u : Vertex m, ∀ c ∈ A,
      (lowerFaceTree T' hconn').1.Adj u (flip u c) → u ⊆ A := by
    intro u c hcA hadj
    by_contra huA
    rw [hloT'_adj, hlo_outside u (flip u c) (fun h => huA h.1)] at hadj
    exact huA (hA_in_QA u c hcA hadj)
  -- 4. Lower signature equality:
  have hsig_eq : signature (lowerFaceTree T' hconn') = signature (uprightTree f_L) := by
    funext d
    by_cases hdA : d ∈ A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hdA
      rw [← hsig_lo' i]
      change dirCount (lowerFaceTree T' hconn').1 (e_lo i) =
        dirCount (lowerFaceTree T_S' hconn_S').1 i
      unfold dirCount
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      refine Finset.card_bij (fun u _ => projSubcube e_lo u) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hnot, hadj⟩ := (Finset.mem_filter.mp hu).2
        have huA : u ⊆ A := hA_in_QA' u (e_lo i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩) hadj
        have hnot' : i ∉ projSubcube e_lo u := by
          intro hi; exact hnot (by
            have := embedSubcube_projSubcube e_lo huA
            rw [← this]; exact Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        have hadj' : (lowerFaceTree T_S' hconn_S').1.Adj (projSubcube e_lo u) (flip (projSubcube e_lo u) i) := by
          rw [← hlo_inside, embedSubcube_flip, embedSubcube_projSubcube e_lo huA]
          exact hadj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot', hadj'⟩
      · intro u1 hu1 u2 hu2 hEq
        have hu1A := hA_in_QA' u1 (e_lo i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (Finset.mem_filter.mp hu1).2.2
        have hu2A := hA_in_QA' u2 (e_lo i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (Finset.mem_filter.mp hu2).2.2
        rw [← embedSubcube_projSubcube e_lo hu1A, ← embedSubcube_projSubcube e_lo hu2A, hEq]
      · intro v hv
        obtain ⟨hnot, hadj⟩ := (Finset.mem_filter.mp hv).2
        have hnot' : e_lo i ∉ embedSubcube e_lo v := by
          intro hmem; obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hmem
          exact hnot (e_lo.injective hEq ▸ hj)
        have hadj' : (lowerFaceTree T' hconn').1.Adj (embedSubcube e_lo v) (flip (embedSubcube e_lo v) (e_lo i)) := by
          rw [hloT'_adj, ← embedSubcube_flip, hlo_inside]; exact hadj
        exact ⟨embedSubcube e_lo v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot', hadj'⟩,
          projSubcube_embedSubcube e_lo v⟩
    · change dirCount (lowerFaceTree T' hconn').1 d = dirCount (uprightTree f_L).1 d
      unfold dirCount
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB_iff u d hdA]
  -- 5. Upper edges of T_S' lift directly to upperFaceGraph T':
  have hup_lift : ∀ u : Vertex k, ∀ a : Fin k, (upperFaceGraph T_S').Adj u (flip u a) →
      (upperFaceGraph T').Adj (embedSubcube e_lo u) (flip (embedSubcube e_lo u) (e_lo a)) := by
    intro u a hadj
    change T'.1.Adj (castUpper (embedSubcube e_lo u)) (castUpper (flip (embedSubcube e_lo u) (e_lo a)))
    rw [← embedSubcube_flip, ← embedSubcube_lift_castUpper, ← embedSubcube_lift_castUpper,
      replaceSubcubeTree_adj_inside]
    exact hadj
  -- 6. Outside vacancy V is NOT reachable from any u ⊆ A in upperFaceGraph T' (via uRoot g Bool cut!):
  have hvac_cut : ∀ (V : Vertex m) (hVne : V.Nonempty), ¬ V ⊆ A → g.1 ⟨V, hVne⟩ = none →
      ∀ u : Vertex m, u ⊆ A → ¬ (upperFaceGraph T').Reachable u V := by
    intro V hVne hVnotA hgV u huA
    let color : Vertex m → Bool := fun z => decide (uRoot g z = V)
    apply not_reachable_of_bool_cut color
    · intro x y hxy
      by_cases hsub : x ⊆ A ∧ y ⊆ A
      · have hx_ne : uRoot g x ≠ V := fun hEq => hVnotA (hEq ▸ (uRoot_subset g x).trans hsub.1)
        have hy_ne : uRoot g y ≠ V := fun hEq => hVnotA (hEq ▸ (uRoot_subset g y).trans hsub.2)
        simp [color, hx_ne, hy_ne]
      · have hout : ¬ (castUpper x ⊆ Finset.univ.map e ∧ castUpper y ⊆ Finset.univ.map e) := by
          rwa [hSu_eq, hSu_eq]
        have hxy0 : (upperFaceGraph (uprightTree f)).Adj x y :=
          (replaceSubcubeTree_adj_outside f e T_S' hout).mp hxy
        simp [color, uRoot_eq_of_upperFaceGraph_adj f_L g hxy0]
    · have hu_ne : uRoot g u ≠ V := fun hEq => hVnotA (hEq ▸ (uRoot_subset g u).trans huA)
      have hV_eq : uRoot g V = V := uRoot_of_none g hVne hgV
      simp [color, hu_ne, hV_eq]
  exact ⟨hconn', hsig_eq, hA_in_QA', hB_iff, hup_lift, hvac_cut⟩

/-! ### Section 5: Sliding an upper edge to any target vertex inside an irreducible cube -/

/-- Inside a lower-connected spanning tree `T_S` of `Q_{k+1}` whose lower signature is
IRREDUCIBLE and connected (`EdgeSlideGraphConnected`), if `upperFaceGraph T_S` has AT LEAST
ONE edge, then `T_S` slides (preserving lower connectivity and lower signature!) to a tree
`T_S'` having an upper edge incident to ANY prescribed target vertex `u* : Vertex k`. -/
theorem slide_edge_to_target_in_irred_cube {k : ℕ}
    (T_S : SpanningTree (k + 1)) (hconn : (faceGraph T_S.1 (Fin.last k)).Connected)
    (hirr : IsIrreducible (signature (lowerFaceTree T_S hconn)))
    (hLconn : EdgeSlideGraphConnected (signature (lowerFaceTree T_S hconn)))
    (hex : ∃ (x : Vertex k) (a : Fin k), (upperFaceGraph T_S).Adj x (flip x a))
    (u_star : Vertex k) :
    ∃ (T_S' : SpanningTree (k + 1)) (hconn' : (faceGraph T_S'.1 (Fin.last k)).Connected),
      SlideReachable T_S T_S' ∧
      signature (lowerFaceTree T_S' hconn') = signature (lowerFaceTree T_S hconn) ∧
      ∃ a : Fin k, (upperFaceGraph T_S').Adj u_star (flip u_star a) := by
  classical
  suffices ∀ r : ℕ, ∀ (T : SpanningTree (k + 1)) (hc : (faceGraph T.1 (Fin.last k)).Connected),
      signature (lowerFaceTree T hc) = signature (lowerFaceTree T_S hconn) →
      (∃ (x : Vertex k) (a : Fin k), (upperFaceGraph T).Adj x (flip x a) ∧
        (symmDiff x u_star).card ≤ r) →
      ∃ (T' : SpanningTree (k + 1)) (hc' : (faceGraph T'.1 (Fin.last k)).Connected),
        SlideReachable T T' ∧
        signature (lowerFaceTree T' hc') = signature (lowerFaceTree T_S hconn) ∧
        ∃ a : Fin k, (upperFaceGraph T').Adj u_star (flip u_star a) by
    obtain ⟨x, a, hadj⟩ := hex
    exact this (symmDiff x u_star).card T_S hconn rfl ⟨x, a, hadj, le_rfl⟩
  intro r
  induction r with
  | zero =>
    intro T hc hlo ⟨x, a, hadj, hcard⟩
    have hEq : x = u_star := symmDiff_eq_bot.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
    subst hEq
    exact ⟨T, hc, .refl, hlo, ⟨a, hadj⟩⟩
  | succ r ih =>
    intro T hc hlo ⟨x, a, hadj, hcard⟩
    by_cases hle : (symmDiff x u_star).card ≤ r
    · exact ih T hc hlo ⟨x, a, hadj, hle⟩
    · have hne : (symmDiff x u_star).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨d, hd⟩ := hne
      have hcard_flip : (symmDiff (flip x d) u_star).card + 1 = (symmDiff x u_star).card := by
        have hEq : symmDiff (flip x d) u_star = (symmDiff x u_star).erase d := by
          ext c
          by_cases hcd : c = d
          · subst hcd
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
            intro hmem
            rw [Finset.mem_symmDiff] at hd hmem
            by_cases hcx : c ∈ x <;> simp [hcx] at hd hmem <;> contradiction
          · simp [Finset.mem_erase, hcd, Finset.mem_symmDiff, mem_flip_of_ne x hcd]
        rw [hEq]
        exact Finset.card_erase_add_one hd
      have hdist_flip : (symmDiff (flip x d) u_star).card ≤ r := by omega
      by_cases hda : d = a
      · subst hda
        have hadj' : (upperFaceGraph T).Adj (flip x d) (flip (flip x d) d) := by
          rw [flip_flip]; exact hadj.symm
        exact ih T hc hlo ⟨flip x d, d, hadj', hdist_flip⟩
      · by_cases hsep : ¬ ((upperFaceGraph T).deleteEdges {s(x, flip x a)}).Reachable
            (flip x d) (flip (flip x a) d)
        · obtain ⟨T₁, hc₁, hreach₁, hlo₁, hup₁⟩ :=
            forest_slide_upper T hc (hlo.symm ▸ hirr) (hlo.symm ▸ hLconn) (Ne.symm hda) hadj hsep
          have hadj₁ : (upperFaceGraph T₁).Adj (flip x d) (flip (flip x d) a) := by
            rw [hup₁, SimpleGraph.sup_adj]
            right
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, flip_comm x d a]
            exact ⟨rfl, by rw [← flip_comm x d a]; exact (flip_ne_self (flip x d) a).symm⟩
          obtain ⟨T', hc', hreach₂, hlo₂, hex'⟩ :=
            ih T₁ hc₁ (hlo₁.trans hlo) ⟨flip x d, a, hadj₁, hdist_flip⟩
          exact ⟨T', hc', hreach₁.trans hreach₂, hlo₂, hex'⟩
        · push Not at hsep
          obtain ⟨p⟩ := hsep
          generalize hy : flip (flip x a) d = y at p
          cases p with
          | nil =>
            exfalso
            have h1 := congrArg (fun z => flip z d) hy
            simp only [flip_flip] at h1
            exact flip_ne_self x a h1
          | @cons _ w _ hstep _ =>
            have hadj_w : (upperFaceGraph T).Adj (flip x d) w := hstep.1
            obtain ⟨c, hc_dir⟩ := upperFaceGraph_le_hypercube T hadj_w
            exact ih T hc hlo ⟨flip x d, c, hc_dir ▸ hadj_w, hdist_flip⟩

/-! ### Section 6: Three-line boundary dichotomy (`three_line_boundary_or_QA_and_vac`) -/

/-- Three-Line Boundary Dichotomy for a reducible subset `A` of the lower face `L` of an
upright tree `T = uprightTree (combineUpright f_L g)` of ordered irreducible signature `I`:
EITHER
  (1) `∃ W₁ ⊆ A` with `g W₁ = some a` (`a ∈ A`) AND `∃ V ∈ vertVerts T` with `¬ V ⊆ A`,
OR
  (2) `∀ W₁ ⊆ A, ∀ a ∈ A, g W₁ ≠ some a` AND there exists a nonempty vertex `W ⊈ A`
      with `g W = some a` (`a ∈ A`), `b := f_L W ∉ A`, and `¬ U.Reachable W (W.erase b)`. -/
theorem three_line_boundary_or_QA_and_vac {m : ℕ}
    {I : Fin (m + 1) → ℕ} (hI_mono : Monotone I) (hI_irr : IsIrreducible I)
    (f_L : UprightSection m) (g : UpperAssign m)
    (hsig : signature (uprightTree (combineUpright f_L g)) = I)
    {A : Finset (Fin m)} (hAne : A.Nonempty) (hAneU : A ≠ Finset.univ)
    (hA : ∑ d ∈ A, signature (uprightTree f_L) d = 2 ^ A.card - 1) :
    ((∃ W₁ : { v : Vertex m // v.Nonempty }, W₁.1 ⊆ A ∧ ∃ a ∈ A, g.1 W₁ = some a) ∧
     (∃ V : { v : Vertex m // v.Nonempty }, ¬ V.1 ⊆ A ∧ g.1 V = none)) ∨
    ((∀ W₁ : { v : Vertex m // v.Nonempty }, W₁.1 ⊆ A → ∀ a ∈ A, g.1 W₁ ≠ some a) ∧
     ∃ W : { v : Vertex m // v.Nonempty }, ¬ W.1 ⊆ A ∧ ∃ a ∈ A,
       g.1 W = some a ∧
       ¬ (upperFaceGraph (uprightTree (combineUpright f_L g))).Reachable
           W.1 (W.1.erase (f_L.1 W))) := by
  classical
  let T := uprightTree (combineUpright f_L g)
  let L := signature (uprightTree f_L)
  have hL_sig : IsSignature L := isSignature_of_spanningTree (uprightTree f_L)
  obtain ⟨hf_notA, _, _⟩ := upright_reducible_props f_L hA
  -- Step 1: Total upper A-edges ≥ 1, so SOME W has g W = some a (a ∈ A)!
  have hex_A_edge : ∃ W : { v : Vertex m // v.Nonempty }, ∃ a ∈ A, g.1 W = some a := by
    have hIA_ge : 2 ^ A.card ≤ ∑ d ∈ A, I d.castSucc := by
      let A' : Finset (Fin (m + 1)) := A.map (castSuccEmb m)
      have hA'ne : A'.Nonempty := hAne.map
      have hA'neU : A' ≠ Finset.univ := fun hEq => by
        have hmem : Fin.last m ∈ A' := hEq ▸ Finset.mem_univ _
        obtain ⟨d, _, hd⟩ := Finset.mem_map.mp hmem
        exact Fin.castSucc_ne_last d hd
      have h1 := (isIrreducible_iff I).mp hI_irr |>.2 A' hA'ne hA'neU
      simpa [A', Finset.sum_map, Finset.card_map, castSuccEmb] using h1
    have hsum_R : ∑ d ∈ A, (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } =>
        g.1 v = some d).card ≥ 1 := by
      have hsum_eq : ∑ d ∈ A, L d + ∑ d ∈ A,
          (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some d).card =
          ∑ d ∈ A, I d.castSucc := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        have h1 := congrFun hsig d.castSucc
        rwa [combineUpright_signature_castSucc] at h1
      change ∑ d ∈ A, L d = 2 ^ A.card - 1 at hA
      have hpow : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
      omega
    have hex_d : ∃ d ∈ A, 0 < (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } =>
        g.1 v = some d).card := by
      by_contra hall
      push Not at hall
      have hzero : ∑ d ∈ A, (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } =>
          g.1 v = some d).card = 0 :=
        Finset.sum_eq_zero fun d hd => Nat.eq_zero_of_le_zero (hall d hd)
      omega
    obtain ⟨a, haA, hpos⟩ := hex_d
    obtain ⟨W, hW⟩ := Finset.card_pos.mp hpos
    exact ⟨W, a, haA, (Finset.mem_filter.mp hW).2⟩
  -- Step 2: 2 ^ |A| ≤ I (Fin.last m) = 1 + #{v | g v = none}!
  have hpow_le_last : 2 ^ A.card ≤ I (Fin.last m) := by
    obtain ⟨b, hbA⟩ : ∃ b : Fin m, b ∉ A := by
      by_contra hall; push Not at hall
      exact hAneU (Finset.eq_univ_iff_forall.mpr hall)
    have hLb : 2 ^ A.card ≤ L b := reducible_val_ge hL_sig hA hbA
    have hIb : L b ≤ I b.castSucc := by
      have h1 := congrFun hsig b.castSucc
      rw [combineUpright_signature_castSucc] at h1
      change L b + _ = I b.castSucc at h1; omega
    exact hLb.trans (hIb.trans (hI_mono (Fin.le_last b.castSucc)))
  -- Dichotomy on whether SOME W₁ ⊆ A has an upper A-edge!
  by_cases hQA : ∃ W₁ : { v : Vertex m // v.Nonempty }, W₁.1 ⊆ A ∧ ∃ a ∈ A, g.1 W₁ = some a
  · left
    refine ⟨hQA, ?_⟩
    obtain ⟨W₁, hW₁A, a₁, _, hgW₁⟩ := hQA
    -- Count vacancies: total nonempty vacancies = I (Fin.last m) - 1 ≥ 2^|A| - 1,
    -- whereas inside A.powerset \ {∅} (size 2^|A| - 1), W₁ is NOT a vacancy!
    let V_all := Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = none
    let V_in := V_all.filter fun v => v.1 ⊆ A
    have hVall_card : 2 ^ A.card - 1 ≤ V_all.card := by
      have h1 := congrFun hsig (Fin.last m)
      rw [combineUpright_signature_last] at h1
      change 1 + V_all.card = I (Fin.last m) at h1
      omega
    have hVin_lt : V_in.card < 2 ^ A.card - 1 := by
      let S_in : Finset { v : Vertex m // v.Nonempty } :=
        Finset.univ.filter fun v => v.1 ⊆ A
      have hSin_card : S_in.card = 2 ^ A.card - 1 := by
        have hbij : S_in.card = (A.powerset.erase ∅).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            exact Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr v.2,
              Finset.mem_powerset.mpr (Finset.mem_filter.mp hv).2⟩
          · intro v1 _ v2 _ hEq; exact Subtype.ext hEq
          · intro w hw
            exact ⟨⟨w, Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hw).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_powerset.mp (Finset.mem_erase.mp hw).2⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset]
      have hssub : V_in ⊂ S_in := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩,
          fun hEq => ?_⟩
        have hW₁_in : W₁ ∈ S_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW₁A⟩
        rw [← hEq] at hW₁_in
        have hnone := (Finset.mem_filter.mp (Finset.mem_filter.mp hW₁_in).1).2
        rw [hgW₁] at hnone; cases hnone
      rw [← hSin_card]
      exact Finset.card_lt_card hssub
    have hdiff_ne : (V_all \ V_in).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hsub : V_in ⊆ V_all := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨V, hV⟩ := hdiff_ne
    have hV_all := (Finset.mem_sdiff.mp hV).1
    have hV_not_in := (Finset.mem_sdiff.mp hV).2
    have hV_none : g.1 V = none := (Finset.mem_filter.mp hV_all).2
    have hV_notA : ¬ V.1 ⊆ A := fun hsub =>
      hV_not_in (Finset.mem_filter.mpr ⟨hV_all, hsub⟩)
    exact ⟨V, hV_notA, hV_none⟩
  · right
    have hnoQA : ∀ W₁ : { v : Vertex m // v.Nonempty }, W₁.1 ⊆ A → ∀ a ∈ A, g.1 W₁ ≠ some a := by
      intro W₁ hW₁A a haA hgW₁; exact hQA ⟨W₁, hW₁A, a, haA, hgW₁⟩
    refine ⟨hnoQA, ?_⟩
    -- Pick W of minimal cardinality among { W | ¬ W ⊆ A ∧ ∃ a ∈ A, g W = some a }!
    let Cands := Finset.univ.filter fun W : { v : Vertex m // v.Nonempty } =>
      ¬ W.1 ⊆ A ∧ ∃ a ∈ A, g.1 W = some a
    have hCne : Cands.Nonempty := by
      obtain ⟨W, a, haA, hgW⟩ := hex_A_edge
      have hWnotA : ¬ W.1 ⊆ A := fun hsub => hnoQA W hsub a haA hgW
      exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWnotA, a, haA, hgW⟩⟩
    obtain ⟨W, hWC, hWmin⟩ := Finset.exists_min_image Cands (fun v => v.1.card) hCne
    obtain ⟨hWnotA, a, haA, hgW⟩ := (Finset.mem_filter.mp hWC).2
    refine ⟨W, hWnotA, a, haA, hgW, ?_⟩
    -- Three-line proof that ¬ U.Reachable W (W.erase (f_L W)):
    rw [upperFaceGraph_reachable_iff_uRoot_eq]
    intro hroot_eq
    have hbnotA : f_L.1 W ∉ A := hf_notA W hWnotA
    have hab : a ≠ f_L.1 W := fun h => hbnotA (h ▸ haA)
    have ha_W : a ∈ W.1 := g.2 W a hgW
    have ha_Wer : a ∈ W.1.erase (f_L.1 W) := Finset.mem_erase.mpr ⟨hab, ha_W⟩
    have ha_not_root : a ∉ uRoot g W.1 := by
      rw [uRoot_of_some g W.2 hgW]
      intro hmem
      exact Finset.notMem_erase a W.1 (uRoot_subset g (W.1.erase a) hmem)
    rw [hroot_eq] at ha_not_root
    obtain ⟨y, hy_sub, hy_g⟩ := exists_some_of_mem_not_mem_uRoot g ha_Wer ha_not_root
    have hy_card_lt : y.1.card < W.1.card :=
      lt_of_le_of_lt (Finset.card_le_card hy_sub) (Finset.card_erase_lt_of_mem (f_L.2 W))
    by_cases hyA : y.1 ⊆ A
    · exact hnoQA y hyA a haA hy_g
    · have hyC : y ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, a, haA, hy_g⟩
      have hle := hWmin y hyC
      omega

/-! ### Section 6b: Subcube-section decomposition on `combineUpright f_L g` -/

/-- Exact characterization of `subcubeSection (combineUpright f_L g) (liftSubcubeEmb e_lo)`:
1. Lower-face connectivity & exact lower signature `i ↦ signature (uprightTree f_L) (e_lo i)`
   whenever `A = Finset.univ.map e_lo` is reducible in `f_L`.
2. Upper-face signature counts at `i.castSucc` and `Fin.last k`.
3. Lifting any `W₁ ⊆ A` with `g W₁ = some (e_lo i)` to an edge of `upperFaceGraph T_S`. -/
theorem subcubeSection_combineUpright_spec {k m : ℕ}
    (f_L : UprightSection m) (g : UpperAssign m) (e_lo : Fin k ↪ Fin m)
    (hA : ∑ d ∈ Finset.univ.map e_lo, signature (uprightTree f_L) d = 2 ^ k - 1) :
    let e := liftSubcubeEmb e_lo
    let f := combineUpright f_L g
    let T_S := uprightTree (subcubeSection f e)
    ∃ hconn_S : (faceGraph T_S.1 (Fin.last k)).Connected,
      (∀ i : Fin k, signature (lowerFaceTree T_S hconn_S) i = signature (uprightTree f_L) (e_lo i)) ∧
      (∀ i : Fin k, signature T_S i.castSucc =
        signature (uprightTree f_L) (e_lo i) +
        (Finset.univ.filter fun v : { v : Vertex k // v.Nonempty } =>
          g.1 ⟨embedSubcube e_lo v.1, by
            obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ =
            some (e_lo i)).card) ∧
      (signature T_S (Fin.last k) = 1 +
        (Finset.univ.filter fun v : { v : Vertex k // v.Nonempty } =>
          g.1 ⟨embedSubcube e_lo v.1, by
            obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ = none).card) ∧
      (∀ (W : { v : Vertex m // v.Nonempty }) (i : Fin k),
        W.1 ⊆ Finset.univ.map e_lo → g.1 W = some (e_lo i) →
        (upperFaceGraph T_S).Adj (projSubcube e_lo W.1) (flip (projSubcube e_lo W.1) i)) := by
  classical
  intro e f T_S
  let A := Finset.univ.map e_lo
  have hAcard : A.card = k := by simp [A]
  have hA' : ∑ d ∈ A, signature (uprightTree f_L) d = 2 ^ A.card - 1 := by rwa [hAcard]
  obtain ⟨hf_notA, _, _⟩ := upright_reducible_props f_L hA'
  let f_sub := subcubeSection f e
  have hconn_S : (faceGraph T_S.1 (Fin.last k)).Connected := by
    have := combineUpright_lower_connected (lowerPart f_sub) (upperPart f_sub)
    rwa [combineUpright_eta f_sub] at this
  have hlo_eq : lowerFaceTree T_S hconn_S = uprightTree (lowerPart f_sub) := by
    have hc := combineUpright_lowerFaceTree (lowerPart f_sub) (upperPart f_sub)
    convert hc using 2
    exact congrArg uprightTree (combineUpright_eta f_sub).symm
  -- Compute lowerPart f_sub at every nonempty v : Vertex k!
  have hlo_val : ∀ (v : { v : Vertex k // v.Nonempty }),
      e_lo ((lowerPart f_sub).1 v) =
        f_L.1 ⟨embedSubcube e_lo v.1, by
          obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ := by
    intro ⟨v, hv⟩
    have hv_lo : (castLower v).Nonempty := by
      obtain ⟨j, hj⟩ := hv; exact ⟨j.castSucc, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
    have h1 := subcubeSection_spec f e ⟨castLower v, hv_lo⟩
    have h2 : (lowerPart f_sub).1 ⟨v, hv⟩ =
        (f_sub.1 ⟨castLower v, hv_lo⟩).castPred
          (fun hEq => last_notMem_castLower v (hEq ▸ f_sub.2 ⟨castLower v, hv_lo⟩)) := rfl
    have hcast : ((lowerPart f_sub).1 ⟨v, hv⟩).castSucc = f_sub.1 ⟨castLower v, hv_lo⟩ := by
      rw [h2]; exact Fin.castSucc_castPred _ _
    rw [← hcast, liftSubcubeEmb_castSucc] at h1
    -- RHS of h1 is f.1 ⟨embedSubcube e (castLower v), ...⟩ = (f_L.1 ⟨embedSubcube e_lo v, ...⟩).castSucc!
    have hEmb : embedSubcube e (castLower v) = castLower (embedSubcube e_lo v) :=
      embedSubcube_lift_castLower e_lo v
    have hEmb_ne : (embedSubcube e (castLower v)).Nonempty := by
      obtain ⟨j, hj⟩ := hv_lo; exact ⟨e j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
    have h3 : f.1 ⟨embedSubcube e (castLower v), hEmb_ne⟩ =
        (f_L.1 ⟨embedSubcube e_lo v, by
          obtain ⟨j, hj⟩ := hv; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩).castSucc := by
      have hsub : (⟨embedSubcube e (castLower v), hEmb_ne⟩ : { x : Vertex (m + 1) // x.Nonempty }) =
          ⟨castLower (embedSubcube e_lo v), by
            obtain ⟨j, hj⟩ := hv
            exact ⟨(e_lo j).castSucc, Finset.mem_map.mpr ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, rfl⟩⟩⟩ :=
        Subtype.ext hEmb
      exact (congrArg f.1 hsub).trans (by
        dsimp only [f, combineUpright]
        rw [dite_eq_right (last_notMem_castLower _)]
        congr 1; exact congrArg f_L.1 (Subtype.ext (projLower_castLower _)))
    exact Fin.castSucc_injective m (h1.trans h3)
  -- Compute upperPart f_sub at every nonempty v : Vertex k!
  have hup_val_some : ∀ (v : { v : Vertex k // v.Nonempty }) (i : Fin k),
      (upperPart f_sub).1 v = some i ↔
        g.1 ⟨embedSubcube e_lo v.1, by
          obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ = some (e_lo i) := by
    intro ⟨v, hv⟩ i
    have hv_up : (castUpper v).Nonempty := ⟨Fin.last k, last_mem_castUpper v⟩
    have hEmb : embedSubcube e (castUpper v) = castUpper (embedSubcube e_lo v) :=
      embedSubcube_lift_castUpper e_lo v
    have hv_emb_ne : (embedSubcube e_lo v).Nonempty := by
      obtain ⟨j, hj⟩ := hv; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
    have h1 := subcubeSection_spec f e ⟨castUpper v, hv_up⟩
    have hEmb_up_ne : (embedSubcube e (castUpper v)).Nonempty := by
      obtain ⟨j, hj⟩ := hv_up; exact ⟨e j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
    have hf_up : f.1 ⟨embedSubcube e (castUpper v), hEmb_up_ne⟩ =
        match g.1 ⟨embedSubcube e_lo v, hv_emb_ne⟩ with
        | none => Fin.last m
        | some d => d.castSucc := by
      have hsub : (⟨embedSubcube e (castUpper v), hEmb_up_ne⟩ : { x : Vertex (m + 1) // x.Nonempty }) =
          ⟨castUpper (embedSubcube e_lo v), ⟨Fin.last m, last_mem_castUpper _⟩⟩ := Subtype.ext hEmb
      exact (congrArg f.1 hsub).trans (by
        dsimp only [f, combineUpright]
        rw [dite_eq_left (last_mem_castUpper _)]
        have hne' : (projLower (castUpper (embedSubcube e_lo v))).Nonempty := by
          rw [projLower_castUpper]; exact hv_emb_ne
        rw [dite_eq_left hne']
        have hg_eq : g.1 ⟨projLower (castUpper (embedSubcube e_lo v)), hne'⟩ =
            g.1 ⟨embedSubcube e_lo v, hv_emb_ne⟩ :=
          congrArg g.1 (Subtype.ext (projLower_castUpper _))
        rw [hg_eq]
        cases g.1 ⟨embedSubcube e_lo v, hv_emb_ne⟩ <;> rfl)
    rw [hf_up] at h1
    dsimp only [upperPart]
    by_cases hlast : f_sub.1 ⟨castUpper v, hv_up⟩ = Fin.last k
    · rw [dite_eq_left hlast]
      rw [hlast, liftSubcubeEmb_last] at h1
      cases hg : g.1 ⟨embedSubcube e_lo v, hv_emb_ne⟩ with
      | none => simp
      | some d =>
        rw [hg] at h1
        exact (Fin.castSucc_ne_last d h1.symm).elim
    · rw [dite_eq_right hlast]
      have hcast : ((f_sub.1 ⟨castUpper v, hv_up⟩).castPred hlast).castSucc =
          f_sub.1 ⟨castUpper v, hv_up⟩ := Fin.castSucc_castPred _ _
      rw [← hcast, liftSubcubeEmb_castSucc] at h1
      cases hg : g.1 ⟨embedSubcube e_lo v, hv_emb_ne⟩ with
      | none =>
        rw [hg] at h1
        exact (Fin.castSucc_ne_last _ h1).elim
      | some d =>
        rw [hg] at h1
        have hd_eq : e_lo ((f_sub.1 ⟨castUpper v, hv_up⟩).castPred hlast) = d :=
          Fin.castSucc_injective m h1
        simp only [Option.some.injEq]
        exact ⟨fun hEq => by rw [← hd_eq, hEq], fun hEq => e_lo.injective (hd_eq.trans hEq)⟩
  have hup_val_none : ∀ (v : { v : Vertex k // v.Nonempty }),
      (upperPart f_sub).1 v = none ↔
        g.1 ⟨embedSubcube e_lo v.1, by
          obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ = none := by
    intro v
    cases hu : (upperPart f_sub).1 v with
    | none =>
      simp only [true_iff]
      cases hg : g.1 ⟨embedSubcube e_lo v.1, _⟩ with
      | none => rfl
      | some d =>
        exfalso
        have hdA : d ∈ A := (embedSubcube_subset e_lo v.1) (g.2 ⟨embedSubcube e_lo v.1, _⟩ d hg)
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hdA
        have := (hup_val_some v i).mpr hg
        rw [hu] at this; cases this
    | some i =>
      simp only [reduceCtorEq, false_iff]
      have := (hup_val_some v i).mp hu
      rw [this]; exact Option.some_ne_none _
  -- 1. Lower signature match:
  have hlo_sig : ∀ i : Fin k,
      signature (lowerFaceTree T_S hconn_S) i = signature (uprightTree f_L) (e_lo i) := by
    intro i
    rw [hlo_eq, uprightTree_signature, uprightTree_signature]
    refine Finset.card_bij (fun v _ => ⟨embedSubcube e_lo v.1, by
      obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩) ?_ ?_ ?_
    · intro v hv
      have h1 := (Finset.mem_filter.mp hv).2
      have h2 := hlo_val v
      rw [h1] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩
    · intro v1 _ v2 _ hEq
      exact Subtype.ext (embedSubcube_injective e_lo (congrArg Subtype.val hEq))
    · intro w hw
      have hfw : f_L.1 w = e_lo i := (Finset.mem_filter.mp hw).2
      have hwA : w.1 ⊆ A := by
        by_contra hnot
        exact hf_notA w hnot (hfw ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hpw_ne : (projSubcube e_lo w.1).Nonempty := by
        obtain ⟨x, hx⟩ := w.2
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hwA hx)
        have hmem : e_lo j ∈ embedSubcube e_lo (projSubcube e_lo w.1) := by
          rw [embedSubcube_projSubcube e_lo hwA]; exact hx
        obtain ⟨j', hj', _⟩ := Finset.mem_map.mp hmem
        exact ⟨j', hj'⟩
      refine ⟨⟨projSubcube e_lo w.1, hpw_ne⟩, ?_, Subtype.ext (embedSubcube_projSubcube e_lo hwA)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply e_lo.injective
      rw [hlo_val]
      convert hfw using 2
      exact Subtype.ext (embedSubcube_projSubcube e_lo hwA)
  -- 2. Full T_S signature at i.castSucc and Fin.last k:
  have hT_cast : ∀ i : Fin k, signature T_S i.castSucc =
      signature (uprightTree f_L) (e_lo i) +
      (Finset.univ.filter fun v : { v : Vertex k // v.Nonempty } =>
        g.1 ⟨embedSubcube e_lo v.1, by
          obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ =
          some (e_lo i)).card := by
    intro i
    change signature (uprightTree f_sub) i.castSucc = _
    rw [← combineUpright_eta f_sub, combineUpright_signature_castSucc, ← hlo_eq, hlo_sig i]
    congr 2; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hup_val_some v i
  have hT_last : signature T_S (Fin.last k) = 1 +
      (Finset.univ.filter fun v : { v : Vertex k // v.Nonempty } =>
        g.1 ⟨embedSubcube e_lo v.1, by
          obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ = none).card := by
    change signature (uprightTree f_sub) (Fin.last k) = _
    rw [← combineUpright_eta f_sub, combineUpright_signature_last]
    congr 2; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hup_val_none v
  -- 3. Upper edge lift from W ⊆ A with g W = some (e_lo i):
  have hup_W : ∀ (W : { v : Vertex m // v.Nonempty }) (i : Fin k),
      W.1 ⊆ A → g.1 W = some (e_lo i) →
      (upperFaceGraph T_S).Adj (projSubcube e_lo W.1) (flip (projSubcube e_lo W.1) i) := by
    intro W i hWA hgW
    have hi_in : i ∈ projSubcube e_lo W.1 := by
      have hmem : e_lo i ∈ embedSubcube e_lo (projSubcube e_lo W.1) := by
        rw [embedSubcube_projSubcube e_lo hWA]; exact g.2 W (e_lo i) hgW
      obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hmem
      exact e_lo.injective hEq ▸ hj
    have hpw_ne : (projSubcube e_lo W.1).Nonempty := ⟨i, hi_in⟩
    have hu_eq : (upperPart f_sub).1 ⟨projSubcube e_lo W.1, hpw_ne⟩ = some i := by
      rw [hup_val_some]
      convert hgW using 2
      exact Subtype.ext (embedSubcube_projSubcube e_lo hWA)
    change (upperFaceGraph (uprightTree f_sub)).Adj _ _
    rw [← combineUpright_eta f_sub, flip_eq_erase hi_in, combineUpright_upperFaceGraph_adj]
    exact Or.inl ⟨hpw_ne, i, hu_eq, rfl⟩
  exact ⟨hconn_S, hlo_sig, hT_cast, hT_last, hup_W⟩

/-! ### Section 7: Unified `Q_3` explicit target & `break_reducible_size_two_12` -/

/-- Explicit upright spanning tree of `Q_3` matching ANY signature `S : Fin 3 → ℕ` with
`S 0 + S 1 + S 2 = 7` and `S 0 ≥ 2, S 1 ≥ 2, S 2 ≥ 2`, having lower signature `![1, 2]`
and an upper `0`-edge incident to any prescribed vertex `u_star : Vertex 2`. -/
private theorem exists_dim3_target_tree (S : Fin 3 → ℕ)
    (hsum : ∑ i : Fin 3, S i = 7) (h0 : 2 ≤ S 0) (h1 : 2 ≤ S 1) (h2 : 2 ≤ S 2)
    (u_star : Vertex 2) :
    ∃ (T_S' : SpanningTree 3) (hconn' : (faceGraph T_S'.1 (Fin.last 2)).Connected),
      signature T_S' = S ∧
      signature (lowerFaceTree T_S' hconn') = ![1, 2] ∧
      (upperFaceGraph T_S').Adj u_star (flip u_star 0) := by
  let fL2 : UprightSection 2 :=
    ⟨fun v => if (1 : Fin 2) ∈ v.1 then 1 else 0, by
      intro ⟨v, hv⟩
      by_cases h1v : (1 : Fin 2) ∈ v
      · simp [h1v]
      · simp only [ite_eq_right h1v]
        obtain ⟨x, hx⟩ := hv
        fin_cases x
        · exact hx
        · exact (h1v hx).elim⟩
  have hfL2_sig : signature (uprightTree fL2) = ![1, 2] := by
    funext i
    rw [uprightTree_signature]
    fin_cases i <;> decide
  have hsum3 : S 0 + S 1 + S 2 = 7 := by rw [Fin.sum_univ_three] at hsum; exact hsum
  let useTop : Bool := decide ((1 : Fin 2) ∈ u_star)
  have hmk : ∀ (g2 : UpperAssign 2),
      signature (uprightTree (combineUpright fL2 g2)) = S →
      (if useTop then g2.1 ⟨({0, 1} : Vertex 2), by decide⟩ = some 0
       else g2.1 ⟨({0} : Vertex 2), by decide⟩ = some 0) →
      ∃ (T_S' : SpanningTree 3) (hconn' : (faceGraph T_S'.1 (Fin.last 2)).Connected),
        signature T_S' = S ∧
        signature (lowerFaceTree T_S' hconn') = ![1, 2] ∧
        (upperFaceGraph T_S').Adj u_star (flip u_star 0) := by
    intro g2 hsig2 hadj_cond
    let T_S' := uprightTree (combineUpright fL2 g2)
    have hconn' := combineUpright_lower_connected fL2 g2
    refine ⟨T_S', hconn', hsig2, ?_, ?_⟩
    · rw [combineUpright_lowerFaceTree]; exact hfL2_sig
    · rw [combineUpright_upperFaceGraph_adj]
      by_cases h1u : (1 : Fin 2) ∈ u_star
      · have htop : g2.1 ⟨({0, 1} : Vertex 2), by decide⟩ = some 0 := by
          simpa [useTop, h1u] using hadj_cond
        by_cases h0u : (0 : Fin 2) ∈ u_star
        · have hu_eq : u_star = ({0, 1} : Vertex 2) := by
            ext x; fin_cases x <;> simp [h0u, h1u]
          have hfl : flip ({0, 1} : Vertex 2) 0 = ({0, 1} : Vertex 2).erase 0 := by decide
          rw [hu_eq, hfl]; exact Or.inl ⟨by decide, 0, htop, rfl⟩
        · have hu_eq : u_star = ({1} : Vertex 2) := by
            ext x; fin_cases x <;> simp [h0u, h1u]
          have hfl : flip ({1} : Vertex 2) 0 = ({0, 1} : Vertex 2) := by decide
          have her : ({1} : Vertex 2) = ({0, 1} : Vertex 2).erase 0 := by decide
          rw [hu_eq, hfl]; exact Or.inr ⟨by decide, 0, htop, her⟩
      · have hbot : g2.1 ⟨({0} : Vertex 2), by decide⟩ = some 0 := by
          simpa [useTop, h1u] using hadj_cond
        by_cases h0u : (0 : Fin 2) ∈ u_star
        · have hu_eq : u_star = ({0} : Vertex 2) := by
            ext x; fin_cases x <;> simp [h0u, h1u]
          have hfl : flip ({0} : Vertex 2) 0 = ({0} : Vertex 2).erase 0 := by decide
          rw [hu_eq, hfl]; exact Or.inl ⟨by decide, 0, hbot, rfl⟩
        · have hu_eq : u_star = (∅ : Vertex 2) := by
            ext x; fin_cases x <;> simp [h0u, h1u]
          have hfl : flip (∅ : Vertex 2) 0 = ({0} : Vertex 2) := by decide
          have her : (∅ : Vertex 2) = ({0} : Vertex 2).erase 0 := by decide
          rw [hu_eq, hfl]; exact Or.inr ⟨by decide, 0, hbot, her⟩
  by_cases hS0 : S 0 = 3
  · let g2 : UpperAssign 2 :=
      ⟨fun v => if (0 : Fin 2) ∈ v.1 then some 0 else none, by
        intro v d hd; dsimp only at hd; split_ifs at hd with h
        · exact Option.some.inj hd ▸ h⟩
    apply hmk g2
    · funext i; fin_cases i
      · change signature (uprightTree (combineUpright fL2 g2)) (0 : Fin 2).castSucc = S 0
        rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_zero]
        have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 0).card = 2 := by
          decide
        omega
      · change signature (uprightTree (combineUpright fL2 g2)) (1 : Fin 2).castSucc = S 1
        rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 1).card = 0 := by
          decide
        omega
      · change signature (uprightTree (combineUpright fL2 g2)) (Fin.last 2) = S 2
        rw [combineUpright_signature_last]
        have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = none).card = 1 := by
          decide
        omega
    · split_ifs <;> decide
  · by_cases hS1 : S 1 = 3
    · by_cases htop : useTop = true
      · let g2 : UpperAssign 2 :=
          ⟨fun v => if v.1 = ({0, 1} : Vertex 2) then some 0
            else if v.1 = ({1} : Vertex 2) then some 1 else none, by
            intro v d hd; dsimp only at hd; split_ifs at hd with h1' h2'
            · rw [h1', ← Option.some.inj hd]; decide
            · rw [h2', ← Option.some.inj hd]; decide⟩
        apply hmk g2
        · funext i; fin_cases i
          · change signature (uprightTree (combineUpright fL2 g2)) (0 : Fin 2).castSucc = S 0
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 0).card = 1 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (1 : Fin 2).castSucc = S 1
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 1).card = 1 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (Fin.last 2) = S 2
            rw [combineUpright_signature_last]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = none).card = 1 := by
              decide
            omega
        · rw [ite_eq_left htop]; decide
      · let g2 : UpperAssign 2 :=
          ⟨fun v => if v.1 = ({0} : Vertex 2) then some 0
            else if v.1 = ({1} : Vertex 2) then some 1 else none, by
            intro v d hd; dsimp only at hd; split_ifs at hd with h1' h2'
            · rw [h1', ← Option.some.inj hd]; decide
            · rw [h2', ← Option.some.inj hd]; decide⟩
        apply hmk g2
        · funext i; fin_cases i
          · change signature (uprightTree (combineUpright fL2 g2)) (0 : Fin 2).castSucc = S 0
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 0).card = 1 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (1 : Fin 2).castSucc = S 1
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 1).card = 1 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (Fin.last 2) = S 2
            rw [combineUpright_signature_last]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = none).card = 1 := by
              decide
            omega
        · rw [ite_eq_right htop]; decide
    · by_cases htop : useTop = true
      · let g2 : UpperAssign 2 :=
          ⟨fun v => if v.1 = ({0, 1} : Vertex 2) then some 0 else none, by
            intro v d hd; dsimp only at hd; split_ifs at hd with h1'
            · rw [h1', ← Option.some.inj hd]; decide⟩
        apply hmk g2
        · funext i; fin_cases i
          · change signature (uprightTree (combineUpright fL2 g2)) (0 : Fin 2).castSucc = S 0
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 0).card = 1 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (1 : Fin 2).castSucc = S 1
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 1).card = 0 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (Fin.last 2) = S 2
            rw [combineUpright_signature_last]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = none).card = 2 := by
              decide
            omega
        · rw [ite_eq_left htop]; decide
      · let g2 : UpperAssign 2 :=
          ⟨fun v => if v.1 = ({0} : Vertex 2) then some 0 else none, by
            intro v d hd; dsimp only at hd; split_ifs at hd with h1'
            · rw [h1', ← Option.some.inj hd]; decide⟩
        apply hmk g2
        · funext i; fin_cases i
          · change signature (uprightTree (combineUpright fL2 g2)) (0 : Fin 2).castSucc = S 0
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 0).card = 1 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (1 : Fin 2).castSucc = S 1
            rw [combineUpright_signature_castSucc, hfL2_sig]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = some 1).card = 0 := by
              decide
            omega
          · change signature (uprightTree (combineUpright fL2 g2)) (Fin.last 2) = S 2
            rw [combineUpright_signature_last]
            have hcnt : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g2.1 v = none).card = 2 := by
              decide
            omega
        · rw [ite_eq_right htop]; decide

/-- Unified handler for `L a₀ = 1, L b₀ = 2` (`A₂ = {a₀, b₀}`): slides an upright tree `T`
with `W₀ ⊆ A₂` (`g W₀ = some a₀`), nonempty `V₀ ⊆ A₂` (`g V₀ = none`), and separated pair
`x₀ ⊆ A₂` (`L.Adj x₀ (flip x₀ b₀)`, `U.Adj x₀ (flip x₀ a₀)`, `¬ U.Reachable x₀ (flip x₀ b₀)`)
to an upright tree `f'` whose lower signature satisfies `∀ i, 2 ≤ L' i` (so `2 ≤ minRedCard L'`). -/
theorem break_reducible_size_two_12 {m : ℕ} (hm : 3 ≤ m)
    {I : Fin (m + 1) → ℕ} (hI_mono : Monotone I)
    (hIH3 : ∀ S : Fin 3 → ℕ, IsIrreducible S → EdgeSlideGraphConnected S)
    {a₀ b₀ : Fin m} (hab : a₀ ≠ b₀)
    (f_L : UprightSection m) (g : UpperAssign m)
    (hsig : signature (uprightTree (combineUpright f_L g)) = I)
    (ha₀ : signature (uprightTree f_L) a₀ = 1)
    (hb₀ : signature (uprightTree f_L) b₀ = 2)
    (W₀ : { v : Vertex m // v.Nonempty }) (hW₀_sub : W₀.1 ⊆ ({a₀, b₀} : Finset (Fin m)))
    (hW₀_g : g.1 W₀ = some a₀)
    (V₀ : { v : Vertex m // v.Nonempty }) (hV₀_sub : V₀.1 ⊆ ({a₀, b₀} : Finset (Fin m)))
    (hV₀_g : g.1 V₀ = none)
    (x₀ : Vertex m) (hx₀_sub : x₀ ⊆ ({a₀, b₀} : Finset (Fin m)))
    (hx₀_L : (uprightTree f_L).1.Adj x₀ (flip x₀ b₀))
    (hx₀_U : (upperFaceGraph (uprightTree (combineUpright f_L g))).Adj x₀ (flip x₀ a₀))
    (hx₀_split : ¬ (upperFaceGraph (uprightTree (combineUpright f_L g))).Reachable x₀ (flip x₀ b₀)) :
    ∃ f' : UprightSection (m + 1),
      SlideReachable (uprightTree (combineUpright f_L g)) (uprightTree f') ∧
      2 ≤ minRedCard (signature (uprightTree (lowerPart f'))) := by
  classical
  let A₂ : Finset (Fin m) := {a₀, b₀}
  have hA₂_card : A₂.card = 2 := Finset.card_pair hab
  -- Helper: there is ALWAYS an outside vacancy V' ⊈ A₂!
  have hex_out_vac : ∀ (fL : UprightSection m) (gu : UpperAssign m),
      signature (uprightTree (combineUpright fL gu)) = I →
      signature (uprightTree fL) a₀ = 1 →
      signature (uprightTree fL) b₀ = 2 →
      gu.1 W₀ = some a₀ →
      ∃ V' : { v : Vertex m // v.Nonempty }, ¬ V'.1 ⊆ A₂ ∧ gu.1 V' = none := by
    intro fL gu hsig_c ha_c hb_c hgW₀_c
    have hA₂_sum : ∑ d ∈ A₂, signature (uprightTree fL) d = 2 ^ A₂.card - 1 := by
      rw [hA₂_card, Finset.sum_pair hab, ha_c, hb_c]; norm_num
    have hA₂_neU : A₂ ≠ Finset.univ := fun hEq => by
      have := congrArg Finset.card hEq; rw [hA₂_card, Finset.card_univ, Fintype.card_fin] at this; omega
    have hL_sig_c := isSignature_of_spanningTree (uprightTree fL)
    obtain ⟨b_out, hb_out⟩ : ∃ b : Fin m, b ∉ A₂ := by
      by_contra hall; push Not at hall; exact hA₂_neU (Finset.eq_univ_iff_forall.mpr hall)
    have h4_le_last : 4 ≤ I (Fin.last m) := by
      have h1 : 2 ^ A₂.card ≤ signature (uprightTree fL) b_out :=
        reducible_val_ge hL_sig_c hA₂_sum hb_out
      rw [hA₂_card] at h1
      have h2 := congrFun hsig_c b_out.castSucc
      rw [combineUpright_signature_castSucc] at h2
      have h3 := hI_mono (Fin.le_last b_out.castSucc)
      omega
    let V_all := Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => gu.1 v = none
    let V_in := V_all.filter fun v => v.1 ⊆ A₂
    have hVall_ge : 3 ≤ V_all.card := by
      have h1 := congrFun hsig_c (Fin.last m)
      rw [combineUpright_signature_last] at h1
      change 1 + V_all.card = I (Fin.last m) at h1; omega
    have hVin_lt : V_in.card < 3 := by
      let S_in : Finset { v : Vertex m // v.Nonempty } := Finset.univ.filter fun v => v.1 ⊆ A₂
      have hSin_card : S_in.card = 3 := by
        have hbij : S_in.card = (A₂.powerset.erase ∅).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            exact Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr v.2,
              Finset.mem_powerset.mpr (Finset.mem_filter.mp hv).2⟩
          · intro v1 _ v2 _ hEq; exact Subtype.ext hEq
          · intro w hw
            exact ⟨⟨w, Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hw).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_powerset.mp (Finset.mem_erase.mp hw).2⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem (Finset.empty_mem_powerset A₂), Finset.card_powerset, hA₂_card]
        norm_num
      have hssub : V_in ⊂ S_in := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩,
          fun hEq => ?_⟩
        have hmem : W₀ ∈ S_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW₀_sub⟩
        rw [← hEq] at hmem
        have hnone := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        rw [hgW₀_c] at hnone; cases hnone
      rw [← hSin_card]; exact Finset.card_lt_card hssub
    have hdiff_ne : (V_all \ V_in).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      change 0 < V_all.card - V_in.card; omega
    obtain ⟨V', hV'⟩ := hdiff_ne
    have h1 := (Finset.mem_sdiff.mp hV').1
    have h2 := (Finset.mem_sdiff.mp hV').2
    exact ⟨V', fun hsub => h2 (Finset.mem_filter.mpr ⟨h1, hsub⟩), (Finset.mem_filter.mp h1).2⟩
  -- Strong induction on r := (V' \ A₂).card ≥ 1!
  suffices ∀ r : ℕ, ∀ (fL : UprightSection m) (gu : UpperAssign m),
      signature (uprightTree (combineUpright fL gu)) = I →
      signature (uprightTree fL) a₀ = 1 →
      signature (uprightTree fL) b₀ = 2 →
      gu.1 W₀ = some a₀ →
      gu.1 V₀ = none →
      (uprightTree fL).1.Adj x₀ (flip x₀ b₀) →
      (upperFaceGraph (uprightTree (combineUpright fL gu))).Adj x₀ (flip x₀ a₀) →
      ¬ (upperFaceGraph (uprightTree (combineUpright fL gu))).Reachable x₀ (flip x₀ b₀) →
      (∃ V' : { v : Vertex m // v.Nonempty }, ¬ V'.1 ⊆ A₂ ∧ gu.1 V' = none ∧
        (V'.1 \ A₂).card ≤ r) →
      ∃ f' : UprightSection (m + 1),
        SlideReachable (uprightTree (combineUpright fL gu)) (uprightTree f') ∧
        2 ≤ minRedCard (signature (uprightTree (lowerPart f'))) by
    obtain ⟨V', hV'not, hV'none⟩ := hex_out_vac f_L g hsig ha₀ hb₀ hW₀_g
    exact this (V'.1 \ A₂).card f_L g hsig ha₀ hb₀ hW₀_g hV₀_g hx₀_L hx₀_U hx₀_split
      ⟨V', hV'not, hV'none, le_rfl⟩
  intro r
  induction r with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ ⟨V', hV'not, _, hle⟩
    exfalso
    have hempty : V'.1 \ A₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    exact hV'not (Finset.sdiff_eq_empty_iff_subset.mp hempty)
  | succ r ih =>
    intro fL gu hsig_c ha_c hb_c hgW₀_c hgV₀_c hx₀L_c hx₀U_c hx₀sp_c ⟨V', hV'not, hV'none, hle⟩
    by_cases hle_r : (V'.1 \ A₂).card ≤ r
    · exact ih fL gu hsig_c ha_c hb_c hgW₀_c hgV₀_c hx₀L_c hx₀U_c hx₀sp_c
        ⟨V', hV'not, hV'none, hle_r⟩
    · have hL_sig_c := isSignature_of_spanningTree (uprightTree fL)
      have hA₂_sum : ∑ d ∈ A₂, signature (uprightTree fL) d = 2 ^ A₂.card - 1 := by
        rw [hA₂_card, Finset.sum_pair hab, ha_c, hb_c]; norm_num
      obtain ⟨hfL_notA₂, _, hfL_eq_b⟩ := upright_reducible_props fL hA₂_sum
      by_cases hcard1 : (V'.1 \ A₂).card = 1
      · -- (V' \ A₂).card = 1: Q_3 subcube lift + Automatic Cut!
        obtain ⟨b'', hb''_sdiff⟩ := Finset.card_eq_one.mp hcard1
        have hb''_in : b'' ∈ V'.1 \ A₂ := hb''_sdiff.symm ▸ Finset.mem_singleton_self b''
        have hb''V' : b'' ∈ V'.1 := (Finset.mem_sdiff.mp hb''_in).1
        have hb''_notA₂ : b'' ∉ A₂ := (Finset.mem_sdiff.mp hb''_in).2
        have hb''_ne_a₀ : b'' ≠ a₀ := fun h => hb''_notA₂ (by simp [A₂, h])
        have hLb''_ge4 : 4 ≤ signature (uprightTree fL) b'' := by
          have := reducible_val_ge hL_sig_c hA₂_sum hb''_notA₂; rw [hA₂_card] at this; exact this
        have hfL_V' : fL.1 V' = b'' := hfL_eq_b V' b'' hb''_sdiff
        let u_star : Vertex m := V'.1 ∩ A₂
        have hu_sub : u_star ⊆ A₂ := Finset.inter_subset_right
        have hV'_eq_flip : flip u_star b'' = V'.1 := by
          ext c
          by_cases hcb : c = b''
          · subst hcb
            have hnot : c ∉ u_star := fun h => hb''_notA₂ (hu_sub h)
            simp [hnot, hb''V']
          · rw [mem_flip_of_ne u_star hcb]
            simp only [u_star, Finset.mem_inter]
            refine ⟨fun h => h.1, fun hcV => ⟨hcV, ?_⟩⟩
            by_contra hcA₂
            have hmem : c ∈ V'.1 \ A₂ := Finset.mem_sdiff.mpr ⟨hcV, hcA₂⟩
            rw [hb''_sdiff, Finset.mem_singleton] at hmem
            exact hcb hmem
        have hL_adj_uV' : (uprightTree fL).1.Adj u_star (flip u_star b'') := by
          rw [hV'_eq_flip]
          have her : V'.1.erase (fL.1 V') = u_star := by
            rw [hfL_V', ← hV'_eq_flip, ← flip_eq_erase (by rw [hV'_eq_flip]; exact hb''V'), flip_flip]
          rw [← her]; exact (uprightGraph_adj_erase fL V'.2).symm
        let e_lo : Fin 2 ↪ Fin m :=
          ⟨fun i => if i = 0 then a₀ else b₀, by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · exact (hab hij).elim
            · exact (hab hij.symm).elim⟩
        have he_lo_0 : e_lo 0 = a₀ := rfl
        have he_lo_1 : e_lo 1 = b₀ := rfl
        have hmap_e_lo : Finset.univ.map e_lo = A₂ := by
          ext x; simp only [A₂, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i
            · exact Or.inl he_lo_0
            · exact Or.inr he_lo_1
          · rintro (rfl | rfl)
            · exact ⟨0, he_lo_0⟩
            · exact ⟨1, he_lo_1⟩
        have hA_emb : ∑ d ∈ Finset.univ.map e_lo, signature (uprightTree fL) d = 2 ^ 2 - 1 := by
          rw [hmap_e_lo, hA₂_sum, hA₂_card]
        let e := liftSubcubeEmb e_lo
        let f := combineUpright fL gu
        let T_S := uprightTree (subcubeSection f e)
        obtain ⟨hconn_S, hlo_S, hT_cast, hT_last, _⟩ :=
          subcubeSection_combineUpright_spec fL gu e_lo hA_emb
        have hS_sum : ∑ i : Fin 3, signature T_S i = 7 := by
          have := sum_signature T_S; norm_num at this; exact this
        have hW₀_map : W₀.1 ⊆ Finset.univ.map e_lo := hmap_e_lo.symm ▸ (hW₀_sub : W₀.1 ⊆ A₂)
        have hV₀_map : V₀.1 ⊆ Finset.univ.map e_lo := hmap_e_lo.symm ▸ (hV₀_sub : V₀.1 ⊆ A₂)
        have hS0_ge : 2 ≤ signature T_S 0 := by
          have h1 := hT_cast 0
          change signature T_S 0 = signature (uprightTree fL) (e_lo 0) + _ at h1
          rw [he_lo_0, ha_c] at h1
          have hW0_proj_ne : (projSubcube e_lo W₀.1).Nonempty := by
            obtain ⟨x, hx⟩ := W₀.2
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hW₀_map hx)
            have hmem : e_lo j ∈ embedSubcube e_lo (projSubcube e_lo W₀.1) := by
              rw [embedSubcube_projSubcube e_lo hW₀_map]; exact hx
            obtain ⟨j', hj', _⟩ := Finset.mem_map.mp hmem; exact ⟨j', hj'⟩
          have hpos : 0 < (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } =>
              gu.1 ⟨embedSubcube e_lo v.1, by
                obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ =
                some a₀).card := by
            refine Finset.card_pos.mpr ⟨⟨projSubcube e_lo W₀.1, hW0_proj_ne⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            convert hgW₀_c using 2
            exact Subtype.ext (embedSubcube_projSubcube e_lo hW₀_map)
          omega
        have hS1_ge : 2 ≤ signature T_S 1 := by
          have h1 := hT_cast 1
          change signature T_S 1 = signature (uprightTree fL) (e_lo 1) + _ at h1
          rw [he_lo_1, hb_c] at h1; omega
        have hS2_ge : 2 ≤ signature T_S 2 := by
          have h1 := hT_last
          change signature T_S 2 = 1 + _ at h1
          have hV0_proj_ne : (projSubcube e_lo V₀.1).Nonempty := by
            obtain ⟨x, hx⟩ := V₀.2
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hV₀_map hx)
            have hmem : e_lo j ∈ embedSubcube e_lo (projSubcube e_lo V₀.1) := by
              rw [embedSubcube_projSubcube e_lo hV₀_map]; exact hx
            obtain ⟨j', hj', _⟩ := Finset.mem_map.mp hmem; exact ⟨j', hj'⟩
          have hpos : 0 < (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } =>
              gu.1 ⟨embedSubcube e_lo v.1, by
                obtain ⟨j, hj⟩ := v.2; exact ⟨e_lo j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩ = none).card := by
            refine Finset.card_pos.mpr ⟨⟨projSubcube e_lo V₀.1, hV0_proj_ne⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            convert hgV₀_c using 2
            exact Subtype.ext (embedSubcube_projSubcube e_lo hV₀_map)
          omega
        have hS_irr : IsIrreducible (signature T_S) := by
          rw [isIrreducible_iff]
          refine ⟨by rw [hS_sum]; norm_num, fun Z hZne hZneU => ?_⟩
          have hZ_lt : Z.card < 3 := by
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hZneU); simpa using this
          have hZ_pos : 1 ≤ Z.card := Finset.card_pos.mpr hZne
          have hS_sum3 : signature T_S 0 + signature T_S 1 + signature T_S 2 = 7 := by
            rw [Fin.sum_univ_three] at hS_sum; exact hS_sum
          by_cases hZ1 : Z.card = 1
          · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hZ1
            simp only [Finset.sum_singleton, Finset.card_singleton, pow_one]
            fin_cases j
            · exact hS0_ge
            · exact hS1_ge
            · exact hS2_ge
          · have hZ2 : Z.card = 2 := by omega
            have hcompl1 : Zᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl1
            have hsplit : ∑ i ∈ Z, signature T_S i + signature T_S j = ∑ i : Fin 3, signature T_S i := by
              rw [← Finset.sum_singleton (f := signature T_S) j, ← hj]
              exact Finset.sum_add_sum_compl Z (signature T_S)
            rw [hS_sum] at hsplit
            rw [hZ2]
            fin_cases j
            · change ∑ i ∈ Z, signature T_S i + signature T_S 0 = 7 at hsplit; omega
            · change ∑ i ∈ Z, signature T_S i + signature T_S 1 = 7 at hsplit; omega
            · change ∑ i ∈ Z, signature T_S i + signature T_S 2 = 7 at hsplit; omega
        -- Construct target T_S' on Q_3 and connect T_S ⇝ T_S' via hIH3!
        let u_k : Vertex 2 := projSubcube e_lo u_star
        obtain ⟨T_S', hconn_S', hsig_S', hlo_S', hup_S'⟩ :=
          exists_dim3_target_tree (signature T_S) hS_sum hS0_ge hS1_ge hS2_ge u_k
        have hreach_S : SlideReachable T_S T_S' := hIH3 (signature T_S) hS_irr T_S T_S' rfl hsig_S'
        have hlift := lift_subcube_slideReachable f e hreach_S
        rw [replaceSubcubeTree_self f e] at hlift
        have hlo_S'_eq : ∀ i : Fin 2, signature (lowerFaceTree T_S' hconn_S') i =
            signature (uprightTree fL) (e_lo i) := by
          intro i; rw [hlo_S']; fin_cases i
          · simp [he_lo_0, ha_c]
          · simp [he_lo_1, hb_c]
        obtain ⟨hconn', hsig_lo', hA₂_in_QA₂', hB_iff', hup_lift', hvac_cut'⟩ :=
          replaceSubcubeTree_lower_connected_and_sig fL gu e_lo hA_emb T_S' hconn_S' hlo_S'_eq
        let T' := replaceSubcubeTree f e T_S'
        have hA₂_sum' : ∑ d ∈ A₂, signature (lowerFaceTree T' hconn') d = 2 ^ A₂.card - 1 := by
          rw [hsig_lo']; exact hA₂_sum
        have hu_emb : embedSubcube e_lo u_k = u_star :=
          embedSubcube_projSubcube e_lo (hmap_e_lo.symm ▸ hu_sub)
        have hf0' : (lowerFaceTree T' hconn').1.Adj u_star (flip u_star b'') :=
          (hB_iff' u_star b'' (hmap_e_lo.symm ▸ hb''_notA₂)).mpr hL_adj_uV'
        have he1' : (upperFaceGraph T').Adj u_star (flip u_star a₀) := by
          have := hup_lift' u_k 0 hup_S'
          rwa [hu_emb, he_lo_0] at this
        have hsplit' : ¬ (upperFaceGraph T').Reachable u_star (flip u_star b'') := by
          rw [hV'_eq_flip]
          exact hvac_cut' V'.1 V'.2 (hmap_e_lo.symm ▸ hV'not) hV'none u_star (hmap_e_lo.symm ▸ hu_sub)
        obtain ⟨T'', hconn'', hslide_ex, hsa'', hsb'', hsother''⟩ :=
          exchange_of_reducible_split T' hconn' hA₂_sum' (hmap_e_lo ▸ hA₂_in_QA₂')
            (by simp [A₂] : a₀ ∈ A₂) hb''_notA₂ hf0' he1' hsplit'
        rw [hsig_lo'] at hsa'' hsb'' hsother''
        obtain ⟨f', hup_reach, hlo_f'⟩ := upright_of_lower_connected T'' hconn''
        refine ⟨f', hlift.trans (hslide_ex.trans hup_reach), ?_⟩
        apply minRedCard_ge_two_of_all_ge_two (by omega)
        rw [hlo_f']
        exact all_ge_two_of_exchange_size_one hL_sig_c ha_c hb''_ne_a₀.symm (by omega)
          hsa'' hsb'' hsother''
      · -- (V' \ A₂).card ≥ 2: descend vacancy V' → W' := V'.erase (fL V')!
        have hcard_ge2 : 2 ≤ (V'.1 \ A₂).card := by
          have hpos : 1 ≤ (V'.1 \ A₂).card := Finset.card_pos.mpr
            (Finset.sdiff_nonempty.mpr hV'not)
          omega
        let b'' := fL.1 V'
        have hb''_notA₂ : b'' ∉ A₂ := hfL_notA₂ V' hV'not
        let W' : Vertex m := V'.1.erase b''
        have hW'_sdiff : W' \ A₂ = (V'.1 \ A₂).erase b'' := by
          ext x; simp [W', Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hW'_sdiff_card : (W' \ A₂).card + 1 = (V'.1 \ A₂).card := by
          rw [hW'_sdiff]
          exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨fL.2 V', hb''_notA₂⟩)
        have hW'_notA₂ : ¬ W' ⊆ A₂ := by
          intro hsub
          have h0 : (W' \ A₂).card = 0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub)
          omega
        have hW'ne : W'.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]; rintro hEq; exact hW'_notA₂ (hEq ▸ Finset.empty_subset A₂)
        have hW'_dist : (W' \ A₂).card ≤ r := by omega
        -- Check whether gu W' = none (already closer vacancy!) or gu W' = some c!
        cases hgW' : gu.1 ⟨W', hW'ne⟩ with
        | none =>
          exact ih fL gu hsig_c ha_c hb_c hgW₀_c hgV₀_c hx₀L_c hx₀U_c hx₀sp_c
            ⟨⟨W', hW'ne⟩, hW'_notA₂, hgW', hW'_dist⟩
        | some c =>
          let b' := fL.1 ⟨W', hW'ne⟩
          have hb'_notA₂ : b' ∉ A₂ := hfL_notA₂ ⟨W', hW'ne⟩ hW'_notA₂
          have hLb'_ge4 : 4 ≤ signature (uprightTree fL) b' := by
            have := reducible_val_ge hL_sig_c hA₂_sum hb'_notA₂; rw [hA₂_card] at this; exact this
          obtain ⟨fL', g', hslide_vd, hfL'_eq, hg'_W, hg'_V, hg'_other, hsig_L'⟩ :=
            vacancy_descent_step_exists fL gu V'.2 hV'none hW'ne rfl c hgW'
          have hsig_new : signature (uprightTree (combineUpright fL' g')) = I :=
            hslide_vd.signature_eq.symm.trans hsig_c
          -- Case split on c = a₀, c = b₀, or c ∉ A₂!
          by_cases hca : c = a₀
          · -- c = a₀: L' = L - e_{b'} + e_{a₀} has EVERY coordinate ≥ 2!
            subst c
            have hb'_ne_a₀ : b' ≠ a₀ := fun h => hb'_notA₂ (by simp [A₂, h])
            refine ⟨combineUpright fL' g', hslide_vd, ?_⟩
            rw [lowerPart_combineUpright]
            apply minRedCard_ge_two_of_all_ge_two (by omega)
            intro i
            by_cases hi1 : i = a₀
            · subst i; have := hsig_L' a₀; simp [b', hb'_ne_a₀.symm] at this; omega
            · by_cases hi2 : i = b'
              · subst i; have := hsig_L' b'; simp [b', hb'_ne_a₀] at this
                change signature (uprightTree fL') b' = signature (uprightTree fL) b' - 1 at this
                omega
              · have := hsig_L' i; simp [b', hi1, hi2] at this
                have hge := reducible_val_ge hL_sig_c (by simp [ha_c] : ∑ d ∈ ({a₀} : Finset (Fin m)),
                  signature (uprightTree fL) d = 2 ^ ({a₀} : Finset (Fin m)).card - 1)
                  (by simpa using hi1 : i ∉ ({a₀} : Finset (Fin m)))
                simp at hge; omega
          · -- Helper: since W' ⊈ A₂ and V' ⊈ A₂, fL' agrees with fL and g' agrees with gu on ALL w ⊆ A₂!
            have hfL_agree : ∀ (w : Vertex m) (hw : w.Nonempty), w ⊆ A₂ →
                fL'.1 ⟨w, hw⟩ = fL.1 ⟨w, hw⟩ := fun w hw hwA₂ =>
              hfL'_eq w hw (fun hEq => hW'_notA₂ (hEq ▸ hwA₂))
            have hg_agree : ∀ (w : Vertex m) (hw : w.Nonempty), w ⊆ A₂ →
                g'.1 ⟨w, hw⟩ = gu.1 ⟨w, hw⟩ := fun w hw hwA₂ =>
              hg'_other w hw (fun hEq => hW'_notA₂ (hEq ▸ hwA₂)) (fun hEq => hV'not (hEq ▸ hwA₂))
            have hx₀L_new : (uprightTree fL').1.Adj x₀ (flip x₀ b₀) := by
              have hfl_sub : flip x₀ b₀ ⊆ A₂ := by
                intro z hz; by_cases hzb : z = b₀
                · subst hzb; simp [A₂]
                · exact hx₀_sub ((mem_flip_of_ne x₀ hzb).mp hz)
              rcases hx₀L_c with ⟨hx, hEq⟩ | ⟨hfl, hEq⟩
              · left; exact ⟨hx, by rw [hfL_agree x₀ hx hx₀_sub]; exact hEq⟩
              · right; exact ⟨hfl, by rw [hfL_agree (flip x₀ b₀) hfl hfl_sub]; exact hEq⟩
            have hx₀U_new : (upperFaceGraph (uprightTree (combineUpright fL' g'))).Adj x₀ (flip x₀ a₀) := by
              have hfl_sub : flip x₀ a₀ ⊆ A₂ := by
                intro z hz; by_cases hza : z = a₀
                · subst hza; simp [A₂]
                · exact hx₀_sub ((mem_flip_of_ne x₀ hza).mp hz)
              rw [combineUpright_upperFaceGraph_adj] at hx₀U_c ⊢
              rcases hx₀U_c with ⟨hx, d, hgd, hEq⟩ | ⟨hfl, d, hgd, hEq⟩
              · left; exact ⟨hx, d, (hg_agree x₀ hx hx₀_sub).trans hgd, hEq⟩
              · right; exact ⟨hfl, d, (hg_agree (flip x₀ a₀) hfl hfl_sub).trans hgd, hEq⟩
            have hx₀sp_new : ¬ (upperFaceGraph (uprightTree (combineUpright fL' g'))).Reachable
                x₀ (flip x₀ b₀) := by
              rw [upperFaceGraph_reachable_iff_uRoot_eq] at hx₀sp_c ⊢
              have hfl_sub : flip x₀ b₀ ⊆ A₂ := by
                intro z hz; by_cases hzb : z = b₀
                · subst hzb; simp [A₂]
                · exact hx₀_sub ((mem_flip_of_ne x₀ hzb).mp hz)
              rw [uRoot_eq_of_subset_agree gu g' (fun z hz hzne => hg_agree z hzne (hz.trans hx₀_sub)),
                uRoot_eq_of_subset_agree gu g' (fun z hz hzne => hg_agree z hzne (hz.trans hfl_sub))]
              exact hx₀sp_c
            by_cases hcb : c = b₀
            · -- c = b₀: L' a₀ = 1, L' b₀ = 3, L' j ≥ 3 for all j ∉ A₂!
              -- Fire exchange_of_reducible_split for A₁ = {a₀} at (x₀, a₀, b₀)!
              subst c
              have hb'_ne_a₀ : b' ≠ a₀ := fun h => hb'_notA₂ (by simp [A₂, h])
              have hb'_ne_b₀ : b' ≠ b₀ := fun h => hb'_notA₂ (by simp [A₂, h])
              have hLa₀' : signature (uprightTree fL') a₀ = 1 := by
                have := hsig_L' a₀; simp [b', hb'_ne_a₀.symm, hab] at this; omega
              have hLb₀' : signature (uprightTree fL') b₀ = 3 := by
                have := hsig_L' b₀; simp [b', hb'_ne_b₀.symm] at this; omega
              have hA₁_sum' : ∑ d ∈ ({a₀} : Finset (Fin m)), signature (uprightTree fL') d =
                  2 ^ ({a₀} : Finset (Fin m)).card - 1 := by simp [hLa₀']
              obtain ⟨_, hA₁_in_QA₁', _⟩ := upright_reducible_props fL' hA₁_sum'
              let T4 := uprightTree (combineUpright fL' g')
              have hconn4 := combineUpright_lower_connected fL' g'
              have hlo4 := combineUpright_lowerFaceTree fL' g'
              obtain ⟨T'', hconn'', hslide_ex, hsa'', hsb'', hsother''⟩ :=
                exchange_of_reducible_split T4 hconn4 (by rw [hlo4]; exact hA₁_sum')
                  (by rw [hlo4]; exact hA₁_in_QA₁') (Finset.mem_singleton_self a₀)
                  (by simpa using hab.symm : b₀ ∉ ({a₀} : Finset (Fin m)))
                  (by rw [hlo4]; exact hx₀L_new) hx₀U_new hx₀sp_new
              rw [hlo4] at hsa'' hsb'' hsother''
              obtain ⟨f', hup_reach, hlo_f'⟩ := upright_of_lower_connected T'' hconn''
              refine ⟨f', hslide_vd.trans (hslide_ex.trans hup_reach), ?_⟩
              apply minRedCard_ge_two_of_all_ge_two (by omega)
              rw [hlo_f']
              exact all_ge_two_of_exchange_size_one (isSignature_of_spanningTree (uprightTree fL'))
                hLa₀' hab (by omega) hsa'' hsb'' hsother''
            · -- c ∉ A₂: L' a₀ = 1, L' b₀ = 2, Q_{A₂} untouched, vacancy moved to W' (distance ≤ r)!
              have hb'_ne_a₀ : b' ≠ a₀ := fun h => hb'_notA₂ (by simp [A₂, h])
              have hb'_ne_b₀ : b' ≠ b₀ := fun h => hb'_notA₂ (by simp [A₂, h])
              have hLa₀' : signature (uprightTree fL') a₀ = 1 := by
                have := hsig_L' a₀; simp [b', hb'_ne_a₀.symm, Ne.symm hca] at this; omega
              have hLb₀' : signature (uprightTree fL') b₀ = 2 := by
                have := hsig_L' b₀; simp [b', hb'_ne_b₀.symm, Ne.symm hcb] at this; omega
              obtain ⟨f', hreach₂, hmin₂⟩ :=
                ih fL' g' hsig_new hLa₀' hLb₀'
                  ((hg_agree W₀.1 W₀.2 hW₀_sub).trans hgW₀_c)
                  ((hg_agree V₀.1 V₀.2 hV₀_sub).trans hgV₀_c)
                  hx₀L_new hx₀U_new hx₀sp_new
                  ⟨⟨W', hW'ne⟩, hW'_notA₂, hg'_W, hW'_dist⟩
              exact ⟨f', hslide_vd.trans hreach₂, hmin₂⟩

/-! ### Section 8: Strictly increasing `minRedCard` (`reach_strictly_larger_minRed`) -/

/-- Single stage of Half 1: given an upright tree `T = uprightTree (combineUpright f_L g)` of
ordered irreducible signature `I` (`m ≥ 3`) whose lower signature `L` is REDUCIBLE
(`minRedCard L < m`), slides `T` to an upright tree `f'` with STRICTLY LARGER `minRedCard`! -/
theorem reach_strictly_larger_minRed {m : ℕ} (hm : 3 ≤ m)
    {I : Fin (m + 1) → ℕ} (hI_mono : Monotone I) (hI_irr : IsIrreducible I)
    (hIH : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ S : Fin k → ℕ, IsIrreducible S → EdgeSlideGraphConnected S)
    (f_L : UprightSection m) (g : UpperAssign m)
    (hsig : signature (uprightTree (combineUpright f_L g)) = I)
    (hred : IsReducible (signature (uprightTree f_L))) :
    ∃ f' : UprightSection (m + 1),
      SlideReachable (uprightTree (combineUpright f_L g)) (uprightTree f') ∧
      minRedCard (signature (uprightTree f_L)) <
        minRedCard (signature (uprightTree (lowerPart f'))) := by
  classical
  have hL_sig := isSignature_of_spanningTree (uprightTree f_L)
  obtain ⟨A₁, hA₁ne, hA₁neU, hA₁sum, hA₁min⟩ := exists_min_reducible hL_sig hred
  have hmin_eq : minRedCard (signature (uprightTree f_L)) = A₁.card :=
    minRedCard_eq_of_min_reducible hA₁ne hA₁neU hA₁sum hA₁min
  rw [hmin_eq]
  -- Case split on |A₁| ≥ 2 vs |A₁| = 1!
  by_cases hA₁_ge2 : 2 ≤ A₁.card
  · -- CASE A: 2 ≤ |A₁| < m!
    -- Helper: given ANY (fL, gu) with the SAME signature I and SAME L|_{A₁} (with A₁ still minimal reducible),
    -- if we have a vacancy V ⊈ A₁ AND W₁ ⊆ A₁ with gu W₁ = some a, induct on (V \ A₁).card ≥ 1!
    have hdesc_ge2 : ∀ r : ℕ, ∀ (fL : UprightSection m) (gu : UpperAssign m),
        signature (uprightTree (combineUpright fL gu)) = I →
        ∑ d ∈ A₁, signature (uprightTree fL) d = 2 ^ A₁.card - 1 →
        (∀ B : Finset (Fin m), B.Nonempty →
          ∑ d ∈ B, signature (uprightTree fL) d = 2 ^ B.card - 1 → A₁ ⊆ B) →
        (∃ W₁ : { v : Vertex m // v.Nonempty }, W₁.1 ⊆ A₁ ∧ ∃ a ∈ A₁, gu.1 W₁ = some a) →
        (∃ V : { v : Vertex m // v.Nonempty }, ¬ V.1 ⊆ A₁ ∧ gu.1 V = none ∧ (V.1 \ A₁).card ≤ r) →
        ∃ f' : UprightSection (m + 1),
          SlideReachable (uprightTree (combineUpright fL gu)) (uprightTree f') ∧
          A₁.card < minRedCard (signature (uprightTree (lowerPart f'))) := by
      intro r
      induction r with
      | zero =>
        intro _ _ _ _ _ _ ⟨V, hVnot, _, hle⟩
        exfalso
        exact hVnot (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)))
      | succ r ih =>
        intro fL gu hsig_c hA₁sum_c hA₁min_c hQA_c ⟨V, hVnot, hVnone, hle⟩
        by_cases hle_r : (V.1 \ A₁).card ≤ r
        · exact ih fL gu hsig_c hA₁sum_c hA₁min_c hQA_c ⟨V, hVnot, hVnone, hle_r⟩
        · have hL_sig_c := isSignature_of_spanningTree (uprightTree fL)
          obtain ⟨hfL_notA₁, _, hfL_eq_b⟩ := upright_reducible_props fL hA₁sum_c
          by_cases hcard1 : (V.1 \ A₁).card = 1
          · -- (V \ A₁).card = 1: slide upper A₁-edge inside Q_{A₁ ∪ {last}} to u* := V ∩ A₁, then Automatic Cut!
            obtain ⟨b, hb_sdiff⟩ := Finset.card_eq_one.mp hcard1
            have hb_in : b ∈ V.1 \ A₁ := hb_sdiff.symm ▸ Finset.mem_singleton_self b
            have hbV : b ∈ V.1 := (Finset.mem_sdiff.mp hb_in).1
            have hb_notA₁ : b ∉ A₁ := (Finset.mem_sdiff.mp hb_in).2
            have hfL_V : fL.1 V = b := hfL_eq_b V b hb_sdiff
            let u_star : Vertex m := V.1 ∩ A₁
            have hu_sub : u_star ⊆ A₁ := Finset.inter_subset_right
            have hV_eq_flip : flip u_star b = V.1 := by
              ext c
              by_cases hcb : c = b
              · subst hcb
                have hnot : c ∉ u_star := fun h => hb_notA₁ (hu_sub h)
                simp [hnot, hbV]
              · rw [mem_flip_of_ne u_star hcb]
                simp only [u_star, Finset.mem_inter]
                refine ⟨fun h => h.1, fun hcV => ⟨hcV, ?_⟩⟩
                by_contra hcA₁
                have hmem : c ∈ V.1 \ A₁ := Finset.mem_sdiff.mpr ⟨hcV, hcA₁⟩
                rw [hb_sdiff, Finset.mem_singleton] at hmem
                exact hcb hmem
            have hL_adj_uV : (uprightTree fL).1.Adj u_star (flip u_star b) := by
              rw [hV_eq_flip]
              have her : V.1.erase (fL.1 V) = u_star := by
                rw [hfL_V, ← hV_eq_flip, ← flip_eq_erase (by rw [hV_eq_flip]; exact hbV), flip_flip]
              rw [← her]; exact (uprightGraph_adj_erase fL V.2).symm
            -- Enumerate A₁ via e_lo : Fin k ↪ Fin m (k = A₁.card)!
            set k := A₁.card
            have hk_lt : k < m := by
              have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hA₁neU); simpa using this
            let e_lo : Fin k ↪ Fin m := (A₁.orderEmbOfFin rfl).toEmbedding
            have hmap_e_lo : Finset.univ.map e_lo = A₁ := by
              ext x; simp only [e_lo, Finset.mem_map, Finset.mem_univ, true_and,
                RelEmbedding.coe_toEmbedding]
              exact ⟨fun ⟨i, hi⟩ => hi ▸ Finset.orderEmbOfFin_mem A₁ rfl i,
                fun hx => by
                  have hmem : x ∈ Set.range (A₁.orderEmbOfFin rfl) := by
                    rw [Finset.range_orderEmbOfFin]; exact hx
                  exact hmem⟩
            have hA_emb : ∑ d ∈ Finset.univ.map e_lo, signature (uprightTree fL) d = 2 ^ k - 1 := by
              rw [hmap_e_lo]; exact hA₁sum_c
            let e := liftSubcubeEmb e_lo
            let f := combineUpright fL gu
            let T_S := uprightTree (subcubeSection f e)
            obtain ⟨hconn_S, hlo_S, _, _, hup_W⟩ :=
              subcubeSection_combineUpright_spec fL gu e_lo hA_emb
            -- Lower signature of T_S is IRREDUCIBLE (from minimality of A₁)!
            have hL_S_irr : IsIrreducible (signature (lowerFaceTree T_S hconn_S)) := by
              rw [isIrreducible_iff]
              refine ⟨sum_signature (lowerFaceTree T_S hconn_S), fun Z hZne hZneU => ?_⟩
              let B : Finset (Fin m) := Z.map e_lo
              have hBne : B.Nonempty := hZne.map
              have hBsub : B ⊆ A₁ := fun x hx => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
                rw [← hmap_e_lo]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
              have hB_lt : B.card < A₁.card := by
                rw [Finset.card_map]
                have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hZneU)
                simpa [k] using this
              have hsum_eq : ∑ i ∈ Z, signature (lowerFaceTree T_S hconn_S) i =
                  ∑ d ∈ B, signature (uprightTree fL) d := by
                rw [Finset.sum_map]
                exact Finset.sum_congr rfl fun i _ => hlo_S i
              have hge := (isSignature_iff _).mp hL_sig_c |>.2 B
              have hne_eq : ∑ d ∈ B, signature (uprightTree fL) d ≠ 2 ^ B.card - 1 := by
                intro hEq
                have hA₁_le := Finset.card_le_card (hA₁min_c B hBne hEq)
                omega
              rw [Finset.card_map] at hge hne_eq
              have hpow : 1 ≤ 2 ^ Z.card := Nat.one_le_two_pow
              omega
            have hL_S_conn : EdgeSlideGraphConnected (signature (lowerFaceTree T_S hconn_S)) :=
              hIH k (by omega) (by omega) _ hL_S_irr
            -- Upper face of T_S has at least one edge (from hQA_c)!
            have hex_S : ∃ (x : Vertex k) (a : Fin k), (upperFaceGraph T_S).Adj x (flip x a) := by
              obtain ⟨W₁, hW₁A₁, a₁, ha₁A₁, hgW₁⟩ := hQA_c
              obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hmap_e_lo.symm ▸ ha₁A₁)
              exact ⟨projSubcube e_lo W₁.1, i, hup_W W₁ i (hmap_e_lo.symm ▸ hW₁A₁) hgW₁⟩
            let u_k : Vertex k := projSubcube e_lo u_star
            obtain ⟨T_S', hconn_S', hreach_S, hlo_S', a_k, hup_S'⟩ :=
              slide_edge_to_target_in_irred_cube T_S hconn_S hL_S_irr hL_S_conn hex_S u_k
            have hlift := lift_subcube_slideReachable f e hreach_S
            rw [replaceSubcubeTree_self f e] at hlift
            have hlo_S'_eq : ∀ i : Fin k, signature (lowerFaceTree T_S' hconn_S') i =
                signature (uprightTree fL) (e_lo i) := fun i => by
              rw [hlo_S']; exact hlo_S i
            obtain ⟨hconn', hsig_lo', hA₁_in_QA₁', hB_iff', hup_lift', hvac_cut'⟩ :=
              replaceSubcubeTree_lower_connected_and_sig fL gu e_lo hA_emb T_S' hconn_S' hlo_S'_eq
            let T' := replaceSubcubeTree f e T_S'
            have hA₁_sum' : ∑ d ∈ A₁, signature (lowerFaceTree T' hconn') d = 2 ^ A₁.card - 1 := by
              rw [hsig_lo']; exact hA₁sum_c
            have hu_emb : embedSubcube e_lo u_k = u_star :=
              embedSubcube_projSubcube e_lo (hmap_e_lo.symm ▸ hu_sub)
            have ha_mem : e_lo a_k ∈ A₁ := by
              rw [← hmap_e_lo]; exact Finset.mem_map.mpr ⟨a_k, Finset.mem_univ _, rfl⟩
            have hf0' : (lowerFaceTree T' hconn').1.Adj u_star (flip u_star b) :=
              (hB_iff' u_star b (hmap_e_lo.symm ▸ hb_notA₁)).mpr hL_adj_uV
            have he1' : (upperFaceGraph T').Adj u_star (flip u_star (e_lo a_k)) := by
              have := hup_lift' u_k a_k hup_S'; rwa [hu_emb] at this
            have hsplit' : ¬ (upperFaceGraph T').Reachable u_star (flip u_star b) := by
              rw [hV_eq_flip]
              exact hvac_cut' V.1 V.2 (hmap_e_lo.symm ▸ hVnot) hVnone u_star (hmap_e_lo.symm ▸ hu_sub)
            obtain ⟨T'', hconn'', hslide_ex, hsa'', hsb'', hsother''⟩ :=
              exchange_of_reducible_split T' hconn' hA₁_sum' (hmap_e_lo ▸ hA₁_in_QA₁')
                ha_mem hb_notA₁ hf0' he1' hsplit'
            rw [hsig_lo'] at hsa'' hsb'' hsother''
            obtain ⟨f', hup_reach, hlo_f'⟩ := upright_of_lower_connected T'' hconn''
            refine ⟨f', hlift.trans (hslide_ex.trans hup_reach), ?_⟩
            have hge := minRedCard_gt_of_exchange_ge_two hL_sig_c hA₁ne hA₁neU hA₁sum_c hA₁min_c
              hA₁_ge2 ha_mem hb_notA₁ hsa'' hsb'' hsother''
            rw [hlo_f']; omega
          · -- (V \ A₁).card ≥ 2: vacancy_descent_step on (V, W := V.erase (fL V))!
            have hcard_ge2 : 2 ≤ (V.1 \ A₁).card := by
              have hpos : 1 ≤ (V.1 \ A₁).card := Finset.card_pos.mpr
                (Finset.sdiff_nonempty.mpr hVnot)
              omega
            let b := fL.1 V
            have hb_notA₁ : b ∉ A₁ := hfL_notA₁ V hVnot
            let W : Vertex m := V.1.erase b
            have hW_sdiff : W \ A₁ = (V.1 \ A₁).erase b := by
              ext x; simp [W, Finset.mem_sdiff, Finset.mem_erase]; tauto
            have hW_sdiff_card : (W \ A₁).card + 1 = (V.1 \ A₁).card := by
              rw [hW_sdiff]
              exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨fL.2 V, hb_notA₁⟩)
            have hW_notA₁ : ¬ W ⊆ A₁ := by
              intro hsub
              have h0 : (W \ A₁).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub)
              omega
            have hWne : W.Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty]; rintro hEq; exact hW_notA₁ (hEq ▸ Finset.empty_subset A₁)
            have hW_dist : (W \ A₁).card ≤ r := by omega
            cases hgW : gu.1 ⟨W, hWne⟩ with
            | none =>
              exact ih fL gu hsig_c hA₁sum_c hA₁min_c hQA_c ⟨⟨W, hWne⟩, hW_notA₁, hgW, hW_dist⟩
            | some c =>
              let b' := fL.1 ⟨W, hWne⟩
              have hb'_notA₁ : b' ∉ A₁ := hfL_notA₁ ⟨W, hWne⟩ hW_notA₁
              obtain ⟨fL', g', hslide_vd, _, hg'_W, _, hg'_other, hsig_L'⟩ :=
                vacancy_descent_step_exists fL gu V.2 hVnone hWne rfl c hgW
              have hsig_new : signature (uprightTree (combineUpright fL' g')) = I :=
                hslide_vd.signature_eq.symm.trans hsig_c
              by_cases hcA₁ : c ∈ A₁
              · -- c ∈ A₁: L' = L - e_{b'} + e_c strictly increases minRedCard!
                have hcb' : c ≠ b' := fun h => hb'_notA₁ (h ▸ hcA₁)
                have hsa : signature (uprightTree fL') c = signature (uprightTree fL) c + 1 := by
                  have := hsig_L' c; simp [b', hcb'] at this; exact this
                have hsb : signature (uprightTree fL') b' + 1 = signature (uprightTree fL) b' := by
                  have := hsig_L' b'; simp [b', hcb'.symm] at this
                  change signature (uprightTree fL') b' = signature (uprightTree fL) b' - 1 at this
                  have hge := reducible_val_ge hL_sig_c hA₁sum_c hb'_notA₁
                  have hpow : 1 ≤ 2 ^ A₁.card := Nat.one_le_two_pow
                  omega
                have hsother : ∀ j : Fin m, j ≠ c → j ≠ b' →
                    signature (uprightTree fL') j = signature (uprightTree fL) j := fun j hjc hjb' => by
                  have := hsig_L' j; simp [b', hjc, hjb'] at this; exact this
                refine ⟨combineUpright fL' g', hslide_vd, ?_⟩
                rw [lowerPart_combineUpright]
                have hge := minRedCard_gt_of_exchange_ge_two hL_sig_c hA₁ne hA₁neU hA₁sum_c hA₁min_c
                  hA₁_ge2 hcA₁ hb'_notA₁ hsa hsb hsother
                omega
              · -- c ∉ A₁: L' agrees with L on ALL of A₁, and if A₁ is still minimal reducible we recurse;
                -- wait: what if exchanging b' ∉ A₁ for c ∉ A₁ creates a SMALLER reducible subset?
                -- IMPOSSIBLE! Any nonempty reducible set S of L' is comparable with A₁ (both reducible in L'!),
                -- and if S ⊂ A₁, L' = L on S (since b', c ∉ A₁), contradicting minimality of A₁ in L!
                have hL'_on_A₁ : ∀ d ∈ A₁, signature (uprightTree fL') d = signature (uprightTree fL) d := by
                  intro d hdA₁
                  have h1 : d ≠ c := fun h => hcA₁ (h ▸ hdA₁)
                  have h2 : d ≠ b' := fun h => hb'_notA₁ (h ▸ hdA₁)
                  have := hsig_L' d; simp [b', h1, h2] at this; exact this
                have hA₁sum' : ∑ d ∈ A₁, signature (uprightTree fL') d = 2 ^ A₁.card - 1 := by
                  rw [Finset.sum_congr rfl fun d hd => hL'_on_A₁ d hd]; exact hA₁sum_c
                have hA₁min' : ∀ B : Finset (Fin m), B.Nonempty →
                    ∑ d ∈ B, signature (uprightTree fL') d = 2 ^ B.card - 1 → A₁ ⊆ B := by
                  intro B hBne hBsum
                  rcases reducible_comparable (isSignature_of_spanningTree (uprightTree fL'))
                    hA₁sum' hBsum with hAB | hBA
                  · exact hAB
                  · have hBsum_old : ∑ d ∈ B, signature (uprightTree fL) d = 2 ^ B.card - 1 := by
                      rw [← Finset.sum_congr rfl fun d hd => hL'_on_A₁ d (hBA hd)]; exact hBsum
                    exact hA₁min_c B hBne hBsum_old
                have hQA' : ∃ W₁ : { v : Vertex m // v.Nonempty }, W₁.1 ⊆ A₁ ∧ ∃ a ∈ A₁, g'.1 W₁ = some a := by
                  obtain ⟨W₁, hW₁A₁, a₁, ha₁A₁, hgW₁⟩ := hQA_c
                  refine ⟨W₁, hW₁A₁, a₁, ha₁A₁, ?_⟩
                  rw [hg'_other W₁.1 W₁.2 (fun h => hW_notA₁ (h ▸ hW₁A₁)) (fun h => hVnot (h ▸ hW₁A₁))]
                  exact hgW₁
                obtain ⟨f', hreach₂, hgt₂⟩ :=
                  ih fL' g' hsig_new hA₁sum' hA₁min' hQA' ⟨⟨W, hWne⟩, hW_notA₁, hg'_W, hW_dist⟩
                exact ⟨f', hslide_vd.trans hreach₂, hgt₂⟩
    -- Apply Three-Line Boundary Dichotomy to A₁!
    rcases three_line_boundary_or_QA_and_vac hI_mono hI_irr f_L g hsig hA₁ne hA₁neU hA₁sum with
      ⟨hQA, ⟨V, hVnot, hVnone⟩⟩ | ⟨_, W, hWnot, a, haA₁, hgW, hnot_reach⟩
    · exact hdesc_ge2 (V.1 \ A₁).card f_L g hsig hA₁sum hA₁min hQA ⟨V, hVnot, hVnone, le_rfl⟩
    · -- Branch 2: direct exchange_of_reducible_split at (W, a, f_L W)!
      obtain ⟨hf_notA₁, hA₁_in_QA₁, _⟩ := upright_reducible_props f_L hA₁sum
      let b := f_L.1 W
      have hb_notA₁ : b ∉ A₁ := hf_notA₁ W hWnot
      have hbW : b ∈ W.1 := f_L.2 W
      have haW : a ∈ W.1 := g.2 W a hgW
      let T0 := uprightTree (combineUpright f_L g)
      have hconn0 := combineUpright_lower_connected f_L g
      have hlo0 := combineUpright_lowerFaceTree f_L g
      have hf0 : (lowerFaceTree T0 hconn0).1.Adj W.1 (flip W.1 b) := by
        rw [hlo0, flip_eq_erase hbW]; exact uprightGraph_adj_erase f_L W.2
      have he1 : (upperFaceGraph T0).Adj W.1 (flip W.1 a) := by
        rw [flip_eq_erase haW, combineUpright_upperFaceGraph_adj]; exact Or.inl ⟨W.2, a, hgW, rfl⟩
      have hsplit : ¬ (upperFaceGraph T0).Reachable W.1 (flip W.1 b) := by
        rwa [flip_eq_erase hbW]
      obtain ⟨T'', hconn'', hslide_ex, hsa'', hsb'', hsother''⟩ :=
        exchange_of_reducible_split T0 hconn0 (by rw [hlo0]; exact hA₁sum)
          (by rw [hlo0]; exact hA₁_in_QA₁) haA₁ hb_notA₁ hf0 he1 hsplit
      rw [hlo0] at hsa'' hsb'' hsother''
      obtain ⟨f', hup_reach, hlo_f'⟩ := upright_of_lower_connected T'' hconn''
      refine ⟨f', hslide_ex.trans hup_reach, ?_⟩
      have hge := minRedCard_gt_of_exchange_ge_two hL_sig hA₁ne hA₁neU hA₁sum hA₁min
        hA₁_ge2 haA₁ hb_notA₁ hsa'' hsb'' hsother''
      rw [hlo_f']; omega
  · -- CASE B: |A₁| = 1, so A₁ = {a₀} and L a₀ = 1!
    have hA₁_eq1 : A₁.card = 1 := by have := Finset.card_pos.mpr hA₁ne; omega
    obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hA₁_eq1
    have hLa₀ : signature (uprightTree f_L) a₀ = 1 := by simpa using hA₁sum
    -- Helper: given (fL, gu) with L a₀ = 1, gu {a₀} = some a₀, and outside vacancy V ⊈ {a₀},
    -- induct on (V \ {a₀}).card ≥ 1 to reach 2 ≤ minRedCard!
    have hdesc_1 : ∀ r : ℕ, ∀ (fL : UprightSection m) (gu : UpperAssign m),
        signature (uprightTree (combineUpright fL gu)) = I →
        signature (uprightTree fL) a₀ = 1 →
        gu.1 ⟨({a₀} : Vertex m), Finset.singleton_nonempty a₀⟩ = some a₀ →
        (∃ V : { v : Vertex m // v.Nonempty }, ¬ V.1 ⊆ ({a₀} : Finset (Fin m)) ∧
          gu.1 V = none ∧ (V.1 \ {a₀}).card ≤ r) →
        ∃ f' : UprightSection (m + 1),
          SlideReachable (uprightTree (combineUpright fL gu)) (uprightTree f') ∧
          1 < minRedCard (signature (uprightTree (lowerPart f'))) := by
      intro r
      induction r with
      | zero =>
        intro _ _ _ _ _ ⟨V, hVnot, _, hle⟩
        exfalso
        exact hVnot (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)))
      | succ r ih =>
        intro fL gu hsig_c ha_c hga0_c ⟨V, hVnot, hVnone, hle⟩
        by_cases hle_r : (V.1 \ {a₀}).card ≤ r
        · exact ih fL gu hsig_c ha_c hga0_c ⟨V, hVnot, hVnone, hle_r⟩
        · have hL_sig_c := isSignature_of_spanningTree (uprightTree fL)
          have hA₁_sum_c : ∑ d ∈ ({a₀} : Finset (Fin m)), signature (uprightTree fL) d =
              2 ^ ({a₀} : Finset (Fin m)).card - 1 := by simp [ha_c]
          obtain ⟨hfL_not, hA₁_in_QA₁, hfL_eq_b⟩ := upright_reducible_props fL hA₁_sum_c
          by_cases hcard1 : (V.1 \ {a₀}).card = 1
          · -- (V \ {a₀}).card = 1: V = insert b u* (u* ⊆ {a₀}, b ≠ a₀)!
            obtain ⟨b, hb_sdiff⟩ := Finset.card_eq_one.mp hcard1
            have hb_in : b ∈ V.1 \ {a₀} := hb_sdiff.symm ▸ Finset.mem_singleton_self b
            have hbV : b ∈ V.1 := (Finset.mem_sdiff.mp hb_in).1
            have hb_not : b ∉ ({a₀} : Finset (Fin m)) := (Finset.mem_sdiff.mp hb_in).2
            have hba₀ : b ≠ a₀ := by simpa using hb_not
            have hfL_V : fL.1 V = b := hfL_eq_b V b hb_sdiff
            let u_star : Vertex m := V.1 ∩ {a₀}
            have hu_sub : u_star ⊆ ({a₀} : Finset (Fin m)) := Finset.inter_subset_right
            have hV_eq_flip : flip u_star b = V.1 := by
              ext c
              by_cases hcb : c = b
              · subst hcb; simp [u_star, hba₀, hbV]
              · rw [mem_flip_of_ne u_star hcb]
                simp only [u_star, Finset.mem_inter]
                refine ⟨fun h => h.1, fun hcV => ⟨hcV, ?_⟩⟩
                by_contra hca
                have hmem : c ∈ V.1 \ {a₀} := Finset.mem_sdiff.mpr ⟨hcV, hca⟩
                rw [hb_sdiff, Finset.mem_singleton] at hmem; exact hcb hmem
            have hL_adj_uV : (uprightTree fL).1.Adj u_star (flip u_star b) := by
              rw [hV_eq_flip]
              have her : V.1.erase (fL.1 V) = u_star := by
                rw [hfL_V, ← hV_eq_flip, ← flip_eq_erase (by rw [hV_eq_flip]; exact hbV), flip_flip]
              rw [← her]; exact (uprightGraph_adj_erase fL V.2).symm
            -- Both u* = ∅ and u* = {a₀} have U.Adj u* (flip u* a₀) and uRoot gu u* = ∅ ≠ V = uRoot gu V!
            have hU_adj_ua : (upperFaceGraph (uprightTree (combineUpright fL gu))).Adj u_star (flip u_star a₀) := by
              rw [combineUpright_upperFaceGraph_adj]
              by_cases ha_u : a₀ ∈ u_star
              · have hu_eq : u_star = ({a₀} : Vertex m) := Finset.Subset.antisymm hu_sub
                  (Finset.singleton_subset_iff.mpr ha_u)
                rw [hu_eq, flip_eq_erase (Finset.mem_singleton_self a₀)]
                exact Or.inl ⟨Finset.singleton_nonempty a₀, a₀, hga0_c, rfl⟩
              · have hu_eq : u_star = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro x hx; have := Finset.mem_singleton.mp (hu_sub hx); exact ha_u (this ▸ hx)
                have hfl : flip (∅ : Vertex m) a₀ = {a₀} := by ext x; simp
                rw [hu_eq, hfl]
                exact Or.inr ⟨Finset.singleton_nonempty a₀, a₀, hga0_c, by simp⟩
            have hsplit_uV : ¬ (upperFaceGraph (uprightTree (combineUpright fL gu))).Reachable
                u_star (flip u_star b) := by
              rw [hV_eq_flip, upperFaceGraph_reachable_iff_uRoot_eq, uRoot_of_none gu V.2 hVnone]
              have hu_root : uRoot gu u_star = ∅ := by
                by_cases ha_u : a₀ ∈ u_star
                · have hu_eq : u_star = ({a₀} : Vertex m) := Finset.Subset.antisymm hu_sub
                    (Finset.singleton_subset_iff.mpr ha_u)
                  rw [hu_eq, uRoot_of_some gu (Finset.singleton_nonempty a₀) hga0_c]
                  simp [uRoot_empty]
                · have hu_eq : u_star = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro x hx; exact ha_u (Finset.mem_singleton.mp (hu_sub hx) ▸ hx)
                  rw [hu_eq, uRoot_empty]
              rw [hu_root]; exact fun hEq => Finset.ne_empty_iff_nonempty.mpr V.2 hEq.symm
            have hLb_ge2 : 2 ≤ signature (uprightTree fL) b := by
              have := reducible_val_ge hL_sig_c hA₁_sum_c hb_not; simpa using this
            by_cases hLb3 : 3 ≤ signature (uprightTree fL) b
            · -- 3 ≤ L b: direct exchange_of_reducible_split at (u*, a₀, b)!
              let T0 := uprightTree (combineUpright fL gu)
              have hconn0 := combineUpright_lower_connected fL gu
              have hlo0 := combineUpright_lowerFaceTree fL gu
              obtain ⟨T'', hconn'', hslide_ex, hsa'', hsb'', hsother''⟩ :=
                exchange_of_reducible_split T0 hconn0 (by rw [hlo0]; exact hA₁_sum_c)
                  (by rw [hlo0]; exact hA₁_in_QA₁) (Finset.mem_singleton_self a₀) hb_not
                  (by rw [hlo0]; exact hL_adj_uV) hU_adj_ua hsplit_uV
              rw [hlo0] at hsa'' hsb'' hsother''
              obtain ⟨f', hup_reach, hlo_f'⟩ := upright_of_lower_connected T'' hconn''
              refine ⟨f', hslide_ex.trans hup_reach, ?_⟩
              have hge := minRedCard_ge_two_of_all_ge_two (by omega)
                (all_ge_two_of_exchange_size_one hL_sig_c ha_c hba₀.symm hLb3 hsa'' hsb'' hsother'')
              rw [hlo_f']; omega
            · -- L b = 2: call break_reducible_size_two_12!
              have hLb2 : signature (uprightTree fL) b = 2 := by omega
              have hV_sub_A₂ : V.1 ⊆ ({a₀, b} : Finset (Fin m)) := by
                intro x hx
                by_cases hxb : x = b
                · subst hxb; simp
                · have hxa : x ∈ u_star := by
                    rw [← hV_eq_flip, mem_flip_of_ne u_star hxb] at hx; exact hx
                  have := Finset.mem_singleton.mp (hu_sub hxa)
                  subst this; simp
              have hu_sub_A₂ : u_star ⊆ ({a₀, b} : Finset (Fin m)) :=
                hu_sub.trans (by intro x hx; simp [Finset.mem_singleton.mp hx])
              obtain ⟨f', hreach', hge2⟩ := break_reducible_size_two_12 hm hI_mono
                (fun S hS => hIH 3 (by omega) hm S hS) hba₀.symm fL gu hsig_c ha_c hLb2
                ⟨{a₀}, Finset.singleton_nonempty a₀⟩ (by intro x hx; simp [Finset.mem_singleton.mp hx]) hga0_c
                V hV_sub_A₂ hVnone u_star hu_sub_A₂ hL_adj_uV hU_adj_ua hsplit_uV
              exact ⟨f', hreach', by omega⟩
          · -- (V \ {a₀}).card ≥ 2: vacancy_descent_step on (V, W := V.erase (fL V))!
            have hcard_ge2 : 2 ≤ (V.1 \ {a₀}).card := by
              have hpos : 1 ≤ (V.1 \ {a₀}).card := Finset.card_pos.mpr
                (Finset.sdiff_nonempty.mpr hVnot)
              omega
            let b := fL.1 V
            have hb_not : b ∉ ({a₀} : Finset (Fin m)) := hfL_not V hVnot
            let W : Vertex m := V.1.erase b
            have hW_sdiff : W \ {a₀} = (V.1 \ {a₀}).erase b := by
              ext x; simp [W, Finset.mem_sdiff, Finset.mem_erase]; tauto
            have hW_sdiff_card : (W \ {a₀}).card + 1 = (V.1 \ {a₀}).card := by
              rw [hW_sdiff]
              exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨fL.2 V, hb_not⟩)
            have hW_not : ¬ W ⊆ ({a₀} : Finset (Fin m)) := by
              intro hsub
              have h0 : (W \ {a₀}).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub)
              omega
            have hWne : W.Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty]; rintro hEq; exact hW_not (hEq ▸ Finset.empty_subset _)
            have hW_dist : (W \ {a₀}).card ≤ r := by omega
            cases hgW : gu.1 ⟨W, hWne⟩ with
            | none =>
              exact ih fL gu hsig_c ha_c hga0_c ⟨⟨W, hWne⟩, hW_not, hgW, hW_dist⟩
            | some c =>
              let b' := fL.1 ⟨W, hWne⟩
              have hb'_not : b' ∉ ({a₀} : Finset (Fin m)) := hfL_not ⟨W, hWne⟩ hW_not
              have hb'_ne_a₀ : b' ≠ a₀ := by simpa using hb'_not
              by_cases hca : c = a₀
              · subst c
                have hLb'_ge2 : 2 ≤ signature (uprightTree fL) b' := by
                  have := reducible_val_ge hL_sig_c hA₁_sum_c hb'_not; simpa using this
                by_cases hLb'3 : 3 ≤ signature (uprightTree fL) b'
                · -- 3 ≤ L b': vacancy_descent_step gives L' = L - e_{b'} + e_{a₀} with ALL coords ≥ 2!
                  obtain ⟨fL', g', hslide_vd, _, _, _, _, hsig_L'⟩ :=
                    vacancy_descent_step_exists fL gu V.2 hVnone hWne rfl a₀ hgW
                  refine ⟨combineUpright fL' g', hslide_vd, ?_⟩
                  rw [lowerPart_combineUpright]
                  have hge := minRedCard_ge_two_of_all_ge_two (by omega)
                    (all_ge_two_of_exchange_size_one hL_sig_c ha_c hb'_ne_a₀.symm hLb'3
                      (by have := hsig_L' a₀; simp [b', hb'_ne_a₀.symm] at this; exact this)
                      (by have := hsig_L' b'; simp [b', hb'_ne_a₀] at this
                          change signature (uprightTree fL') b' = signature (uprightTree fL) b' - 1 at this
                          omega)
                      (fun j hj1 hj2 => by have := hsig_L' j; simp [b', hj1, hj2] at this; exact this))
                  omega
                · -- L b' = 2: A₂ := {a₀, b'} is reducible, forcing W = {a₀, b'}, b ∉ A₂ (L b ≥ 4),
                  -- and V = flip W b is a vacancy -> direct exchange_of_reducible_split for A₂ at (W, a₀, b)!
                  have hLb'2 : signature (uprightTree fL) b' = 2 := by omega
                  let A₂ : Finset (Fin m) := {a₀, b'}
                  have hA₂_card : A₂.card = 2 := Finset.card_pair hb'_ne_a₀.symm
                  have hA₂_sum : ∑ d ∈ A₂, signature (uprightTree fL) d = 2 ^ A₂.card - 1 := by
                    rw [hA₂_card, Finset.sum_pair hb'_ne_a₀.symm, ha_c, hLb'2]; norm_num
                  obtain ⟨hfL_notA₂, hA₂_in_QA₂, _⟩ := upright_reducible_props fL hA₂_sum
                  have hW_sub_A₂ : W ⊆ A₂ := by
                    by_contra hnot
                    exact hfL_notA₂ ⟨W, hWne⟩ hnot
                      (by simp only [A₂, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr rfl)
                  have hb_notA₂ : b ∉ A₂ := by
                    intro hbA₂
                    have hV_sub_A₂ : V.1 ⊆ A₂ := by
                      intro x hx; by_cases hxb : x = b
                      · exact hxb ▸ hbA₂
                      · exact hW_sub_A₂ (Finset.mem_erase.mpr ⟨hxb, hx⟩)
                    have hsub_sdiff : V.1 \ {a₀} ⊆ {b'} := by
                      intro x hx
                      have hxA₂ := hV_sub_A₂ (Finset.mem_sdiff.mp hx).1
                      have hxa := (Finset.mem_sdiff.mp hx).2
                      simp only [A₂, Finset.mem_insert, Finset.mem_singleton] at hxA₂ hxa ⊢
                      tauto
                    have := Finset.card_le_card hsub_sdiff
                    simp at this; omega
                  have hLb_ge4 : 4 ≤ signature (uprightTree fL) b := by
                    have := reducible_val_ge hL_sig_c hA₂_sum hb_notA₂; rw [hA₂_card] at this; exact this
                  have hba₀ : b ≠ a₀ := by simpa using hb_not
                  have hW_flip_b : flip W b = V.1 := by
                    have hbW : b ∉ W := Finset.notMem_erase b V.1
                    have hbV : b ∈ V.1 := fL.2 V
                    ext x; by_cases hxb : x = b
                    · subst hxb; simp [hbW, hbV]
                    · simp [W, mem_flip_of_ne W hxb, Finset.mem_erase, hxb]
                  have hf0_W : (uprightTree fL).1.Adj W (flip W b) := by
                    rw [hW_flip_b]; exact (uprightGraph_adj_erase fL V.2).symm
                  have ha_W : a₀ ∈ W := gu.2 ⟨W, hWne⟩ a₀ hgW
                  have he1_W : (upperFaceGraph (uprightTree (combineUpright fL gu))).Adj W (flip W a₀) := by
                    rw [flip_eq_erase ha_W, combineUpright_upperFaceGraph_adj]
                    exact Or.inl ⟨hWne, a₀, hgW, rfl⟩
                  have hsplit_WV : ¬ (upperFaceGraph (uprightTree (combineUpright fL gu))).Reachable
                      W (flip W b) := by
                    rw [hW_flip_b, upperFaceGraph_reachable_iff_uRoot_eq, uRoot_of_none gu V.2 hVnone]
                    intro hEq
                    exact Finset.notMem_erase b V.1 (uRoot_subset gu W (hEq.symm ▸ fL.2 V))
                  let T0 := uprightTree (combineUpright fL gu)
                  have hconn0 := combineUpright_lower_connected fL gu
                  have hlo0 := combineUpright_lowerFaceTree fL gu
                  obtain ⟨T'', hconn'', hslide_ex, hsa'', hsb'', hsother''⟩ :=
                    exchange_of_reducible_split T0 hconn0 (by rw [hlo0]; exact hA₂_sum)
                      (by rw [hlo0]; exact hA₂_in_QA₂) (by simp [A₂] : a₀ ∈ A₂) hb_notA₂
                      (by rw [hlo0]; exact hf0_W) he1_W hsplit_WV
                  rw [hlo0] at hsa'' hsb'' hsother''
                  obtain ⟨f', hup_reach, hlo_f'⟩ := upright_of_lower_connected T'' hconn''
                  refine ⟨f', hslide_ex.trans hup_reach, ?_⟩
                  have hge := minRedCard_ge_two_of_all_ge_two (by omega)
                    (all_ge_two_of_exchange_size_one hL_sig_c ha_c hba₀.symm (by omega)
                      hsa'' hsb'' hsother'')
                  rw [hlo_f']; omega
              · -- c ≠ a₀: vacancy_descent_step keeps L a₀ = 1 and g' {a₀} = some a₀, and moves vacancy to W!
                obtain ⟨fL', g', hslide_vd, _, hg'_W, _, hg'_other, hsig_L'⟩ :=
                  vacancy_descent_step_exists fL gu V.2 hVnone hWne rfl c hgW
                have hsig_new : signature (uprightTree (combineUpright fL' g')) = I :=
                  hslide_vd.signature_eq.symm.trans hsig_c
                have hLa₀' : signature (uprightTree fL') a₀ = 1 := by
                  have := hsig_L' a₀; simp [b', hb'_ne_a₀.symm, Ne.symm hca] at this; omega
                have hga0' : g'.1 ⟨({a₀} : Vertex m), Finset.singleton_nonempty a₀⟩ = some a₀ := by
                  rw [hg'_other {a₀} (Finset.singleton_nonempty a₀)
                    (fun h => hW_not (h ▸ Finset.Subset.refl _))
                    (fun h => hVnot (h ▸ Finset.Subset.refl _))]
                  exact hga0_c
                obtain ⟨f', hreach₂, hgt₂⟩ :=
                  ih fL' g' hsig_new hLa₀' hga0' ⟨⟨W, hWne⟩, hW_not, hg'_W, hW_dist⟩
                exact ⟨f', hslide_vd.trans hreach₂, hgt₂⟩
    -- Apply Three-Line Boundary Dichotomy to A₁ = {a₀}!
    rcases three_line_boundary_or_QA_and_vac hI_mono hI_irr f_L g hsig hA₁ne hA₁neU hA₁sum with
      ⟨⟨W₁, hW₁_sub, a₁, ha₁, hgW₁⟩, ⟨V, hVnot, hVnone⟩⟩ | ⟨hnoQA, W, hWnot, a, ha, hgW, hnot_reach⟩
    · have ha₁_eq : a₁ = a₀ := Finset.mem_singleton.mp ha₁
      subst a₁
      have hW₁_eq : W₁ = ⟨{a₀}, Finset.singleton_nonempty a₀⟩ := by
        apply Subtype.ext
        exact Finset.Subset.antisymm hW₁_sub
          (Finset.singleton_subset_iff.mpr (by
            obtain ⟨x, hx⟩ := W₁.2; exact Finset.mem_singleton.mp (hW₁_sub hx) ▸ hx))
      rw [hW₁_eq] at hgW₁
      exact hdesc_1 (V.1 \ {a₀}).card f_L g hsig hLa₀ hgW₁ ⟨V, hVnot, hVnone, le_rfl⟩
    · -- Branch 2: W ⊈ {a₀}, g W = some a₀, g {a₀} = none, ¬ U.Reachable W (W.erase b)!
      have ha_eq : a = a₀ := Finset.mem_singleton.mp ha
      subst a
      obtain ⟨hf_not, hA₁_in_QA₁, _⟩ := upright_reducible_props f_L hA₁sum
      let b := f_L.1 W
      have hb_not : b ∉ ({a₀} : Finset (Fin m)) := hf_not W hWnot
      have hba₀ : b ≠ a₀ := by simpa using hb_not
      have hbW : b ∈ W.1 := f_L.2 W
      have haW : a₀ ∈ W.1 := g.2 W a₀ hgW
      let T0 := uprightTree (combineUpright f_L g)
      have hconn0 := combineUpright_lower_connected f_L g
      have hlo0 := combineUpright_lowerFaceTree f_L g
      have hf0 : (uprightTree f_L).1.Adj W.1 (flip W.1 b) := by
        rw [flip_eq_erase hbW]; exact uprightGraph_adj_erase f_L W.2
      have he1 : (upperFaceGraph T0).Adj W.1 (flip W.1 a₀) := by
        rw [flip_eq_erase haW, combineUpright_upperFaceGraph_adj]; exact Or.inl ⟨W.2, a₀, hgW, rfl⟩
      have hsplit : ¬ (upperFaceGraph T0).Reachable W.1 (flip W.1 b) := by
        rwa [flip_eq_erase hbW]
      have hLb_ge2 : 2 ≤ signature (uprightTree f_L) b := by
        have := reducible_val_ge hL_sig hA₁sum hb_not; simpa using this
      by_cases hLb3 : 3 ≤ signature (uprightTree f_L) b
      · -- 3 ≤ L b: direct exchange_of_reducible_split at (W, a₀, b)!
        obtain ⟨T'', hconn'', hslide_ex, hsa'', hsb'', hsother''⟩ :=
          exchange_of_reducible_split T0 hconn0 (by rw [hlo0]; exact hA₁sum)
            (by rw [hlo0]; exact hA₁_in_QA₁) (Finset.mem_singleton_self a₀) hb_not
            (by rw [hlo0]; exact hf0) he1 hsplit
        rw [hlo0] at hsa'' hsb'' hsother''
        obtain ⟨f', hup_reach, hlo_f'⟩ := upright_of_lower_connected T'' hconn''
        refine ⟨f', hslide_ex.trans hup_reach, ?_⟩
        have hge := minRedCard_ge_two_of_all_ge_two (by omega)
          (all_ge_two_of_exchange_size_one hL_sig hLa₀ hba₀.symm hLb3 hsa'' hsb'' hsother'')
        rw [hlo_f']; omega
      · -- L b = 2: A₂ = {a₀, b} is reducible, forcing W = {a₀, b} ⊆ A₂, and g {a₀} = none!
        have hLb2 : signature (uprightTree f_L) b = 2 := by omega
        let A₂ : Finset (Fin m) := {a₀, b}
        have hA₂_card : A₂.card = 2 := Finset.card_pair hba₀.symm
        have hA₂_sum : ∑ d ∈ A₂, signature (uprightTree f_L) d = 2 ^ A₂.card - 1 := by
          rw [hA₂_card, Finset.sum_pair hba₀.symm, hLa₀, hLb2]; norm_num
        obtain ⟨hf_notA₂, _, _⟩ := upright_reducible_props f_L hA₂_sum
        have hW_sub_A₂ : W.1 ⊆ A₂ := by
          by_contra hnot
          exact hf_notA₂ W hnot
            (by simp only [A₂, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr rfl)
        have hg_a0_none : g.1 ⟨({a₀} : Vertex m), Finset.singleton_nonempty a₀⟩ = none := by
          cases hg1 : g.1 ⟨({a₀} : Vertex m), Finset.singleton_nonempty a₀⟩ with
          | none => rfl
          | some d =>
            have hda : d = a₀ := Finset.mem_singleton.mp (g.2 ⟨{a₀}, _⟩ d hg1)
            subst d
            exact (hnoQA ⟨{a₀}, Finset.singleton_nonempty a₀⟩ (Finset.Subset.refl _) a₀
              (Finset.mem_singleton_self a₀) hg1).elim
        obtain ⟨f', hreach', hge2⟩ := break_reducible_size_two_12 hm hI_mono
          (fun S hS => hIH 3 (by omega) hm S hS) hba₀.symm f_L g hsig hLa₀ hLb2
          W hW_sub_A₂ hgW ⟨{a₀}, Finset.singleton_nonempty a₀⟩
          (by intro x hx; simp [Finset.mem_singleton.mp hx]) hg_a0_none
          W.1 hW_sub_A₂ hf0 he1 hsplit
        exact ⟨f', hreach', by omega⟩

/-! ### Section 9: Half 1 (`reach_irreducible_lower_face`) & AST19 Theorem 8.2 -/

/-- Complete Half 1: ANY upright tree `uprightTree f` of ordered irreducible signature `I`
(`m ≥ 3`) is slide-reachable to an upright tree `uprightTree f'` whose lower face is
IRREDUCIBLE! -/
theorem reach_irreducible_lower_face {m : ℕ} (hm : 3 ≤ m)
    {I : Fin (m + 1) → ℕ} (hI_mono : Monotone I) (hI_irr : IsIrreducible I)
    (hIH : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ S : Fin k → ℕ, IsIrreducible S → EdgeSlideGraphConnected S)
    (f : UprightSection (m + 1)) (hsig : signature (uprightTree f) = I) :
    ∃ f' : UprightSection (m + 1),
      SlideReachable (uprightTree f) (uprightTree f') ∧
      IsIrreducible (signature (uprightTree (lowerPart f'))) := by
  suffices ∀ d : ℕ, ∀ f : UprightSection (m + 1),
      signature (uprightTree f) = I →
      m - minRedCard (signature (uprightTree (lowerPart f))) ≤ d →
      ∃ f' : UprightSection (m + 1),
        SlideReachable (uprightTree f) (uprightTree f') ∧
        IsIrreducible (signature (uprightTree (lowerPart f'))) by
    exact this (m - minRedCard (signature (uprightTree (lowerPart f)))) f hsig le_rfl
  intro d
  induction d with
  | zero =>
    intro f _ hle
    have hL_sig := isSignature_of_spanningTree (uprightTree (lowerPart f))
    have hle_m := minRedCard_le (signature (uprightTree (lowerPart f)))
    have heq : minRedCard (signature (uprightTree (lowerPart f))) = m := by omega
    exact ⟨f, .refl, (minRedCard_eq_iff_isIrreducible hL_sig).mp heq⟩
  | succ d ih =>
    intro f hsig hle
    have hL_sig := isSignature_of_spanningTree (uprightTree (lowerPart f))
    by_cases hred : IsReducible (signature (uprightTree (lowerPart f)))
    · have hsig_comb : signature (uprightTree (combineUpright (lowerPart f) (upperPart f))) = I := by
        rwa [combineUpright_eta f]
      obtain ⟨f₁, hreach₁, hgt₁⟩ :=
        reach_strictly_larger_minRed hm hI_mono hI_irr hIH (lowerPart f) (upperPart f) hsig_comb hred
      rw [combineUpright_eta f] at hreach₁
      have hsig₁ : signature (uprightTree f₁) = I := hreach₁.signature_eq.symm.trans hsig
      have hle_m := minRedCard_le (signature (uprightTree (lowerPart f)))
      have hdist₁ : m - minRedCard (signature (uprightTree (lowerPart f₁))) ≤ d := by omega
      obtain ⟨f', hreach₂, hirr'⟩ := ih f₁ hsig₁ hdist₁
      exact ⟨f', hreach₁.trans hreach₂, hirr'⟩
    · exact ⟨f, .refl, ⟨hL_sig, hred⟩⟩

/-- **AST19 Theorem 8.2 (Full Inductive Step):**
For any `m ≥ 3`, ordered irreducible signature `I : Fin (m + 1) → ℕ`, and water-filling
splitting signature `D : Fin m → ℕ` whose `D`-basin class of upright trees is connected,
assuming connectivity for all irreducible signatures of dimension `1 ≤ k ≤ m`,
the entire edge-slide graph `E(I)` is connected! -/
theorem ast19_theorem_8_2 {m : ℕ} (hm : 3 ≤ m)
    {I : Fin (m + 1) → ℕ} (hI_mono : Monotone I) (hI_irr : IsIrreducible I)
    {D : Fin m → ℕ} (hD_mono : Monotone D) (hD_irr : IsIrreducible D)
    (hD_le : ∀ i : Fin m, D i ≤ I i.castSucc)
    (hD_basin : ∀ i : Fin m, D i < I i.castSucc → D ⟨m - 1, by omega⟩ - 1 ≤ D i)
    (hbasin_conn : ∀ f₁ f₂ : UprightSection (m + 1),
      signature (uprightTree f₁) = I → signature (uprightTree f₂) = I →
      signature (uprightTree (lowerPart f₁)) = D → signature (uprightTree (lowerPart f₂)) = D →
      SlideReachable (uprightTree f₁) (uprightTree f₂))
    (hIH : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ S : Fin k → ℕ, IsIrreducible S → EdgeSlideGraphConnected S) :
    EdgeSlideGraphConnected I := by
  intro T₁ T₂ hsig₁ hsig₂
  -- Step 1: Slide both trees to upright trees via Tuffley (2012) Corollary 15.
  obtain ⟨f₁, hup₁⟩ := exists_upright_slideReachable T₁
  obtain ⟨f₂, hup₂⟩ := exists_upright_slideReachable T₂
  have hf₁_sig : signature (uprightTree f₁) = I := hup₁.signature_eq.symm.trans hsig₁
  have hf₂_sig : signature (uprightTree f₂) = I := hup₂.signature_eq.symm.trans hsig₂
  -- Step 2 (Half 1): Slide both upright trees to upright trees with IRREDUCIBLE lower faces.
  obtain ⟨g₁, hirr_reach₁, hirr₁⟩ := reach_irreducible_lower_face hm hI_mono hI_irr hIH f₁ hf₁_sig
  obtain ⟨g₂, hirr_reach₂, hirr₂⟩ := reach_irreducible_lower_face hm hI_mono hI_irr hIH f₂ hf₂_sig
  have hg₁_sig : signature (uprightTree g₁) = I := hirr_reach₁.signature_eq.symm.trans hf₁_sig
  have hg₂_sig : signature (uprightTree g₂) = I := hirr_reach₂.signature_eq.symm.trans hf₂_sig
  -- Step 3 (Half 2): Slide both to upright trees whose lower face equals the splitting signature D.
  obtain ⟨d₁, hD_reach₁, hD₁⟩ :=
    reach_water_split_of_irreducible hm hI_mono hD_mono hD_irr hD_le hD_basin
      (hIH m (by omega) le_rfl) g₁ hg₁_sig hirr₁
  obtain ⟨d₂, hD_reach₂, hD₂⟩ :=
    reach_water_split_of_irreducible hm hI_mono hD_mono hD_irr hD_le hD_basin
      (hIH m (by omega) le_rfl) g₂ hg₂_sig hirr₂
  have hd₁_sig : signature (uprightTree d₁) = I := hD_reach₁.signature_eq.symm.trans hg₁_sig
  have hd₂_sig : signature (uprightTree d₂) = I := hD_reach₂.signature_eq.symm.trans hg₂_sig
  -- Step 4 (Sliding-Tile Theorem): Connect d₁ and d₂ inside the D-basin class!
  have hmid := hbasin_conn d₁ d₂ hd₁_sig hd₂_sig hD₁ hD₂
  exact hup₁.trans (hirr_reach₁.trans (hD_reach₁.trans
    (hmid.trans (hD_reach₂.symm.trans (hirr_reach₂.symm.trans hup₂.symm)))))

end AlFranSimpsonTuffley
