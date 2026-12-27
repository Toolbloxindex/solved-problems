module

public import AlFranSimpsonTuffley.Moves

@[expose] public section

/-!
# Forest slides, Free Slides 1 and 2, Hall 1-slot prescription, and Universal Exchanges

This module builds the high-level edge-slide engines on top of `Moves.lean`:
1. `prescribe_one_of_irreducible`: for any irreducible signature `L` of `Q_m` and any nonempty
   `W : Vertex m`, `d ∈ W`, constructs an upright tree of signature `L` with `f_L W = d`.
2. Free Slide 2 (`walk_vertical_edge_in_component`): walks a vertical edge along its upper-face
   component without altering `lowerFaceTree` or `upperFaceGraph`.
3. Free Slide 1 (`slide_A_edge_in_lower`): slides an `A`-edge of a reducible lower face freely
   across `Aᶜ`-directions without altering `B`-fibers, `upperFaceGraph`, or `vertVerts`.
4. `forest_slide_upper` (Universal Forest Slide Lemma) and `tile_slide_lift`: realizes ANY
   acyclic single-edge slide in `upperFaceGraph T` (and any legal tile slide of `UpperAssign`)
   whenever `lowerFaceTree T` has irreducible connected signature `L`.
5. `exchange_of_cut_and_split`, `exchange_of_split_b_neighbor`, and `exchange_telescope_step`:
   realizes lower/upper exchanges for both Half 1 and Half 2.
-/

namespace AlFranSimpsonTuffley

open Finset SimpleGraph

/-! ### Section 3: 1-slot Hall prescription and Free Slides 1 & 2 -/

/-- For any irreducible signature `L` of `Q_m` (`m ≥ 1`), any nonempty cell `W : Vertex m`,
and any coordinate `d ∈ W`, there exists an upright tree of signature `L` assigning `d` to `W`. -/
theorem prescribe_one_of_irreducible {m : ℕ} {L : Fin m → ℕ}
    (hirr : IsIrreducible L) (W : Vertex m) (hW : W.Nonempty) (d : Fin m) (hd : d ∈ W) :
    ∃ f : UprightSection m, signature (uprightTree f) = L ∧ f.1 ⟨W, hW⟩ = d := by
  classical
  have ⟨hsumL, hstrict⟩ := (isIrreducible_iff L).mp hirr
  have hLd_pos : 1 ≤ L d := by
    by_cases hm1 : ({d} : Finset (Fin m)) = Finset.univ
    · have h1 := hsumL
      rw [← hm1, Finset.sum_singleton] at h1
      have hcard : m = 1 := by
        have := congrArg Finset.card hm1
        simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
        exact this.symm
      rw [hcard] at h1
      omega
    · have h2 := hstrict {d} (Finset.singleton_nonempty d) hm1
      simp only [Finset.sum_singleton, Finset.card_singleton, pow_one] at h2
      omega
  let cells : Finset (Vertex m) := (Finset.univ.filter Finset.Nonempty).erase W
  let cap : Fin m → ℕ := Function.update L d (L d - 1)
  have hWmem : W ∈ Finset.univ.filter Finset.Nonempty := by simp [hW]
  have hcells_card : cells.card = 2 ^ m - 2 := by
    rw [Finset.card_erase_of_mem hWmem]
    have hne : (Finset.univ.filter (Finset.Nonempty : Vertex m → Prop)).card = 2 ^ m - 1 := by
      have hcompl : (Finset.univ.filter (Finset.Nonempty : Vertex m → Prop)) =
          (Finset.univ : Finset (Vertex m)).erase ∅ := by
        ext v; simp
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    rw [hne]
    omega
  have hcap_sum : ∑ i : Fin m, cap i = cells.card := by
    have hupd : ∑ i : Fin m, cap i = (∑ i : Fin m, L i) - 1 := by
      have h1 := Finset.add_sum_erase Finset.univ cap (Finset.mem_univ d)
      have h2 := Finset.add_sum_erase Finset.univ L (Finset.mem_univ d)
      have heq : ∑ x ∈ Finset.univ.erase d, cap x = ∑ x ∈ Finset.univ.erase d, L x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [cap, Finset.ne_of_mem_erase hx]
      have hcd : cap d = L d - 1 := Function.update_self d (L d - 1) L
      rw [hcd, heq] at h1
      omega
    rw [hupd, hsumL, hcells_card]
    omega
  have hhall : ∀ A ⊆ cells, A.card ≤ ∑ i ∈ A.biUnion id, cap i := by
    intro A hA
    by_cases hAne : A.Nonempty
    · let U : Finset (Fin m) := A.biUnion id
      change A.card ≤ ∑ i ∈ U, cap i
      by_cases hUuniv : U = Finset.univ
      · rw [hUuniv, hcap_sum]
        exact Finset.card_le_card hA
      · have hUne : U.Nonempty := by
          obtain ⟨v, hv⟩ := hAne
          have hvne : v.Nonempty := by
            have := Finset.mem_of_mem_erase (hA hv)
            simpa using this
          obtain ⟨c, hc⟩ := hvne
          exact ⟨c, Finset.mem_biUnion.mpr ⟨v, hv, hc⟩⟩
        have hstrictU := hstrict U hUne hUuniv
        have hcapU : ∑ i ∈ U, L i - 1 ≤ ∑ i ∈ U, cap i := by
          by_cases hdU : d ∈ U
          · have h1 := Finset.add_sum_erase U cap hdU
            have h2 := Finset.add_sum_erase U L hdU
            have heq : ∑ x ∈ U.erase d, cap x = ∑ x ∈ U.erase d, L x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              simp [cap, Finset.ne_of_mem_erase hx]
            have hcd : cap d = L d - 1 := Function.update_self d (L d - 1) L
            rw [hcd, heq] at h1
            omega
          · have heq : ∑ x ∈ U, cap x = ∑ x ∈ U, L x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hne : x ≠ d := fun hEq => hdU (hEq ▸ hx)
              simp [cap, hne]
            omega
        have hAsub : A ⊆ U.powerset.erase ∅ := by
          intro v hv
          rw [Finset.mem_erase, Finset.mem_powerset]
          refine ⟨?_, ?_⟩
          · have hvne : v.Nonempty := by
              have := Finset.mem_of_mem_erase (hA hv)
              simpa using this
            exact Finset.ne_empty_iff_nonempty.mpr hvne
          · intro c hc
            exact Finset.mem_biUnion.mpr ⟨v, hv, hc⟩
        have hAcard : A.card ≤ 2 ^ U.card - 1 := by
          have h1 := Finset.card_le_card hAsub
          rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset U), Finset.card_powerset] at h1
          exact h1
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      simp
  obtain ⟨g, hg_mem, hg_card⟩ := exists_matching_of_hall cells cap hcap_sum.symm hhall
  let f : UprightSection m :=
    ⟨fun v => if hv : v.1 = W then d else g ⟨v.1, Finset.mem_erase.mpr ⟨hv, by simp [v.2]⟩⟩,
      by
        intro v
        dsimp only
        split_ifs with hv
        · rwa [hv]
        · exact hg_mem ⟨v.1, Finset.mem_erase.mpr ⟨hv, by simp [v.2]⟩⟩⟩
  refine ⟨f, ?_, by simp [f]⟩
  funext c
  rw [uprightTree_signature]
  have hcard_eq : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f.1 v = c).card =
      (if c = d then 1 else 0) + (Finset.univ.filter fun v : { v // v ∈ cells } => g v = c).card := by
    have hsplit : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f.1 v = c).card =
        (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f.1 v = c ∧ v.1 = W).card +
        (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f.1 v = c ∧ v.1 ≠ W).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro v h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    rw [hsplit]
    congr 1
    · by_cases hcd : c = d
      · subst hcd
        rw [ite_eq_left rfl]
        have hsing : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f.1 v = c ∧ v.1 = W) =
            {⟨W, hW⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hv⟩; exact Subtype.ext hv
          · rintro rfl; exact ⟨by simp [f], rfl⟩
        rw [hsing, Finset.card_singleton]
      · rw [ite_eq_right hcd]
        have hemp : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => f.1 v = c ∧ v.1 = W) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hfv, hv⟩
          simp only [f, hv, ↓reduceDIte] at hfv
          exact hcd hfv.symm
        rw [hemp, Finset.card_empty]
    · refine Finset.card_bij
        (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.2, by simp [v.2]⟩⟩)
        ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hfv := hv.1
        simp only [f, hv.2, ↓reduceDIte] at hfv
        exact hfv
      · intro v₁ _ v₂ _ hEq
        exact Subtype.ext (congrArg (fun s : { v // v ∈ cells } => s.1) hEq)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hu_ne : u.1 ≠ W := (Finset.mem_erase.mp u.2).1
        have hu_nonempty : u.1.Nonempty := by
          have := Finset.mem_of_mem_erase u.2; simpa using this
        refine ⟨⟨u.1, hu_nonempty⟩, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp only [f, hu_ne, ↓reduceDIte]; exact hu, hu_ne⟩
  rw [hcard_eq, hg_card c]
  by_cases hcd : c = d
  · subst hcd; simp only [↓reduceIte, cap, Function.update_self]; omega
  · simp [hcd, cap]

/-- Free Slide 2 (single step): if `u ∈ vertVerts T` and `(upperFaceGraph T).Adj u w`, then
sliding the vertical edge `(castLower u, castUpper u)` to `(castLower w, castUpper w)` is a
single legal `EdgeSlide` preserving `lowerFaceTree` and `upperFaceGraph`. -/
theorem walk_vertical_edge_step {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    {u w : Vertex m} (hu : u ∈ vertVerts T) (hadj : (upperFaceGraph T).Adj u w) :
    ∃ T' : SpanningTree (m + 1), ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
      EdgeSlide T T' ∧
      lowerFaceTree T' hconn' = lowerFaceTree T hconn ∧
      upperFaceGraph T' = upperFaceGraph T ∧
      vertVerts T' = insert w ((vertVerts T).erase u) := by
  classical
  obtain ⟨c, hc⟩ := upperFaceGraph_le_hypercube T hadj
  have hmem : T.1.Adj (castLower u) (flip (castLower u) (Fin.last m)) := by
    rw [flip_castLower_last]
    exact (mem_vertVerts T u).mp hu
  have hcut : ¬ (T.1.deleteEdges {s(castLower u, flip (castLower u) (Fin.last m))}).Reachable
      (flip (castLower u) c.castSucc) (flip (flip (castLower u) (Fin.last m)) c.castSucc) := by
    rw [flip_castLower_last, ← castLower_flip, ← castUpper_flip, hc]
    intro ⟨p⟩
    -- Any walk from castUpper w to castLower w in T \ {(u, u')} hits a first vertical edge at some r ≠ u
    let p_rev := p.reverse
    have hwalk : ∀ {a b : Vertex (m + 1)}
        (q : (T.1.deleteEdges {s(castLower u, castUpper u)}).Walk a b),
        Fin.last m ∈ a → Fin.last m ∉ b →
        ∃ r : Vertex m, r ∈ vertVerts T ∧ r ≠ u ∧ (upperFaceGraph T).Reachable (projLower a) r := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons x y z hxy q' ih =>
        intro hx hz
        have hxyT : T.1.Adj x y := hxy.1
        have hxyNe : s(x, y) ≠ s(castLower u, castUpper u) := fun hEq =>
          hxy.2 ⟨Set.mem_singleton_iff.mpr hEq, hxy.1.ne⟩
        by_cases hy : Fin.last m ∈ y
        · obtain ⟨r, hr, hru, hreach⟩ := ih hy hz
          refine ⟨r, hr, hru, ?_⟩
          have hadj_xy : (upperFaceGraph T).Adj (projLower x) (projLower y) := by
            show T.1.Adj (castUpper (projLower x)) (castUpper (projLower y))
            rw [castUpper_projLower hx, castUpper_projLower hy]
            exact hxyT
          exact hadj_xy.reachable.trans hreach
        · have hdir : y = flip x (Fin.last m) := by
            obtain ⟨d, hd⟩ := T.2.1 hxyT
            cases d using Fin.lastCases with
            | last => exact hd.symm
            | cast j =>
              exfalso
              have : Fin.last m ∈ y := by
                rw [← hd, mem_flip_of_ne x (Fin.castSucc_ne_last j).symm]
                exact hx
              exact hy this
          have h1 : castUpper (projLower x) = x := castUpper_projLower hx
          have h2 : castLower (projLower x) = y := by rw [← flip_castUpper_last, h1, hdir]
          refine ⟨projLower x, ?_, ?_, SimpleGraph.Reachable.refl _⟩
          · rw [mem_vertVerts, h1, h2]; exact hxyT.symm
          · intro hEq
            apply hxyNe
            rw [← h1, ← h2, hEq, Sym2.eq_swap]
    obtain ⟨r, hr, hru, hreach⟩ := hwalk p_rev (last_mem_castUpper w) (last_notMem_castLower w)
    rw [show projLower (castUpper w) = w by
      ext i; simp [projLower, castUpper, castLower, castSuccEmb]] at hreach
    have hur : (upperFaceGraph T).Reachable u r := hadj.reachable.trans hreach
    have h1 := upperRoot_unique T hconn hu (SimpleGraph.Reachable.refl u)
    have h2 := upperRoot_unique T hconn hr hur
    exact hru (h2.trans h1.symm)
  obtain ⟨T', hslide, hedgeSet⟩ := edgeSlide_of_cut T (Fin.castSucc_ne_last c).symm hmem hcut
  rw [flip_castLower_last, ← castLower_flip, ← castUpper_flip, hc] at hedgeSet
  have hlo_iff : ∀ a b : Vertex m, T'.1.Adj (castLower a) (castLower b) ↔ T.1.Adj (castLower a) (castLower b) := by
    intro a b
    have h := Set.ext_iff.mp hedgeSet s(castLower a, castLower b)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at h
    have hne1 : s(castLower a, castLower b) ≠ s(castLower w, castUpper w) := by
      intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact last_notMem_castLower b (hb ▸ last_mem_castUpper w)
      · exact last_notMem_castLower a (ha ▸ last_mem_castUpper w)
    have hne2 : s(castLower a, castLower b) ≠ s(castLower u, castUpper u) := by
      intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact last_notMem_castLower b (hb ▸ last_mem_castUpper u)
      · exact last_notMem_castLower a (ha ▸ last_mem_castUpper u)
    simpa [hne1, hne2] using h
  have hconn' : (faceGraph T'.1 (Fin.last m)).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨castLower ∅, last_notMem_castLower ∅⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨p⟩ := hconn ⟨castLower ∅, last_notMem_castLower ∅⟩ ⟨v, hv⟩
    refine ⟨p.map ⟨id, fun {x y} hxy => ?_⟩⟩
    change T'.1.Adj x.1 y.1
    rw [← castLower_projLower x.2, ← castLower_projLower y.2, hlo_iff,
      castLower_projLower x.2, castLower_projLower y.2]
    exact hxy
  refine ⟨T', hconn', hslide, ?_, ?_, ?_⟩
  · apply SpanningTree.ext; ext a b
    rw [lowerFaceTree_adj, lowerFaceTree_adj]
    exact hlo_iff a b
  · ext a b
    change T'.1.Adj (castUpper a) (castUpper b) ↔ T.1.Adj (castUpper a) (castUpper b)
    have h := Set.ext_iff.mp hedgeSet s(castUpper a, castUpper b)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at h
    have hne1 : s(castUpper a, castUpper b) ≠ s(castLower w, castUpper w) := by
      intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact last_notMem_castLower w (ha ▸ last_mem_castUpper a)
      · exact last_notMem_castLower w (hb ▸ last_mem_castUpper b)
    have hne2 : s(castUpper a, castUpper b) ≠ s(castLower u, castUpper u) := by
      intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact last_notMem_castLower u (ha ▸ last_mem_castUpper a)
      · exact last_notMem_castLower u (hb ▸ last_mem_castUpper b)
    simpa [hne1, hne2] using h
  · ext a
    simp only [mem_vertVerts, Finset.mem_insert, Finset.mem_erase]
    have h := Set.ext_iff.mp hedgeSet s(castLower a, castUpper a)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at h
    rw [h]
    have heq_sym : ∀ z : Vertex m, s(castLower a, castUpper a) = s(castLower z, castUpper z) ↔ a = z := by
      intro z
      simp only [Sym2.eq_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact castLower_injective m h1
        · exact (last_notMem_castLower a (h1 ▸ last_mem_castUpper z)).elim
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    simp only [ne_eq, heq_sym]
    tauto

/-- Free Slide 2 (full component walk): walk the vertical edge of any upper-face component
from `u ∈ vertVerts T` to any vertex `w` reachable from `u` in `upperFaceGraph T`. -/
theorem walk_vertical_edge_in_component {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    {u w : Vertex m} (hu : u ∈ vertVerts T) (hreach : (upperFaceGraph T).Reachable u w) :
    ∃ T' : SpanningTree (m + 1), ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
      SlideReachable T T' ∧
      lowerFaceTree T' hconn' = lowerFaceTree T hconn ∧
      upperFaceGraph T' = upperFaceGraph T ∧
      vertVerts T' = insert w ((vertVerts T).erase u) := by
  classical
  suffices ∀ len : ℕ, ∀ (T : SpanningTree (m + 1))
      (hconn : (faceGraph T.1 (Fin.last m)).Connected) (u w : Vertex m),
      u ∈ vertVerts T →
      (∃ p : (upperFaceGraph T).Walk u w, p.length = len) →
      ∃ T' : SpanningTree (m + 1), ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
        SlideReachable T T' ∧
        lowerFaceTree T' hconn' = lowerFaceTree T hconn ∧
        upperFaceGraph T' = upperFaceGraph T ∧
        vertVerts T' = insert w ((vertVerts T).erase u) by
    obtain ⟨p⟩ := hreach
    exact this p.length T hconn u w hu ⟨p, rfl⟩
  intro len
  induction len with
  | zero =>
    intro T hconn u w hu ⟨p, hlen⟩
    have hEq : u = w := SimpleGraph.Walk.eq_of_length_eq_zero hlen
    subst hEq
    refine ⟨T, hconn, .refl, rfl, rfl, ?_⟩
    rw [Finset.insert_erase hu]
  | succ len ih =>
    intro T hconn u w hu ⟨p, hlen⟩
    cases p with
    | nil => simp at hlen
    | @cons _ b _ hab p' =>
      obtain ⟨T₁, hconn₁, hstep, hlo₁, hup₁, hv₁⟩ := walk_vertical_edge_step T hconn hu hab
      have hb₁ : b ∈ vertVerts T₁ := by rw [hv₁]; exact Finset.mem_insert_self b _
      have hnotmem : b ∉ (vertVerts T).erase u := by
        intro hb_mem
        have hb_v := Finset.mem_of_mem_erase hb_mem
        have hbu := (Finset.mem_erase.mp hb_mem).1
        have h1 := upperRoot_unique T hconn hu (SimpleGraph.Reachable.refl u)
        have h2 := upperRoot_unique T hconn hb_v hab.reachable
        exact hbu (h2.trans h1.symm)
      have hp' : ∃ q : (upperFaceGraph T₁).Walk b w, q.length = len := by
        refine ⟨p'.map ⟨id, fun {x y} hxy => (hup₁.symm ▸ hxy)⟩, ?_⟩
        rw [SimpleGraph.Walk.length_map]
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
      obtain ⟨T₂, hconn₂, hreach₂, hlo₂, hup₂, hv₂⟩ := ih T₁ hconn₁ b w hb₁ hp'
      refine ⟨T₂, hconn₂, (Relation.ReflTransGen.single hstep).trans hreach₂,
        hlo₂.trans hlo₁, hup₂.trans hup₁, ?_⟩
      rw [hv₂, hv₁, Finset.erase_insert hnotmem]

/-- Helper: walk all vertical edges of `T` to prescribed targets `target` (one per component
of `upperFaceGraph T`), preserving `lowerFaceTree` and `upperFaceGraph`. -/
theorem walk_all_vertical_edges {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    (target : Finset (Vertex m))
    (htarg : ∀ u : Vertex m, ∃! r : Vertex m, r ∈ target ∧ (upperFaceGraph T).Reachable u r) :
    ∃ T' : SpanningTree (m + 1), ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
      SlideReachable T T' ∧
      lowerFaceTree T' hconn' = lowerFaceTree T hconn ∧
      upperFaceGraph T' = upperFaceGraph T ∧
      vertVerts T' = target := by
  classical
  -- Induct on the number of vertical vertices in `vertVerts T \ target`.
  suffices ∀ k : ℕ, ∀ (T : SpanningTree (m + 1))
      (hconn : (faceGraph T.1 (Fin.last m)).Connected),
      (∀ u : Vertex m, ∃! r : Vertex m, r ∈ target ∧ (upperFaceGraph T).Reachable u r) →
      (vertVerts T \ target).card ≤ k →
      ∃ T' : SpanningTree (m + 1), ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
        SlideReachable T T' ∧
        lowerFaceTree T' hconn' = lowerFaceTree T hconn ∧
        upperFaceGraph T' = upperFaceGraph T ∧
        vertVerts T' = target by
    exact this (vertVerts T \ target).card T hconn htarg le_rfl
  intro k
  induction k with
  | zero =>
    intro T hconn htarg hcard
    have hsub : vertVerts T ⊆ target := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
    have hEq : vertVerts T = target := by
      refine Finset.Subset.antisymm hsub ?_
      intro w hw
      have hr := upperRoot_spec T hconn w
      have hw_uniq := (htarg w).unique ⟨hw, SimpleGraph.Reachable.refl w⟩
        ⟨hsub hr.1, hr.2⟩
      rw [hw_uniq]
      exact hr.1
    exact ⟨T, hconn, .refl, rfl, rfl, hEq⟩
  | succ k ih =>
    intro T hconn htarg hcard
    by_cases hemp : (vertVerts T \ target) = ∅
    · exact ih T hconn htarg (by simp [hemp])
    · obtain ⟨u, hu_sdiff⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      have hu_v : u ∈ vertVerts T := (Finset.mem_sdiff.mp hu_sdiff).1
      have hu_nt : u ∉ target := (Finset.mem_sdiff.mp hu_sdiff).2
      obtain ⟨w, ⟨hw_t, huw⟩, _⟩ := htarg u
      obtain ⟨T₁, hconn₁, hreach₁, hlo₁, hup₁, hv₁⟩ :=
        walk_vertical_edge_in_component T hconn hu_v huw
      have hcard₁ : (vertVerts T₁ \ target).card ≤ k := by
        have hsub : vertVerts T₁ \ target ⊆ (vertVerts T \ target).erase u := by
          intro x hx
          rw [hv₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx
          rw [Finset.mem_erase, Finset.mem_sdiff]
          rcases hx.1 with rfl | ⟨hxu, hxv⟩
          · exact (hx.2 hw_t).elim
          · exact ⟨hxu, hxv, hx.2⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu_sdiff] at h1
        omega
      have htarg₁ : ∀ v : Vertex m, ∃! r : Vertex m, r ∈ target ∧ (upperFaceGraph T₁).Reachable v r := by
        rw [hup₁]; exact htarg
      obtain ⟨T₂, hconn₂, hreach₂, hlo₂, hup₂, hv₂⟩ := ih T₁ hconn₁ htarg₁ hcard₁
      exact ⟨T₂, hconn₂, hreach₁.trans hreach₂, hlo₂.trans hlo₁, hup₂.trans hup₁, hv₂⟩

/-- Free Slide 1 (single step in `Q_m`): if `A` is a reducible set of `signature L`,
`e = (u, flip u a)` is an `A`-edge of `L` (`a ∈ A`), and `b ∉ A`, then sliding `e` in direction `b`
is a single legal `EdgeSlide` of `L` preserving all `Aᶜ`-fiber edges! -/
theorem slide_A_edge_step_lower {m : ℕ} (L : SpanningTree m)
    {A : Finset (Fin m)} (hA : ∑ d ∈ A, signature L d = 2 ^ A.card - 1)
    {u : Vertex m} {a b : Fin m} (ha : a ∈ A) (hb : b ∉ A)
    (hadj : L.1.Adj u (flip u a)) :
    ∃ L' : SpanningTree m,
      EdgeSlide L L' ∧
      L'.1.edgeSet = insert s(flip u b, flip (flip u a) b) (L.1.edgeSet \ {s(u, flip u a)}) := by
  have hab : a ≠ b := fun hEq => hb (hEq ▸ ha)
  have hcut : ¬ (L.1.deleteEdges {s(u, flip u a)}).Reachable (flip u b) (flip (flip u a) b) := by
    intro hreach
    -- u and flip u b lie in the same Aᶜ-fiber (x₁ = u ∩ A), which is connected avoiding s(u, flip u a)!
    have hfiber_reach : ∀ v : Vertex m, (L.1.deleteEdges {s(u, flip u a)}).Reachable v (flip v b) := by
      intro v
      have htree := reducible_fiber_isTree L hA (v ∩ A) Finset.inter_subset_right
      have hv1 : v ∩ A = v ∩ A := rfl
      have hv2 : (flip v b) ∩ A = v ∩ A := by
        ext c
        simp only [Finset.mem_inter]
        by_cases hcb : c = b
        · subst hcb; simp [hb]
        · simp [mem_flip_of_ne v hcb]
      obtain ⟨p⟩ := htree.connected ⟨v, hv1⟩ ⟨flip v b, hv2⟩
      refine ⟨p.map ⟨Subtype.val, fun {x y} hxy => ?_⟩⟩
      refine ⟨hxy, fun hm => ?_⟩
      have hEq : s(x.1, y.1) = s(u, flip u a) := hm.1
      have hsame : x.1 ∩ A = y.1 ∩ A := x.2.trans y.2.symm
      have hdiff : u ∩ A ≠ (flip u a) ∩ A := by
        intro hEqA
        have hmem := congrArg (fun s => a ∈ s) hEqA
        by_cases hua : a ∈ u <;> simp [Finset.mem_inter, ha, mem_flip, hua] at hmem
      rcases Sym2.eq_iff.mp hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy] at hsame; exact hdiff hsame
      · rw [hx, hy] at hsame; exact hdiff hsame.symm
    have h1 := hfiber_reach u
    have h2 := hfiber_reach (flip u a)
    exact deleteEdge_not_reachable L.2.2 hadj (h1.trans (hreach.trans h2.symm))
  obtain ⟨L', hslide, hset⟩ := edgeSlide_of_cut L hab hadj hcut
  exact ⟨L', hslide, hset⟩

/-- Free Slide 1 (arbitrary `B`-shift in `Q_m`): move a single `A`-edge `e = (u, flip u a)`
of `L` to `(symmDiff u y, flip (symmDiff u y) a)` for ANY `y ⊆ Aᶜ`, keeping all other edges of `L`
identical! -/
theorem slide_A_edge_shift_lower {m : ℕ} (L : SpanningTree m)
    {A : Finset (Fin m)} (hA : ∑ d ∈ A, signature L d = 2 ^ A.card - 1)
    {u : Vertex m} {a : Fin m} (ha : a ∈ A) (hadj : L.1.Adj u (flip u a))
    (y : Vertex m) (hy : ∀ b ∈ y, b ∉ A) :
    ∃ L' : SpanningTree m,
      SlideReachable L L' ∧
      L'.1.edgeSet = insert s(symmDiff u y, flip (symmDiff u y) a) (L.1.edgeSet \ {s(u, flip u a)}) := by
  classical
  induction y using Finset.induction_on generalizing L u with
  | empty =>
    refine ⟨L, .refl, ?_⟩
    have h0 : symmDiff u ∅ = u := symmDiff_bot u
    rw [h0]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro he; by_cases hEq : e = s(u, flip u a) <;> simp [hEq, he]
    · rintro (rfl | ⟨he, _⟩)
      · exact hadj
      · exact he
  | @insert b y' hb ih =>
    have hbA : b ∉ A := hy b (Finset.mem_insert_self b y')
    have hy' : ∀ c ∈ y', c ∉ A := fun c hc => hy c (Finset.mem_insert_of_mem hc)
    obtain ⟨L₁, hstep, hset₁⟩ := slide_A_edge_step_lower L hA ha hbA hadj
    have hA₁ : ∑ d ∈ A, signature L₁ d = 2 ^ A.card - 1 := by
      have hsig := hstep.signature_eq
      rw [← hsig]; exact hA
    have hadj₁ : L₁.1.Adj (flip u b) (flip (flip u b) a) := by
      have h1 : s(flip u b, flip (flip u a) b) ∈ L₁.1.edgeSet := by rw [hset₁]; simp
      rw [flip_comm] at h1
      exact h1
    obtain ⟨L₂, hreach₂, hset₂⟩ := ih L₁ hA₁ hadj₁ hy'
    refine ⟨L₂, (Relation.ReflTransGen.single hstep).trans hreach₂, ?_⟩
    have hsymm : symmDiff (flip u b) y' = symmDiff u (insert b y') := by
      ext c
      simp only [flip, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hcb : c = b
      · subst hcb; simp [hb]
      · simp [hcb]
    rw [hset₂, hsymm, hset₁]
    have hab : a ≠ b := fun hEq => hbA (hEq ▸ ha)
    have hne : s(flip u b, flip (flip u b) a) ≠ s(u, flip u a) := by
      rw [flip_comm u b a]
      exact sym2_flip_slide_ne u hab
    have hnotmem_old : s(flip u b, flip (flip u b) a) ∉ L.1.edgeSet := by
      intro hmem
      have h := EdgeSlide.not_mem_old (T₁ := L) (T₂ := L₁) (u := u) (d := a) (s := b)
        hab hadj hset₁
      rw [flip_comm u b a] at hmem
      exact h hmem
    ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [flip_comm u b a] at hne hnotmem_old ⊢
    constructor
    · rintro (rfl | ⟨rfl | ⟨he, hne_u⟩, hne_b⟩)
      · exact Or.inl rfl
      · exact (hne_b rfl).elim
      · exact Or.inr ⟨he, hne_u⟩
    · rintro (rfl | ⟨he, hne_u⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨Or.inr ⟨he, hne_u⟩, fun hEq => hnotmem_old (hEq ▸ he)⟩

/-! ### Section 4: Universal Forest Slide Lemma, Tile-Slide Lifting, and Universal Exchanges -/

/-- Deleting a finite subset `S ⊆ T.1.edgeSet` from a spanning tree `T` leaves
`2^n - 1 - S.card` edges. -/
theorem card_deleteEdges_of_subset {n : ℕ} (T : SpanningTree n)
    (S : Finset (Sym2 (Vertex n))) (hsub : ∀ e ∈ S, e ∈ T.1.edgeSet) :
    Nat.card (T.1.deleteEdges (S : Set (Sym2 (Vertex n)))).edgeSet + S.card = 2 ^ n - 1 := by
  classical
  have hT := T.card_edgeSet
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hT ⊢
  have hEq : (Finset.univ.filter fun e => e ∈ (T.1.deleteEdges (S : Set (Sym2 (Vertex n)))).edgeSet) =
      (Finset.univ.filter fun e => e ∈ T.1.edgeSet) \ S := by
    ext e
    simp [SimpleGraph.edgeSet_deleteEdges]
  have hSsub : S ⊆ Finset.univ.filter fun e => e ∈ T.1.edgeSet := fun e he => by
    simp [hsub e he]
  rw [hEq, Finset.card_sdiff_of_subset hSsub]
  have hle : S.card ≤ (Finset.univ.filter fun e => e ∈ T.1.edgeSet).card := Finset.card_le_card hSsub
  omega

/-- Single-edge forest slide inside `upperFaceGraph T` when at least one endpoint of the new
edge `e' = (flip x d, flip (flip x c) d)` lies in the component `K` of `e = (x, flip x c)`. -/
private theorem forest_slide_upper_touching {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    {x : Vertex m} {c d : Fin m} (hcd : c ≠ d)
    (he : (upperFaceGraph T).Adj x (flip x c))
    (hsep : ¬ ((upperFaceGraph T).deleteEdges {s(x, flip x c)}).Reachable
      (flip x d) (flip (flip x c) d))
    (htouch :
      ((upperFaceGraph T).deleteEdges {s(x, flip x c)}).Reachable x (flip x d) ∨
      ((upperFaceGraph T).deleteEdges {s(x, flip x c)}).Reachable (flip x c) (flip x d) ∨
      ((upperFaceGraph T).deleteEdges {s(x, flip x c)}).Reachable x (flip (flip x c) d) ∨
      ((upperFaceGraph T).deleteEdges {s(x, flip x c)}).Reachable (flip x c) (flip (flip x c) d)) :
    ∃ T' : SpanningTree (m + 1), ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
      SlideReachable T T' ∧
      lowerFaceTree T' hconn' = lowerFaceTree T hconn ∧
      upperFaceGraph T' =
        ((upperFaceGraph T).deleteEdges {s(x, flip x c)}) ⊔
          SimpleGraph.fromEdgeSet {s(flip x d, flip (flip x c) d)} := by
  classical
  -- Choose which endpoint of e to place v_K on: the side NOT touched by {flip x d, flip (flip x c) d}
  let U := upperFaceGraph T
  let U' := U.deleteEdges {s(x, flip x c)}
  have htouch_cases :
      (∃ v_attach v_det : Vertex m,
        ((v_attach = flip x c ∧ v_det = x) ∨ (v_attach = x ∧ v_det = flip x c)) ∧
        (U'.Reachable v_det (flip x d) ∨ U'.Reachable v_det (flip (flip x c) d))) := by
    rcases htouch with h | h | h | h
    · exact ⟨flip x c, x, Or.inl ⟨rfl, rfl⟩, Or.inl h⟩
    · exact ⟨x, flip x c, Or.inr ⟨rfl, rfl⟩, Or.inl h⟩
    · exact ⟨flip x c, x, Or.inl ⟨rfl, rfl⟩, Or.inr h⟩
    · exact ⟨x, flip x c, Or.inr ⟨rfl, rfl⟩, Or.inr h⟩
  obtain ⟨v_attach, v_det, hpair, hdet_reach⟩ := htouch_cases
  have hrx : U.Reachable (upperRoot T hconn x) v_attach := by
    have h1 := (upperRoot_spec T hconn x).2.symm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.trans he.reachable
    · exact h1
  obtain ⟨T₁, hconn₁, hwalk, hlo₁, hup₁, hv₁⟩ :=
    walk_vertical_edge_in_component T hconn (upperRoot_spec T hconn x).1 hrx
  have hU₁ : upperFaceGraph T₁ = U := hup₁
  have hdet_not_attach : ¬ U'.Reachable v_det v_attach := by
    intro hreach
    rcases hpair with ⟨hva, hvd⟩ | ⟨hva, hvd⟩
    · rw [hva, hvd] at hreach
      obtain ⟨p⟩ := hreach
      have hpT : (T.1.deleteEdges {s(castUpper x, castUpper (flip x c))}).Walk
          (castUpper x) (castUpper (flip x c)) :=
        p.map (⟨castUpper, fun {a b} hab => ⟨hab.1, fun hmem => by
          apply hab.2
          have hEq : s(castUpper a, castUpper b) = s(castUpper x, castUpper (flip x c)) := hmem.1
          have hEq' : s(a, b) = s(x, flip x c) := by
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [castUpper_injective m h1, castUpper_injective m h2]
            · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
          exact ⟨hEq', hab.1.ne⟩⟩⟩ : U' →g T.1.deleteEdges {s(castUpper x, castUpper (flip x c))})
      exact deleteEdge_not_reachable T.2.2 he ⟨hpT⟩
    · rw [hva, hvd] at hreach
      obtain ⟨p⟩ := hreach
      have hpT : (T.1.deleteEdges {s(castUpper x, castUpper (flip x c))}).Walk
          (castUpper (flip x c)) (castUpper x) :=
        p.map (⟨castUpper, fun {a b} hab => ⟨hab.1, fun hmem => by
          apply hab.2
          have hEq : s(castUpper a, castUpper b) = s(castUpper x, castUpper (flip x c)) := hmem.1
          have hEq' : s(a, b) = s(x, flip x c) := by
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [castUpper_injective m h1, castUpper_injective m h2]
            · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
          exact ⟨hEq', hab.1.ne⟩⟩⟩ : U' →g T.1.deleteEdges {s(castUpper x, castUpper (flip x c))})
      exact deleteEdge_not_reachable T.2.2 he ⟨hpT.reverse⟩
  -- Key property of T₁ \ {s(castUpper x, castUpper (flip x c))}:
  -- v_det's U'-component has ZERO vertical edges in T₁!
  have hno_vert_det : ∀ z : Vertex m, U'.Reachable v_det z → z ∉ vertVerts T₁ := by
    intro z hdz hz_v
    have hz_in_K : U.Reachable x z := by
      have h1 : U.Reachable v_det z := hdz.mono (SimpleGraph.deleteEdges_le _)
      rcases hpair with ⟨_, hvd⟩ | ⟨_, hvd⟩
      · rwa [hvd] at h1
      · rw [hvd] at h1; exact he.reachable.trans h1
    have hattach_v : v_attach ∈ vertVerts T₁ := by rw [hv₁]; exact Finset.mem_insert_self _ _
    have huniq1 : v_attach = upperRoot T₁ hconn₁ x := upperRoot_unique T₁ hconn₁ hattach_v (by
      rw [hU₁]
      rcases hpair with ⟨hva, _⟩ | ⟨hva, _⟩
      · rw [hva]; exact he.reachable
      · rw [hva])
    have huniq2 : z = upperRoot T₁ hconn₁ x := upperRoot_unique T₁ hconn₁ hz_v (by rw [hU₁]; exact hz_in_K)
    have hEq : z = v_attach := huniq2.trans huniq1.symm
    exact hdet_not_attach (hEq ▸ hdz)
  -- Therefore NO walk in T₁ \ {e} can go from a vertex in U'-comp(v_det) to any vertex outside it!
  have hclosed_det : ∀ {a b : Vertex (m + 1)},
      (T₁.1.deleteEdges {s(castUpper x, castUpper (flip x c))}).Reachable a b →
      (Fin.last m ∈ a ∧ U'.Reachable v_det (projLower a)) →
      (Fin.last m ∈ b ∧ U'.Reachable v_det (projLower b)) := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact id
    | @cons y z w hyz p' ih =>
      rintro ⟨hy_up, hy_reach⟩
      apply ih
      have hyzT : T₁.1.Adj y z := hyz.1
      have hyzNe : s(y, z) ≠ s(castUpper x, castUpper (flip x c)) := fun hEq =>
        hyz.2 ⟨Set.mem_singleton_iff.mpr hEq, hyzT.ne⟩
      by_cases hz_up : Fin.last m ∈ z
      · refine ⟨hz_up, hy_reach.trans (SimpleGraph.Adj.reachable ?_)⟩
        refine ⟨?_, ?_⟩
        · show T.1.Adj (castUpper (projLower y)) (castUpper (projLower z))
          rw [castUpper_projLower hy_up, castUpper_projLower hz_up]
          have : (upperFaceGraph T₁).Adj (projLower y) (projLower z) := by
            show T₁.1.Adj (castUpper (projLower y)) (castUpper (projLower z))
            rw [castUpper_projLower hy_up, castUpper_projLower hz_up]
            exact hyzT
          rw [hU₁] at this
          rw [← castUpper_projLower hy_up, ← castUpper_projLower hz_up]
          exact this
        · intro hmem
          apply hyzNe
          have hEq : s(projLower y, projLower z) = s(x, flip x c) := hmem.1
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← castUpper_projLower hy_up, ← castUpper_projLower hz_up, h1, h2]
          · rw [← castUpper_projLower hy_up, ← castUpper_projLower hz_up, h1, h2, Sym2.eq_swap]
      · exfalso
        have hdir : z = flip y (Fin.last m) := by
          obtain ⟨k, hk⟩ := T₁.2.1 hyzT
          cases k using Fin.lastCases with
          | last => exact hk.symm
          | cast j =>
            exfalso
            have : Fin.last m ∈ z := by
              rw [← hk, mem_flip_of_ne y (Fin.castSucc_ne_last j).symm]
              exact hy_up
            exact hz_up this
        have h1 : castUpper (projLower y) = y := castUpper_projLower hy_up
        have h2 : castLower (projLower y) = z := by rw [← flip_castUpper_last, h1, hdir]
        have hv_mem : projLower y ∈ vertVerts T₁ := by
          rw [mem_vertVerts, h1, h2]; exact hyzT.symm
        exact hno_vert_det (projLower y) hy_reach hv_mem
  have hmem₁ : T₁.1.Adj (castUpper x) (flip (castUpper x) c.castSucc) := by
    rw [← castUpper_flip]
    change (upperFaceGraph T₁).Adj x (flip x c)
    rw [hU₁]; exact he
  have hcut : ¬ (T₁.1.deleteEdges {s(castUpper x, flip (castUpper x) c.castSucc)}).Reachable
      (flip (castUpper x) d.castSucc) (flip (flip (castUpper x) c.castSucc) d.castSucc) := by
    rw [← castUpper_flip, ← castUpper_flip, ← castUpper_flip]
    intro hreach
    have hp_eq : ∀ u : Vertex m, projLower (castUpper u) = u := fun u => by
      ext i; simp [projLower, castUpper, castLower, castSuccEmb]
    rcases hdet_reach with hd1 | hd2
    · have h2 := (hclosed_det hreach ⟨last_mem_castUpper _, by rw [hp_eq]; exact hd1⟩).2
      rw [hp_eq] at h2
      exact hsep (hd1.symm.trans h2)
    · have h1 := (hclosed_det hreach.symm ⟨last_mem_castUpper _, by rw [hp_eq]; exact hd2⟩).2
      rw [hp_eq] at h1
      exact hsep (h1.symm.trans hd2)
  obtain ⟨T₂, hslide, hedgeSet⟩ :=
    edgeSlide_of_cut T₁ (fun hEq => hcd (Fin.castSucc_injective m hEq)) hmem₁ hcut
  rw [← castUpper_flip, ← castUpper_flip, ← castUpper_flip] at hedgeSet
  have hlo_iff : ∀ a b : Vertex m,
      T₂.1.Adj (castLower a) (castLower b) ↔ T₁.1.Adj (castLower a) (castLower b) := by
    intro a b
    have h := Set.ext_iff.mp hedgeSet s(castLower a, castLower b)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at h
    have hne1 : s(castLower a, castLower b) ≠ s(castUpper (flip x d), castUpper (flip (flip x c) d)) := by
      intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        exact last_notMem_castLower a (ha ▸ last_mem_castUpper _)
    have hne2 : s(castLower a, castLower b) ≠ s(castUpper x, castUpper (flip x c)) := by
      intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        exact last_notMem_castLower a (ha ▸ last_mem_castUpper _)
    simpa [hne1, hne2] using h
  have hconn₂ : (faceGraph T₂.1 (Fin.last m)).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨castLower ∅, last_notMem_castLower ∅⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨p⟩ := hconn₁ ⟨castLower ∅, last_notMem_castLower ∅⟩ ⟨v, hv⟩
    refine ⟨p.map ⟨id, fun {a b} hab => ?_⟩⟩
    change T₂.1.Adj a.1 b.1
    rw [← castLower_projLower a.2, ← castLower_projLower b.2, hlo_iff,
      castLower_projLower a.2, castLower_projLower b.2]
    exact hab
  refine ⟨T₂, hconn₂, hwalk.tail hslide, ?_, ?_⟩
  · rw [← hlo₁]; apply SpanningTree.ext; ext a b
    rw [lowerFaceTree_adj, lowerFaceTree_adj]
    exact hlo_iff a b
  · ext a b
    change T₂.1.Adj (castUpper a) (castUpper b) ↔
      ((upperFaceGraph T).Adj a b ∧ ¬ (SimpleGraph.fromEdgeSet {s(x, flip x c)}).Adj a b) ∨
      (SimpleGraph.fromEdgeSet {s(flip x d, flip (flip x c) d)}).Adj a b
    have h := Set.ext_iff.mp hedgeSet s(castUpper a, castUpper b)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at h
    rw [h]
    have hEq_cast : ∀ p q : Vertex m,
        s(castUpper a, castUpper b) = s(castUpper p, castUpper q) ↔ s(a, b) = s(p, q) := by
      intro p q
      simp only [Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨castUpper_injective m h1, castUpper_injective m h2⟩
        · exact Or.inr ⟨castUpper_injective m h1, castUpper_injective m h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hne_new : flip x d ≠ flip (flip x c) d := fun hEq =>
      flip_ne x c (flip_injective d hEq).symm
    have hne_old : x ≠ flip x c := (flip_ne x c).symm
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hEq_cast]
    have hadj₁ : T₁.1.Adj (castUpper a) (castUpper b) ↔ (upperFaceGraph T).Adj a b := by
      change (upperFaceGraph T₁).Adj a b ↔ (upperFaceGraph T).Adj a b
      rw [hU₁]
    rw [hadj₁]
    constructor
    · rintro (hnew | ⟨hUab, hne⟩)
      · right
        refine ⟨hnew, ?_⟩
        intro hab; subst hab
        rcases Sym2.eq_iff.mp hnew with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_new (h1.symm.trans h2)
        · exact hne_new (h2.symm.trans h1)
      · left; exact ⟨hUab, fun hc => hne hc.1⟩
    · rintro (⟨hUab, hne⟩ | ⟨hnew, _⟩)
      · right; exact ⟨hUab, fun hEq => hne ⟨hEq, hUab.ne⟩⟩
      · left; exact hnew

/-- **Universal Forest Slide Lemma:** For ANY spanning tree `T` of `Q_{m+1}` whose lower face
`T_0` is a spanning tree of IRREDUCIBLE signature `L` (with `EdgeSlideGraphConnected L`),
ANY acyclic single-edge slide `(x, flip x c) → (flip x d, flip (flip x c) d)` (`c ≠ d`) in
`upperFaceGraph T` lifts to a sequence of edge slides in `Q_{m+1}` preserving `signature T_0 = L`! -/
theorem forest_slide_upper {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    (hirr : IsIrreducible (signature (lowerFaceTree T hconn)))
    (hLconn : EdgeSlideGraphConnected (signature (lowerFaceTree T hconn)))
    {x : Vertex m} {c d : Fin m} (hcd : c ≠ d)
    (he : (upperFaceGraph T).Adj x (flip x c))
    (hsep : ¬ ((upperFaceGraph T).deleteEdges {s(x, flip x c)}).Reachable
      (flip x d) (flip (flip x c) d)) :
    ∃ T' : SpanningTree (m + 1), ∃ hconn' : (faceGraph T'.1 (Fin.last m)).Connected,
      SlideReachable T T' ∧
      signature (lowerFaceTree T' hconn') = signature (lowerFaceTree T hconn) ∧
      upperFaceGraph T' =
        ((upperFaceGraph T).deleteEdges {s(x, flip x c)}) ⊔
          SimpleGraph.fromEdgeSet {s(flip x d, flip (flip x c) d)} := by
  classical
  let U := upperFaceGraph T
  let U' := U.deleteEdges {s(x, flip x c)}
  by_cases htouch :
      U'.Reachable x (flip x d) ∨ U'.Reachable (flip x c) (flip x d) ∨
      U'.Reachable x (flip (flip x c) d) ∨ U'.Reachable (flip x c) (flip (flip x c) d)
  · obtain ⟨T', hconn', hreach, hlo, hup⟩ :=
      forest_slide_upper_touching T hconn hcd he hsep htouch
    exact ⟨T', hconn', hreach, congrArg signature hlo, hup⟩
  · -- Case 2: 7-class 4-slide Forest V-move!
    push Not at htouch
    obtain ⟨hnt1, hnt2, hnt3, hnt4⟩ := htouch
    have hnotK_d : ¬ U.Reachable x (flip x d) := by
      intro hreach
      -- If x reaches flip x d in U, then in U' either x or flip x c reaches flip x d!
      obtain ⟨p⟩ := hreach
      have haux : ∀ {a b : Vertex m} (q : U.Walk a b),
          U'.Reachable a b ∨ (U'.Reachable a x ∧ U'.Reachable (flip x c) b) ∨
          (U'.Reachable a (flip x c) ∧ U'.Reachable x b) := by
        intro a b q
        induction q with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons u v w huv q' ih =>
          by_cases hEq : s(u, v) = s(x, flip x c)
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
              · exact Or.inl h2
            · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact Or.inl h2
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · have huv' : U'.Adj u v := ⟨huv, fun hm => hEq hm.1⟩
            rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (huv'.reachable.trans h)
            · exact Or.inr (Or.inl ⟨huv'.reachable.trans h1, h2⟩)
            · exact Or.inr (Or.inr ⟨huv'.reachable.trans h1, h2⟩)
      rcases haux p with h | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hnt1 h
      · exact hnt2 h2
      · exact hnt1 h2
    have hnotK_cd : ¬ U.Reachable x (flip (flip x c) d) := by
      intro hreach
      obtain ⟨p⟩ := hreach
      have haux : ∀ {a b : Vertex m} (q : U.Walk a b),
          U'.Reachable a b ∨ (U'.Reachable a x ∧ U'.Reachable (flip x c) b) ∨
          (U'.Reachable a (flip x c) ∧ U'.Reachable x b) := by
        intro a b q
        induction q with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons u v w huv q' ih =>
          by_cases hEq : s(u, v) = s(x, flip x c)
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
              · exact Or.inl h2
            · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact Or.inl h2
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · have huv' : U'.Adj u v := ⟨huv, fun hm => hEq hm.1⟩
            rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (huv'.reachable.trans h)
            · exact Or.inr (Or.inl ⟨huv'.reachable.trans h1, h2⟩)
            · exact Or.inr (Or.inr ⟨huv'.reachable.trans h1, h2⟩)
      rcases haux p with h | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hnt3 h
      · exact hnt4 h2
      · exact hnt3 h2
    have hnot_d_cd : ¬ U.Reachable (flip x d) (flip (flip x c) d) := by
      intro hreach
      obtain ⟨p⟩ := hreach
      have hnot_e : ∀ e ∈ p.edges, e ≠ s(x, flip x c) := by
        intro e he_mem hEq
        have hmem_x : x ∈ p.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges p (hEq ▸ he_mem)
        exact hnotK_d (SimpleGraph.Reachable.symm ⟨p.takeUntil x hmem_x⟩)
      exact hsep ⟨p.transfer U' fun e he_mem => by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨p.edges_subset_edgeSet he_mem, fun hmem =>
          hnot_e e he_mem (Set.mem_singleton_iff.mp hmem)⟩⟩
    -- Step 1: Walk the 3 distinct vertical edges v_K -> x, v_{C_0} -> flip x d, v_{C_1} -> flip (flip x c) d!
    let rK := upperRoot T hconn x
    let r0 := upperRoot T hconn (flip x d)
    let r1 := upperRoot T hconn (flip (flip x c) d)
    have hrK0 : rK ≠ r0 := fun hEq => hnotK_d ((upperRoot_eq_iff T hconn _ _).mp hEq)
    have hrK1 : rK ≠ r1 := fun hEq => hnotK_cd ((upperRoot_eq_iff T hconn _ _).mp hEq)
    have hr01 : r0 ≠ r1 := fun hEq => hnot_d_cd ((upperRoot_eq_iff T hconn _ _).mp hEq)
    obtain ⟨T₁, hconn₁, hwalk₁, hlo₁, hup₁, hv₁⟩ :=
      walk_vertical_edge_in_component T hconn (upperRoot_spec T hconn x).1
        (upperRoot_spec T hconn x).2.symm
    have hr0_1 : r0 ∈ vertVerts T₁ := by
      rw [hv₁, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hrK0.symm, (upperRoot_spec T hconn (flip x d)).1⟩
    obtain ⟨T₂, hconn₂, hwalk₂, hlo₂, hup₂, hv₂⟩ :=
      walk_vertical_edge_in_component T₁ hconn₁ (w := flip x d) hr0_1
        (show (upperFaceGraph T₁).Reachable r0 (flip x d) by
          rw [hup₁]; exact (upperRoot_spec T hconn (flip x d)).2.symm)
    have hr1_2 : r1 ∈ vertVerts T₂ := by
      rw [hv₂, Finset.mem_insert, Finset.mem_erase, hv₁, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hr01.symm, Or.inr ⟨hrK1.symm, (upperRoot_spec T hconn (flip (flip x c) d)).1⟩⟩
    obtain ⟨T₃, hconn₃, hwalk₃, hlo₃, hup₃, hv₃⟩ :=
      walk_vertical_edge_in_component T₂ hconn₂ (w := flip (flip x c) d) hr1_2
        (show (upperFaceGraph T₂).Reachable r1 (flip (flip x c) d) by
          rw [hup₂, hup₁]; exact (upperRoot_spec T hconn (flip (flip x c) d)).2.symm)
    have hU₃ : upperFaceGraph T₃ = U := hup₃.trans (hup₂.trans hup₁)
    have hlo_eq₃ : lowerFaceTree T₃ hconn₃ = lowerFaceTree T hconn := hlo₃.trans (hlo₂.trans hlo₁)
    have hx_v3 : x ∈ vertVerts T₃ := by
      have hx_r0 : x ≠ r0 := fun hEq => by
        have h : U.Reachable r0 (flip x d) := (upperRoot_spec T hconn (flip x d)).2.symm
        rw [← hEq] at h; exact hnotK_d h
      have hx_r1 : x ≠ r1 := fun hEq => by
        have h : U.Reachable r1 (flip (flip x c) d) :=
          (upperRoot_spec T hconn (flip (flip x c) d)).2.symm
        rw [← hEq] at h; exact hnotK_cd h
      rw [hv₃, Finset.mem_insert, Finset.mem_erase, hv₂, Finset.mem_insert, Finset.mem_erase,
        hv₁, Finset.mem_insert]
      exact Or.inr ⟨hx_r1, Or.inr ⟨hx_r0, Or.inl rfl⟩⟩
    have hxd_v3 : flip x d ∈ vertVerts T₃ := by
      have hxd_r1 : flip x d ≠ r1 := fun hEq => by
        have h : U.Reachable r1 (flip (flip x c) d) :=
          (upperRoot_spec T hconn (flip (flip x c) d)).2.symm
        rw [← hEq] at h; exact hnot_d_cd h
      rw [hv₃, Finset.mem_insert, Finset.mem_erase, hv₂, Finset.mem_insert]
      exact Or.inr ⟨hxd_r1, Or.inl rfl⟩
    have hxcd_v3 : flip (flip x c) d ∈ vertVerts T₃ := by
      rw [hv₃]; exact Finset.mem_insert_self _ _
    -- Step 2: Prescribe lower tree L* = xorTree x (uprightTree f₀) with f₀ {c, d} = d!
    let Wcd : Vertex m := {c, d}
    have hWcd : Wcd.Nonempty := ⟨d, Finset.mem_insert_of_mem (Finset.mem_singleton_self d)⟩
    have hdWcd : d ∈ Wcd := Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    obtain ⟨f₀, hf₀_sig, hf₀_val⟩ := prescribe_one_of_irreducible hirr Wcd hWcd d hdWcd
    let Lstar : SpanningTree m := xorTree x (uprightTree f₀)
    have hLstar_sig : signature Lstar = signature (lowerFaceTree T hconn) := by
      rw [xorTree_signature, hf₀_sig]
    have hLreach : SlideReachable (lowerFaceTree T₃ hconn₃) Lstar := by
      apply hLconn
      · rw [hlo_eq₃]
      · exact hLstar_sig
    let T₄ : SpanningTree (m + 1) := replaceLowerTree T₃ hconn₃ Lstar
    have hconn₄ : (faceGraph T₄.1 (Fin.last m)).Connected :=
      replaceLowerTree_lower_connected T₃ hconn₃ Lstar
    have hslide_to_4 : SlideReachable T T₄ :=
      (hwalk₁.trans (hwalk₂.trans hwalk₃)).trans (slideReachable_replaceLowerTree T₃ hconn₃ hLreach)
    have hU₄ : upperFaceGraph T₄ = U := (replaceLowerTree_upperFaceGraph T₃ hconn₃ Lstar).trans hU₃
    have hV₄ : vertVerts T₄ = vertVerts T₃ := replaceLowerTree_vertVerts T₃ hconn₃ Lstar
    have hL₄ : lowerFaceTree T₄ hconn₄ = Lstar := replaceLowerTree_lowerFaceTree T₃ hconn₃ Lstar
    -- Step 3: Build the 7-class quotient forest F = T₄ \ patchEdgeSet pt vmoveS0 and apply quotient_forest_vmove!
    have hc_last : c.castSucc ≠ Fin.last m := Fin.castSucc_ne_last c
    have hd_last : d.castSucc ≠ Fin.last m := Fin.castSucc_ne_last d
    have hcd_cast : c.castSucc ≠ d.castSucc := fun hEq => hcd (Fin.castSucc_injective m hEq)
    let pt := cubePoint (castLower x) c.castSucc d.castSucc (Fin.last m)
    have hpt0 : pt 0 = castLower x := by simp [pt, cubePoint]
    have hpt1 : pt 1 = castLower (flip x c) := by
      simp [pt, cubePoint, castLower_flip]
    have hpt2 : pt 2 = castLower (flip x d) := by
      simp [pt, cubePoint, castLower_flip]
    have hpt3 : pt 3 = castLower (flip (flip x c) d) := by
      simp [pt, cubePoint, castLower_flip]
    have hpt4 : pt 4 = castUpper x := by
      simp [pt, cubePoint]
    have hpt5 : pt 5 = castUpper (flip x c) := by
      change flip (flip (castLower x) c.castSucc) (Fin.last m) = castUpper (flip x c)
      rw [← castLower_flip, flip_castLower_last]
    have hpt6 : pt 6 = castUpper (flip x d) := by
      change flip (flip (castLower x) d.castSucc) (Fin.last m) = castUpper (flip x d)
      rw [← castLower_flip, flip_castLower_last]
    have hpt7 : pt 7 = castUpper (flip (flip x c) d) := by
      change flip (flip (flip (castLower x) c.castSucc) d.castSucc) (Fin.last m) =
        castUpper (flip (flip x c) d)
      rw [← castLower_flip, ← castLower_flip, flip_castLower_last]
    -- Check edges of Lstar: (x, flip x c), (x, flip x d), (flip x c, flip (flip x c) d)
    have hLstar_xc : Lstar.1.Adj x (flip x c) := by
      rw [xorTree_adj_iff]
      have h0 : symmDiff x x = ∅ := symmDiff_self x
      have h1 : symmDiff (flip x c) x = {c} := by
        rw [symmDiff_comm]; exact symmDiff_symmDiff_cancel_left x {c}
      rw [h0, h1]
      have hsc : f₀.1 ⟨{c}, Finset.singleton_nonempty c⟩ = c :=
        Finset.mem_singleton.mp (f₀.2 ⟨{c}, Finset.singleton_nonempty c⟩)
      have hadj := uprightGraph_adj_erase f₀ (Finset.singleton_nonempty c)
      rw [hsc, Finset.erase_singleton] at hadj
      exact hadj.symm
    have hLstar_xd : Lstar.1.Adj x (flip x d) := by
      rw [xorTree_adj_iff]
      have h0 : symmDiff x x = ∅ := symmDiff_self x
      have h1 : symmDiff (flip x d) x = {d} := by
        rw [symmDiff_comm]; exact symmDiff_symmDiff_cancel_left x {d}
      rw [h0, h1]
      have hsd : f₀.1 ⟨{d}, Finset.singleton_nonempty d⟩ = d :=
        Finset.mem_singleton.mp (f₀.2 ⟨{d}, Finset.singleton_nonempty d⟩)
      have hadj := uprightGraph_adj_erase f₀ (Finset.singleton_nonempty d)
      rw [hsd, Finset.erase_singleton] at hadj
      exact hadj.symm
    have hLstar_xcd : Lstar.1.Adj (flip x c) (flip (flip x c) d) := by
      rw [xorTree_adj_iff]
      have h1 : symmDiff (flip x c) x = {c} := by
        rw [symmDiff_comm]; exact symmDiff_symmDiff_cancel_left x {c}
      have h2 : symmDiff (flip (flip x c) d) x = Wcd := by
        ext i; simp only [Wcd, flip, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        by_cases hic : i = c <;> by_cases hid : i = d <;> by_cases hix : i ∈ x <;>
          simp_all [hcd.symm]
      rw [h1, h2]
      have hadj := uprightGraph_adj_erase f₀ hWcd
      rw [hf₀_val] at hadj
      have her : Wcd.erase d = {c} := by
        ext i; simp only [Wcd, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩; exact rfl; exact (hne rfl).elim
        · rintro rfl; exact ⟨hcd, Or.inl rfl⟩
      rw [her] at hadj
      exact hadj.symm
    -- All 6 edges of vmoveS0 belong to T₄.1.edgeSet
    let S0 := patchEdgeSet pt vmoveS0
    have hS0_sub : ∀ e ∈ S0, e ∈ T₄.1.edgeSet := by
      intro e he_mem
      simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at he_mem
      rcases he_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hpt0, hpt1]; exact (replaceLowerGraph_adj_lower T₃ Lstar x (flip x c)).mpr hLstar_xc
      · rw [hpt1, hpt3]; exact (replaceLowerGraph_adj_lower T₃ Lstar _ _).mpr hLstar_xcd
      · rw [hpt4, hpt5]; change (upperFaceGraph T₄).Adj x (flip x c); rw [hU₄]; exact he
      · rw [hpt0, hpt4]; exact (mem_vertVerts T₄ x).mp (hV₄ ▸ hx_v3)
      · rw [hpt2, hpt6]; exact (mem_vertVerts T₄ (flip x d)).mp (hV₄ ▸ hxd_v3)
      · rw [hpt3, hpt7]; exact (mem_vertVerts T₄ (flip (flip x c) d)).mp (hV₄ ▸ hxcd_v3)
    let F : SimpleGraph (Vertex (m + 1)) := T₄.1.deleteEdges (S0 : Set (Sym2 (Vertex (m + 1))))
    have hFle : F ≤ hypercube (m + 1) := le_trans (SimpleGraph.deleteEdges_le _) T₄.2.1
    have hFcard : Nat.card F.edgeSet + 6 = 2 ^ (m + 1) - 1 := by
      have h1 : Nat.card F.edgeSet + S0.card = 2 ^ (m + 1) - 1 :=
        card_deleteEdges_of_subset T₄ S0 hS0_sub
      have h2 : S0.card = 6 := patchEdgeSet_card
        (cubePoint_injective (castLower x) hcd_cast hc_last hd_last) valid_vmoveS0
      rw [h2] at h1; exact h1
    -- Lower 3-class decomposition of Lstar \ {s(x, flip x c), s(flip x c, flip (flip x c) d)}
    let Ldel := Lstar.1.deleteEdges {s(x, flip x c), s(flip x c, flip (flip x c) d)}
    have hLdel_adj_F : ∀ a b : Vertex m, Ldel.Adj a b → F.Adj (castLower a) (castLower b) := by
      intro a b hab
      refine ⟨(replaceLowerGraph_adj_lower T₃ Lstar a b).mpr hab.1, ?_⟩
      intro hmem
      have heS0 : s(castLower a, castLower b) ∈ S0 := hmem.1
      simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
      have hcast_eq : ∀ p q : Vertex m,
          s(castLower a, castLower b) = s(castLower p, castLower q) → s(a, b) = s(p, q) := by
        intro p q hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [castLower_injective m h1, castLower_injective m h2]
        · rw [castLower_injective m h1, castLower_injective m h2, Sym2.eq_swap]
      rcases heS0 with hEq | hEq | hEq | hEq | hEq | hEq
      · rw [hpt0, hpt1] at hEq
        exact hab.2 ⟨Set.mem_insert_iff.mpr (Or.inl (hcast_eq _ _ hEq)), hab.1.ne⟩
      · rw [hpt1, hpt3] at hEq
        exact hab.2 ⟨Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (hcast_eq _ _ hEq))),
          hab.1.ne⟩
      · rw [hpt4, hpt5] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact last_notMem_castLower a (h1 ▸ last_mem_castUpper _)
      · rw [hpt0, hpt4] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact last_notMem_castLower b (h2 ▸ last_mem_castUpper _)
        · exact last_notMem_castLower a (h1 ▸ last_mem_castUpper _)
      · rw [hpt2, hpt6] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact last_notMem_castLower b (h2 ▸ last_mem_castUpper _)
        · exact last_notMem_castLower a (h1 ▸ last_mem_castUpper _)
      · rw [hpt3, hpt7] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact last_notMem_castLower b (h2 ▸ last_mem_castUpper _)
        · exact last_notMem_castLower a (h1 ▸ last_mem_castUpper _)
    -- Every vertex of Q_m reaches one of {x, flip x c, flip (flip x c) d} in Ldel
    have hLdel_cover : ∀ v : Vertex m,
        Ldel.Reachable v x ∨ Ldel.Reachable v (flip x c) ∨ Ldel.Reachable v (flip (flip x c) d) := by
      intro v
      obtain ⟨p⟩ := Lstar.2.2.connected v x
      have haux : ∀ {a b : Vertex m} (q : Lstar.1.Walk a b),
          Ldel.Reachable a b ∨ Ldel.Reachable a x ∨
          Ldel.Reachable a (flip x c) ∨ Ldel.Reachable a (flip (flip x c) d) := by
        intro a b q
        induction q with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons u w z huw q' ih =>
          by_cases h1 : s(u, w) = s(x, flip x c)
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
            · exact Or.inr (Or.inr (Or.inl (SimpleGraph.Reachable.refl _)))
          · by_cases h2 : s(u, w) = s(flip x c, flip (flip x c) d)
            · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inl (SimpleGraph.Reachable.refl _)))
              · exact Or.inr (Or.inr (Or.inr (SimpleGraph.Reachable.refl _)))
            · have huw' : Ldel.Adj u w := ⟨huw, fun hm => by
                rcases Set.mem_insert_iff.mp hm.1 with heq1 | heq2
                · exact h1 heq1
                · exact h2 (Set.mem_singleton_iff.mp heq2)⟩
              rcases ih with h | h | h | h
              · exact Or.inl (huw'.reachable.trans h)
              · exact Or.inr (Or.inl (huw'.reachable.trans h))
              · exact Or.inr (Or.inr (Or.inl (huw'.reachable.trans h)))
              · exact Or.inr (Or.inr (Or.inr (huw'.reachable.trans h)))
      rcases haux p with h | h | h | h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    -- Pairwise separation of x, flip x c, flip (flip x c) d in Ldel
    have hLdel_sep01 : ¬ Ldel.Reachable x (flip x c) := fun h =>
      deleteEdge_not_reachable Lstar.2.2 hLstar_xc
        (h.mono (SimpleGraph.deleteEdges_anti (by simp)))
    have hLdel_sep12 : ¬ Ldel.Reachable (flip x c) (flip (flip x c) d) := fun h =>
      deleteEdge_not_reachable Lstar.2.2 hLstar_xcd
        (h.mono (SimpleGraph.deleteEdges_anti (by simp)))
    have hLdel_sep02 : ¬ Ldel.Reachable x (flip (flip x c) d) := by
      intro ⟨p⟩
      let p1 := p.toPath
      let p1_L : Lstar.1.Walk x (flip (flip x c) d) :=
        p1.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
      have hp1_path : p1_L.IsPath := p1.2.map Function.injective_id
      let p2_L : Lstar.1.Walk x (flip (flip x c) d) :=
        SimpleGraph.Walk.cons hLstar_xc (SimpleGraph.Walk.cons hLstar_xcd SimpleGraph.Walk.nil)
      have hp2_path : p2_L.IsPath := by
        refine SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_) ?_
        · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
          exact (flip_ne (flip x c) d).symm
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨(flip_ne x c).symm, fun hEq => ?_⟩
          have hmem := congrArg (fun s => c ∈ s) hEq
          simp only [mem_flip_of_ne _ hcd, mem_flip] at hmem
          by_cases hxc : c ∈ x <;> simp [hxc] at hmem
      have hEqp : p1_L = p2_L := (Lstar.2.2.existsUnique_path x (flip (flip x c) d)).unique
        hp1_path hp2_path
      have hmem_e : s(x, flip x c) ∈ p1_L.edges := by rw [hEqp]; simp [p2_L]
      have hmem_p1 : s(x, flip x c) ∈ p1.1.edges := by
        simpa [p1_L] using hmem_e
      have hadj_del := p1.1.edges_subset_edgeSet hmem_p1
      exact hadj_del.2 ⟨Set.mem_insert_iff.mpr (Or.inl rfl), (flip_ne x c).symm⟩
    have hLdel_xd : Ldel.Reachable (flip x d) x := by
      have hadj : Ldel.Adj (flip x d) x := by
        refine ⟨hLstar_xd.symm, fun hm => ?_⟩
        rcases Set.mem_insert_iff.mp hm.1 with h1 | h2
        · rcases Sym2.eq_iff.mp h1 with ⟨h1a, _⟩ | ⟨h1a, _⟩
          · exact flip_ne x d h1a
          · exact hcd (flip_eq_iff_dir_eq h1a).symm
        · have h2' := Set.mem_singleton_iff.mp h2
          rcases Sym2.eq_iff.mp h2' with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact hcd (flip_eq_iff_dir_eq h2a).symm
          · exact flip_ne x c h2b.symm
      exact hadj.reachable
    let lowerCls : Vertex m → Fin 3 := fun v =>
      if Ldel.Reachable v (flip (flip x c) d) then 2
      else if Ldel.Reachable v (flip x c) then 1
      else 0
    have hlowerCls_rep : ∀ v : Vertex m,
        (lowerCls v = 0 → Ldel.Reachable v x) ∧
        (lowerCls v = 1 → Ldel.Reachable v (flip x c)) ∧
        (lowerCls v = 2 → Ldel.Reachable v (flip (flip x c) d)) := by
      intro v
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        simp only [lowerCls] at h0
        split_ifs at h0 with h2 h1
        · exact (by decide : (2 : Fin 3) ≠ 0) h0 |>.elim
        · exact (by decide : (1 : Fin 3) ≠ 0) h0 |>.elim
        · rcases hLdel_cover v with hv0 | hv1 | hv2
          · exact hv0
          · exact (h1 hv1).elim
          · exact (h2 hv2).elim
      · intro h1
        simp only [lowerCls] at h1
        split_ifs at h1 with h2 h1'
        · exact (by decide : (2 : Fin 3) ≠ 1) h1 |>.elim
        · exact h1'
        · exact (by decide : (0 : Fin 3) ≠ 1) h1 |>.elim
      · intro h2
        simp only [lowerCls] at h2
        split_ifs at h2 with h2' h1
        · exact h2'
        · exact (by decide : (1 : Fin 3) ≠ 2) h2 |>.elim
        · exact (by decide : (0 : Fin 3) ≠ 2) h2 |>.elim
    have hlowerCls_eq_of_reach : ∀ {a b : Vertex m}, Ldel.Reachable a b → lowerCls a = lowerCls b := by
      intro a b hab
      simp only [lowerCls]
      have h2 : Ldel.Reachable a (flip (flip x c) d) ↔ Ldel.Reachable b (flip (flip x c) d) :=
        ⟨fun h => hab.symm.trans h, fun h => hab.trans h⟩
      have h1 : Ldel.Reachable a (flip x c) ↔ Ldel.Reachable b (flip x c) :=
        ⟨fun h => hab.symm.trans h, fun h => hab.trans h⟩
      simp only [h2, h1]
    have hU'_adj_F : ∀ a b : Vertex m, U'.Adj a b → F.Adj (castUpper a) (castUpper b) := by
      intro a b hab
      refine ⟨(replaceLowerGraph_adj_upper T₃ Lstar a b).mpr (by
        change (upperFaceGraph T₃).Adj a b; rw [hU₃]; exact hab.1), ?_⟩
      intro hmem
      have heS0 : s(castUpper a, castUpper b) ∈ S0 := hmem.1
      simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
      rcases heS0 with hEq | hEq | hEq | hEq | hEq | hEq
      · rw [hpt0, hpt1] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper a)
      · rw [hpt1, hpt3] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper a)
      · rw [hpt4, hpt5] at hEq
        have hEq' : s(a, b) = s(x, flip x c) := by
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [castUpper_injective m h1, castUpper_injective m h2]
          · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
        exact hab.2 ⟨hEq', hab.1.ne⟩
      · rw [hpt0, hpt4] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact last_notMem_castLower x (h1 ▸ last_mem_castUpper a)
        · exact last_notMem_castLower x (h2 ▸ last_mem_castUpper b)
      · rw [hpt2, hpt6] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper a)
        · exact last_notMem_castLower _ (h2 ▸ last_mem_castUpper b)
      · rw [hpt3, hpt7] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper a)
        · exact last_notMem_castLower _ (h2 ▸ last_mem_castUpper b)
    -- Define the 7-class component map on Q_{m+1}
    let comp : Vertex (m + 1) → Fin 7 := fun w =>
      if Fin.last m ∉ w then
        (lowerCls (projLower w)).castLE (by decide)
      else
        let u := projLower w
        if U'.Reachable u x then 3
        else if U'.Reachable u (flip x c) then 4
        else if U'.Reachable u (flip x d) then 5
        else if U'.Reachable u (flip (flip x c) d) then 6
        else (lowerCls (upperRoot T₄ hconn₄ u)).castLE (by decide)
    -- Verify hclasses : ∀ p, comp (pt p) = vmoveCls p
    have hxc_not_x : ¬ U'.Reachable (flip x c) x := by
      intro ⟨p⟩
      have hpT : (T.1.deleteEdges {s(castUpper x, castUpper (flip x c))}).Walk
          (castUpper (flip x c)) (castUpper x) :=
        p.map (⟨castUpper, fun {a b} hab => ⟨hab.1, fun hmem => by
          apply hab.2
          have hEq : s(castUpper a, castUpper b) = s(castUpper x, castUpper (flip x c)) := hmem.1
          have hEq' : s(a, b) = s(x, flip x c) := by
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [castUpper_injective m h1, castUpper_injective m h2]
            · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
          exact ⟨hEq', hab.1.ne⟩⟩⟩ : U' →g T.1.deleteEdges {s(castUpper x, castUpper (flip x c))})
      exact deleteEdge_not_reachable T.2.2 he ⟨hpT.reverse⟩
    have hp_up : ∀ u : Vertex m, projLower (castUpper u) = u := fun u => by
      ext i; simp [projLower, castUpper, castLower, castSuccEmb]
    have hclasses : ∀ p : Fin 8, comp (pt p) = vmoveCls p := by
      intro p
      fin_cases p
      · change comp (pt 0) = vmoveCls 0
        simp only [hpt0, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
          lowerCls, hLdel_sep02, hLdel_sep01]; rfl
      · change comp (pt 1) = vmoveCls 1
        simp only [hpt1, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
          lowerCls, hLdel_sep12, SimpleGraph.Reachable.refl]; rfl
      · change comp (pt 2) = vmoveCls 2
        have h20 : ¬ Ldel.Reachable (flip x d) (flip (flip x c) d) := fun h =>
          hLdel_sep02 (hLdel_xd.symm.trans h)
        have h21 : ¬ Ldel.Reachable (flip x d) (flip x c) := fun h =>
          hLdel_sep01 (hLdel_xd.symm.trans h)
        simp only [hpt2, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
          lowerCls, h20, h21]; rfl
      · change comp (pt 3) = vmoveCls 3
        simp only [hpt3, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
          lowerCls, SimpleGraph.Reachable.refl]; rfl
      · change comp (pt 4) = vmoveCls 4
        simp only [hpt4, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
          SimpleGraph.Reachable.refl]; rfl
      · change comp (pt 5) = vmoveCls 5
        simp only [hpt5, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
          hxc_not_x, SimpleGraph.Reachable.refl]; rfl
      · change comp (pt 6) = vmoveCls 6
        simp only [hpt6, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
          show ¬ U'.Reachable (flip x d) x from fun h => hnt1 h.symm,
          show ¬ U'.Reachable (flip x d) (flip x c) from fun h => hnt2 h.symm,
          SimpleGraph.Reachable.refl]; rfl
      · change comp (pt 7) = vmoveCls 7
        simp only [hpt7, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
          show ¬ U'.Reachable (flip (flip x c) d) x from fun h => hnt3 h.symm,
          show ¬ U'.Reachable (flip (flip x c) d) (flip x c) from fun h => hnt4 h.symm,
          show ¬ U'.Reachable (flip (flip x c) d) (flip x d) from fun h => hsep h.symm,
          SimpleGraph.Reachable.refl]; rfl
    -- Helper: if u is NOT in {K_0, K_1, C_0, C_1}, then u reaches castLower (upperRoot T₄ hconn₄ u) in F!
    have hother_vert_in_F : ∀ u : Vertex m,
        ¬ U'.Reachable u x → ¬ U'.Reachable u (flip x c) →
        ¬ U'.Reachable u (flip x d) → ¬ U'.Reachable u (flip (flip x c) d) →
        F.Reachable (castUpper u) (castLower (upperRoot T₄ hconn₄ u)) := by
      intro u h1 h2 h3 h4
      let r := upperRoot T₄ hconn₄ u
      have hr := upperRoot_spec T₄ hconn₄ u
      have hUr : U.Reachable u r := by rw [← hU₄]; exact hr.2
      have hUr' : U'.Reachable u r := by
        obtain ⟨p⟩ := hUr
        refine ⟨p.transfer U' fun e he_mem => ?_⟩
        rw [SimpleGraph.edgeSet_deleteEdges]
        refine ⟨p.edges_subset_edgeSet he_mem, fun hm => ?_⟩
        have hEq : e = s(x, flip x c) := Set.mem_singleton_iff.mp hm
        have hmem_x : x ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p (hEq ▸ he_mem)
        have huK : U.Reachable x u := (SimpleGraph.Reachable.symm ⟨p.takeUntil x hmem_x⟩)
        -- If x reaches u in U, then u reaches x or flip x c in U'!
        obtain ⟨q⟩ := huK
        have haux : ∀ {a b : Vertex m} (qw : U.Walk a b),
            U'.Reachable a b ∨ U'.Reachable x b ∨ U'.Reachable (flip x c) b := by
          intro a b qw
          induction qw with
          | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
          | @cons y z w hyz qw' ih =>
            by_cases hE : s(y, z) = s(x, flip x c)
            · rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases ih with hi | hi | hi
                · exact Or.inr (Or.inr hi)
                · exact Or.inr (Or.inl hi)
                · exact Or.inr (Or.inr hi)
              · rcases ih with hi | hi | hi
                · exact Or.inr (Or.inl hi)
                · exact Or.inr (Or.inl hi)
                · exact Or.inr (Or.inr hi)
            · have hyz' : U'.Adj y z := ⟨hyz, fun h => hE h.1⟩
              rcases ih with hi | hi | hi
              · exact Or.inl (hyz'.reachable.trans hi)
              · exact Or.inr (Or.inl hi)
              · exact Or.inr (Or.inr hi)
        rcases haux q with hi | hi | hi
        · exact h1 hi.symm
        · exact h1 hi.symm
        · exact h2 hi.symm
      have hF_up : F.Reachable (castUpper u) (castUpper r) := by
        obtain ⟨p⟩ := hUr'
        exact ⟨p.map ⟨castUpper, fun hab => hU'_adj_F _ _ hab⟩⟩
      have hr_adj_F : F.Adj (castUpper r) (castLower r) := by
        refine ⟨((mem_vertVerts T₄ r).mp hr.1).symm, fun hm => ?_⟩
        have heS0 : s(castUpper r, castLower r) ∈ S0 := hm.1
        simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
        have hver_eq : ∀ z : Vertex m,
            s(castUpper r, castLower r) = s(castLower z, castUpper z) → r = z := by
          intro z hEq
          rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact (last_notMem_castLower z (ha ▸ last_mem_castUpper r)).elim
          · exact castLower_injective m hb
        rcases heS0 with hEq | hEq | hEq | hEq | hEq | hEq
        · rw [hpt0, hpt1] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            exact last_notMem_castLower _ (ha ▸ last_mem_castUpper r)
        · rw [hpt1, hpt3] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            exact last_notMem_castLower _ (ha ▸ last_mem_castUpper r)
        · rw [hpt4, hpt5] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            exact last_notMem_castLower r (hb ▸ last_mem_castUpper _)
        · rw [hpt0, hpt4] at hEq; exact h1 (hver_eq x hEq ▸ hUr')
        · rw [hpt2, hpt6] at hEq; exact h3 (hver_eq (flip x d) hEq ▸ hUr')
        · rw [hpt3, hpt7] at hEq; exact h4 (hver_eq (flip (flip x c) d) hEq ▸ hUr')
      exact hF_up.trans hr_adj_F.reachable
    -- Verify hrespect : ∀ u v, F.Adj u v → comp u = comp v
    have hrespect : ∀ u v : Vertex (m + 1), F.Adj u v → comp u = comp v := by
      intro u v huv
      have huvT : T₄.1.Adj u v := huv.1
      have huvS0 : s(u, v) ∉ S0 := fun hm => huv.2 ⟨hm, huvT.ne⟩
      by_cases hu : Fin.last m ∈ u <;> by_cases hv : Fin.last m ∈ v
      · -- Both upper: u' = projLower u and v' = projLower v are adjacent in U'!
        let u' := projLower u; let v' := projLower v
        have hadjU : U.Adj u' v' := by
          rw [← hU₄]; show T₄.1.Adj (castUpper u') (castUpper v')
          rw [castUpper_projLower hu, castUpper_projLower hv]; exact huvT
        have hadjU' : U'.Adj u' v' := by
          refine ⟨hadjU, fun hm => huvS0 ?_⟩
          have hEq : s(u', v') = s(x, flip x c) := hm.1
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          right; right; left; rw [hpt4, hpt5]
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← castUpper_projLower hu, ← castUpper_projLower hv]
            change s(castUpper u', castUpper v') = s(castUpper x, castUpper (flip x c))
            rw [h1, h2]
          · rw [← castUpper_projLower hu, ← castUpper_projLower hv]
            change s(castUpper u', castUpper v') = s(castUpper x, castUpper (flip x c))
            rw [h1, h2, Sym2.eq_swap]
        have hroot_eq : upperRoot T₄ hconn₄ u' = upperRoot T₄ hconn₄ v' :=
          (upperRoot_eq_iff T₄ hconn₄ u' v').mpr (by rw [hU₄]; exact hadjU.reachable)
        have hr_iff : ∀ z : Vertex m, U'.Reachable u' z ↔ U'.Reachable v' z := fun z =>
          ⟨fun h => hadjU'.symm.reachable.trans h, fun h => hadjU'.reachable.trans h⟩
        simp only [comp, hu, hv, not_true_eq_false, ↓reduceIte]
        change (if U'.Reachable u' x then (3 : Fin 7)
          else if U'.Reachable u' (flip x c) then 4
          else if U'.Reachable u' (flip x d) then 5
          else if U'.Reachable u' (flip (flip x c) d) then 6
          else (lowerCls (upperRoot T₄ hconn₄ u')).castLE (by decide)) =
          (if U'.Reachable v' x then 3
          else if U'.Reachable v' (flip x c) then 4
          else if U'.Reachable v' (flip x d) then 5
          else if U'.Reachable v' (flip (flip x c) d) then 6
          else (lowerCls (upperRoot T₄ hconn₄ v')).castLE (by decide))
        simp only [hr_iff, hroot_eq]
      · -- Vertical edge: u upper, v lower (v = castLower (projLower u))
        have hdir : v = flip u (Fin.last m) := by
          obtain ⟨k, hk⟩ := T₄.2.1 huvT
          cases k using Fin.lastCases with
          | last => exact hk.symm
          | cast j =>
            exfalso
            have : Fin.last m ∈ v := by
              rw [← hk, mem_flip_of_ne u (Fin.castSucc_ne_last j).symm]; exact hu
            exact hv this
        let u' := projLower u
        have h1 : castUpper u' = u := castUpper_projLower hu
        have h2 : castLower u' = v := by rw [← flip_castUpper_last, h1, hdir]
        have hv_mem : u' ∈ vertVerts T₄ := by rw [mem_vertVerts, h1, h2]; exact huvT.symm
        have hroot_u' : upperRoot T₄ hconn₄ u' = u' :=
          (upperRoot_unique T₄ hconn₄ hv_mem (SimpleGraph.Reachable.refl u')).symm
        have hu'_ne_x : u' ≠ x := fun hEq => huvS0 (by
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          right; right; right; left; rw [hpt0, hpt4, ← hEq, h1, h2, Sym2.eq_swap])
        have hu'_ne_d : u' ≠ flip x d := fun hEq => huvS0 (by
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          right; right; right; right; left; rw [hpt2, hpt6, ← hEq, h1, h2, Sym2.eq_swap])
        have hu'_ne_cd : u' ≠ flip (flip x c) d := fun hEq => huvS0 (by
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          right; right; right; right; right; rw [hpt3, hpt7, ← hEq, h1, h2, Sym2.eq_swap])
        have hnot1 : ¬ U'.Reachable u' x := fun h => by
          have hr1 : u' = upperRoot T₄ hconn₄ x := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable x u' by
              rw [hU₄]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
          have hr2 : x = upperRoot T₄ hconn₄ x :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hx_v3) (SimpleGraph.Reachable.refl x)
          exact hu'_ne_x (hr1.trans hr2.symm)
        have hnot2 : ¬ U'.Reachable u' (flip x c) := fun h => by
          have hr1 : u' = upperRoot T₄ hconn₄ x := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable x u' by
              rw [hU₄]; exact he.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
          have hr2 : x = upperRoot T₄ hconn₄ x :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hx_v3) (SimpleGraph.Reachable.refl x)
          exact hu'_ne_x (hr1.trans hr2.symm)
        have hnot3 : ¬ U'.Reachable u' (flip x d) := fun h => by
          have hr1 : u' = upperRoot T₄ hconn₄ (flip x d) := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable (flip x d) u' by
              rw [hU₄]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
          have hr2 : flip x d = upperRoot T₄ hconn₄ (flip x d) :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hxd_v3) (SimpleGraph.Reachable.refl _)
          exact hu'_ne_d (hr1.trans hr2.symm)
        have hnot4 : ¬ U'.Reachable u' (flip (flip x c) d) := fun h => by
          have hr1 : u' = upperRoot T₄ hconn₄ (flip (flip x c) d) := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable (flip (flip x c) d) u' by
              rw [hU₄]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
          have hr2 : flip (flip x c) d = upperRoot T₄ hconn₄ (flip (flip x c) d) :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hxcd_v3) (SimpleGraph.Reachable.refl _)
          exact hu'_ne_cd (hr1.trans hr2.symm)
        have hpv : projLower v = u' := by rw [← h2, projLower_castLower]
        simp only [comp, hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        change (if U'.Reachable u' x then (3 : Fin 7)
          else if U'.Reachable u' (flip x c) then 4
          else if U'.Reachable u' (flip x d) then 5
          else if U'.Reachable u' (flip (flip x c) d) then 6
          else (lowerCls (upperRoot T₄ hconn₄ u')).castLE (by decide)) =
          (lowerCls (projLower v)).castLE (by decide)
        simp only [hnot1, hnot2, hnot3, hnot4, ↓reduceIte, hroot_u', hpv]
      · -- Vertical edge: u lower, v upper (symmetric)
        have hdir : u = flip v (Fin.last m) := by
          obtain ⟨k, hk⟩ := T₄.2.1 huvT.symm
          cases k using Fin.lastCases with
          | last => exact hk.symm
          | cast j =>
            exfalso
            have : Fin.last m ∈ u := by
              rw [← hk, mem_flip_of_ne v (Fin.castSucc_ne_last j).symm]; exact hv
            exact hu this
        let v' := projLower v
        have h1 : castUpper v' = v := castUpper_projLower hv
        have h2 : castLower v' = u := by rw [← flip_castUpper_last, h1, hdir]
        have hv_mem : v' ∈ vertVerts T₄ := by rw [mem_vertVerts, h1, h2]; exact huvT
        have hroot_v' : upperRoot T₄ hconn₄ v' = v' :=
          (upperRoot_unique T₄ hconn₄ hv_mem (SimpleGraph.Reachable.refl v')).symm
        have hv'_ne_x : v' ≠ x := fun hEq => huvS0 (by
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          right; right; right; left; rw [hpt0, hpt4, ← hEq, h1, h2])
        have hv'_ne_d : v' ≠ flip x d := fun hEq => huvS0 (by
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          right; right; right; right; left; rw [hpt2, hpt6, ← hEq, h1, h2])
        have hv'_ne_cd : v' ≠ flip (flip x c) d := fun hEq => huvS0 (by
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          right; right; right; right; right; rw [hpt3, hpt7, ← hEq, h1, h2])
        have hnot1 : ¬ U'.Reachable v' x := fun h => by
          have hr1 : v' = upperRoot T₄ hconn₄ x := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable x v' by
              rw [hU₄]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
          have hr2 : x = upperRoot T₄ hconn₄ x :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hx_v3) (SimpleGraph.Reachable.refl x)
          exact hv'_ne_x (hr1.trans hr2.symm)
        have hnot2 : ¬ U'.Reachable v' (flip x c) := fun h => by
          have hr1 : v' = upperRoot T₄ hconn₄ x := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable x v' by
              rw [hU₄]; exact he.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
          have hr2 : x = upperRoot T₄ hconn₄ x :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hx_v3) (SimpleGraph.Reachable.refl x)
          exact hv'_ne_x (hr1.trans hr2.symm)
        have hnot3 : ¬ U'.Reachable v' (flip x d) := fun h => by
          have hr1 : v' = upperRoot T₄ hconn₄ (flip x d) := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable (flip x d) v' by
              rw [hU₄]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
          have hr2 : flip x d = upperRoot T₄ hconn₄ (flip x d) :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hxd_v3) (SimpleGraph.Reachable.refl _)
          exact hv'_ne_d (hr1.trans hr2.symm)
        have hnot4 : ¬ U'.Reachable v' (flip (flip x c) d) := fun h => by
          have hr1 : v' = upperRoot T₄ hconn₄ (flip (flip x c) d) := upperRoot_unique T₄ hconn₄ hv_mem
            (show (upperFaceGraph T₄).Reachable (flip (flip x c) d) v' by
              rw [hU₄]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
          have hr2 : flip (flip x c) d = upperRoot T₄ hconn₄ (flip (flip x c) d) :=
            upperRoot_unique T₄ hconn₄ (hV₄ ▸ hxcd_v3) (SimpleGraph.Reachable.refl _)
          exact hv'_ne_cd (hr1.trans hr2.symm)
        have hpu : projLower u = v' := by rw [← h2, projLower_castLower]
        simp only [comp, hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        change (lowerCls (projLower u)).castLE (by decide) =
          (if U'.Reachable v' x then (3 : Fin 7)
          else if U'.Reachable v' (flip x c) then 4
          else if U'.Reachable v' (flip x d) then 5
          else if U'.Reachable v' (flip (flip x c) d) then 6
          else (lowerCls (upperRoot T₄ hconn₄ v')).castLE (by decide))
        simp only [hnot1, hnot2, hnot3, hnot4, ↓reduceIte, hroot_v', hpu]
      · -- Both lower: projLower u and projLower v are adjacent in Ldel!
        let u' := projLower u; let v' := projLower v
        have hadjL : Lstar.1.Adj u' v' := by
          rw [← hL₄, lowerFaceTree_adj, castLower_projLower hu, castLower_projLower hv]; exact huvT
        have hadjLdel : Ldel.Adj u' v' := by
          refine ⟨hadjL, fun hm => huvS0 ?_⟩
          simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          rcases Set.mem_insert_iff.mp hm.1 with h1 | h2
          · left; rw [hpt0, hpt1]
            rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [← castLower_projLower hu, ← castLower_projLower hv]
              change s(castLower u', castLower v') = s(castLower x, castLower (flip x c))
              rw [ha, hb]
            · rw [← castLower_projLower hu, ← castLower_projLower hv]
              change s(castLower u', castLower v') = s(castLower x, castLower (flip x c))
              rw [ha, hb, Sym2.eq_swap]
          · right; left; rw [hpt1, hpt3]
            have h2' := Set.mem_singleton_iff.mp h2
            rcases Sym2.eq_iff.mp h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [← castLower_projLower hu, ← castLower_projLower hv]
              change s(castLower u', castLower v') = s(castLower (flip x c), castLower (flip (flip x c) d))
              rw [ha, hb]
            · rw [← castLower_projLower hu, ← castLower_projLower hv]
              change s(castLower u', castLower v') = s(castLower (flip x c), castLower (flip (flip x c) d))
              rw [ha, hb, Sym2.eq_swap]
        simp only [comp, hu, hv, not_false_eq_true, ↓reduceIte]
        exact congrArg (Fin.castLE _) (hlowerCls_eq_of_reach hadjLdel.reachable)
    -- Verify hinside : ∀ u v, comp u = comp v → F.Reachable u v (via canonical rep for each q : Fin 7!)
    let rep : Fin 7 → Vertex (m + 1) := ![pt 0, pt 1, pt 3, pt 4, pt 5, pt 6, pt 7]
    have hto_rep : ∀ w : Vertex (m + 1), F.Reachable w (rep (comp w)) := by
      intro w
      have hlo_to_rep : ∀ v : Vertex m,
          F.Reachable (castLower v) (rep ((lowerCls v).castLE (by decide))) := by
        intro v
        have hlift : ∀ {a b : Vertex m}, Ldel.Reachable a b →
            F.Reachable (castLower a) (castLower b) := fun ⟨p⟩ =>
          ⟨p.map ⟨castLower, fun hab => hLdel_adj_F _ _ hab⟩⟩
        have hspec := hlowerCls_rep v
        match hlv : lowerCls v with
        | 0 => change F.Reachable (castLower v) (pt 0); rw [hpt0]; exact hlift (hspec.1 hlv)
        | 1 => change F.Reachable (castLower v) (pt 1); rw [hpt1]; exact hlift (hspec.2.1 hlv)
        | 2 => change F.Reachable (castLower v) (pt 3); rw [hpt3]; exact hlift (hspec.2.2 hlv)
      by_cases hw : Fin.last m ∈ w
      · let u := projLower w
        have hcu : castUpper u = w := castUpper_projLower hw
        have hliftU : ∀ {a b : Vertex m}, U'.Reachable a b →
            F.Reachable (castUpper a) (castUpper b) := fun ⟨p⟩ =>
          ⟨p.map ⟨castUpper, fun hab => hU'_adj_F _ _ hab⟩⟩
        simp only [comp, hw, not_true_eq_false, ↓reduceIte]
        change F.Reachable w (rep (if U'.Reachable u x then (3 : Fin 7)
          else if U'.Reachable u (flip x c) then 4
          else if U'.Reachable u (flip x d) then 5
          else if U'.Reachable u (flip (flip x c) d) then 6
          else (lowerCls (upperRoot T₄ hconn₄ u)).castLE (by decide)))
        by_cases h1 : U'.Reachable u x
        · simp only [h1, ↓reduceIte]; change F.Reachable w (pt 4); rw [← hcu, hpt4]; exact hliftU h1
        · by_cases h2 : U'.Reachable u (flip x c)
          · simp only [h1, h2, ↓reduceIte]; change F.Reachable w (pt 5); rw [← hcu, hpt5]; exact hliftU h2
          · by_cases h3 : U'.Reachable u (flip x d)
            · simp only [h1, h2, h3, ↓reduceIte]; change F.Reachable w (pt 6); rw [← hcu, hpt6]; exact hliftU h3
            · by_cases h4 : U'.Reachable u (flip (flip x c) d)
              · simp only [h1, h2, h3, h4, ↓reduceIte]; change F.Reachable w (pt 7); rw [← hcu, hpt7]; exact hliftU h4
              · simp only [h1, h2, h3, h4, ↓reduceIte]
                rw [← hcu]
                exact (hother_vert_in_F u h1 h2 h3 h4).trans (hlo_to_rep (upperRoot T₄ hconn₄ u))
      · simp only [comp, hw, not_false_eq_true, ↓reduceIte]
        have hlo := hlo_to_rep (projLower w)
        rwa [castLower_projLower hw] at hlo
    have hinside : ∀ u v : Vertex (m + 1), comp u = comp v → F.Reachable u v := fun u v hEq =>
      (hto_rep u).trans (hEq ▸ (hto_rep v).symm)
    -- Identify T₄ with quotientTree ... vmoveS0 and run quotient_forest_vmove!
    let T_start := quotientTree F hFle hFcard comp hinside hrespect (castLower x)
      hcd_cast hc_last hd_last vmoveCls hclasses vmoveS0 valid_vmoveS0
    let T_end := quotientTree F hFle hFcard comp hinside hrespect (castLower x)
      hcd_cast hc_last hd_last vmoveCls hclasses vmoveS4 valid_vmoveS4
    have hT₄_eq : T₄ = T_start := by
      apply SpanningTree.ext_edgeSet
      change T₄.1.edgeSet = (patchGraph F pt vmoveS0).edgeSet
      rw [patchGraph_edgeSet hclasses valid_vmoveS0.cross]
      ext e
      simp only [F, SimpleGraph.edgeSet_deleteEdges, Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun he4 => by by_cases hS : e ∈ S0; exact Or.inr hS; exact Or.inl ⟨he4, hS⟩,
        fun h => h.elim (fun h1 => h1.1) (fun h2 => hS0_sub e h2)⟩
    have hvmove : SlideReachable T₄ T_end := by
      rw [hT₄_eq]
      exact quotient_forest_vmove F hFle hFcard comp hinside hrespect (castLower x)
        hcd_cast hc_last hd_last hclasses
    -- Verify T_end has the exact same lowerFaceTree (= Lstar) and exact new upperFaceGraph!
    have hEnd_edges : T_end.1.edgeSet =
        (T₄.1.edgeSet \ (S0 : Set (Sym2 (Vertex (m + 1))))) ∪
        (patchEdgeSet pt vmoveS4 : Set (Sym2 (Vertex (m + 1)))) := by
      change (patchGraph F pt vmoveS4).edgeSet = _
      rw [patchGraph_edgeSet hclasses valid_vmoveS4.cross]
      simp [F, SimpleGraph.edgeSet_deleteEdges]
    have hlo_end_iff : ∀ a b : Vertex m, T_end.1.Adj (castLower a) (castLower b) ↔ Lstar.1.Adj a b := by
      intro a b
      have h := Set.ext_iff.mp hEnd_edges s(castLower a, castLower b)
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Finset.mem_coe] at h
      rw [h]
      have h_lo_S0 : s(castLower a, castLower b) ∈ S0 ↔
          s(a, b) = s(x, flip x c) ∨ s(a, b) = s(flip x c, flip (flip x c) d) := by
        simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        have hcast : ∀ p q : Vertex m,
            s(castLower a, castLower b) = s(castLower p, castLower q) ↔ s(a, b) = s(p, q) := by
          intro p q; simp only [Sym2.eq_iff]; constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨castLower_injective m h1, castLower_injective m h2⟩
            · exact Or.inr ⟨castLower_injective m h1, castLower_injective m h2⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
        have hno_up : ∀ p q : Vertex (m + 1), Fin.last m ∈ q →
            s(castLower a, castLower b) ≠ s(p, q) := by
          intro p q hq hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact last_notMem_castLower b (h2 ▸ hq)
          · exact last_notMem_castLower a (h1 ▸ hq)
        rw [hpt0, hpt1, hpt2, hpt3, hpt4, hpt5, hpt6, hpt7]
        simp only [hcast, hno_up _ _ (last_mem_castUpper _), or_false]
      have h_lo_S4 : s(castLower a, castLower b) ∈ patchEdgeSet pt vmoveS4 ↔
          s(a, b) = s(x, flip x c) ∨ s(a, b) = s(flip x c, flip (flip x c) d) := by
        simp only [patchEdgeSet, vmoveS4, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        have hcast : ∀ p q : Vertex m,
            s(castLower a, castLower b) = s(castLower p, castLower q) ↔ s(a, b) = s(p, q) := by
          intro p q; simp only [Sym2.eq_iff]; constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨castLower_injective m h1, castLower_injective m h2⟩
            · exact Or.inr ⟨castLower_injective m h1, castLower_injective m h2⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
        have hno_up : ∀ p q : Vertex (m + 1), Fin.last m ∈ q →
            s(castLower a, castLower b) ≠ s(p, q) := by
          intro p q hq hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact last_notMem_castLower b (h2 ▸ hq)
          · exact last_notMem_castLower a (h1 ▸ hq)
        rw [hpt0, hpt1, hpt2, hpt3, hpt4, hpt5, hpt6, hpt7]
        simp only [hcast, hno_up _ _ (last_mem_castUpper _), or_false, false_or]
      rw [h_lo_S0, h_lo_S4]
      have hT4_lo : T₄.1.Adj (castLower a) (castLower b) ↔ Lstar.1.Adj a b :=
        replaceLowerGraph_adj_lower T₃ Lstar a b
      rw [hT4_lo]
      constructor
      · rintro (⟨hL, _⟩ | hEq | hEq)
        · exact hL
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hLstar_xc
          · exact hLstar_xc.symm
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hLstar_xcd
          · exact hLstar_xcd.symm
      · intro hL
        by_cases hEq : s(a, b) = s(x, flip x c) ∨ s(a, b) = s(flip x c, flip (flip x c) d)
        · exact Or.inr hEq
        · exact Or.inl ⟨hL, hEq⟩
    have hconn_end : (faceGraph T_end.1 (Fin.last m)).Connected := by
      refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        ⟨⟨castLower ∅, last_notMem_castLower ∅⟩, fun ⟨v, hv⟩ => ?_⟩
      obtain ⟨p⟩ := Lstar.2.2.connected ∅ (projLower v)
      let f : Lstar.1 →g faceGraph T_end.1 (Fin.last m) :=
        ⟨fun z => ⟨castLower z, last_notMem_castLower z⟩, fun h => (hlo_end_iff _ _).mpr h⟩
      have hwalk : (faceGraph T_end.1 (Fin.last m)).Walk
          ⟨castLower ∅, last_notMem_castLower ∅⟩
          ⟨castLower (projLower v), last_notMem_castLower (projLower v)⟩ := p.map f
      have hEq : (⟨castLower (projLower v), last_notMem_castLower (projLower v)⟩ :
          { z : Vertex (m + 1) // Fin.last m ∉ z }) = ⟨v, hv⟩ := Subtype.ext (castLower_projLower hv)
      rw [hEq] at hwalk
      exact ⟨hwalk⟩
    refine ⟨T_end, hconn_end, hslide_to_4.trans hvmove, ?_, ?_⟩
    · have hlo_eq : lowerFaceTree T_end hconn_end = Lstar := by
        apply SpanningTree.ext; ext a b; exact hlo_end_iff a b
      rw [hlo_eq, hLstar_sig]
    · ext a b
      change T_end.1.Adj (castUpper a) (castUpper b) ↔
        (U.Adj a b ∧ ¬ (SimpleGraph.fromEdgeSet {s(x, flip x c)}).Adj a b) ∨
        (SimpleGraph.fromEdgeSet {s(flip x d, flip (flip x c) d)}).Adj a b
      have h := Set.ext_iff.mp hEnd_edges s(castUpper a, castUpper b)
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Finset.mem_coe] at h
      rw [h]
      have hcast : ∀ p q : Vertex m,
          s(castUpper a, castUpper b) = s(castUpper p, castUpper q) ↔ s(a, b) = s(p, q) := by
        intro p q; simp only [Sym2.eq_iff]; constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨castUpper_injective m h1, castUpper_injective m h2⟩
          · exact Or.inr ⟨castUpper_injective m h1, castUpper_injective m h2⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
      have hno_lo : ∀ p q : Vertex (m + 1), Fin.last m ∉ p →
          s(castUpper a, castUpper b) ≠ s(p, q) := by
        intro p q hp hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hp (h1 ▸ last_mem_castUpper a)
        · exact hp (h2 ▸ last_mem_castUpper b)
      have h_up_S0 : s(castUpper a, castUpper b) ∈ S0 ↔ s(a, b) = s(x, flip x c) := by
        simp only [S0, patchEdgeSet, vmoveS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        rw [hpt0, hpt1, hpt2, hpt3, hpt4, hpt5, hpt6, hpt7]
        simp only [hcast, hno_lo _ _ (last_notMem_castLower _), false_or, or_false]
      have h_up_S4 : s(castUpper a, castUpper b) ∈ patchEdgeSet pt vmoveS4 ↔
          s(a, b) = s(flip x d, flip (flip x c) d) := by
        simp only [patchEdgeSet, vmoveS4, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        rw [hpt0, hpt1, hpt2, hpt3, hpt4, hpt5, hpt6, hpt7]
        simp only [hcast, hno_lo _ _ (last_notMem_castLower _), false_or, or_false]
      rw [h_up_S0, h_up_S4]
      have hT4_up : T₄.1.Adj (castUpper a) (castUpper b) ↔ U.Adj a b := by
        change (upperFaceGraph T₄).Adj a b ↔ U.Adj a b; rw [hU₄]
      rw [hT4_up]
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      have hne_new : flip x d ≠ flip (flip x c) d := fun hEq =>
        flip_ne x c (flip_injective d hEq).symm
      constructor
      · rintro (⟨hUab, hne⟩ | hnew)
        · left; exact ⟨hUab, fun hc => hne hc.1⟩
        · right
          refine ⟨hnew, ?_⟩
          intro hab; subst hab
          rcases Sym2.eq_iff.mp hnew with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne_new (h1.symm.trans h2)
          · exact hne_new (h2.symm.trans h1)
      · rintro (⟨hUab, hne⟩ | ⟨hnew, _⟩)
        · left; exact ⟨hUab, fun hEq => hne ⟨hEq, hUab.ne⟩⟩
        · right; exact hnew

end AlFranSimpsonTuffley
