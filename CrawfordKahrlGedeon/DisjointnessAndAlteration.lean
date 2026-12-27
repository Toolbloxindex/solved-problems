module

public import CrawfordKahrlGedeon.Basic

@[expose] public section

/-!
# Disjointness, Alteration, and Deterministic Typical-Graph Criterion

Formalizes Section 4 (Lemmas 2 & 3 and Proposition 1) of the paper:
- Non-loop out-neighborhood `nonLoopOutNb` and external common out-neighborhood `extCommonOutNb`
- Empirical label collision probability `collisionProb`
- Universal pairwise edge-disjointness of `{e_1(k), e_2(k)}` across all 4 graph models
- Lemma 2 (`lemma2_common_nb_and_disjoint`): common-neighbor preservation under `dupVertex`
  and pairwise edge-disjointness
- Lemma 3 (`lemma3_alteration_inequality`): vertex-deletion alteration `D(H) ≥ |V_H| - |F(H)|`
- Proposition 1 (`prop1_deterministic_typical`): deterministic typical-graph criterion via
  purely finite product factorization of `relabelProb`
-/

namespace CrawfordKahrlGedeon

open Finset

/-- The non-loop out-slot from `u` to `k` (`u ≠ k`) in graph model `m`. -/
def outSlot (m : GraphModel) {n : ℕ} (u k : Fin n) (h : u ≠ k) : Slot m n :=
  match m with
  | .undirLoopless => ⟨s(u, k), Sym2.mk_isDiag_iff.not.mpr h⟩
  | .undirLooped   => s(u, k)
  | .dirLoopless   => ⟨(u, k), h⟩
  | .dirLooped     => (u, k)

/-- Boolean test for a present non-loop out-edge from `v` to `k`. -/
def hasNonLoopOutEdge {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (v k : Fin n) : Bool :=
  if h : v ≠ k then (G (outSlot m v k h)).isSome else false

/-- Non-loop out-neighborhood `N^+_nl(v; G)`. -/
def nonLoopOutNb {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k => hasNonLoopOutEdge G v k

theorem mem_nonLoopOutNb {m : GraphModel} {n q : ℕ} {G : LGraph m n q} {v k : Fin n} :
    k ∈ nonLoopOutNb G v ↔ ∃ h : v ≠ k, (G (outSlot m v k h)).isSome := by
  by_cases h : v ≠ k
  · simp [nonLoopOutNb, hasNonLoopOutEdge, h]
  · simp [nonLoopOutNb, hasNonLoopOutEdge, h]

theorem ne_of_mem_nonLoopOutNb {m : GraphModel} {n q : ℕ} {G : LGraph m n q} {v k : Fin n}
    (hk : k ∈ nonLoopOutNb G v) : v ≠ k :=
  (mem_nonLoopOutNb.mp hk).1

/-- External common out-neighborhood `C_G(u, v) := (N^+_nl(u; G) ∩ N^+_nl(v; G)) \ {u, v}`. -/
def extCommonOutNb {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) : Finset (Fin n) :=
  (nonLoopOutNb G u ∩ nonLoopOutNb G v) \ {u, v}

theorem mem_extCommonOutNb {m : GraphModel} {n q : ℕ} {G : LGraph m n q} {u v k : Fin n} :
    k ∈ extCommonOutNb G u v ↔ k ∈ nonLoopOutNb G u ∧ k ∈ nonLoopOutNb G v ∧ k ≠ u ∧ k ≠ v := by
  simp [extCommonOutNb, and_assoc]

theorem ne_of_mem_extCommonOutNb_left {m : GraphModel} {n q : ℕ} {G : LGraph m n q}
    {u v k : Fin n} (hk : k ∈ extCommonOutNb G u v) : u ≠ k :=
  (mem_extCommonOutNb.mp hk).2.2.1.symm

theorem ne_of_mem_extCommonOutNb_right {m : GraphModel} {n q : ℕ} {G : LGraph m n q}
    {u v k : Fin n} (hk : k ∈ extCommonOutNb G u v) : v ≠ k :=
  (mem_extCommonOutNb.mp hk).2.2.2.symm

/-- Empirical label collision probability `γ(H) := ∑_{a ∈ L} p_H(a)^2`. -/
noncomputable def collisionProb {m : GraphModel} {n q : ℕ} (H : LGraph m n q) : ℝ :=
  ∑ a : Fin q, (empDist H a) ^ 2

theorem collisionProb_nonneg {m : GraphModel} {n q : ℕ} (H : LGraph m n q) :
    0 ≤ collisionProb H :=
  Finset.sum_nonneg fun a _ => sq_nonneg (empDist H a)

/-! ### Universal Pairwise Edge-Disjointness of `{e_1(k), e_2(k)}` -/

/-- Map sending each external vertex `k ∉ {u, v}` and branch `false/true` to the out-slot
from `u` or `v` to `k`. Used in both Lemma 2(b) and Lemma 4 (`E_1` concentration). -/
def extPairSlot (m : GraphModel) {n : ℕ} (u v : Fin n) :
    {k : Fin n // k ≠ u ∧ k ≠ v} × Bool → Slot m n
  | (⟨k, hku, _⟩, false) => outSlot m u k hku.symm
  | (⟨k, _, hkv⟩, true)  => outSlot m v k hkv.symm

theorem extPairSlot_injective (m : GraphModel) {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Function.Injective (extPairSlot m u v) := by
  rintro ⟨⟨k₁, h1u, h1v⟩, b₁⟩ ⟨⟨k₂, h2u, h2v⟩, b₂⟩ heq
  cases m with
  | undirLoopless =>
    cases b₁ <;> cases b₂
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨huk2, _⟩
      · rfl
      · exact absurd huk2.symm h2u
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨huk2, _⟩
      · exact absurd h huv
      · exact absurd huk2.symm h2u
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨hvk2, _⟩
      · exact absurd h.symm huv
      · exact absurd hvk2.symm h2v
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨hvk2, _⟩
      · rfl
      · exact absurd hvk2.symm h2v
  | undirLooped =>
    cases b₁ <;> cases b₂
    · simp only [extPairSlot, outSlot, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨huk2, _⟩
      · rfl
      · exact absurd huk2.symm h2u
    · simp only [extPairSlot, outSlot, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨huk2, _⟩
      · exact absurd h huv
      · exact absurd huk2.symm h2u
    · simp only [extPairSlot, outSlot, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨hvk2, _⟩
      · exact absurd h.symm huv
      · exact absurd hvk2.symm h2v
    · simp only [extPairSlot, outSlot, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨hvk2, _⟩
      · rfl
      · exact absurd hvk2.symm h2v
  | dirLoopless =>
    cases b₁ <;> cases b₂
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl⟩; rfl
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact absurd heq.1 huv
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact absurd heq.1.symm huv
    · simp only [extPairSlot, outSlot, Subtype.mk.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl⟩; rfl
  | dirLooped =>
    cases b₁ <;> cases b₂
    · simp only [extPairSlot, outSlot, Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl⟩; rfl
    · simp only [extPairSlot, outSlot, Prod.mk.injEq] at heq
      exact absurd heq.1 huv
    · simp only [extPairSlot, outSlot, Prod.mk.injEq] at heq
      exact absurd heq.1.symm huv
    · simp only [extPairSlot, outSlot, Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl⟩; rfl

/-- The `2 |C_G(u, v)|` edge map `edgePairMap G u v` for a graph `G`. -/
def edgePairMap {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) :
    {k : Fin n // k ∈ extCommonOutNb G u v} × Bool → Slot m n
  | (⟨k, hk⟩, false) => outSlot m u k (ne_of_mem_extCommonOutNb_left hk)
  | (⟨k, hk⟩, true)  => outSlot m v k (ne_of_mem_extCommonOutNb_right hk)

/-- Pairwise edge-disjointness of `{e_1(k), e_2(k) : k ∈ C_G(u, v)} ⊆ E(G)`. -/
def PairwiseEdgeDisjoint {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) : Prop :=
  Function.Injective (edgePairMap G u v) ∧ ∀ x, edgePairMap G u v x ∈ edgeSet G

theorem pairwiseEdgeDisjoint_of_ne {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    {u v : Fin n} (huv : u ≠ v) :
    PairwiseEdgeDisjoint G u v := by
  constructor
  · intro x y hxy
    rcases x with ⟨⟨k₁, hk₁⟩, b₁⟩
    rcases y with ⟨⟨k₂, hk₂⟩, b₂⟩
    rcases (mem_extCommonOutNb.mp hk₁).2.2 with ⟨h1u, h1v⟩
    rcases (mem_extCommonOutNb.mp hk₂).2.2 with ⟨h2u, h2v⟩
    have hinj := extPairSlot_injective m huv
      (a₁ := (⟨k₁, ⟨h1u, h1v⟩⟩, b₁)) (a₂ := (⟨k₂, ⟨h2u, h2v⟩⟩, b₂))
    have hval : extPairSlot m u v (⟨k₁, ⟨h1u, h1v⟩⟩, b₁) =
        extPairSlot m u v (⟨k₂, ⟨h2u, h2v⟩⟩, b₂) := by
      cases b₁ <;> cases b₂ <;> exact hxy
    have heq := hinj hval
    cases heq
    rfl
  · rintro ⟨⟨k, hk⟩, b⟩
    have hmem := mem_extCommonOutNb.mp hk
    cases b
    · rcases mem_nonLoopOutNb.mp hmem.1 with ⟨huk, hsome⟩
      simpa [edgePairMap, mem_edgeSet] using hsome
    · rcases mem_nonLoopOutNb.mp hmem.2.1 with ⟨hvk, hsome⟩
      simpa [edgePairMap, mem_edgeSet] using hsome

/-! ### Lemma 2: Common-Neighbor Preservation and Pairwise Edge-Disjointness -/

theorem dupVertex_outSlot_castSucc_castSucc {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (d u k : Fin n) (huk : u ≠ k) :
    dupVertex G d (outSlot m u.castSucc k.castSucc (Fin.castSucc_inj.ne.mpr huk)) =
      G (outSlot m u k huk) := by
  cases m with
  | undirLoopless =>
    change (if h : (s(u.castSucc, k.castSucc).map (collapseVert d)).IsDiag then none
      else G ⟨s(u.castSucc, k.castSucc).map (collapseVert d), h⟩) =
      G ⟨s(u, k), Sym2.mk_isDiag_iff.not.mpr huk⟩
    have hmap : s(u.castSucc, k.castSucc).map (collapseVert d) = s(u, k) := by
      rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_castSucc]
    have hnd : ¬ (s(u.castSucc, k.castSucc).map (collapseVert d)).IsDiag := by
      rw [hmap]; exact Sym2.mk_isDiag_iff.not.mpr huk
    rw [dite_eq_right hnd]
    congr 1
    exact Subtype.ext hmap
  | undirLooped =>
    change G (s(u.castSucc, k.castSucc).map (collapseVert d)) = G s(u, k)
    rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_castSucc]
  | dirLoopless =>
    change (if h : collapseVert d u.castSucc = collapseVert d k.castSucc then none
      else G ⟨(collapseVert d u.castSucc, collapseVert d k.castSucc), h⟩) = G ⟨(u, k), huk⟩
    have hnd : collapseVert d u.castSucc ≠ collapseVert d k.castSucc := by
      simpa using huk
    rw [dite_eq_right hnd]
    congr 1
    apply Subtype.ext
    simp
  | dirLooped =>
    change G (collapseVert d u.castSucc, collapseVert d k.castSucc) = G (u, k)
    simp

theorem dupVertex_outSlot_last_castSucc {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (d k : Fin n) (hdk : d ≠ k) :
    dupVertex G d (outSlot m (Fin.last n) k.castSucc (Fin.castSucc_ne_last k).symm) =
      G (outSlot m d k hdk) := by
  cases m with
  | undirLoopless =>
    change (if h : (s(Fin.last n, k.castSucc).map (collapseVert d)).IsDiag then none
      else G ⟨s(Fin.last n, k.castSucc).map (collapseVert d), h⟩) =
      G ⟨s(d, k), Sym2.mk_isDiag_iff.not.mpr hdk⟩
    have hmap : s(Fin.last n, k.castSucc).map (collapseVert d) = s(d, k) := by
      rw [Sym2.map_mk, collapseVert_last, collapseVert_castSucc]
    have hnd : ¬ (s(Fin.last n, k.castSucc).map (collapseVert d)).IsDiag := by
      rw [hmap]; exact Sym2.mk_isDiag_iff.not.mpr hdk
    rw [dite_eq_right hnd]
    congr 1
    exact Subtype.ext hmap
  | undirLooped =>
    change G (s(Fin.last n, k.castSucc).map (collapseVert d)) = G s(d, k)
    rw [Sym2.map_mk, collapseVert_last, collapseVert_castSucc]
  | dirLoopless =>
    change (if h : collapseVert d (Fin.last n) = collapseVert d k.castSucc then none
      else G ⟨(collapseVert d (Fin.last n), collapseVert d k.castSucc), h⟩) = G ⟨(d, k), hdk⟩
    have hnd : collapseVert d (Fin.last n) ≠ collapseVert d k.castSucc := by
      simpa using hdk
    rw [dite_eq_right hnd]
    congr 1
    apply Subtype.ext
    simp
  | dirLooped =>
    change G (collapseVert d (Fin.last n), collapseVert d k.castSucc) = G (d, k)
    simp

/-- **Lemma 2:** Common-neighbor preservation under vertex duplication and universal
pairwise edge-disjointness across all four graph models. -/
theorem lemma2_common_nb_and_disjoint {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    (∀ u v : Fin n, u ≠ v →
      (extCommonOutNb G u v).map Fin.castSuccEmb ⊆
        extCommonOutNb (dupVertex G d) u.castSucc v.castSucc) ∧
    (∀ u : Fin n, u ≠ d →
      (extCommonOutNb G u d).map Fin.castSuccEmb ⊆
        extCommonOutNb (dupVertex G d) u.castSucc (Fin.last n)) ∧
    (extCommonOutNb (dupVertex G d) d.castSucc (Fin.last n) =
      (nonLoopOutNb G d).map Fin.castSuccEmb) ∧
    (∀ u v : Fin (n + 1), u ≠ v → PairwiseEdgeDisjoint (dupVertex G d) u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) C_{G'}(u, v) ⊇ C_G(u, v)
    intro u v _ x hx
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rcases mem_extCommonOutNb.mp hk with ⟨hku, hkv, hne_u, hne_v⟩
    rcases mem_nonLoopOutNb.mp hku with ⟨huk, hsu⟩
    rcases mem_nonLoopOutNb.mp hkv with ⟨hvk, hsv⟩
    rw [mem_extCommonOutNb]
    refine ⟨mem_nonLoopOutNb.mpr ⟨Fin.castSucc_inj.ne.mpr huk, ?_⟩,
            mem_nonLoopOutNb.mpr ⟨Fin.castSucc_inj.ne.mpr hvk, ?_⟩,
            Fin.castSucc_inj.ne.mpr hne_u, Fin.castSucc_inj.ne.mpr hne_v⟩
    · rwa [dupVertex_outSlot_castSucc_castSucc G d u k huk]
    · rwa [dupVertex_outSlot_castSucc_castSucc G d v k hvk]
  · -- (2) C_{G'}(u, d') ⊇ C_G(u, d)
    intro u _ x hx
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rcases mem_extCommonOutNb.mp hk with ⟨hku, hkd, hne_u, hne_d⟩
    rcases mem_nonLoopOutNb.mp hku with ⟨huk, hsu⟩
    rcases mem_nonLoopOutNb.mp hkd with ⟨hdk, hsd⟩
    rw [mem_extCommonOutNb]
    refine ⟨mem_nonLoopOutNb.mpr ⟨Fin.castSucc_inj.ne.mpr huk, ?_⟩,
            mem_nonLoopOutNb.mpr ⟨(Fin.castSucc_ne_last k).symm, ?_⟩,
            Fin.castSucc_inj.ne.mpr hne_u, Fin.castSucc_ne_last k⟩
    · rwa [dupVertex_outSlot_castSucc_castSucc G d u k huk]
    · rwa [dupVertex_outSlot_last_castSucc G d k hdk]
  · -- (3) C_{G'}(d, d') = N^+_nl(d; G)
    ext x
    refine Fin.lastCases ?_ (fun k => ?_) x
    · simp [mem_extCommonOutNb, Fin.castSucc_ne_last]
    · simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
        mem_extCommonOutNb]
      constructor
      · rintro ⟨hkd, _, hne_d, _⟩
        rcases mem_nonLoopOutNb.mp hkd with ⟨_, hsd⟩
        have hdk : d ≠ k := fun h => hne_d (congrArg Fin.castSucc h.symm)
        rw [dupVertex_outSlot_castSucc_castSucc G d d k hdk] at hsd
        exact mem_nonLoopOutNb.mpr ⟨hdk, hsd⟩
      · intro hkd
        rcases mem_nonLoopOutNb.mp hkd with ⟨hdk, hsd⟩
        refine ⟨mem_nonLoopOutNb.mpr ⟨Fin.castSucc_inj.ne.mpr hdk, ?_⟩,
                mem_nonLoopOutNb.mpr ⟨(Fin.castSucc_ne_last k).symm, ?_⟩,
                Fin.castSucc_inj.ne.mpr hdk.symm, Fin.castSucc_ne_last k⟩
        · rwa [dupVertex_outSlot_castSucc_castSucc G d d k hdk]
        · rwa [dupVertex_outSlot_last_castSucc G d k hdk]
  · -- (4) Pairwise edge-disjointness for all distinct u, v in G'
    intro u v huv
    exact pairwiseEdgeDisjoint_of_ne (dupVertex G d) huv

/-! ### Lemma 3: Vertex-Deletion Alteration Inequality -/

/-- Set `F(H)` of indistinguishable unordered vertex pairs of `H`. -/
noncomputable def indistPairs {m : GraphModel} {n q : ℕ} (H : LGraph m n q) :
    Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} := by
  classical
  exact Finset.univ.filter fun e =>
    Sym2.lift ⟨fun u v => ¬ Distinguishable H u v,
      fun u v => propext ⟨fun h h' => h (distinguishable_symm H h'),
                          fun h h' => h (distinguishable_symm H h')⟩⟩ e.1

theorem mem_indistPairs_mk {m : GraphModel} {n q : ℕ} (H : LGraph m n q)
    {u v : Fin n} (huv : u ≠ v) :
    (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : {e : Sym2 (Fin n) // ¬ e.IsDiag}) ∈
      indistPairs H ↔ ¬ Distinguishable H u v := by
  classical
  simp [indistPairs]

/-- Purely combinatorial vertex-deletion lemma: removing one endpoint per pair in `F`
leaves a vertex subset `U` of size at least `n - |F|` avoiding every pair in `F`. -/
theorem exists_hitting_complement {n : ℕ} (F : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag}) :
    ∃ U : Finset (Fin n), n ≤ U.card + F.card ∧
      ∀ u ∈ U, ∀ v ∈ U, (huv : u ≠ v) →
        (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : {e : Sym2 (Fin n) // ¬ e.IsDiag}) ∉ F := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Finset.univ, by simp, ?_⟩
    intro u _ v _ huv
    simp
  | @insert e F he ih =>
    rcases ih with ⟨U, hcard, havoid⟩
    have hex : ∃ a b : Fin n, e.1 = s(a, b) := by
      induction e.1 using Sym2.ind with
      | _ a b => exact ⟨a, b, rfl⟩
    rcases hex with ⟨a, b, hab⟩
    have ha_mem : a ∈ e.1 := by
      rw [hab]
      exact Sym2.mem_mk_left a b
    refine ⟨U.erase a, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem he]
      have herase : U.card ≤ (U.erase a).card + 1 := by
        by_cases haU : a ∈ U
        · rw [Finset.card_erase_of_mem haU]
          have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨a, haU⟩
          omega
        · rw [Finset.erase_eq_of_notMem haU]
          omega
      omega
    · intro u hu v hv huv hmem
      rcases Finset.mem_insert.mp hmem with hEq | hF
      · have hau : u ≠ a := (Finset.mem_erase.mp hu).1
        have hav : v ≠ a := (Finset.mem_erase.mp hv).1
        have heq1 : s(u, v) = e.1 := congrArg Subtype.val hEq
        rw [← heq1, Sym2.mem_iff] at ha_mem
        rcases ha_mem with rfl | rfl
        · exact hau rfl
        · exact hav rfl
      · exact havoid u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv hF

/-- **Lemma 3 (Vertex-Deletion Alteration Inequality):** `D(H) ≥ |V_H| - |F(H)|`. -/
theorem lemma3_alteration_inequality {m : GraphModel} {n q : ℕ} (_hn : 1 ≤ n)
    (H : LGraph m n q) :
    (n : ℤ) - (indistPairs H).card ≤ (Dnum H : ℤ) := by
  rcases exists_hitting_complement (indistPairs H) with ⟨U, hcard, havoid⟩
  have hcl : (distGraph H).IsClique (U : Set (Fin n)) := by
    intro u hu v hv huv
    have hnot := havoid u hu v hv huv
    rw [mem_indistPairs_mk H huv, not_not] at hnot
    exact hnot
  have hle : U.card ≤ Dnum H := hcl.card_le_cliqueNum
  omega

/-! ### Proposition 1: Deterministic Typical-Graph Criterion -/

theorem distinguishable_of_outSlot_ne {m : GraphModel} {n q : ℕ} (H : LGraph m n q)
    {u v k : Fin n} (huv : u ≠ v) (huk : u ≠ k) (hvk : v ≠ k) {a b : Fin q}
    (ha : H (outSlot m u k huk) = some a)
    (hb : H (outSlot m v k hvk) = some b)
    (hab : a ≠ b) :
    Distinguishable H u v := by
  refine ⟨huv, ?_⟩
  cases m with
  | undirLoopless =>
    exact ⟨k, Sym2.mk_isDiag_iff.not.mpr huk, Sym2.mk_isDiag_iff.not.mpr hvk, a, b, ha, hb, hab⟩
  | undirLooped =>
    exact ⟨k, a, b, ha, hb, hab⟩
  | dirLoopless =>
    exact Or.inl ⟨k, huk, hvk, a, b, ha, hb, hab⟩
  | dirLooped =>
    exact Or.inl ⟨k, a, b, ha, hb, hab⟩

section
open Classical

/-- Exact finite-sum pair-indistinguishability bound:
`P_{G'}(u, v indistinguishable in G'_s) ≤ γ(G') ^ |C_{G'}(u, v)|`. -/
theorem pair_indist_prob_le {m : GraphModel} {n q : ℕ} (H : LGraph m n q)
    (hne : (edgeSet H).Nonempty) {u v : Fin n} (huv : u ≠ v) :
    (∑ lr : {e : Slot m n // e ∈ edgeSet H} → Fin q,
      if ¬ Distinguishable (relabelGraph H lr) u v then relabelProb H lr else 0) ≤
      (collisionProb H) ^ (extCommonOutNb H u v).card := by
  let E := {e : Slot m n // e ∈ edgeSet H}
  let K := {k : Fin n // k ∈ extCommonOutNb H u v}
  have hped : PairwiseEdgeDisjoint H u v := pairwiseEdgeDisjoint_of_ne H huv
  let f : K × Bool → E := fun x => ⟨edgePairMap H u v x, hped.2 x⟩
  have hf_inj : Function.Injective f := fun x y hxy =>
    hped.1 (congrArg Subtype.val hxy)
  -- Decompose E into (range f) ⊕ (E \ range f) ≃ (K × Bool) ⊕ {e : E // e ∉ range f}
  let Rest := {e : E // e ∉ Set.range f}
  let eDom : (K × Bool) ⊕ Rest ≃ E :=
    ((Equiv.ofInjective f hf_inj).sumCongr (Equiv.refl Rest)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  -- Equivalence (E → Fin q) ≃ ((K → Fin q × Fin q) × (Rest → Fin q))
  let eKB : (K × Bool → Fin q) ≃ (K → Fin q × Fin q) :=
    { toFun := fun g k => (g (k, false), g (k, true))
      invFun := fun p kb => if kb.2 then (p kb.1).2 else (p kb.1).1
      left_inv := fun g => by
        funext ⟨k, b⟩
        cases b <;> rfl
      right_inv := fun p => by
        funext k
        rfl }
  let eFun : (E → Fin q) ≃ (K → Fin q × Fin q) × (Rest → Fin q) :=
    (Equiv.arrowCongr eDom (Equiv.refl (Fin q))).symm.trans
      ((Equiv.sumArrowEquivProdArrow (K × Bool) Rest (Fin q)).trans
        (Equiv.prodCongr eKB (Equiv.refl (Rest → Fin q))))
  -- Step 1: Every indistinguishable relabeling must collide on every k ∈ K
  have hstep1 :
      (∑ lr : E → Fin q,
        if ¬ Distinguishable (relabelGraph H lr) u v then relabelProb H lr else 0) ≤
      (∑ lr : E → Fin q,
        if ∀ k : K, ((eFun lr).1 k).1 = ((eFun lr).1 k).2 then
          relabelProb H lr else 0) := by
    refine Finset.sum_le_sum fun lr _ => ?_
    by_cases hnd : ¬ Distinguishable (relabelGraph H lr) u v
    · have hcoll : ∀ k : K, ((eFun lr).1 k).1 = ((eFun lr).1 k).2 := by
        intro k
        by_contra hne_ab
        apply hnd
        have h1 : (relabelGraph H lr) (outSlot m u k.1 (ne_of_mem_extCommonOutNb_left k.2)) =
            some ((eFun lr).1 k).1 := by
          have hm : outSlot m u k.1 (ne_of_mem_extCommonOutNb_left k.2) ∈ edgeSet H :=
            hped.2 (k, false)
          simp only [relabelGraph, dite_eq_left hm]
          rfl
        have h2 : (relabelGraph H lr) (outSlot m v k.1 (ne_of_mem_extCommonOutNb_right k.2)) =
            some ((eFun lr).1 k).2 := by
          have hm : outSlot m v k.1 (ne_of_mem_extCommonOutNb_right k.2) ∈ edgeSet H :=
            hped.2 (k, true)
          simp only [relabelGraph, dite_eq_left hm]
          rfl
        exact distinguishable_of_outSlot_ne (relabelGraph H lr) huv
          (ne_of_mem_extCommonOutNb_left k.2) (ne_of_mem_extCommonOutNb_right k.2) h1 h2 hne_ab
      rw [ite_eq_left hnd, ite_eq_left hcoll]
    · rw [ite_eq_right hnd]
      split_ifs
      · exact relabelProb_nonneg H lr
      · exact le_rfl
  -- Step 2: Reindex via eFun and factor the product probability
  have hprod : ∀ lr : E → Fin q,
      relabelProb H lr =
        (∏ k : K, empDist H ((eFun lr).1 k).1 * empDist H ((eFun lr).1 k).2) *
        (∏ r : Rest, empDist H ((eFun lr).2 r)) := by
    intro lr
    unfold relabelProb
    rw [← Equiv.prod_comp eDom]
    rw [Fintype.prod_sum_type]
    congr 1
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    rfl
  have hstep2 :
      (∑ lr : E → Fin q,
        if ∀ k : K, ((eFun lr).1 k).1 = ((eFun lr).1 k).2 then
          relabelProb H lr else 0) =
      (collisionProb H) ^ (extCommonOutNb H u v).card := by
    have hreidx :
        (∑ lr : E → Fin q,
          if ∀ k : K, ((eFun lr).1 k).1 = ((eFun lr).1 k).2 then
            relabelProb H lr else 0) =
        ∑ pr : (K → Fin q × Fin q) × (Rest → Fin q),
          if ∀ k : K, (pr.1 k).1 = (pr.1 k).2 then
            (∏ k : K, empDist H (pr.1 k).1 * empDist H (pr.1 k).2) *
            (∏ r : Rest, empDist H (pr.2 r))
          else 0 := by
      rw [← Equiv.sum_comp eFun]
      refine Finset.sum_congr rfl fun lr _ => ?_
      rw [hprod lr]
    rw [hreidx, Fintype.sum_prod_type]
    have hrest : ∑ r : Rest → Fin q, ∏ x : Rest, empDist H (r x) = 1 := by
      rw [← Fintype.prod_sum]
      simp [sum_empDist H hne]
    calc ∑ p : K → Fin q × Fin q, ∑ r : Rest → Fin q,
            (if ∀ k : K, (p k).1 = (p k).2 then
              (∏ k : K, empDist H (p k).1 * empDist H (p k).2) *
              (∏ x : Rest, empDist H (r x))
             else 0)
        = ∑ p : K → Fin q × Fin q,
            (if ∀ k : K, (p k).1 = (p k).2 then
              (∏ k : K, empDist H (p k).1 * empDist H (p k).2) *
              (∑ r : Rest → Fin q, ∏ x : Rest, empDist H (r x))
             else 0) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs
          · rw [← Finset.mul_sum]
          · simp
      _ = ∑ p : K → Fin q × Fin q,
            (if ∀ k : K, (p k).1 = (p k).2 then
              ∏ k : K, empDist H (p k).1 * empDist H (p k).2
             else 0) := by
          simp [hrest]
      _ = ∑ p : K → Fin q × Fin q,
            ∏ k : K, (if (p k).1 = (p k).2 then
              empDist H (p k).1 * empDist H (p k).2 else 0) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h : ∀ k : K, (p k).1 = (p k).2
          · rw [ite_eq_left h]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [ite_eq_left (h k)]
          · rw [ite_eq_right h]
            push Not at h
            rcases h with ⟨k0, hk0⟩
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ k0) (ite_eq_right hk0)
      _ = ∏ k : K, ∑ ab : Fin q × Fin q,
            (if ab.1 = ab.2 then empDist H ab.1 * empDist H ab.2 else 0) :=
          (Fintype.prod_sum (fun (_ : K) (ab : Fin q × Fin q) =>
            if ab.1 = ab.2 then empDist H ab.1 * empDist H ab.2 else 0)).symm
      _ = ∏ _k : K, collisionProb H := by
          refine Finset.prod_congr rfl fun _ _ => ?_
          rw [Fintype.sum_prod_type]
          unfold collisionProb
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [sq]
      _ = (collisionProb H) ^ (extCommonOutNb H u v).card := by
          simp [K]
  exact hstep1.trans_eq hstep2

end

/-- **Proposition 1 (Deterministic Typical-Graph Criterion):**
If every pair has `≥ c_0` external common out-neighbors, every vertex has `≥ c_0` non-loop
out-neighbors, and every duplication has collision probability `≤ γ_0`, then for every `d`,
`⟨D(D_d(G))⟩ ≥ (n + 1) - C(n + 1, 2) * γ_0^{c_0}`. -/
theorem prop1_deterministic_typical {m : GraphModel} {n q : ℕ} (_hn : 2 ≤ n)
    (G : LGraph m n q) (c0 : ℕ) (hc0 : 1 ≤ c0) (γ0 : ℝ) (hγ0 : 0 < γ0) (hγ1 : γ0 < 1)
    (hT1 : ∀ u v : Fin n, u ≠ v → c0 ≤ (extCommonOutNb G u v).card)
    (hT2 : ∀ d : Fin n, c0 ≤ (nonLoopOutNb G d).card)
    (hT3 : ∀ d : Fin n, collisionProb (dupVertex G d) ≤ γ0) :
    ∀ d : Fin n, ((n + 1 : ℕ) : ℝ) - ((n + 1).choose 2 : ℝ) * γ0 ^ c0 ≤
      expectedD (dupVertex G d) := by
  classical
  intro d
  let G' := dupVertex G d
  have hL2 := lemma2_common_nb_and_disjoint G d
  -- Every distinct pair in G' has |C_{G'}(u, v)| ≥ c0
  have hC_ge : ∀ u v : Fin (n + 1), u ≠ v → c0 ≤ (extCommonOutNb G' u v).card := by
    intro u v huv
    revert huv
    refine Fin.lastCases ?_ (fun u' => ?_) u
    · refine Fin.lastCases ?_ (fun v' => ?_) v
      · intro huv; exact (huv rfl).elim
      · intro _
        have hsymm : extCommonOutNb G' (Fin.last n) v'.castSucc =
            extCommonOutNb G' v'.castSucc (Fin.last n) := by
          ext k
          simp only [mem_extCommonOutNb]
          tauto
        rw [hsymm]
        by_cases hvd : v' = d
        · subst hvd
          rw [hL2.2.2.1, Finset.card_map]
          exact hT2 v'
        · calc c0 ≤ (extCommonOutNb G v' d).card := hT1 v' d hvd
            _ = ((extCommonOutNb G v' d).map Fin.castSuccEmb).card := (Finset.card_map _).symm
            _ ≤ (extCommonOutNb G' v'.castSucc (Fin.last n)).card :=
                Finset.card_le_card (hL2.2.1 v' hvd)
    · refine Fin.lastCases ?_ (fun v' => ?_) v
      · intro _
        by_cases hud : u' = d
        · subst hud
          rw [hL2.2.2.1, Finset.card_map]
          exact hT2 u'
        · calc c0 ≤ (extCommonOutNb G u' d).card := hT1 u' d hud
            _ = ((extCommonOutNb G u' d).map Fin.castSuccEmb).card := (Finset.card_map _).symm
            _ ≤ (extCommonOutNb G' u'.castSucc (Fin.last n)).card :=
                Finset.card_le_card (hL2.2.1 u' hud)
      · intro huv
        have huv' : u' ≠ v' := fun h => huv (congrArg Fin.castSucc h)
        calc c0 ≤ (extCommonOutNb G u' v').card := hT1 u' v' huv'
          _ = ((extCommonOutNb G u' v').map Fin.castSuccEmb).card := (Finset.card_map _).symm
          _ ≤ (extCommonOutNb G' u'.castSucc v'.castSucc).card :=
              Finset.card_le_card (hL2.1 u' v' huv')
  -- E(G') is nonempty because |N^+_nl(d; G)| ≥ c0 ≥ 1
  have hne : (edgeSet G').Nonempty := by
    have hpos : 0 < (extCommonOutNb G' d.castSucc (Fin.last n)).card :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega))
        (hC_ge d.castSucc (Fin.last n) (Fin.castSucc_ne_last d))
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    have hped := hL2.2.2.2 d.castSucc (Fin.last n) (Fin.castSucc_ne_last d)
    exact ⟨edgePairMap G' d.castSucc (Fin.last n) (⟨k, hk⟩, false), hped.2 _⟩
  -- Unfold expectedD G'
  change ((n + 1 : ℕ) : ℝ) - ((n + 1).choose 2 : ℝ) * γ0 ^ c0 ≤ expectedD G'
  unfold expectedD
  rw [ite_eq_left hne]
  -- Apply Lemma 3 pointwise and sum with weights relabelProb G' lr
  have hpt : ∀ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
      relabelProb G' lr * (((n + 1 : ℕ) : ℝ) - ((indistPairs (relabelGraph G' lr)).card : ℝ)) ≤
      relabelProb G' lr * (Dnum (relabelGraph G' lr) : ℝ) := by
    intro lr
    refine mul_le_mul_of_nonneg_left ?_ (relabelProb_nonneg G' lr)
    have h3 : ((n + 1 : ℕ) : ℤ) - ((indistPairs (relabelGraph G' lr)).card : ℤ) ≤
        (Dnum (relabelGraph G' lr) : ℤ) :=
      lemma3_alteration_inequality (by omega) (relabelGraph G' lr)
    exact_mod_cast h3
  have hsum_alt :
      ((n + 1 : ℕ) : ℝ) -
        ∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
          relabelProb G' lr * ((indistPairs (relabelGraph G' lr)).card : ℝ) ≤
      ∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
        relabelProb G' lr * (Dnum (relabelGraph G' lr) : ℝ) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun lr _ => hpt lr
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_relabelProb G' hne,
      one_mul] at h1
    exact h1
  -- Exchange sums to express E[|F(G'_s)|] as sum over unordered non-diagonal pairs e
  have hexchange :
      ∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
        relabelProb G' lr * ((indistPairs (relabelGraph G' lr)).card : ℝ) =
      ∑ e : {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag},
        ∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
          if e ∈ indistPairs (relabelGraph G' lr) then relabelProb G' lr else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lr _ => ?_
    have hcard : ((indistPairs (relabelGraph G' lr)).card : ℝ) =
        ∑ e : {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag},
          if e ∈ indistPairs (relabelGraph G' lr) then (1 : ℝ) else 0 := by
      simp
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  -- Bound each pair's indistinguishability probability by γ0 ^ c0
  have hpair_le : ∀ e : {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag},
      (∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
        if e ∈ indistPairs (relabelGraph G' lr) then relabelProb G' lr else 0) ≤ γ0 ^ c0 := by
    intro e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
      have hrewrite :
          (∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
            if (⟨s(u, v), hs⟩ : {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}) ∈
                indistPairs (relabelGraph G' lr)
            then relabelProb G' lr else 0) =
          (∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
            if ¬ Distinguishable (relabelGraph G' lr) u v then relabelProb G' lr else 0) := by
        refine Finset.sum_congr rfl fun lr _ => ?_
        have hmem := mem_indistPairs_mk (relabelGraph G' lr) huv
        simp only [hmem]
      rw [hrewrite]
      have hγ_le : collisionProb G' ≤ γ0 := hT3 d
      have hγ_nn : 0 ≤ collisionProb G' := collisionProb_nonneg G'
      calc (∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
              if ¬ Distinguishable (relabelGraph G' lr) u v then relabelProb G' lr else 0)
          ≤ (collisionProb G') ^ (extCommonOutNb G' u v).card :=
              pair_indist_prob_le G' hne huv
        _ ≤ γ0 ^ (extCommonOutNb G' u v).card :=
              pow_le_pow_left₀ hγ_nn hγ_le _
        _ ≤ γ0 ^ c0 :=
              pow_le_pow_of_le_one (le_of_lt hγ0) (le_of_lt hγ1) (hC_ge u v huv)
  have htot :
      ∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
        relabelProb G' lr * ((indistPairs (relabelGraph G' lr)).card : ℝ) ≤
      ((n + 1).choose 2 : ℝ) * γ0 ^ c0 := by
    rw [hexchange]
    calc ∑ e : {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag},
            ∑ lr : {e : Slot m (n + 1) // e ∈ edgeSet G'} → Fin q,
              (if e ∈ indistPairs (relabelGraph G' lr) then relabelProb G' lr else 0)
        ≤ ∑ _e : {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}, γ0 ^ c0 :=
            Finset.sum_le_sum fun e _ => hpair_le e
      _ = (Fintype.card {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag} : ℝ) * γ0 ^ c0 := by
            simp
      _ = ((n + 1).choose 2 : ℝ) * γ0 ^ c0 := by
            rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  linarith

/-- Consequence of Proposition 1: if `C(n + 1, 2) * γ0^c0 < 1`, then `G ∈ U_n^pt`. -/
theorem prop1_inUnPt {m : GraphModel} {n q : ℕ} (hn : 2 ≤ n)
    (G : LGraph m n q) (c0 : ℕ) (hc0 : 1 ≤ c0) (γ0 : ℝ) (hγ0 : 0 < γ0) (hγ1 : γ0 < 1)
    (hT1 : ∀ u v : Fin n, u ≠ v → c0 ≤ (extCommonOutNb G u v).card)
    (hT2 : ∀ d : Fin n, c0 ≤ (nonLoopOutNb G d).card)
    (hT3 : ∀ d : Fin n, collisionProb (dupVertex G d) ≤ γ0)
    (hcrit : ((n + 1).choose 2 : ℝ) * γ0 ^ c0 < 1) :
    inUnPt G := by
  intro d
  have hlb := prop1_deterministic_typical hn G c0 hc0 γ0 hγ0 hγ1 hT1 hT2 hT3 d
  have hub := expectedD_le_card (by omega : 1 ≤ n) G
  refine ⟨?_, hub⟩
  push_cast at hlb
  linarith

end CrawfordKahrlGedeon
