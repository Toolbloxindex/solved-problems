module

public import DairykoEntropy.ForestMatching

@[expose] public section

/-!
# Generalized Tree Shift (GTS) and Csikvari's Subdivision Matching Monotonicity

Formalizes the Generalized Tree Shift (GTS) along a bare path and proves from scratch:

1. `PathGluedPair`: abstract decomposition of two graphs `H = H_A ⊔ H_P ⊔ H_B` and
   `H' = H_A ⊔ H_P ⊔ swap_{x,y}(H_B)` sharing a bare path `q : Fin (s + 1) → W` (`s >= 1`).
2. `matchingCount_pathGlued_le` & `matchingCount_pathGlued_two_lt`: direct explicit
   combinatorial injection `kMatchings H' k ↪ kMatchings H k` (using path-reversal on `H_P`
   when `M'_B` covers `x`), proving `m(H', k) <= m(H, k)` for all `k` and strictly
   `m(H', 2) < m(H, 2)` whenever both `H_A` at `x` and `H_B` at `y` are nonempty.
3. `BarePath`, `gtsGraph`, `gtsGraph_isTree`: concrete GTS on a tree `T` on `Fin n` along a
   bare path `p : Fin (r + 1) → Fin n` (`r >= 1`), preserving tree structure.
4. `subdiv_gts_pathGluedPair`: explicit realization of `(subdivGraph T, subdivGraph (gtsGraph T p))`
   as a `PathGluedPair` with even path length `s = 2 * r`, shared by both Conjecture 1.3
   (`TreeExtremal.lean`) and Theorem 2 (`SubdivisionWalks.lean`).
5. `lapCoeff_gts_le` & `lapCoeff_gts_two_lt`: strict GTS monotonicity of unsigned Laplacian
   coefficients `lapCoeff T' k <= lapCoeff T k` (`k < n`) and `lapCoeff T' 2 < lapCoeff T 2`.
-/

namespace DairykoEntropy

open scoped BigOperators
open SimpleGraph Finset

/-! ## Section 1: Abstract `PathGluedPair` and Csikvari's Direct Matching Injection -/

/-- Two simple graphs `H` and `H'` on a finite vertex set `W` forming a path-glued GTS pair:
- `W` is covered by `V_A, V_P, V_B` with `V_A ∩ V_P = {x}`, `V_B ∩ V_P = {y}`, `V_A ∩ V_B = ∅`,
  where `V_P = Set.range q` for an injective bare path `q : Fin (s + 1) → W` (`s >= 1`),
  `x = q 0`, `y = q s`.
- `H` is the edge-disjoint union `H_A ⊔ H_P ⊔ H_B`.
- `H'` is `H_A ⊔ H_P ⊔ H_B'`, where `H_B'` is `H_B` conjugated by `Equiv.swap x y`. -/
structure PathGluedPair (W : Type*) [Fintype W] [DecidableEq W] where
  s : ℕ
  hs : 1 ≤ s
  q : Fin (s + 1) → W
  hq_inj : Function.Injective q
  V_A : Finset W
  V_B : Finset W
  H_A : SimpleGraph W
  H_B : SimpleGraph W
  [decA : DecidableRel H_A.Adj]
  [decB : DecidableRel H_B.Adj]
  hx_mem_A : q 0 ∈ V_A
  hy_mem_B : q ⟨s, Nat.lt_succ_self s⟩ ∈ V_B
  hAB_disj : Disjoint V_A V_B
  hAP_inter : ∀ i : Fin (s + 1), q i ∈ V_A → i = 0
  hBP_inter : ∀ i : Fin (s + 1), q i ∈ V_B → i = ⟨s, Nat.lt_succ_self s⟩
  hA_supp : ∀ a b, H_A.Adj a b → a ∈ V_A ∧ b ∈ V_A
  hB_supp : ∀ a b, H_B.Adj a b → a ∈ V_B ∧ b ∈ V_B

attribute [instance] PathGluedPair.decA PathGluedPair.decB

namespace PathGluedPair

variable {W : Type*} [Fintype W] [DecidableEq W] (P : PathGluedPair W)

/-- Left endpoint `x = q 0`. -/
def x : W := P.q 0

/-- Right endpoint `y = q s`. -/
def y : W := P.q ⟨P.s, Nat.lt_succ_self P.s⟩

lemma x_ne_y : P.x ≠ P.y := fun h => by
  have := P.hq_inj h
  have hv := congrArg Fin.val this
  dsimp at hv; have := P.hs; omega

/-- Path graph `H_P` on `W` consisting of the `s` edges `{q i, q (i+1)}`. -/
def H_P : SimpleGraph W where
  Adj a b := ∃ i : Fin P.s, (a = P.q i.castSucc ∧ b = P.q i.succ) ∨ (a = P.q i.succ ∧ b = P.q i.castSucc)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, by tauto⟩⟩
  loopless := ⟨fun a ⟨i, h⟩ => by
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · have := congrArg Fin.val (P.hq_inj h2); simp at this
    · have := congrArg Fin.val (P.hq_inj h2); simp at this⟩

instance : DecidableRel P.H_P.Adj := by intro a b; unfold H_P; infer_instance

/-- Shifted `B`-component `H_B'` obtained by swapping `x` and `y` in `H_B`. -/
def H_B' : SimpleGraph W :=
  P.H_B.comap (Equiv.swap P.x P.y)

instance : DecidableRel P.H_B'.Adj := by intro a b; unfold H_B'; infer_instance

/-- Pre-shift graph `H = H_A ⊔ H_P ⊔ H_B`. -/
def H : SimpleGraph W := P.H_A ⊔ P.H_P ⊔ P.H_B

/-- Post-shift graph `H' = H_A ⊔ H_P ⊔ H_B'`. -/
def H' : SimpleGraph W := P.H_A ⊔ P.H_P ⊔ P.H_B'

instance : DecidableRel P.H.Adj := by intro a b; unfold H; infer_instance
instance : DecidableRel P.H'.Adj := by intro a b; unfold H'; infer_instance

/-- Involution on `W` reversing the bare path `q i ↦ q (s - i)` and fixing all other vertices. -/
noncomputable def pathRev : Equiv.Perm W :=
  { toFun := fun w => if h : ∃ i : Fin (P.s + 1), P.q i = w then
        P.q (Fin.rev (Classical.choose h)) else w
    invFun := fun w => if h : ∃ i : Fin (P.s + 1), P.q i = w then
        P.q (Fin.rev (Classical.choose h)) else w
    left_inv := fun w => by
      dsimp only
      by_cases h : ∃ i : Fin (P.s + 1), P.q i = w
      · rw [dite_eq_left h]
        set i := Classical.choose h
        have hi : P.q i = w := Classical.choose_spec h
        have h' : ∃ j : Fin (P.s + 1), P.q j = P.q (Fin.rev i) := ⟨Fin.rev i, rfl⟩
        rw [dite_eq_left h']
        have hch : Classical.choose h' = Fin.rev i := P.hq_inj (Classical.choose_spec h')
        rw [hch, Fin.rev_rev, hi]
      · rw [dite_eq_right h, dite_eq_right h]
    right_inv := fun w => by
      dsimp only
      by_cases h : ∃ i : Fin (P.s + 1), P.q i = w
      · rw [dite_eq_left h]
        set i := Classical.choose h
        have hi : P.q i = w := Classical.choose_spec h
        have h' : ∃ j : Fin (P.s + 1), P.q j = P.q (Fin.rev i) := ⟨Fin.rev i, rfl⟩
        rw [dite_eq_left h']
        have hch : Classical.choose h' = Fin.rev i := P.hq_inj (Classical.choose_spec h')
        rw [hch, Fin.rev_rev, hi]
      · rw [dite_eq_right h, dite_eq_right h] }

lemma pathRev_q (i : Fin (P.s + 1)) : P.pathRev (P.q i) = P.q (Fin.rev i) := by
  change (if h : ∃ j, P.q j = P.q i then P.q (Fin.rev (Classical.choose h)) else P.q i) = _
  have hex : ∃ j : Fin (P.s + 1), P.q j = P.q i := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  congr 2
  exact P.hq_inj (Classical.choose_spec hex)

lemma pathRev_x : P.pathRev P.x = P.y := by
  unfold x y
  rw [P.pathRev_q 0]
  congr 1

lemma pathRev_y : P.pathRev P.y = P.x := by
  unfold x y
  rw [P.pathRev_q]
  congr 1; apply Fin.ext; simp

lemma pathRev_involutive (w : W) : P.pathRev (P.pathRev w) = w :=
  P.pathRev.left_inv w

lemma pathRev_adj_H_P {a b : W} (hab : P.H_P.Adj a b) : P.H_P.Adj (P.pathRev a) (P.pathRev b) := by
  rcases hab with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨Fin.rev i, Or.inr ⟨?_, ?_⟩⟩
    · rw [P.pathRev_q]; congr 1; apply Fin.ext; simp; omega
    · rw [P.pathRev_q]; congr 1; apply Fin.ext; simp
  · refine ⟨Fin.rev i, Or.inl ⟨?_, ?_⟩⟩
    · rw [P.pathRev_q]; congr 1; apply Fin.ext; simp
    · rw [P.pathRev_q]; congr 1; apply Fin.ext; simp; omega

lemma pathRev_mem_range_iff {w : W} : (∃ i, P.q i = P.pathRev w) ↔ (∃ i, P.q i = w) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨Fin.rev i, ?_⟩
    rw [← P.pathRev_q i, hi, P.pathRev_involutive]
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.rev i, (P.pathRev_q i).symm⟩

/-- Every edge of `H_B'` has endpoints in `(V_B \ {y}) ∪ {x}` and does NOT contain `y`. -/
lemma H_B'_supp {a b : W} (hab : P.H_B'.Adj a b) :
    (a ∈ P.V_B ∧ a ≠ P.y ∨ a = P.x) ∧ (b ∈ P.V_B ∧ b ≠ P.y ∨ b = P.x) := by
  have h1 : P.H_B.Adj (Equiv.swap P.x P.y a) (Equiv.swap P.x P.y b) := hab
  obtain ⟨ha, hb⟩ := P.hB_supp _ _ h1
  have hmem : ∀ w : W, Equiv.swap P.x P.y w ∈ P.V_B → (w ∈ P.V_B ∧ w ≠ P.y) ∨ w = P.x := by
    intro w hw
    by_cases hwx : w = P.x
    · exact Or.inr hwx
    · by_cases hwy : w = P.y
      · subst hwy
        rw [Equiv.swap_apply_right] at hw
        exact False.elim (Finset.disjoint_left.mp P.hAB_disj P.hx_mem_A hw)
      · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy] at hw
        exact Or.inl ⟨hw, hwy⟩
  exact ⟨hmem a ha, hmem b hb⟩

lemma H_B'_not_adj_y {a b : W} (hab : P.H_B'.Adj a b) : a ≠ P.y ∧ b ≠ P.y := by
  obtain ⟨ha, hb⟩ := P.H_B'_supp hab
  constructor
  · rcases ha with ⟨_, h⟩ | rfl; exact h; exact P.x_ne_y
  · rcases hb with ⟨_, h⟩ | rfl; exact h; exact P.x_ne_y

/-- Edge-disjointness of `H_A`, `H_P`, `H_B` and of `H_A`, `H_P`, `H_B'`. -/
lemma edge_disjoint_AP {a b : W} (hA : P.H_A.Adj a b) (hP : P.H_P.Adj a b) : False := by
  obtain ⟨ha, hb⟩ := P.hA_supp a b hA
  rcases hP with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h1 := P.hAP_inter i.castSucc ha
    have h2 := P.hAP_inter i.succ hb
    have := congrArg Fin.val h2; simp at this
  · have h1 := P.hAP_inter i.succ ha
    have := congrArg Fin.val h1; simp at this

lemma edge_disjoint_AB {a b : W} (hA : P.H_A.Adj a b) (hB : P.H_B.Adj a b) : False := by
  obtain ⟨ha, _⟩ := P.hA_supp a b hA
  obtain ⟨hb, _⟩ := P.hB_supp a b hB
  exact Finset.disjoint_left.mp P.hAB_disj ha hb

lemma edge_disjoint_PB {a b : W} (hP : P.H_P.Adj a b) (hB : P.H_B.Adj a b) : False := by
  obtain ⟨ha, hb⟩ := P.hB_supp a b hB
  rcases hP with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h1 := P.hBP_inter i.castSucc ha
    have hv := congrArg Fin.val h1; dsimp at hv; have := i.isLt; omega
  · have h2 := P.hBP_inter i.castSucc hb
    have hv := congrArg Fin.val h2; dsimp at hv; have := i.isLt; omega

lemma edge_disjoint_AB' {a b : W} (hA : P.H_A.Adj a b) (hB' : P.H_B'.Adj a b) : False := by
  obtain ⟨haA, hbA⟩ := P.hA_supp a b hA
  obtain ⟨haB, hbB⟩ := P.H_B'_supp hB'
  have ha_x : a = P.x := by
    rcases haB with ⟨ha', _⟩ | rfl
    · exact False.elim (Finset.disjoint_left.mp P.hAB_disj haA ha')
    · rfl
  have hb_x : b = P.x := by
    rcases hbB with ⟨hb', _⟩ | rfl
    · exact False.elim (Finset.disjoint_left.mp P.hAB_disj hbA hb')
    · rfl
  exact P.H_A.ne_of_adj hA (ha_x.trans hb_x.symm)

lemma edge_disjoint_PB' {a b : W} (hP : P.H_P.Adj a b) (hB' : P.H_B'.Adj a b) : False := by
  obtain ⟨haB, hbB⟩ := P.H_B'_supp hB'
  have hno_VB : ∀ i : Fin (P.s + 1), P.q i ∈ P.V_B → P.q i ≠ P.y → False := fun i h1 h2 =>
    h2 (by rw [P.hBP_inter i h1]; rfl)
  rcases hP with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases hbB with ⟨hb1, hb2⟩ | hb_x
    · exact hno_VB i.succ hb1 hb2
    · have := congrArg Fin.val (P.hq_inj hb_x); simp at this
  · rcases haB with ⟨ha1, ha2⟩ | ha_x
    · exact hno_VB i.succ ha1 ha2
    · have := congrArg Fin.val (P.hq_inj ha_x); simp at this

/-- **Csikvari's Matching Injection**: For every `k : ℕ`, `matchingCount P.H' k ≤ matchingCount P.H k`,
and if `H_A` has an edge at `x` and `H_B` has an edge at `y`, then strictly
`matchingCount P.H' 2 < matchingCount P.H 2`. -/
theorem matchingCount_le_and_two_lt :
    (∀ k : ℕ, matchingCount P.H' k ≤ matchingCount P.H k) ∧
    ((∃ uA, P.H_A.Adj P.x uA) → (∃ uB, P.H_B.Adj P.y uB) →
      matchingCount P.H' 2 < matchingCount P.H 2) := by
  let swapE : Sym2 W → Sym2 W := Sym2.map (Equiv.swap P.x P.y)
  let revE : Sym2 W → Sym2 W := Sym2.map P.pathRev
  have hswap_invol : ∀ e, swapE (swapE e) = e := fun e => by
    induction e using Sym2.ind with | _ a b => simp [swapE]
  have hrev_invol : ∀ e, revE (revE e) = e := fun e => by
    induction e using Sym2.ind with | _ a b => simp [revE, P.pathRev_involutive]
  have hswap_inj : Function.Injective swapE := Sym2.map.injective (Equiv.swap P.x P.y).injective
  have hrev_inj : Function.Injective revE := Sym2.map.injective P.pathRev.injective
  -- Map Φ on a matching M' of H':
  -- If some e ∈ M' lies in H_B' and contains x, send:
  --   e ∈ H_A -> e,  e ∈ H_P -> revE e,  e ∈ H_B' -> swapE e.
  -- Otherwise (no e ∈ M' in H_B' contains x), keep M' unchanged (every e ∈ M' ∩ H_B' is ALREADY in H_B!).
  let hasBx (M' : Finset (Sym2 W)) : Prop := ∃ e ∈ M', e ∈ P.H_B'.edgeFinset ∧ P.x ∈ e
  let _ : DecidablePred hasBx := fun M' => by unfold hasBx; infer_instance
  let mapEdge (e : Sym2 W) : Sym2 W :=
    if e ∈ P.H_P.edgeFinset then revE e
    else if e ∈ P.H_B'.edgeFinset then swapE e
    else e
  let Φ (M' : Finset (Sym2 W)) : Finset (Sym2 W) :=
    if hasBx M' then M'.image mapEdge else M'
  -- Helper: edge classification for H' and H
  have hH'_edges : ∀ e ∈ P.H'.edgeFinset,
      e ∈ P.H_A.edgeFinset ∨ e ∈ P.H_P.edgeFinset ∨ e ∈ P.H_B'.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with (hA | hP) | hB'
      · exact Or.inl (SimpleGraph.mem_edgeFinset.mpr hA)
      · exact Or.inr (Or.inl (SimpleGraph.mem_edgeFinset.mpr hP))
      · exact Or.inr (Or.inr (SimpleGraph.mem_edgeFinset.mpr hB'))
  have hswap_B'_to_B : ∀ e, e ∈ P.H_B'.edgeFinset ↔ swapE e ∈ P.H_B.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [swapE, Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rfl
  have hrev_P : ∀ e, e ∈ P.H_P.edgeFinset ↔ revE e ∈ P.H_P.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [revE, Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · exact P.pathRev_adj_H_P
      · intro h; simpa [P.pathRev_involutive] using P.pathRev_adj_H_P h
  have hB'_fix_of_not_x : ∀ e ∈ P.H_B'.edgeFinset, P.x ∉ e → swapE e = e := by
    intro e he hnx
    induction e using Sym2.ind with
    | _ a b =>
      have hab : P.H_B'.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      have ⟨hay, hby⟩ := P.H_B'_not_adj_y hab
      have hax : a ≠ P.x := fun h => hnx (by simp [h])
      have hbx : b ≠ P.x := fun h => hnx (by simp [h])
      simp [swapE, Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_of_ne_of_ne hbx hby]
  have hdisj_AP_e : ∀ e, e ∈ P.H_A.edgeFinset → e ∉ P.H_P.edgeFinset := by
    intro e hA hP
    induction e using Sym2.ind with
    | _ a b => exact P.edge_disjoint_AP (SimpleGraph.mem_edgeFinset.mp hA) (SimpleGraph.mem_edgeFinset.mp hP)
  have hdisj_AB'_e : ∀ e, e ∈ P.H_A.edgeFinset → e ∉ P.H_B'.edgeFinset := by
    intro e hA hB'
    induction e using Sym2.ind with
    | _ a b => exact P.edge_disjoint_AB' (SimpleGraph.mem_edgeFinset.mp hA) (SimpleGraph.mem_edgeFinset.mp hB')
  have hdisj_PB'_e : ∀ e, e ∈ P.H_P.edgeFinset → e ∉ P.H_B'.edgeFinset := by
    intro e hP hB'
    induction e using Sym2.ind with
    | _ a b => exact P.edge_disjoint_PB' (SimpleGraph.mem_edgeFinset.mp hP) (SimpleGraph.mem_edgeFinset.mp hB')
  have hdisj_AB_e : ∀ e, e ∈ P.H_A.edgeFinset → e ∉ P.H_B.edgeFinset := by
    intro e hA hB
    induction e using Sym2.ind with
    | _ a b => exact P.edge_disjoint_AB (SimpleGraph.mem_edgeFinset.mp hA) (SimpleGraph.mem_edgeFinset.mp hB)
  have hdisj_PB_e : ∀ e, e ∈ P.H_P.edgeFinset → e ∉ P.H_B.edgeFinset := by
    intro e hP hB
    induction e using Sym2.ind with
    | _ a b => exact P.edge_disjoint_PB (SimpleGraph.mem_edgeFinset.mp hP) (SimpleGraph.mem_edgeFinset.mp hB)
  -- Vertex support helpers
  have hA_verts : ∀ e ∈ P.H_A.edgeFinset, ∀ w ∈ e, w ∈ P.V_A := by
    intro e he w hw
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb⟩ := P.hA_supp a b (SimpleGraph.mem_edgeFinset.mp he)
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  have hB_verts : ∀ e ∈ P.H_B.edgeFinset, ∀ w ∈ e, w ∈ P.V_B := by
    intro e he w hw
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb⟩ := P.hB_supp a b (SimpleGraph.mem_edgeFinset.mp he)
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  have hP_verts : ∀ e ∈ P.H_P.edgeFinset, ∀ w ∈ e, ∃ i, P.q i = w := by
    intro e he w hw
    induction e using Sym2.ind with
    | _ a b =>
      rcases SimpleGraph.mem_edgeFinset.mp he with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      · rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  -- Check Φ maps kMatchings H' k into kMatchings H k!
  have hΦ_mem : ∀ k M', M' ∈ kMatchings P.H' k → Φ M' ∈ kMatchings P.H k := by
    intro k M' hM'
    rw [mem_kMatchings_iff] at hM' ⊢
    rcases hM' with ⟨⟨hsub, hdisj⟩, hcard⟩
    by_cases hbx : hasBx M'
    · -- Case 2: some e₀ ∈ M' ∩ H_B' covers x!
      rcases hbx with ⟨e₀, he₀M, he₀B', hx_e₀⟩
      have hΦ_eq : Φ M' = M'.image mapEdge := ite_eq_left ⟨e₀, he₀M, he₀B', hx_e₀⟩
      rw [hΦ_eq]
      -- In M', NO edge in H_A or H_P can contain x (since e₀ ∈ H_B' contains x and M' is a matching)!
      have hno_x_AP : ∀ e ∈ M', (e ∈ P.H_A.edgeFinset ∨ e ∈ P.H_P.edgeFinset) → P.x ∉ e := by
        intro e he hAP hx_e
        have hne : e ≠ e₀ := by
          intro h; subst h
          rcases hAP with hA | hP
          · exact hdisj_AB'_e e hA he₀B'
          · exact hdisj_PB'_e e hP he₀B'
        exact hdisj e he e₀ he₀M hne P.x ⟨hx_e, hx_e₀⟩
      -- mapEdge is injective on M'
      have hmap_inj : Set.InjOn mapEdge (M' : Set (Sym2 W)) := by
        intro e₁ he₁ e₂ he₂ heq
        rcases hH'_edges e₁ (hsub he₁) with hA₁ | hP₁ | hB₁ <;>
        rcases hH'_edges e₂ (hsub he₂) with hA₂ | hP₂ | hB₂
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e e₁ hA₁), ite_eq_right (hdisj_AB'_e e₁ hA₁),
            ite_eq_right (hdisj_AP_e e₂ hA₂), ite_eq_right (hdisj_AB'_e e₂ hA₂)] at heq
          exact heq
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e e₁ hA₁), ite_eq_right (hdisj_AB'_e e₁ hA₁),
            ite_eq_left hP₂] at heq
          exact False.elim (hdisj_AP_e e₁ hA₁ (heq ▸ (hrev_P e₂).mp hP₂))
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e e₁ hA₁), ite_eq_right (hdisj_AB'_e e₁ hA₁),
            ite_eq_right (fun h => hdisj_PB'_e e₂ h hB₂), ite_eq_left hB₂] at heq
          exact False.elim (hdisj_AB_e e₁ hA₁ (heq ▸ (hswap_B'_to_B e₂).mp hB₂))
        · simp only [mapEdge, ite_eq_left hP₁, ite_eq_right (hdisj_AP_e e₂ hA₂),
            ite_eq_right (hdisj_AB'_e e₂ hA₂)] at heq
          exact False.elim (hdisj_AP_e e₂ hA₂ (heq.symm ▸ (hrev_P e₁).mp hP₁))
        · simp only [mapEdge, ite_eq_left hP₁, ite_eq_left hP₂] at heq
          exact hrev_inj heq
        · simp only [mapEdge, ite_eq_left hP₁, ite_eq_right (fun h => hdisj_PB'_e e₂ h hB₂),
            ite_eq_left hB₂] at heq
          exact False.elim (hdisj_PB_e (revE e₁) ((hrev_P e₁).mp hP₁) (heq ▸ (hswap_B'_to_B e₂).mp hB₂))
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e e₁ h hB₁), ite_eq_left hB₁,
            ite_eq_right (hdisj_AP_e e₂ hA₂), ite_eq_right (hdisj_AB'_e e₂ hA₂)] at heq
          exact False.elim (hdisj_AB_e e₂ hA₂ (heq.symm ▸ (hswap_B'_to_B e₁).mp hB₁))
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e e₁ h hB₁), ite_eq_left hB₁,
            ite_eq_left hP₂] at heq
          exact False.elim (hdisj_PB_e (revE e₂) ((hrev_P e₂).mp hP₂) (heq.symm ▸ (hswap_B'_to_B e₁).mp hB₁))
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e e₁ h hB₁), ite_eq_left hB₁,
            ite_eq_right (fun h => hdisj_PB'_e e₂ h hB₂), ite_eq_left hB₂] at heq
          exact hswap_inj heq
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
        rcases hH'_edges e (hsub he) with hA | hP | hB'
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e e hA), ite_eq_right (hdisj_AB'_e e hA)]
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hA ⊢
            exact Or.inl (Or.inl hA)
        · simp only [mapEdge, ite_eq_left hP]
          have hP' := (hrev_P e).mp hP
          generalize revE e = e' at hP' ⊢
          induction e' using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hP' ⊢
            exact Or.inl (Or.inr hP')
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e e h hB'), ite_eq_left hB']
          have hB := (hswap_B'_to_B e).mp hB'
          generalize swapE e = e' at hB ⊢
          induction e' using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hB ⊢
            exact Or.inr hB
      · intro x₁ hx₁ x₂ hx₂ hne w ⟨hw₁, hw₂⟩
        rcases Finset.mem_image.mp hx₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨e₂, he₂, rfl⟩
        have he_ne : e₁ ≠ e₂ := fun h => hne (by rw [h])
        -- Classify e₁, e₂ into A, P, B':
        rcases hH'_edges e₁ (hsub he₁) with hA₁ | hP₁ | hB₁ <;>
        rcases hH'_edges e₂ (hsub he₂) with hA₂ | hP₂ | hB₂
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e _ hA₁), ite_eq_right (hdisj_AB'_e _ hA₁),
            ite_eq_right (hdisj_AP_e _ hA₂), ite_eq_right (hdisj_AB'_e _ hA₂)] at hw₁ hw₂
          exact hdisj e₁ he₁ e₂ he₂ he_ne w ⟨hw₁, hw₂⟩
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e _ hA₁), ite_eq_right (hdisj_AB'_e _ hA₁),
            ite_eq_left hP₂] at hw₁ hw₂
          have hwA : w ∈ P.V_A := hA_verts e₁ hA₁ w hw₁
          have ⟨i, hi⟩ := hP_verts (revE e₂) ((hrev_P e₂).mp hP₂) w hw₂
          have hi0 : i = 0 := P.hAP_inter i (hi ▸ hwA)
          subst hi0
          have hwx : w = P.x := hi.symm
          exact hno_x_AP e₁ he₁ (Or.inl hA₁) (hwx ▸ hw₁)
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e _ hA₁), ite_eq_right (hdisj_AB'_e _ hA₁),
            ite_eq_right (fun h => hdisj_PB'_e _ h hB₂), ite_eq_left hB₂] at hw₁ hw₂
          exact Finset.disjoint_left.mp P.hAB_disj (hA_verts e₁ hA₁ w hw₁)
            (hB_verts (swapE e₂) ((hswap_B'_to_B e₂).mp hB₂) w hw₂)
        · simp only [mapEdge, ite_eq_left hP₁, ite_eq_right (hdisj_AP_e _ hA₂),
            ite_eq_right (hdisj_AB'_e _ hA₂)] at hw₁ hw₂
          have hwA : w ∈ P.V_A := hA_verts e₂ hA₂ w hw₂
          have ⟨i, hi⟩ := hP_verts (revE e₁) ((hrev_P e₁).mp hP₁) w hw₁
          have hi0 : i = 0 := P.hAP_inter i (hi ▸ hwA)
          subst hi0
          have hwx : w = P.x := hi.symm
          exact hno_x_AP e₂ he₂ (Or.inl hA₂) (hwx ▸ hw₂)
        · simp only [mapEdge, ite_eq_left hP₁, ite_eq_left hP₂] at hw₁ hw₂
          rcases Sym2.mem_map.mp hw₁ with ⟨w₁, hw₁', h1⟩
          rcases Sym2.mem_map.mp hw₂ with ⟨w₂, hw₂', h2⟩
          have hw_eq : w₁ = w₂ := P.pathRev.injective (h1.trans h2.symm)
          subst hw_eq
          exact hdisj e₁ he₁ e₂ he₂ he_ne w₁ ⟨hw₁', hw₂'⟩
        · simp only [mapEdge, ite_eq_left hP₁, ite_eq_right (fun h => hdisj_PB'_e _ h hB₂),
            ite_eq_left hB₂] at hw₁ hw₂
          have hwB : w ∈ P.V_B := hB_verts (swapE e₂) ((hswap_B'_to_B e₂).mp hB₂) w hw₂
          have ⟨i, hi⟩ := hP_verts (revE e₁) ((hrev_P e₁).mp hP₁) w hw₁
          have his : i = ⟨P.s, Nat.lt_succ_self P.s⟩ := P.hBP_inter i (hi ▸ hwB)
          subst his
          have hwy : w = P.y := hi.symm
          rcases Sym2.mem_map.mp (hwy ▸ hw₁) with ⟨w₁, hw₁', h1⟩
          have hw1x : w₁ = P.x := P.pathRev.injective (h1.trans P.pathRev_x.symm)
          exact hno_x_AP e₁ he₁ (Or.inr hP₁) (hw1x ▸ hw₁')
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e _ h hB₁), ite_eq_left hB₁,
            ite_eq_right (hdisj_AP_e _ hA₂), ite_eq_right (hdisj_AB'_e _ hA₂)] at hw₁ hw₂
          exact Finset.disjoint_left.mp P.hAB_disj (hA_verts e₂ hA₂ w hw₂)
            (hB_verts (swapE e₁) ((hswap_B'_to_B e₁).mp hB₁) w hw₁)
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e _ h hB₁), ite_eq_left hB₁,
            ite_eq_left hP₂] at hw₁ hw₂
          have hwB : w ∈ P.V_B := hB_verts (swapE e₁) ((hswap_B'_to_B e₁).mp hB₁) w hw₁
          have ⟨i, hi⟩ := hP_verts (revE e₂) ((hrev_P e₂).mp hP₂) w hw₂
          have his : i = ⟨P.s, Nat.lt_succ_self P.s⟩ := P.hBP_inter i (hi ▸ hwB)
          subst his
          have hwy : w = P.y := hi.symm
          rcases Sym2.mem_map.mp (hwy ▸ hw₂) with ⟨w₂, hw₂', h2⟩
          have hw2x : w₂ = P.x := P.pathRev.injective (h2.trans P.pathRev_x.symm)
          exact hno_x_AP e₂ he₂ (Or.inr hP₂) (hw2x ▸ hw₂')
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e _ h hB₁), ite_eq_left hB₁,
            ite_eq_right (fun h => hdisj_PB'_e _ h hB₂), ite_eq_left hB₂] at hw₁ hw₂
          rcases Sym2.mem_map.mp hw₁ with ⟨w₁, hw₁', h1⟩
          rcases Sym2.mem_map.mp hw₂ with ⟨w₂, hw₂', h2⟩
          have hw_eq : w₁ = w₂ := (Equiv.swap P.x P.y).injective (h1.trans h2.symm)
          subst hw_eq
          exact hdisj e₁ he₁ e₂ he₂ he_ne w₁ ⟨hw₁', hw₂'⟩
      · rw [Finset.card_image_of_injOn hmap_inj, hcard]
    · -- Case 1: no edge of M' ∩ H_B' contains x -> M' is ALREADY a k-matching of H!
      have hΦ_eq : Φ M' = M' := ite_eq_right hbx
      rw [hΦ_eq]
      refine ⟨⟨?_, hdisj⟩, hcard⟩
      intro e he
      rcases hH'_edges e (hsub he) with hA | hP | hB'
      · induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hA ⊢
          exact Or.inl (Or.inl hA)
      · induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hP ⊢
          exact Or.inl (Or.inr hP)
      · have hnx : P.x ∉ e := fun hx => hbx ⟨e, he, hB', hx⟩
        have he_B : e ∈ P.H_B.edgeFinset := by
          rw [← hB'_fix_of_not_x e hB' hnx]
          exact (hswap_B'_to_B e).mp hB'
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_B ⊢
          exact Or.inr he_B
  -- Check Φ is injective on kMatchings H' k!
  have hΦ_inj : ∀ k, Set.InjOn Φ (kMatchings P.H' k : Set (Finset (Sym2 W))) := by
    intro k M₁ hM₁ M₂ hM₂ heq
    have hsub₁ : M₁ ⊆ P.H'.edgeFinset := ((mem_kMatchings_iff _ _ _).mp hM₁).1.1
    have hsub₂ : M₂ ⊆ P.H'.edgeFinset := ((mem_kMatchings_iff _ _ _).mp hM₂).1.1
    -- Key invariant: hasBx M' ↔ ∃ e ∈ Φ M', e ∈ H_B.edgeFinset ∧ y ∈ e!
    have hinv_y : ∀ M', M' ⊆ P.H'.edgeFinset →
        (hasBx M' ↔ ∃ e ∈ Φ M', e ∈ P.H_B.edgeFinset ∧ P.y ∈ e) := by
      intro M' hsub'
      constructor
      · rintro ⟨e₀, he₀, he₀B', hx₀⟩
        refine ⟨swapE e₀, ?_, (hswap_B'_to_B e₀).mp he₀B', ?_⟩
        · rw [show Φ M' = M'.image mapEdge from ite_eq_left ⟨e₀, he₀, he₀B', hx₀⟩]
          refine Finset.mem_image.mpr ⟨e₀, he₀, ?_⟩
          simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e e₀ h he₀B'), ite_eq_left he₀B']
        · exact Sym2.mem_map.mpr ⟨P.x, hx₀, Equiv.swap_apply_left P.x P.y⟩
      · rintro ⟨e, heΦ, heB, hy_e⟩
        by_contra hnbx
        rw [show Φ M' = M' from ite_eq_right hnbx] at heΦ
        rcases hH'_edges e (hsub' heΦ) with hA | hP | hB'
        · exact hdisj_AB_e e hA heB
        · exact hdisj_PB_e e hP heB
        · induction e using Sym2.ind with
          | _ a b =>
            have ⟨hay, hby⟩ := P.H_B'_not_adj_y (SimpleGraph.mem_edgeFinset.mp hB')
            rcases Sym2.mem_iff.mp hy_e with rfl | rfl
            · exact hay rfl
            · exact hby rfl
    have hbx_iff : hasBx M₁ ↔ hasBx M₂ := by
      rw [hinv_y M₁ hsub₁, hinv_y M₂ hsub₂, heq]
    by_cases hbx₁ : hasBx M₁
    · have hbx₂ : hasBx M₂ := hbx_iff.mp hbx₁
      rw [show Φ M₁ = M₁.image mapEdge from ite_eq_left hbx₁,
          show Φ M₂ = M₂.image mapEdge from ite_eq_left hbx₂] at heq
      -- Define explicit inverse unmapEdge on H.edgeFinset!
      let unmapEdge (e : Sym2 W) : Sym2 W :=
        if e ∈ P.H_P.edgeFinset then revE e
        else if e ∈ P.H_B.edgeFinset then swapE e
        else e
      have hunmap : ∀ e ∈ P.H'.edgeFinset, unmapEdge (mapEdge e) = e := by
        intro e he
        rcases hH'_edges e he with hA | hP | hB'
        · simp only [mapEdge, unmapEdge, ite_eq_right (hdisj_AP_e e hA), ite_eq_right (hdisj_AB'_e e hA),
            ite_eq_right (hdisj_AB_e e hA)]
        · simp only [mapEdge, unmapEdge, ite_eq_left hP, ite_eq_left ((hrev_P e).mp hP), hrev_invol]
        · have hB := (hswap_B'_to_B e).mp hB'
          simp only [mapEdge, unmapEdge, ite_eq_right (fun h => hdisj_PB'_e e h hB'), ite_eq_left hB',
            ite_eq_right (fun h => hdisj_PB_e _ h hB), ite_eq_left hB, hswap_invol]
      have hrec : ∀ M, M ⊆ P.H'.edgeFinset → (M.image mapEdge).image unmapEdge = M := by
        intro M hsubM
        rw [Finset.image_image]
        ext e
        simp only [Finset.mem_image, Function.comp_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; rwa [hunmap a (hsubM ha)]
        · intro he; exact ⟨e, he, hunmap e (hsubM he)⟩
      calc M₁ = (M₁.image mapEdge).image unmapEdge := (hrec M₁ hsub₁).symm
        _ = (M₂.image mapEdge).image unmapEdge := by rw [heq]
        _ = M₂ := hrec M₂ hsub₂
    · have hbx₂ : ¬hasBx M₂ := fun h => hbx₁ (hbx_iff.mpr h)
      rwa [show Φ M₁ = M₁ from ite_eq_right hbx₁, show Φ M₂ = M₂ from ite_eq_right hbx₂] at heq
  constructor
  · intro k
    unfold matchingCount
    exact Finset.card_le_card_of_injOn Φ (fun M' hM' => hΦ_mem k M' hM') (hΦ_inj k)
  · rintro ⟨uA, huA⟩ ⟨uB, huB⟩
    -- Exhibit the 2-matching M₀ = {s(x, uA), s(y, uB)} ∈ kMatchings H 2 \ image Φ!
    have huA_mem : uA ∈ P.V_A := (P.hA_supp P.x uA huA).2
    have huB_mem : uB ∈ P.V_B := (P.hB_supp P.y uB huB).2
    have hdisj_e : ∀ w, ¬(w ∈ s(P.x, uA) ∧ w ∈ s(P.y, uB)) := by
      intro w ⟨hw1, hw2⟩
      have hwA : w ∈ P.V_A := by
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl; exact P.hx_mem_A; exact huA_mem
      have hwB : w ∈ P.V_B := by
        rcases Sym2.mem_iff.mp hw2 with rfl | rfl; exact P.hy_mem_B; exact huB_mem
      exact Finset.disjoint_left.mp P.hAB_disj hwA hwB
    have hne_e : s(P.x, uA) ≠ s(P.y, uB) := fun h =>
      hdisj_e P.x ⟨by simp, by rw [← h]; simp⟩
    let M₀ : Finset (Sym2 W) := {s(P.x, uA), s(P.y, uB)}
    have hM₀_mem : M₀ ∈ kMatchings P.H 2 := by
      rw [mem_kMatchings_iff]
      refine ⟨⟨?_, ?_⟩, Finset.card_pair hne_e⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact Or.inl (Or.inl huA)
        · rw [Finset.mem_singleton.mp he', SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact Or.inr huB
      · intro e₁ he₁ e₂ he₂ hne w hw
        rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact hne rfl
        · rw [Finset.mem_singleton.mp he₂'] at hw; exact hdisj_e w hw
        · rw [Finset.mem_singleton.mp he₁'] at hw; exact hdisj_e w ⟨hw.2, hw.1⟩
        · exact hne ((Finset.mem_singleton.mp he₁').trans (Finset.mem_singleton.mp he₂').symm)
    have hM₀_not_img : M₀ ∉ (kMatchings P.H' 2).image Φ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨M', hM', hΦM'⟩
      have hsub' := ((mem_kMatchings_iff _ _ _).mp hM').1.1
      have hdisj' := ((mem_kMatchings_iff _ _ _).mp hM').1.2
      by_cases hbx : hasBx M'
      · -- In Case 2, no H_A-edge of Φ M' can contain x!
        rcases hbx with ⟨e₀, he₀, he₀B', hx₀⟩
        rw [show Φ M' = M'.image mapEdge from ite_eq_left ⟨e₀, he₀, he₀B', hx₀⟩] at hΦM'
        have hxA_mem : s(P.x, uA) ∈ M'.image mapEdge := by rw [hΦM']; simp [M₀]
        rcases Finset.mem_image.mp hxA_mem with ⟨e₁, he₁, he₁_eq⟩
        have hA_x : s(P.x, uA) ∈ P.H_A.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huA
        rcases hH'_edges e₁ (hsub' he₁) with hA₁ | hP₁ | hB₁
        · simp only [mapEdge, ite_eq_right (hdisj_AP_e _ hA₁), ite_eq_right (hdisj_AB'_e _ hA₁)] at he₁_eq
          subst he₁_eq
          have hne : s(P.x, uA) ≠ e₀ := fun h => hdisj_AB'_e _ hA₁ (h ▸ he₀B')
          exact hdisj' _ he₁ e₀ he₀ hne P.x ⟨by simp, hx₀⟩
        · simp only [mapEdge, ite_eq_left hP₁] at he₁_eq
          exact hdisj_AP_e _ hA_x (he₁_eq ▸ (hrev_P e₁).mp hP₁)
        · simp only [mapEdge, ite_eq_right (fun h => hdisj_PB'_e _ h hB₁), ite_eq_left hB₁] at he₁_eq
          exact hdisj_AB_e _ hA_x (he₁_eq ▸ (hswap_B'_to_B e₁).mp hB₁)
      · -- In Case 1, Φ M' = M' has no edge containing y in H_B, contradicting s(y, uB) ∈ M₀!
        rw [show Φ M' = M' from ite_eq_right hbx] at hΦM'
        have hyB_mem : s(P.y, uB) ∈ M' := by rw [hΦM']; simp [M₀]
        have hB_y : s(P.y, uB) ∈ P.H_B.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huB
        rcases hH'_edges _ (hsub' hyB_mem) with hA | hP | hB'
        · exact hdisj_AB_e _ hA hB_y
        · exact hdisj_PB_e _ hP hB_y
        · exact (P.H_B'_not_adj_y (SimpleGraph.mem_edgeFinset.mp hB')).1 rfl
    unfold matchingCount
    calc (kMatchings P.H' 2).card
        = ((kMatchings P.H' 2).image Φ).card := (Finset.card_image_of_injOn (hΦ_inj 2)).symm
      _ < (kMatchings P.H 2).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨M', hM', rfl⟩
            exact hΦ_mem 2 M' hM'
          · intro heq; exact hM₀_not_img (heq ▸ hM₀_mem)

end PathGluedPair

/-! ## Section 2: Concrete Bare-Path GTS on Trees on `Fin n` -/

/-- A bare path `p : Fin (r + 1) → Fin n` (`r >= 1`) in a tree `T` on `Fin n`:
`p` is injective, consecutive vertices are adjacent in `T`, and every internal vertex
`p j` (`0 < j < r`) has only `p (j - 1)` and `p (j + 1)` as neighbors in `T`. -/
structure BarePath {n : ℕ} (T : SimpleGraph (Fin n)) (r : ℕ) where
  hr : 1 ≤ r
  p : Fin (r + 1) → Fin n
  hp_inj : Function.Injective p
  hp_adj : ∀ i : Fin r, T.Adj (p i.castSucc) (p i.succ)
  hp_int : ∀ (j : Fin (r + 1)) (hj0 : 0 < j.1) (hjr : j.1 < r) (w : Fin n),
    T.Adj (p j) w → w = p ⟨j.1 - 1, by omega⟩ ∨ w = p ⟨j.1 + 1, by omega⟩

namespace BarePath

variable {n r : ℕ} {T : SimpleGraph (Fin n)} (B : BarePath T r)

/-- Start vertex `x = p 0`. -/
def x : Fin n := B.p 0

/-- End vertex `y = p r`. -/
def y : Fin n := B.p ⟨r, Nat.lt_succ_self r⟩

/-- Predecessor of `y` on the bare path: `yp = p (r - 1)`. -/
def yp : Fin n := B.p ⟨r - 1, by have := B.hr; omega⟩

lemma x_ne_y : B.x ≠ B.y := fun h => by
  have := congrArg Fin.val (B.hp_inj h); dsimp at this; have := B.hr; omega

lemma yp_adj_y : T.Adj B.yp B.y := by
  have h := B.hp_adj ⟨r - 1, by have := B.hr; omega⟩
  have h1 : (⟨r - 1, by have := B.hr; omega⟩ : Fin r).castSucc = ⟨r - 1, by have := B.hr; omega⟩ := rfl
  have h2 : (⟨r - 1, by have := B.hr; omega⟩ : Fin r).succ = ⟨r, Nat.lt_succ_self r⟩ := by
    apply Fin.ext; dsimp; have := B.hr; omega
  rwa [h1, h2] at h

/-- Walk along the bare path from `p a` to `p (a + d)`. -/
def walkForwardAux : ∀ (d : ℕ) (a : Fin (r + 1)) (h : a.1 + d ≤ r),
    T.Walk (B.p a) (B.p ⟨a.1 + d, by omega⟩)
  | 0, a, _ => SimpleGraph.Walk.nil
  | d + 1, a, h =>
    have ha_lt : a.1 < r := by omega
    have hadj : T.Adj (B.p a) (B.p ⟨a.1 + 1, by omega⟩) := by
      have h1 := B.hp_adj ⟨a.1, ha_lt⟩
      have he1 : (⟨a.1, ha_lt⟩ : Fin r).castSucc = a := Fin.ext rfl
      have he2 : (⟨a.1, ha_lt⟩ : Fin r).succ = ⟨a.1 + 1, by omega⟩ := Fin.ext rfl
      rwa [he1, he2] at h1
    let rest := walkForwardAux d ⟨a.1 + 1, by omega⟩ (by dsimp; omega)
    SimpleGraph.Walk.cons hadj (rest.copy rfl (by congr 1; apply Fin.ext; dsimp; omega))

lemma walkForwardAux_edges_mem : ∀ (d : ℕ) (a : Fin (r + 1)) (h : a.1 + d ≤ r)
    (e : Sym2 (Fin n)), e ∈ (B.walkForwardAux d a h).edges →
    ∃ k : Fin r, a.1 ≤ k.1 ∧ k.1 < a.1 + d ∧ e = s(B.p k.castSucc, B.p k.succ)
  | 0, a, _, e, he => by simp [walkForwardAux] at he
  | d + 1, a, h, e, he => by
    simp only [walkForwardAux, SimpleGraph.Walk.edges_cons, List.mem_cons,
      SimpleGraph.Walk.edges_copy] at he
    rcases he with rfl | he'
    · refine ⟨⟨a.1, by omega⟩, le_refl _, by dsimp; omega, rfl⟩
    · rcases walkForwardAux_edges_mem d ⟨a.1 + 1, by omega⟩ (by dsimp; omega) e he' with
        ⟨k, hk1, hk2, hk3⟩
      dsimp at hk1 hk2
      exact ⟨k, by omega, by omega, hk3⟩

/-- Walk along the bare path from `p a` to `p b` for `a <= b`. -/
def walkForward (a b : Fin (r + 1)) (hab : a.1 ≤ b.1) : T.Walk (B.p a) (B.p b) :=
  (B.walkForwardAux (b.1 - a.1) a (by have := b.isLt; omega)).copy rfl
    (by congr 1; apply Fin.ext; dsimp; omega)

/-- Every edge of `walkForward a b hab` is of the form `s(p k, p (k+1))` with `a <= k < b`. -/
lemma walkForward_edges_mem (a b : Fin (r + 1)) (hab : a.1 ≤ b.1) (e : Sym2 (Fin n))
    (he : e ∈ (B.walkForward a b hab).edges) :
    ∃ k : Fin r, a.1 ≤ k.1 ∧ k.1 < b.1 ∧ e = s(B.p k.castSucc, B.p k.succ) := by
  unfold walkForward at he
  rw [SimpleGraph.Walk.edges_copy] at he
  rcases B.walkForwardAux_edges_mem (b.1 - a.1) a (by have := b.isLt; omega) e he with
    ⟨k, hk1, hk2, hk3⟩
  exact ⟨k, hk1, by omega, hk3⟩

/-- The `B`-side of `T` separated by the edge `s(yp, y)`: vertices reachable from `y` without
using `s(yp, y)`. -/
def sideB (v : Fin n) : Prop :=
  ∃ w : T.Walk B.y v, s(B.yp, B.y) ∉ w.edges

/-- Key tree separation lemma: in a tree `T`, no vertex `p j` with `j < r` lies in `sideB`. -/
lemma not_sideB_of_lt_r (hT : T.IsTree) (j : Fin (r + 1)) (hj : j.1 < r) :
    ¬B.sideB (B.p j) := by
  rintro ⟨w, hnot⟩
  have hj_le : j.1 ≤ (⟨r - 1, by have := B.hr; omega⟩ : Fin (r + 1)).1 := by dsimp; omega
  let w_to_yp : T.Walk (B.p j) B.yp := B.walkForward j ⟨r - 1, by have := B.hr; omega⟩ hj_le
  have hw_to_yp_not : s(B.yp, B.y) ∉ w_to_yp.edges := by
    intro hm
    rcases B.walkForward_edges_mem j ⟨r - 1, by have := B.hr; omega⟩ hj_le _ hm with ⟨k, _, hk2, hkeq⟩
    have hk2' : k.1 < r - 1 := by simpa using hk2
    rw [Sym2.eq_iff] at hkeq
    rcases hkeq with ⟨_, h2⟩ | ⟨_, h2⟩
    · have hv : r = k.1 + 1 := by simpa using congrArg Fin.val (B.hp_inj h2)
      have := B.hr; omega
    · have hv : r = k.1 := by simpa using congrArg Fin.val (B.hp_inj h2)
      have := B.hr; omega
  let comb := (w.append w_to_yp).toPath
  have hcomb_not : s(B.yp, B.y) ∉ comb.1.edges := by
    intro hm
    have hm' := SimpleGraph.Walk.edges_toPath_subset_edges (w.append w_to_yp) hm
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hm'
    exact hm'.elim hnot hw_to_yp_not
  have hcyc : (SimpleGraph.Walk.cons B.yp_adj_y comb.1).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨comb.2, hcomb_not⟩
  exact hT.isAcyclic _ hcyc

lemma y_mem_sideB : B.sideB B.y :=
  ⟨SimpleGraph.Walk.nil, by simp⟩

lemma sideB_adj_iff {a b : Fin n} (hab : T.Adj a b)
    (hne : s(a, b) ≠ s(B.yp, B.y)) :
    B.sideB a ↔ B.sideB b := by
  have hstep : ∀ u v : Fin n, T.Adj u v → s(u, v) ≠ s(B.yp, B.y) → B.sideB u → B.sideB v := by
    intro u v huv hne' ⟨w, hw⟩
    refine ⟨w.concat huv, ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hw h
    · exact hne' h.symm
  exact ⟨hstep a b hab hne, hstep b a hab.symm (by rwa [Sym2.eq_swap])⟩

/-- If `w ≠ yp` is adjacent to `y` in a tree `T`, then `w ∈ sideB`, `w ≠ x`, `¬T.Adj x w`, and `w`
does not lie on `p`. -/
lemma nbr_y_outside_props (hT : T.IsTree) {w : Fin n} (hyw : T.Adj B.y w) (hw : w ≠ B.yp) :
    B.sideB w ∧ w ≠ B.x ∧ ¬T.Adj B.x w ∧ (∀ j : Fin (r + 1), w ≠ B.p j) := by
  have h0_lt : (0 : Fin (r + 1)).1 < r := by dsimp; have := B.hr; omega
  have hne_e : s(B.y, w) ≠ s(B.yp, B.y) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact T.ne_of_adj B.yp_adj_y h1.symm
    · exact hw h2
  have hwB : B.sideB w := (B.sideB_adj_iff hyw hne_e).mp B.y_mem_sideB
  have hwx : w ≠ B.x := fun h => by
    apply B.not_sideB_of_lt_r hT 0 h0_lt
    change B.sideB B.x
    exact h ▸ hwB
  have hnot_xw : ¬T.Adj B.x w := by
    intro hxw
    have hne_xw : s(B.x, w) ≠ s(B.yp, B.y) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact T.ne_of_adj hyw h2.symm
      · exact B.x_ne_y h1
    exact B.not_sideB_of_lt_r hT 0 h0_lt
      ((B.sideB_adj_iff hxw hne_xw).mpr hwB)
  have hnot_p : ∀ j : Fin (r + 1), w ≠ B.p j := by
    intro j hEq
    subst hEq
    by_cases hj : j.1 < r
    · exact B.not_sideB_of_lt_r hT j hj hwB
    · have hjr : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      subst hjr
      exact T.loopless.irrefl _ hyw
  exact ⟨hwB, hwx, hnot_xw, hnot_p⟩

/-- The Generalized Tree Shift `gtsGraph` obtained by moving every neighbor `w ≠ yp` of `y`
to become adjacent to `x`. -/
def gtsGraph : SimpleGraph (Fin n) where
  Adj a b :=
    (a = B.x ∧ b ≠ B.x ∧ b ≠ B.yp ∧ T.Adj B.y b) ∨
    (b = B.x ∧ a ≠ B.x ∧ a ≠ B.yp ∧ T.Adj B.y a) ∨
    (T.Adj a b ∧ ¬((a = B.y ∧ b ≠ B.yp) ∨ (b = B.y ∧ a ≠ B.yp)))
  symm := ⟨fun a b h => by
    rcases h with h1 | h2 | ⟨hab, hnot⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨hab.symm, fun h => hnot h.symm⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨haa, _⟩
    · exact h2 h1
    · exact h2 h1
    · exact T.loopless.irrefl a haa⟩

instance [DecidableRel T.Adj] : DecidableRel B.gtsGraph.Adj := by
  intro a b; unfold gtsGraph; infer_instance

/-- Every edge of `B.gtsGraph` is obtained from an edge of `T` by the explicit bijection
`shiftEdge`: `s(y, w) ↦ s(x, w)` for `w ≠ yp`, and fixing all other edges. -/
lemma gtsGraph_adj_iff (hT : T.IsTree) (a b : Fin n) :
    B.gtsGraph.Adj a b ↔
      (T.Adj a b ∧ ¬((a = B.y ∧ b ≠ B.yp) ∨ (b = B.y ∧ a ≠ B.yp))) ∨
      (a = B.x ∧ b ≠ B.yp ∧ T.Adj B.y b) ∨
      (b = B.x ∧ a ≠ B.yp ∧ T.Adj B.y a) := by
  unfold gtsGraph
  constructor
  · rintro (⟨rfl, _, hbp, hyb⟩ | ⟨rfl, _, hap, hya⟩ | h)
    · exact Or.inr (Or.inl ⟨rfl, hbp, hyb⟩)
    · exact Or.inr (Or.inr ⟨rfl, hap, hya⟩)
    · exact Or.inl h
  · rintro (h | ⟨rfl, hbp, hyb⟩ | ⟨rfl, hap, hya⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨rfl, (B.nbr_y_outside_props hT hyb hbp).2.1, hbp, hyb⟩
    · exact Or.inr (Or.inl ⟨rfl, (B.nbr_y_outside_props hT hya hap).2.1, hap, hya⟩)

/-- The GTS graph `B.gtsGraph` has the exact same number of edges as `T`, is connected, and is
therefore a tree! -/
lemma gtsGraph_isTree [DecidableRel T.Adj] (hT : T.IsTree) : B.gtsGraph.IsTree := by
  have : Nonempty (Fin n) := ⟨B.x⟩
  have h0_lt : (0 : Fin (r + 1)).1 < r := by dsimp; have := B.hr; omega
  have hp_adj' : ∀ i : Fin r, B.gtsGraph.Adj (B.p i.castSucc) (B.p i.succ) := by
    intro i
    rw [B.gtsGraph_adj_iff hT]
    refine Or.inl ⟨B.hp_adj i, ?_⟩
    rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
    · have := congrArg Fin.val (B.hp_inj h1); dsimp [y] at this; have := i.isLt; omega
    · have hi : i.1 + 1 = r := by
        have := congrArg Fin.val (B.hp_inj h1); dsimp [y] at this; exact this
      apply h2; congr 1; apply Fin.ext; dsimp [yp]; omega
  have hreach_xy : B.gtsGraph.Reachable B.x B.y := by
    have hwalk : ∀ (a : Fin (r + 1)), B.gtsGraph.Reachable (B.p 0) (B.p a) := by
      intro a
      rcases a with ⟨k, hk⟩
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        have hstep : B.gtsGraph.Adj (B.p ⟨k, by omega⟩) (B.p ⟨k + 1, hk⟩) := by
          have h := hp_adj' ⟨k, by omega⟩
          have h1 : (⟨k, by omega⟩ : Fin r).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
          have h2 : (⟨k, by omega⟩ : Fin r).succ = ⟨k + 1, hk⟩ := Fin.ext rfl
          rwa [h1, h2] at h
        exact (ih (by omega)).trans hstep.reachable
    exact hwalk ⟨r, Nat.lt_succ_self r⟩
  have hconn' : B.gtsGraph.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨w⟩ := hT.connected u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases h1 : a = B.y ∧ b ≠ B.yp
      · rcases h1 with ⟨rfl, hbp⟩
        have hxb : B.gtsGraph.Adj B.x b :=
          (B.gtsGraph_adj_iff hT B.x b).mpr (Or.inr (Or.inl ⟨rfl, hbp, hab⟩))
        exact hreach_xy.symm.trans hxb.reachable
      · by_cases h2 : b = B.y ∧ a ≠ B.yp
        · rcases h2 with ⟨rfl, hap⟩
          have hxa : B.gtsGraph.Adj B.x a :=
            (B.gtsGraph_adj_iff hT B.x a).mpr (Or.inr (Or.inl ⟨rfl, hap, hab.symm⟩))
          exact hxa.reachable.symm.trans hreach_xy
        · exact ((B.gtsGraph_adj_iff hT a b).mpr (Or.inl ⟨hab, fun h => h.elim h1 h2⟩)).reachable
  let shiftE (e : Sym2 (Fin n)) : Sym2 (Fin n) :=
    if e = s(B.yp, B.y) then e else if B.y ∈ e then Sym2.map (Equiv.swap B.x B.y) e else e
  have hcard_eq : B.gtsGraph.edgeFinset.card = T.edgeFinset.card := by
    refine (Finset.card_bij (fun e _ => shiftE e) ?_ ?_ ?_).symm
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        rw [SimpleGraph.mem_edgeFinset]
        by_cases hep : s(a, b) = s(B.yp, B.y)
        · simp only [shiftE, ite_eq_left hep, SimpleGraph.mem_edgeSet]
          rw [B.gtsGraph_adj_iff hT]
          refine Or.inl ⟨hab, ?_⟩
          rw [Sym2.eq_iff] at hep
          rintro (⟨rfl, hbp⟩ | ⟨rfl, hap⟩)
          · rcases hep with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact T.ne_of_adj B.yp_adj_y h1.symm
            · exact hbp h2
          · rcases hep with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hap h1
            · exact T.ne_of_adj B.yp_adj_y h2.symm
        · by_cases hy : B.y ∈ s(a, b)
          · simp only [shiftE, ite_eq_right hep, ite_eq_left hy, Sym2.map_mk, SimpleGraph.mem_edgeSet]
            rcases Sym2.mem_iff.mp hy with rfl | rfl
            · have hbp : b ≠ B.yp := fun h => hep (by rw [h, Sym2.eq_swap])
              have hbx : b ≠ B.x := (B.nbr_y_outside_props hT hab hbp).2.1
              have hby : b ≠ B.y := (T.ne_of_adj hab).symm
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby,
                B.gtsGraph_adj_iff hT]
              exact Or.inr (Or.inl ⟨rfl, hbp, hab⟩)
            · have hap : a ≠ B.yp := fun h => hep (by rw [h])
              have hax : a ≠ B.x := (B.nbr_y_outside_props hT hab.symm hap).2.1
              have hay : a ≠ B.y := T.ne_of_adj hab
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hax hay,
                B.gtsGraph_adj_iff hT]
              exact Or.inr (Or.inr ⟨rfl, hap, hab.symm⟩)
          · simp only [shiftE, ite_eq_right hep, ite_eq_right hy, SimpleGraph.mem_edgeSet]
            rw [B.gtsGraph_adj_iff hT]
            refine Or.inl ⟨hab, ?_⟩
            rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hy (by simp)
    · intro e₁ he₁ e₂ he₂ heq
      have hB_side : ∀ e ∈ T.edgeFinset, e ≠ s(B.yp, B.y) → B.y ∈ e →
          ∃ w, e = s(B.y, w) ∧ shiftE e = s(B.x, w) ∧ B.sideB w ∧ ¬T.Adj B.x w := by
        intro e he hne hy
        induction e using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          rcases Sym2.mem_iff.mp hy with rfl | rfl
          · have hbp : b ≠ B.yp := fun h => hne (by rw [h, Sym2.eq_swap])
            have hprops := B.nbr_y_outside_props hT hab hbp
            refine ⟨b, rfl, ?_, hprops.1, hprops.2.2.1⟩
            dsimp [shiftE]; rw [ite_eq_right hne, ite_eq_left hy]
            simp [Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hab).symm]
          · have hap : a ≠ B.yp := fun h => hne (by rw [h])
            have hprops := B.nbr_y_outside_props hT hab.symm hap
            refine ⟨a, Sym2.eq_swap, ?_, hprops.1, hprops.2.2.1⟩
            dsimp [shiftE]; rw [ite_eq_right hne, ite_eq_left hy]
            simp [Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hab), Sym2.eq_swap]
      by_cases h1 : e₁ ≠ s(B.yp, B.y) ∧ B.y ∈ e₁ <;>
      by_cases h2 : e₂ ≠ s(B.yp, B.y) ∧ B.y ∈ e₂
      · rcases hB_side e₁ he₁ h1.1 h1.2 with ⟨w₁, rfl, hs1, hw1B, _⟩
        rcases hB_side e₂ he₂ h2.1 h2.2 with ⟨w₂, rfl, hs2, hw2B, _⟩
        rw [hs1, hs2, Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨hax, _⟩
        · rfl
        · exfalso
          apply B.not_sideB_of_lt_r hT 0 h0_lt
          change B.sideB B.x
          exact hax ▸ hw2B
      · exfalso
        rcases hB_side e₁ he₁ h1.1 h1.2 with ⟨w₁, _, hs1, _, hnot⟩
        have hs2 : shiftE e₂ = e₂ := by
          dsimp [shiftE]; split_ifs with ha hb
          · rfl
          · exact False.elim (h2 ⟨ha, hb⟩)
          · rfl
        rw [hs1, hs2] at heq
        have he2T : s(B.x, w₁) ∈ T.edgeFinset := heq ▸ he₂
        exact hnot (SimpleGraph.mem_edgeFinset.mp he2T)
      · exfalso
        rcases hB_side e₂ he₂ h2.1 h2.2 with ⟨w₂, _, hs2, _, hnot⟩
        have hs1 : shiftE e₁ = e₁ := by
          dsimp [shiftE]; split_ifs with ha hb
          · rfl
          · exact False.elim (h1 ⟨ha, hb⟩)
          · rfl
        rw [hs1, hs2] at heq
        have he1T : s(B.x, w₂) ∈ T.edgeFinset := heq.symm ▸ he₁
        exact hnot (SimpleGraph.mem_edgeFinset.mp he1T)
      · have hs1 : shiftE e₁ = e₁ := by
          dsimp [shiftE]; split_ifs with ha hb; rfl; exact False.elim (h1 ⟨ha, hb⟩); rfl
        have hs2 : shiftE e₂ = e₂ := by
          dsimp [shiftE]; split_ifs with ha hb; rfl; exact False.elim (h2 ⟨ha, hb⟩); rfl
        rwa [hs1, hs2] at heq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab := (B.gtsGraph_adj_iff hT a b).mp (SimpleGraph.mem_edgeFinset.mp he)
        rcases hab with ⟨habT, hnot⟩ | ⟨rfl, hbp, hyb⟩ | ⟨rfl, hap, hya⟩
        · refine ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr habT, ?_⟩
          by_cases hep : s(a, b) = s(B.yp, B.y)
          · simp [shiftE, hep]
          · have hny : B.y ∉ s(a, b) := by
              intro hy; rcases Sym2.mem_iff.mp hy with rfl | rfl
              · exact hnot (Or.inl ⟨rfl, fun h => hep (by rw [h, Sym2.eq_swap])⟩)
              · exact hnot (Or.inr ⟨rfl, fun h => hep (by rw [h])⟩)
            simp [shiftE, hep, hny]
        · have hprops := B.nbr_y_outside_props hT hyb hbp
          have hne : s(B.y, b) ≠ s(B.yp, B.y) := fun h => by
            rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact T.ne_of_adj B.yp_adj_y h1.symm
            · exact hbp h2
          refine ⟨s(B.y, b), SimpleGraph.mem_edgeFinset.mpr hyb, ?_⟩
          dsimp [shiftE]; rw [ite_eq_right hne, ite_eq_left (by simp)]
          simp [Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hyb).symm]
        · have hprops := B.nbr_y_outside_props hT hya hap
          have hne : s(a, B.y) ≠ s(B.yp, B.y) := fun h => by
            rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hap h1
            · exact T.ne_of_adj B.yp_adj_y h2.symm
          refine ⟨s(a, B.y), SimpleGraph.mem_edgeFinset.mpr hya.symm, ?_⟩
          dsimp [shiftE]; rw [ite_eq_right hne, ite_eq_left (by simp)]
          simp [Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hya).symm]
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn', ?_⟩
  have h1 := hT.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  change B.gtsGraph.edgeFinset.card + 1 = Fintype.card (Fin n)
  rw [hcard_eq]
  exact h1

/-! ## Section 3: Explicit `PathGluedPair` Realization on `subdivGraph T` -/

/-- Explicit realization of `(subdivGraph T, subdivGraph (B.gtsGraph))` as a `PathGluedPair`
of even length `s = 2 * r` on `W = Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}`.
Provides BOTH:
- `subdiv_gts_iso`: an isomorphism `subdivGraph B.gtsGraph ≃g P.H'`,
- `subdiv_orig_eq`: `P.H = subdivGraph T`. -/
noncomputable def toSubdivPathGlued [DecidableRel T.Adj] (hT : T.IsTree) :
    PathGluedPair (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) := by
  classical
  -- Build the even-length path q : Fin (2 * r + 1) → Fin n ⊕ E
  let q : Fin (2 * r + 1) → Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset} := fun j =>
    if h : Even j.1 then
      Sum.inl (B.p ⟨j.1 / 2, by omega⟩)
    else
      have hj_lt : j.1 / 2 < r := by
        have hne : j.1 ≠ 2 * r := fun hEq => h ⟨r, by omega⟩
        have := j.isLt; omega
      Sum.inr ⟨s(B.p ⟨j.1 / 2, by omega⟩, B.p ⟨j.1 / 2 + 1, by omega⟩),
        SimpleGraph.mem_edgeFinset.mpr (by
          have h1 := B.hp_adj ⟨j.1 / 2, hj_lt⟩
          exact h1)⟩
  let V_B : Finset (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) :=
    Finset.univ.filter fun w => match w with
      | Sum.inl v => B.sideB v
      | Sum.inr e => ∀ v ∈ e.1, B.sideB v
  let V_A : Finset (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) :=
    Finset.univ.filter fun w => match w with
      | Sum.inl v => ¬B.sideB v ∧ ∀ j : Fin (r + 1), 0 < j.1 → v ≠ B.p j
      | Sum.inr e => ∀ v ∈ e.1, ¬B.sideB v ∧ ∀ j : Fin (r + 1), 0 < j.1 → v ≠ B.p j
  let H_A : SimpleGraph (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) :=
    { Adj := fun a b => (subdivGraph T).Adj a b ∧ a ∈ V_A ∧ b ∈ V_A
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun a ⟨h1, _⟩ => (subdivGraph T).loopless.irrefl a h1⟩ }
  let H_B : SimpleGraph (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) :=
    { Adj := fun a b => (subdivGraph T).Adj a b ∧ a ∈ V_B ∧ b ∈ V_B
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun a ⟨h1, _⟩ => (subdivGraph T).loopless.irrefl a h1⟩ }
  refine
    { s := 2 * r
      hs := by have := B.hr; omega
      q := q
      hq_inj := ?_
      V_A := V_A
      V_B := V_B
      H_A := H_A
      H_B := H_B
      hx_mem_A := ?_
      hy_mem_B := ?_
      hAB_disj := ?_
      hAP_inter := ?_
      hBP_inter := ?_
      hA_supp := fun _ _ h => ⟨h.2.1, h.2.2⟩
      hB_supp := fun _ _ h => ⟨h.2.1, h.2.2⟩ }
  · -- hq_inj
    intro i j hij
    dsimp [q] at hij
    by_cases hi : Even i.1 <;> by_cases hj : Even j.1
    · simp only [dite_eq_left hi, dite_eq_left hj] at hij
      have hp := B.hp_inj (Sum.inl.inj hij)
      have hv := congrArg Fin.val hp; dsimp at hv
      rcases hi with ⟨ki, hki⟩; rcases hj with ⟨kj, hkj⟩
      exact Fin.ext (by omega)
    · simp only [dite_eq_left hi, dite_eq_right hj] at hij; exact nomatch hij
    · simp only [dite_eq_right hi, dite_eq_left hj] at hij; exact nomatch hij
    · simp only [dite_eq_right hi, dite_eq_right hj] at hij
      have he := congrArg Subtype.val (Sum.inr.inj hij)
      dsimp at he
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (B.hp_inj h1); dsimp at hv
        have hi' : Odd i.1 := Nat.not_even_iff_odd.mp hi
        have hj' : Odd j.1 := Nat.not_even_iff_odd.mp hj
        rcases hi' with ⟨ki, hki⟩; rcases hj' with ⟨kj, hkj⟩
        exact Fin.ext (by omega)
      · have hv1 := congrArg Fin.val (B.hp_inj h1)
        have hv2 := congrArg Fin.val (B.hp_inj h2)
        dsimp at hv1 hv2; omega
  · -- hx_mem_A: q 0 = Sum.inl (p 0) ∈ V_A
    have h0 : q 0 = Sum.inl (B.p 0) := by simp [q]
    rw [h0]
    simp only [V_A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨B.not_sideB_of_lt_r hT 0 (by dsimp; have := B.hr; omega), fun j hj hEq => ?_⟩
    have := congrArg Fin.val (B.hp_inj hEq); simp at this; omega
  · -- hy_mem_B: q (2 * r) = Sum.inl (p r) ∈ V_B
    have h2r : q ⟨2 * r, Nat.lt_succ_self (2 * r)⟩ = Sum.inl B.y := by
      have hev : Even (2 * r) := ⟨r, by omega⟩
      simp only [q, dite_eq_left hev]
      congr 1; unfold y; congr 1; apply Fin.ext; dsimp; omega
    rw [h2r]
    simp only [V_B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact B.y_mem_sideB
  · -- hAB_disj
    rw [Finset.disjoint_left]
    intro w hwA hwB
    simp only [V_A, V_B, Finset.mem_filter, Finset.mem_univ, true_and] at hwA hwB
    cases w with
    | inl v => exact hwA.1 hwB
    | inr e =>
      rcases e with ⟨e, _⟩
      induction e using Sym2.ind with
      | _ a b => exact (hwA a (by simp)).1 (hwB a (by simp))
  · -- hAP_inter
    intro i hi
    simp only [V_A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    dsimp [q] at hi
    by_cases hev : Even i.1
    · rw [dite_eq_left hev] at hi
      by_contra hi0
      have hpos : 0 < i.1 / 2 := by
        rcases hev with ⟨k, hk⟩
        have : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        omega
      exact hi.2 ⟨i.1 / 2, by omega⟩ hpos rfl
    · rw [dite_eq_right hev] at hi
      have hlt : i.1 / 2 < r := by
        have hne : i.1 ≠ 2 * r := fun h => hev ⟨r, by omega⟩
        have := i.isLt; omega
      have hpos : 0 < i.1 / 2 + 1 := by omega
      exact False.elim ((hi (B.p ⟨i.1 / 2 + 1, by omega⟩) (by simp)).2 ⟨i.1 / 2 + 1, by omega⟩ hpos rfl)
  · -- hBP_inter
    intro i hi
    simp only [V_B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    dsimp [q] at hi
    by_cases hev : Even i.1
    · rw [dite_eq_left hev] at hi
      by_contra hir
      have hlt : i.1 / 2 < r := by
        have := i.isLt
        have : i.1 ≠ 2 * r := fun h => hir (Fin.ext h)
        omega
      exact B.not_sideB_of_lt_r hT ⟨i.1 / 2, by omega⟩ hlt hi
    · rw [dite_eq_right hev] at hi
      have hlt : i.1 / 2 < r := by
        have hne : i.1 ≠ 2 * r := fun h => hev ⟨r, by omega⟩
        have := i.isLt; omega
      exact False.elim (B.not_sideB_of_lt_r hT ⟨i.1 / 2, by omega⟩ hlt
        (hi (B.p ⟨i.1 / 2, by omega⟩) (by simp)))

/-- Every edge of `subdivGraph T` belongs to `H_A`, `H_P`, or `H_B` of `B.toSubdivPathGlued hT`,
so `(B.toSubdivPathGlued hT).H = subdivGraph T`. -/
lemma toSubdivPathGlued_H_eq [DecidableRel T.Adj] (hT : T.IsTree) :
    (B.toSubdivPathGlued hT).H = subdivGraph T := by
  classical
  set P := B.toSubdivPathGlued hT
  -- Every edge e = s(a, b) of T falls into one of three classes:
  -- (1) path edge s(p i, p (i+1))
  -- (2) both endpoints in sideB
  -- (3) neither in sideB and neither an internal/right vertex of p!
  have hedge_class : ∀ (a b : Fin n), T.Adj a b →
      (∃ i : Fin r, (a = B.p i.castSucc ∧ b = B.p i.succ) ∨ (a = B.p i.succ ∧ b = B.p i.castSucc)) ∨
      (B.sideB a ∧ B.sideB b) ∨
      ((¬B.sideB a ∧ ∀ j : Fin (r + 1), 0 < j.1 → a ≠ B.p j) ∧
       (¬B.sideB b ∧ ∀ j : Fin (r + 1), 0 < j.1 → b ≠ B.p j)) := by
    intro a b hab
    by_cases hpath : ∃ i : Fin r, (a = B.p i.castSucc ∧ b = B.p i.succ) ∨ (a = B.p i.succ ∧ b = B.p i.castSucc)
    · exact Or.inl hpath
    · right
      have hne_last : s(a, b) ≠ s(B.yp, B.y) := by
        intro heq
        apply hpath
        refine ⟨⟨r - 1, by have := B.hr; omega⟩, ?_⟩
        rw [Sym2.eq_iff] at heq
        have h1 : (⟨r - 1, by have := B.hr; omega⟩ : Fin r).castSucc = ⟨r - 1, by have := B.hr; omega⟩ := rfl
        have h2 : (⟨r - 1, by have := B.hr; omega⟩ : Fin r).succ = ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.ext (by dsimp; have := B.hr; omega)
        simpa [h1, h2, yp, y] using heq
      have hiff := B.sideB_adj_iff hab hne_last
      by_cases haB : B.sideB a
      · exact Or.inl ⟨haB, hiff.mp haB⟩
      · have hbB : ¬B.sideB b := fun h => haB (hiff.mpr h)
        right
        -- Neither a nor b can be p j for 0 < j!
        have hno_p : ∀ u v : Fin n, T.Adj u v → ¬B.sideB u →
            (∀ i : Fin r, ¬((u = B.p i.castSucc ∧ v = B.p i.succ) ∨ (u = B.p i.succ ∧ v = B.p i.castSucc))) →
            ∀ j : Fin (r + 1), 0 < j.1 → u ≠ B.p j := by
          intro u v huv huB hnot j hj0 hEq
          subst hEq
          by_cases hjr : j.1 < r
          · rcases B.hp_int j hj0 hjr v huv with rfl | rfl
            · exact hnot ⟨j.1 - 1, by omega⟩ (Or.inr ⟨by congr 1; apply Fin.ext; dsimp; omega, rfl⟩)
            · exact hnot ⟨j.1, hjr⟩ (Or.inl ⟨rfl, by congr 1⟩)
          · have hj_eq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
            subst hj_eq; exact huB B.y_mem_sideB
        have hnot' : ∀ i : Fin r, ¬((a = B.p i.castSucc ∧ b = B.p i.succ) ∨ (a = B.p i.succ ∧ b = B.p i.castSucc)) :=
          fun i h => hpath ⟨i, h⟩
        have hnot'' : ∀ i : Fin r, ¬((b = B.p i.castSucc ∧ a = B.p i.succ) ∨ (b = B.p i.succ ∧ a = B.p i.castSucc)) :=
          fun i h => hpath ⟨i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
        exact ⟨⟨haB, hno_p a b hab haB hnot'⟩, ⟨hbB, hno_p b a hab.symm hbB hnot''⟩⟩
  have hPs : P.s = 2 * r := rfl
  have hq_even : ∀ (j : Fin (2 * r + 1)), Even j.1 →
      P.q j = Sum.inl (B.p ⟨j.1 / 2, by omega⟩) := fun j hj => by
    change (if h : Even j.1 then _ else _) = _; rw [dite_eq_left hj]
  have hq_odd : ∀ (j : Fin (2 * r + 1)) (h : ¬Even j.1),
      P.q j = Sum.inr ⟨s(B.p ⟨j.1 / 2, by
          have : j.1 ≠ 2 * r := fun hEq => h ⟨r, by omega⟩; have := j.isLt; omega⟩,
        B.p ⟨j.1 / 2 + 1, by
          have : j.1 ≠ 2 * r := fun hEq => h ⟨r, by omega⟩; have := j.isLt; omega⟩),
        SimpleGraph.mem_edgeFinset.mpr (B.hp_adj ⟨j.1 / 2, by
          have : j.1 ≠ 2 * r := fun hEq => h ⟨r, by omega⟩; have := j.isLt; omega⟩)⟩ := fun j hj => by
    change (if h : Even j.1 then _ else _) = _; rw [dite_eq_right hj]
  ext u v
  constructor
  · rintro ((hA | hP) | hB)
    · exact hA.1
    · rcases hP with ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · by_cases hk : Even k.1
        · have hk1 : ¬Even (k.1 + 1) := by rcases hk with ⟨m, hm⟩; intro ⟨m', hm'⟩; omega
          rw [hq_even k.castSucc hk, hq_odd k.succ hk1]
          have hdiv : (k.1 + 1) / 2 = k.1 / 2 := by rcases hk with ⟨m, hm⟩; omega
          simp [subdivGraph, hdiv]
        · have hk1 : Even (k.1 + 1) := by
            rcases Nat.not_even_iff_odd.mp hk with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          rw [hq_odd k.castSucc hk, hq_even k.succ hk1]
          have hdiv : (k.1 + 1) / 2 = k.1 / 2 + 1 := by
            rcases Nat.not_even_iff_odd.mp hk with ⟨m, hm⟩; omega
          simp [subdivGraph, hdiv]
      · by_cases hk : Even k.1
        · have hk1 : ¬Even (k.1 + 1) := by rcases hk with ⟨m, hm⟩; intro ⟨m', hm'⟩; omega
          rw [hq_odd k.succ hk1, hq_even k.castSucc hk]
          have hdiv : (k.1 + 1) / 2 = k.1 / 2 := by rcases hk with ⟨m, hm⟩; omega
          simp [subdivGraph, hdiv]
        · have hk1 : Even (k.1 + 1) := by
            rcases Nat.not_even_iff_odd.mp hk with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          rw [hq_even k.succ hk1, hq_odd k.castSucc hk]
          have hdiv : (k.1 + 1) / 2 = k.1 / 2 + 1 := by
            rcases Nat.not_even_iff_odd.mp hk with ⟨m, hm⟩; omega
          simp [subdivGraph, hdiv]
    · exact hB.1
  · intro huv
    have hstep : ∀ (a : Fin n) (e : {e : Sym2 (Fin n) // e ∈ T.edgeFinset}),
        a ∈ e.1 → P.H.Adj (Sum.inl a) (Sum.inr e) := by
      intro a ⟨e, he⟩ ha
      induction e using Sym2.ind with
      | _ u₁ u₂ =>
        have hadj : T.Adj u₁ u₂ := SimpleGraph.mem_edgeFinset.mp he
        rcases hedge_class u₁ u₂ hadj with ⟨i, hpi⟩ | ⟨hB1, hB2⟩ | ⟨hA1, hA2⟩
        · left; right
          have he_eq : (⟨s(u₁, u₂), he⟩ : {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) =
              ⟨s(B.p i.castSucc, B.p i.succ), SimpleGraph.mem_edgeFinset.mpr (B.hp_adj i)⟩ := by
            apply Subtype.ext
            rcases hpi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          have ha_or : a = B.p i.castSucc ∨ a = B.p i.succ := by
            rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
            · rcases hpi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          rcases ha_or with rfl | rfl
          · refine ⟨⟨2 * i.1, by rw [hPs]; have := i.isLt; omega⟩, Or.inl ⟨?_, ?_⟩⟩
            · have hev : Even (2 * i.1) := ⟨i.1, by omega⟩
              have hj : (⟨2 * i.1, by rw [hPs]; have := i.isLt; omega⟩ : Fin P.s).castSucc =
                  (⟨2 * i.1, by have := i.isLt; omega⟩ : Fin (2 * r + 1)) := Fin.ext rfl
              rw [hj, hq_even _ hev]; congr 2; apply Fin.ext; dsimp; omega
            · have hodd : ¬Even (2 * i.1 + 1) := by intro ⟨m, hm⟩; omega
              have hj : (⟨2 * i.1, by rw [hPs]; have := i.isLt; omega⟩ : Fin P.s).succ =
                  (⟨2 * i.1 + 1, by have := i.isLt; omega⟩ : Fin (2 * r + 1)) := Fin.ext rfl
              rw [hj, hq_odd _ hodd, he_eq]; congr 1; apply Subtype.ext; dsimp
              have h1 : (2 * i.1 + 1) / 2 = i.1 := by omega
              simp only [h1, Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩
          · refine ⟨⟨2 * i.1 + 1, by rw [hPs]; have := i.isLt; omega⟩, Or.inr ⟨?_, ?_⟩⟩
            · have hev : Even (2 * i.1 + 1 + 1) := ⟨i.1 + 1, by omega⟩
              have hj : (⟨2 * i.1 + 1, by rw [hPs]; have := i.isLt; omega⟩ : Fin P.s).succ =
                  (⟨2 * i.1 + 1 + 1, by have := i.isLt; omega⟩ : Fin (2 * r + 1)) := Fin.ext rfl
              rw [hj, hq_even _ hev]; congr 2; apply Fin.ext; dsimp; omega
            · have hodd : ¬Even (2 * i.1 + 1) := by intro ⟨m, hm⟩; omega
              have hj : (⟨2 * i.1 + 1, by rw [hPs]; have := i.isLt; omega⟩ : Fin P.s).castSucc =
                  (⟨2 * i.1 + 1, by have := i.isLt; omega⟩ : Fin (2 * r + 1)) := Fin.ext rfl
              rw [hj, hq_odd _ hodd, he_eq]; congr 1; apply Subtype.ext; dsimp
              have h1 : (2 * i.1 + 1) / 2 = i.1 := by omega
              simp only [h1, Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩
        · right
          refine ⟨ha, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
        · left; left
          refine ⟨ha, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    cases u <;> cases v
    · exact False.elim huv
    · exact hstep _ _ huv
    · exact (hstep _ _ huv).symm
    · exact False.elim huv

/-- Explicit graph isomorphism `subdivGraph B.gtsGraph ≃g (B.toSubdivPathGlued hT).H'`. -/
noncomputable def subdivGtsIso [DecidableRel T.Adj] (hT : T.IsTree) :
    subdivGraph B.gtsGraph ≃g (B.toSubdivPathGlued hT).H' := by
  classical
  set P := B.toSubdivPathGlued hT
  have h0_lt : (0 : Fin (r + 1)).1 < r := by dsimp; have := B.hr; omega
  have hPx : P.x = Sum.inl B.x := by
    have h : P.q 0 = Sum.inl (B.p 0) := by
      unfold P toSubdivPathGlued; simp
    exact h
  have hPy : P.y = Sum.inl B.y := by
    have hev : Even (2 * r) := ⟨r, by omega⟩
    have h : P.q ⟨2 * r, Nat.lt_succ_self (2 * r)⟩ = Sum.inl B.y := by
      unfold P toSubdivPathGlued; dsimp only; rw [dite_eq_left hev]
      congr 2; apply Fin.ext; dsimp; omega
    exact h
  let shiftE (e : Sym2 (Fin n)) : Sym2 (Fin n) :=
    if e = s(B.yp, B.y) then e else if B.y ∈ e then Sym2.map (Equiv.swap B.x B.y) e else e
  have hshift_mem : ∀ e : {e : Sym2 (Fin n) // e ∈ T.edgeFinset}, shiftE e.1 ∈ B.gtsGraph.edgeFinset := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rw [SimpleGraph.mem_edgeFinset]
      by_cases hep : s(a, b) = s(B.yp, B.y)
      · simp only [shiftE, ite_eq_left hep, SimpleGraph.mem_edgeSet]
        rw [B.gtsGraph_adj_iff hT]
        refine Or.inl ⟨hab, ?_⟩
        rw [Sym2.eq_iff] at hep
        rintro (⟨rfl, hbp⟩ | ⟨rfl, hap⟩)
        · rcases hep with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact T.ne_of_adj B.yp_adj_y h1.symm
          · exact hbp h2
        · rcases hep with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hap h1
          · exact T.ne_of_adj B.yp_adj_y h2.symm
      · by_cases hy : B.y ∈ s(a, b)
        · simp only [shiftE, ite_eq_right hep, ite_eq_left hy, Sym2.map_mk, SimpleGraph.mem_edgeSet]
          rcases Sym2.mem_iff.mp hy with rfl | rfl
          · have hbp : b ≠ B.yp := fun h => hep (by rw [h, Sym2.eq_swap])
            have hprops := B.nbr_y_outside_props hT hab hbp
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hab).symm,
              B.gtsGraph_adj_iff hT]
            exact Or.inr (Or.inl ⟨rfl, hbp, hab⟩)
          · have hap : a ≠ B.yp := fun h => hep (by rw [h])
            have hprops := B.nbr_y_outside_props hT hab.symm hap
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hab),
              B.gtsGraph_adj_iff hT]
            exact Or.inr (Or.inr ⟨rfl, hap, hab.symm⟩)
        · simp only [shiftE, ite_eq_right hep, ite_eq_right hy, SimpleGraph.mem_edgeSet]; rw [B.gtsGraph_adj_iff hT]
          refine Or.inl ⟨hab, ?_⟩
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hy (by simp)
  let fwdE : {e : Sym2 (Fin n) // e ∈ T.edgeFinset} → {e : Sym2 (Fin n) // e ∈ B.gtsGraph.edgeFinset} :=
    fun e => ⟨shiftE e.1, hshift_mem e⟩
  have hfwdE_bij : Function.Bijective fwdE := by
    have hinj : Function.Injective fwdE := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      have heq : shiftE e₁ = shiftE e₂ := congrArg Subtype.val h
      apply Subtype.ext
      have hB_side : ∀ e ∈ T.edgeFinset, e ≠ s(B.yp, B.y) → B.y ∈ e →
          ∃ w, e = s(B.y, w) ∧ shiftE e = s(B.x, w) ∧ B.sideB w ∧ ¬T.Adj B.x w := by
        intro e he hne hy
        induction e using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          rcases Sym2.mem_iff.mp hy with rfl | rfl
          · have hbp : b ≠ B.yp := fun h => hne (by rw [h, Sym2.eq_swap])
            have hprops := B.nbr_y_outside_props hT hab hbp
            refine ⟨b, rfl, ?_, hprops.1, hprops.2.2.1⟩
            dsimp [shiftE]; rw [ite_eq_right hne, ite_eq_left hy]
            simp [Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hab).symm]
          · have hap : a ≠ B.yp := fun h => hne (by rw [h])
            have hprops := B.nbr_y_outside_props hT hab.symm hap
            refine ⟨a, Sym2.eq_swap, ?_, hprops.1, hprops.2.2.1⟩
            dsimp [shiftE]; rw [ite_eq_right hne, ite_eq_left hy]
            simp [Equiv.swap_apply_of_ne_of_ne hprops.2.1 (T.ne_of_adj hab), Sym2.eq_swap]
      by_cases h1 : e₁ ≠ s(B.yp, B.y) ∧ B.y ∈ e₁ <;>
      by_cases h2 : e₂ ≠ s(B.yp, B.y) ∧ B.y ∈ e₂
      · rcases hB_side e₁ he₁ h1.1 h1.2 with ⟨w₁, rfl, hs1, _, _⟩
        rcases hB_side e₂ he₂ h2.1 h2.2 with ⟨w₂, rfl, hs2, hw2B, _⟩
        rw [hs1, hs2, Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨hax, _⟩
        · rfl
        · exfalso
          apply B.not_sideB_of_lt_r hT 0 h0_lt
          change B.sideB B.x
          exact hax ▸ hw2B
      · rcases hB_side e₁ he₁ h1.1 h1.2 with ⟨w₁, _, hs1, _, hnot⟩
        have hs2 : shiftE e₂ = e₂ := by dsimp [shiftE]; split_ifs with ha hb; rfl; exact False.elim (h2 ⟨ha, hb⟩); rfl
        rw [hs1, hs2] at heq; exact False.elim (hnot (SimpleGraph.mem_edgeFinset.mp (heq ▸ he₂)))
      · rcases hB_side e₂ he₂ h2.1 h2.2 with ⟨w₂, _, hs2, _, hnot⟩
        have hs1 : shiftE e₁ = e₁ := by dsimp [shiftE]; split_ifs with ha hb; rfl; exact False.elim (h1 ⟨ha, hb⟩); rfl
        rw [hs1, hs2] at heq; exact False.elim (hnot (SimpleGraph.mem_edgeFinset.mp (heq.symm ▸ he₁)))
      · have hs1 : shiftE e₁ = e₁ := by dsimp [shiftE]; split_ifs with ha hb; rfl; exact False.elim (h1 ⟨ha, hb⟩); rfl
        have hs2 : shiftE e₂ = e₂ := by dsimp [shiftE]; split_ifs with ha hb; rfl; exact False.elim (h2 ⟨ha, hb⟩); rfl
        rwa [hs1, hs2] at heq
    have hcard : Fintype.card {e : Sym2 (Fin n) // e ∈ T.edgeFinset} =
        Fintype.card {e : Sym2 (Fin n) // e ∈ B.gtsGraph.edgeFinset} := by
      simp only [Fintype.card_coe]
      have h1 := hT.card_edgeFinset
      have h2 := (B.gtsGraph_isTree hT).card_edgeFinset
      omega
    exact (Fintype.bijective_iff_injective_and_card fwdE).mpr ⟨hinj, hcard⟩
  let eqE := Equiv.ofBijective fwdE hfwdE_bij
  have hmap_adj : ∀ u v, P.H'.Adj u v ↔
      (subdivGraph B.gtsGraph).Adj (Equiv.sumCongr (Equiv.refl (Fin n)) eqE u)
        (Equiv.sumCongr (Equiv.refl (Fin n)) eqE v) := by
    have hpair : ∀ (v : Fin n) (e : {e : Sym2 (Fin n) // e ∈ T.edgeFinset}),
        P.H'.Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ shiftE e.1 := by
      intro v e
      have hH := B.toSubdivPathGlued_H_eq hT
      have hP_inl_inr : P.H.Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ e.1 := by
        rw [hH]; rfl
      by_cases heB : (Sum.inr e : Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) ∈ P.V_B
      · have he_ne_last : e.1 ≠ s(B.yp, B.y) := by
          intro heq
          have hypB : B.sideB B.yp := (Finset.mem_filter.mp heB).2 B.yp (by rw [heq]; simp)
          exact B.not_sideB_of_lt_r hT ⟨r - 1, by have := B.hr; omega⟩ (by dsimp; have := B.hr; omega) hypB
        have hnotA : ¬P.H_A.Adj (Sum.inl v) (Sum.inr e) := fun h =>
          Finset.disjoint_left.mp P.hAB_disj (P.hA_supp _ _ h).2 heB
        have hnotP : ¬P.H_P.Adj (Sum.inl v) (Sum.inr e) := by
          rintro ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
          · have hi := P.hBP_inter i.succ (h2 ▸ heB)
            have hq : P.q i.succ = Sum.inl B.y := by rw [hi]; exact hPy
            exact nomatch (h2.trans hq)
          · have hi := P.hBP_inter i.castSucc (h2 ▸ heB)
            have hq : P.q i.castSucc = Sum.inl B.y := by rw [hi]; exact hPy
            exact nomatch (h2.trans hq)
        have hHB'_iff : P.H'.Adj (Sum.inl v) (Sum.inr e) ↔ P.H_B'.Adj (Sum.inl v) (Sum.inr e) := by
          change (P.H_A.Adj _ _ ∨ P.H_P.Adj _ _) ∨ P.H_B'.Adj _ _ ↔ _
          tauto
        rw [hHB'_iff]
        have hsw_e : Equiv.swap P.x P.y (Sum.inr e) = Sum.inr e := by
          rw [hPx, hPy]; apply Equiv.swap_apply_of_ne_of_ne <;> simp
        have hsw_v : Equiv.swap P.x P.y (Sum.inl v) = Sum.inl (Equiv.swap B.x B.y v) := by
          rw [hPx, hPy]
          by_cases hvx : v = B.x
          · subst hvx; simp
          · by_cases hvy : v = B.y
            · subst hvy; simp
            · rw [Equiv.swap_apply_of_ne_of_ne hvx hvy,
                Equiv.swap_apply_of_ne_of_ne (by simp [hvx]) (by simp [hvy])]
        change P.H_B.Adj (Equiv.swap P.x P.y (Sum.inl v)) (Equiv.swap P.x P.y (Sum.inr e)) ↔ _
        rw [hsw_e, hsw_v]
        have hHB_eq : P.H_B.Adj (Sum.inl (Equiv.swap B.x B.y v)) (Sum.inr e) ↔
            Equiv.swap B.x B.y v ∈ e.1 := by
          constructor
          · exact fun h => h.1
          · intro hmem
            refine ⟨hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heB).2 _ hmem⟩, heB⟩
        rw [hHB_eq]
        by_cases hy_e : B.y ∈ e.1
        · simp only [shiftE, ite_eq_right he_ne_last, ite_eq_left hy_e]
          constructor
          · intro hm; exact Sym2.mem_map.mpr ⟨Equiv.swap B.x B.y v, hm, Equiv.swap_apply_self _ _ _⟩
          · intro hm
            rcases Sym2.mem_map.mp hm with ⟨w, hw, hwv⟩
            have : w = Equiv.swap B.x B.y v := by rw [← hwv, Equiv.swap_apply_self]
            rwa [← this]
        · simp only [shiftE, ite_eq_right he_ne_last, ite_eq_right hy_e]
          have hx_e : B.x ∉ e.1 := fun hx =>
            B.not_sideB_of_lt_r hT 0 h0_lt ((Finset.mem_filter.mp heB).2 _ hx)
          by_cases hvx : v = B.x
          · subst hvx; simp [hy_e, hx_e]
          · by_cases hvy : v = B.y
            · subst hvy; simp [hy_e, hx_e]
            · rw [Equiv.swap_apply_of_ne_of_ne hvx hvy]
      · have hnotB : ¬P.H_B.Adj (Sum.inl v) (Sum.inr e) := fun h => heB (P.hB_supp _ _ h).2
        have hnotB' : ¬P.H_B'.Adj (Sum.inl v) (Sum.inr e) := by
          intro h
          have hsw_e : Equiv.swap P.x P.y (Sum.inr e) = Sum.inr e := by
            rw [hPx, hPy]; apply Equiv.swap_apply_of_ne_of_ne <;> simp
          have h2 : P.H_B.Adj (Equiv.swap P.x P.y (Sum.inl v)) (Sum.inr e) := by
            simpa [PathGluedPair.H_B', hsw_e] using h
          exact heB (P.hB_supp _ _ h2).2
        have hshift_eq : shiftE e.1 = e.1 := by
          by_cases hep : e.1 = s(B.yp, B.y)
          · simp [shiftE, hep]
          · by_cases hy : B.y ∈ e.1
            · exfalso; apply heB
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases e with ⟨e, he⟩
              induction e using Sym2.ind with
              | _ a b =>
                have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
                have hiff := B.sideB_adj_iff hab hep
                intro w hw
                rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact B.y_mem_sideB
                · exact hiff.mp B.y_mem_sideB
                · exact hiff.mpr B.y_mem_sideB
                · exact B.y_mem_sideB
            · simp [shiftE, hep, hy]
        rw [hshift_eq, ← hP_inl_inr]
        change (P.H_A.Adj _ _ ∨ P.H_P.Adj _ _) ∨ P.H_B'.Adj _ _ ↔
          (P.H_A.Adj _ _ ∨ P.H_P.Adj _ _) ∨ P.H_B.Adj _ _
        tauto
    intro u v
    cases u <;> cases v
    · rename_i u₁ u₂
      simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, subdivGraph]
      have hH := B.toSubdivPathGlued_H_eq hT
      constructor
      · rintro ((hA | hP) | hB')
        · have : P.H.Adj (Sum.inl u₁) (Sum.inl u₂) := Or.inl (Or.inl hA)
          rw [hH] at this; exact this
        · have : P.H.Adj (Sum.inl u₁) (Sum.inl u₂) := Or.inl (Or.inr hP)
          rw [hH] at this; exact this
        · have hsw : ∀ w : Fin n, ∃ w' : Fin n, Equiv.swap P.x P.y (Sum.inl w) = Sum.inl w' := fun w => by
            rw [hPx, hPy]
            by_cases h1 : w = B.x; · exact ⟨B.y, by simp [h1]⟩
            by_cases h2 : w = B.y; · exact ⟨B.x, by simp [h2]⟩
            exact ⟨w, Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2])⟩
          rcases hsw u₁ with ⟨w₁, hw₁⟩; rcases hsw u₂ with ⟨w₂, hw₂⟩
          have hB : P.H_B.Adj (Sum.inl w₁) (Sum.inl w₂) := by
            change P.H_B.Adj (Equiv.swap P.x P.y (Sum.inl u₁)) (Equiv.swap P.x P.y (Sum.inl u₂)) at hB'
            rwa [hw₁, hw₂] at hB'
          have : P.H.Adj (Sum.inl w₁) (Sum.inl w₂) := Or.inr hB
          rw [hH] at this; exact this
      · exact False.elim
    · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, subdivGraph]
      exact hpair _ _
    · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, subdivGraph]
      rw [P.H'.adj_comm]; exact hpair _ _
    · rename_i e₁ e₂
      simp only [Equiv.sumCongr_apply, Sum.map_inr, subdivGraph]
      have hH := B.toSubdivPathGlued_H_eq hT
      constructor
      · rintro ((hA | hP) | hB')
        · have : P.H.Adj (Sum.inr e₁) (Sum.inr e₂) := Or.inl (Or.inl hA)
          rw [hH] at this; exact this
        · have : P.H.Adj (Sum.inr e₁) (Sum.inr e₂) := Or.inl (Or.inr hP)
          rw [hH] at this; exact this
        · have hsw : ∀ e, Equiv.swap P.x P.y (Sum.inr e) = Sum.inr e := fun e => by
            rw [hPx, hPy]; apply Equiv.swap_apply_of_ne_of_ne <;> simp
          have hB : P.H_B.Adj (Sum.inr e₁) (Sum.inr e₂) := by
            change P.H_B.Adj (Equiv.swap P.x P.y (Sum.inr e₁)) (Equiv.swap P.x P.y (Sum.inr e₂)) at hB'
            rwa [hsw, hsw] at hB'
          have : P.H.Adj (Sum.inr e₁) (Sum.inr e₂) := Or.inr hB
          rw [hH] at this; exact this
      · exact False.elim
  exact
    ({ toEquiv := Equiv.sumCongr (Equiv.refl (Fin n)) eqE
       map_rel_iff' := fun {u v} => (hmap_adj u v).symm } : P.H' ≃g subdivGraph B.gtsGraph).symm

/-- **Master GTS Laplacian-Coefficient Monotonicity Theorem**:
If `T` is a tree on `Fin n` (`n >= 1`) with bare path `B`, then `T' = B.gtsGraph` is a tree
satisfying `lapCoeff T' k <= lapCoeff T k` for every `k < n`.
Moreover, if the GTS is nontrivial (`x` has a neighbor outside `B` and `y` has a neighbor
other than `yp`), then strictly `lapCoeff T' 2 < lapCoeff T 2` (and `n >= 3`). -/
theorem lapCoeff_gts_le_and_two_lt [DecidableRel T.Adj] (hT : T.IsTree) :
    (∀ k < n, lapCoeff B.gtsGraph k ≤ lapCoeff T k) ∧
    ((∃ wA, T.Adj B.x wA ∧ wA ≠ B.p ⟨1, by have := B.hr; omega⟩) →
     (∃ wB, T.Adj B.y wB ∧ wB ≠ B.yp) →
     lapCoeff B.gtsGraph 2 < lapCoeff T 2) := by
  classical
  have h0_lt : (0 : Fin (r + 1)).1 < r := by dsimp; have := B.hr; omega
  have hn1 : 1 ≤ n := by
    have h := Fintype.card_pos_iff.mpr ⟨B.x⟩
    rw [Fintype.card_fin] at h; omega
  have hT' : B.gtsGraph.IsTree := B.gtsGraph_isTree hT
  set P := B.toSubdivPathGlued hT
  have hH_eq : P.H = subdivGraph T := B.toSubdivPathGlued_H_eq hT
  have hiso : subdivGraph B.gtsGraph ≃g P.H' := B.subdivGtsIso hT
  obtain ⟨hle_m, hlt2_m⟩ := P.matchingCount_le_and_two_lt
  have hcnt_eq_T : ∀ k, matchingCount P.H k = matchingCount (subdivGraph T) k := fun k => by
    have he : P.H ≃g subdivGraph T :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by intro a b; rw [hH_eq]; rfl }
    exact matchingCount_iso he k
  have hcnt_eq_T' : ∀ k, matchingCount (subdivGraph B.gtsGraph) k = matchingCount P.H' k := fun k =>
    matchingCount_iso hiso k
  constructor
  · intro k hk
    rw [lapCoeff_tree_eq_matchingCount_subdiv hn1 B.gtsGraph hT' hk,
        lapCoeff_tree_eq_matchingCount_subdiv hn1 T hT hk,
        hcnt_eq_T' k, ← hcnt_eq_T k]
    exact_mod_cast hle_m k
  · rintro ⟨wA, hxwA, hwA_ne⟩ ⟨wB, hywB, hwB_ne⟩
    have hpropsB := B.nbr_y_outside_props hT hywB hwB_ne
    have h4 : 2 < n := by
      have hcard : ({B.x, B.y, wB} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact T.ne_of_adj hywB
        · simp [B.x_ne_y, hpropsB.2.1.symm]
      have hle := Finset.card_le_univ ({B.x, B.y, wB} : Finset (Fin n))
      rw [hcard, Fintype.card_fin] at hle; omega
    rw [lapCoeff_tree_eq_matchingCount_subdiv hn1 B.gtsGraph hT' h4,
        lapCoeff_tree_eq_matchingCount_subdiv hn1 T hT h4,
        hcnt_eq_T' 2, ← hcnt_eq_T 2]
    have hPx : P.x = Sum.inl B.x := by
      have h : P.q 0 = Sum.inl (B.p 0) := by unfold P toSubdivPathGlued; simp
      exact h
    have hPy : P.y = Sum.inl B.y := by
      have hev : Even (2 * r) := ⟨r, by omega⟩
      have h : P.q ⟨2 * r, Nat.lt_succ_self (2 * r)⟩ = Sum.inl B.y := by
        unfold P toSubdivPathGlued; dsimp only; rw [dite_eq_left hev]
        congr 2; apply Fin.ext; dsimp; omega
      exact h
    have hexA : ∃ uA, P.H_A.Adj P.x uA := by
      refine ⟨Sum.inr ⟨s(B.x, wA), SimpleGraph.mem_edgeFinset.mpr hxwA⟩, ?_⟩
      rw [hPx]
      have hne_last : s(B.x, wA) ≠ s(B.yp, B.y) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hr1 : r = 1 := by
            have := congrArg Fin.val (B.hp_inj h1); dsimp [x, yp] at this; have := B.hr; omega
          apply hwA_ne
          rw [h2]; unfold y; congr 1; apply Fin.ext; dsimp; omega
        · exact B.x_ne_y h1
      have hwA_notB : ¬B.sideB wA := fun h =>
        B.not_sideB_of_lt_r hT 0 h0_lt ((B.sideB_adj_iff hxwA hne_last).mpr h)
      have hwA_not_p : ∀ j : Fin (r + 1), 0 < j.1 → wA ≠ B.p j := by
        intro j hj0 hEq
        subst hEq
        have hj1 : 1 < j.1 := by
          have : j ≠ ⟨1, by have := B.hr; omega⟩ := fun h => hwA_ne (by rw [h])
          have : j.1 ≠ 1 := fun h => this (Fin.ext h)
          omega
        have h0j : (0 : Fin (r + 1)).1 ≤ j.1 := by dsimp; omega
        let wf := B.walkForward 0 j h0j
        have hnot_e : s(B.p j, B.p 0) ∉ wf.edges := by
          intro hm
          rcases B.walkForward_edges_mem 0 j h0j _ hm with ⟨k, _, hk2, hkeq⟩
          rw [Sym2.eq_iff] at hkeq
          rcases hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv1 := congrArg Fin.val (B.hp_inj h1); dsimp at hv1; omega
          · have hv2 := congrArg Fin.val (B.hp_inj h2)
            have hv1 := congrArg Fin.val (B.hp_inj h1)
            dsimp at hv1 hv2; omega
        have hwf_path : wf.toPath.1.IsPath := wf.toPath.2
        have hnot_e' : s(B.p j, B.p 0) ∉ wf.toPath.1.edges := fun hm =>
          hnot_e (SimpleGraph.Walk.edges_toPath_subset_edges wf hm)
        have hxwA' : T.Adj (B.p j) (B.p 0) := hxwA.symm
        have hcyc : (SimpleGraph.Walk.cons hxwA' wf.toPath.1).IsCycle := by
          rw [SimpleGraph.Walk.cons_isCycle_iff]; exact ⟨hwf_path, hnot_e'⟩
        exact hT.isAcyclic _ hcyc
      have hx_not_p : ∀ j : Fin (r + 1), 0 < j.1 → B.x ≠ B.p j := fun j hj0 hEq => by
        have := congrArg Fin.val (B.hp_inj hEq); simp at this; omega
      refine ⟨by simp [subdivGraph], ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.not_sideB_of_lt_r hT 0 h0_lt, hx_not_p⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact ⟨B.not_sideB_of_lt_r hT 0 h0_lt, hx_not_p⟩
          · exact ⟨hwA_notB, hwA_not_p⟩⟩
    have hexB : ∃ uB, P.H_B.Adj P.y uB := by
      refine ⟨Sum.inr ⟨s(B.y, wB), SimpleGraph.mem_edgeFinset.mpr hywB⟩, ?_⟩
      rw [hPy]
      refine ⟨by simp [subdivGraph], ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.y_mem_sideB⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact B.y_mem_sideB
          · exact hpropsB.1⟩
    exact_mod_cast hlt2_m hexA hexB

end BarePath

end DairykoEntropy
