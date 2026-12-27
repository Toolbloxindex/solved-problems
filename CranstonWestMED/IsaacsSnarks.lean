module

public import CranstonWestMED.TriangleExclusion
public import CranstonWestMED.Truncation

/-!
# Isaacs Flower Snarks and Theorem 5

Formalizes:
- Explicit Isaacs flower snark `isaacsSnark k` on `Fin k × Fin 4` (`0 = a_i`, `1 = b_i`,
  `2 = c_i`, `3 = d_i`) for any `k : ℕ`.
- Lemma 6 (`lemma6_isaacs_props`): for every odd `k ≥ 5`, `isaacsSnark k` is cubic,
  3-connected, not 3-edge-colorable (via the Klein four-group petal invariant), and has
  vertex cover number `2 * k + 1`.
- Theorem 5 (`theorem5_truncated_isaacs`, `theorem5_isaacs_min_and_full`): for every odd
  `k ≥ 5` and every vertex cover `S` of `isaacsSnark k`, `partialTrunc (isaacsSnark k) S`
  is a 3-connected simple cubic graph of order `4 * k + 2 * S.card` admitting no MED
  decomposition; in particular, minimum vertex covers and full truncation yield 3-connected
  counterexamples of orders `8 * k + 2` and `12 * k`.
-/

@[expose] public section

namespace CranstonWestMED

open SimpleGraph

/-! ### Cyclic Index Arithmetic and Isaacs Flower Snark Definition -/

/-- Next index modulo `k` on `Fin k`. -/
def nextIdx {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Previous index modulo `k` on `Fin k`. -/
def prevIdx {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma prevIdx_nextIdx {k : ℕ} (i : Fin k) : prevIdx (nextIdx i) = i := by
  apply Fin.ext
  dsimp only [prevIdx, nextIdx]
  by_cases h : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + k - 1 = i.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hlast : i.val + 1 = k := by omega
    rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    omega

private lemma nextIdx_prevIdx {k : ℕ} (i : Fin k) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  dsimp only [nextIdx, prevIdx]
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
      show k - 1 + 1 = k by omega, Nat.mod_self]
  · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < k),
      show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

private lemma nextIdx_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : nextIdx i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextIdx] at hv
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hlast : i.val + 1 = k := by omega
    rw [hlast, Nat.mod_self] at hv; omega

private lemma prevIdx_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : prevIdx i ≠ i := by
  intro h
  have := congrArg nextIdx h
  rw [nextIdx_prevIdx] at this
  exact nextIdx_ne_self hk i this.symm

private lemma nextIdx_ne_prevIdx {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : nextIdx i ≠ prevIdx i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextIdx, prevIdx] at hv
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv
    omega
  · by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt, show i.val + k - 1 = (i.val - 1) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at hv
      omega
    · have hlast : i.val + 1 = k := by omega
      rw [hlast, Nat.mod_self, show i.val + k - 1 = (i.val - 1) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at hv
      omega

private lemma nextIdx_iterate {k : ℕ} (d : ℕ) (i : Fin k) :
    (nextIdx^[d] i).val = (i.val + d) % k := by
  induction d with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [nextIdx]
    rw [ih, Nat.mod_add_mod, add_assoc]

/-- Forward step along the twisted `2k`-cycle `C_CD` of `J_k`. -/
def cdStep {k : ℕ} (v : Fin k × Fin 4) : Fin k × Fin 4 :=
  if v.1.val + 1 < k then
    (nextIdx v.1, v.2)
  else
    (nextIdx v.1, if v.2 == 2 then 3 else 2)

/-- Backward step along the twisted `2k`-cycle `C_CD` of `J_k`. -/
def cdPrev {k : ℕ} (v : Fin k × Fin 4) : Fin k × Fin 4 :=
  if v.1.val == 0 then
    (prevIdx v.1, if v.2 == 2 then 3 else 2)
  else
    (prevIdx v.1, v.2)

private lemma cdStep_fst {k : ℕ} (v : Fin k × Fin 4) : (cdStep v).1 = nextIdx v.1 := by
  dsimp only [cdStep]; split <;> rfl

private lemma cdPrev_fst {k : ℕ} (v : Fin k × Fin 4) : (cdPrev v).1 = prevIdx v.1 := by
  dsimp only [cdPrev]; split <;> rfl

private lemma cdStep_snd_mem {k : ℕ} (v : Fin k × Fin 4) (hv : v.2 = 2 ∨ v.2 = 3) :
    (cdStep v).2 = 2 ∨ (cdStep v).2 = 3 := by
  dsimp only [cdStep]
  split
  · exact hv
  · rcases hv with h | h <;> simp [h]

private lemma cdPrev_snd_mem {k : ℕ} (v : Fin k × Fin 4) (hv : v.2 = 2 ∨ v.2 = 3) :
    (cdPrev v).2 = 2 ∨ (cdPrev v).2 = 3 := by
  dsimp only [cdPrev]
  split
  · rcases hv with h | h <;> simp [h]
  · exact hv

private lemma cdPrev_cdStep {k : ℕ} (v : Fin k × Fin 4) (hv : v.2 = 2 ∨ v.2 = 3) :
    cdPrev (cdStep v) = v := by
  dsimp only [cdStep, cdPrev]
  by_cases hlt : v.1.val + 1 < k
  · simp only [hlt, ite_true]
    have hne0 : (nextIdx v.1).val ≠ 0 := by
      dsimp only [nextIdx]; rw [Nat.mod_eq_of_lt hlt]; omega
    simp only [beq_iff_eq, hne0, ite_false, prevIdx_nextIdx]
  · have hlast : v.1.val + 1 = k := by have := v.1.isLt; omega
    simp only [hlt, ite_false]
    have h0 : (nextIdx v.1).val = 0 := by
      dsimp only [nextIdx]; rw [hlast, Nat.mod_self]
    simp only [beq_iff_eq, h0, ite_true, prevIdx_nextIdx]
    refine Prod.ext rfl ?_
    rcases hv with h | h <;> simp [h]

private lemma cdStep_cdPrev {k : ℕ} (v : Fin k × Fin 4) (hv : v.2 = 2 ∨ v.2 = 3) :
    cdStep (cdPrev v) = v := by
  dsimp only [cdPrev, cdStep]
  by_cases h0 : v.1.val = 0
  · simp only [beq_iff_eq, h0, ite_true]
    have hnotlt : ¬ (prevIdx v.1).val + 1 < k := by
      dsimp only [prevIdx]
      rw [h0, zero_add, Nat.mod_eq_of_lt (by have := v.1.isLt; omega : k - 1 < k)]
      have := v.1.isLt; omega
    simp only [hnotlt, ite_false, nextIdx_prevIdx]
    refine Prod.ext rfl ?_
    rcases hv with h | h <;> simp [h]
  · simp only [beq_iff_eq, h0, ite_false]
    have hlt : (prevIdx v.1).val + 1 < k := by
      dsimp only [prevIdx]
      have hk := v.1.isLt
      rw [show v.1.val + k - 1 = (v.1.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : v.1.val - 1 < k)]
      omega
    simp only [hlt, ite_true, nextIdx_prevIdx]

/-- Directed adjacency helper for the Isaacs flower snark `J_k`. -/
def isaacsDirAdj {k : ℕ} (u v : Fin k × Fin 4) : Bool :=
  (u.1 == v.1 && u.2 == 0 && v.2 != 0) ||
  (u.2 == 1 && v.2 == 1 && v.1 == nextIdx u.1) ||
  ((u.2 == 2 || u.2 == 3) && v == cdStep u)

/-- Computable symmetric irreflexive adjacency of the Isaacs flower snark `J_k`. -/
def isaacsAdj {k : ℕ} (u v : Fin k × Fin 4) : Bool :=
  u != v && (isaacsDirAdj u v || isaacsDirAdj v u)

/-- The Isaacs flower snark `J_k` on `Fin k × Fin 4` (`0 = a_i`, `1 = b_i`, `2 = c_i`, `3 = d_i`). -/
def isaacsSnark (k : ℕ) : SimpleGraph (Fin k × Fin 4) where
  Adj u v := isaacsAdj u v = true
  symm := ⟨fun u v h => by
    simp only [isaacsAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    simp only [isaacsAdj, Bool.and_eq_true, bne_iff_ne] at h
    exact h.1 rfl⟩

instance (k : ℕ) : DecidableRel (isaacsSnark k).Adj :=
  fun u v => inferInstanceAs (Decidable (isaacsAdj u v = true))

/-! ### Neighborhood Characterization and Cubicity of `J_k` -/

private lemma isaacs_adj_a_iff {k : ℕ} (i : Fin k) (v : Fin k × Fin 4) :
    (isaacsSnark k).Adj (i, 0) v ↔ v = (i, 1) ∨ v = (i, 2) ∨ v = (i, 3) := by
  change isaacsAdj (i, 0) v = true ↔ _
  simp only [isaacsAdj, isaacsDirAdj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨_, ((⟨⟨h1, _⟩, hv0⟩ | ⟨⟨h01, _⟩, _⟩) | ⟨h02 | h03, _⟩) |
        ((⟨⟨_, _⟩, h00⟩ | ⟨⟨_, h01⟩, _⟩) | ⟨hv23, heq⟩)⟩
    · rcases v with ⟨vj, vt⟩; dsimp only at h1 hv0
      subst h1; fin_cases vt
      · exact False.elim (hv0 rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact False.elim ((by decide : (0 : Fin 4) ≠ 1) h01)
    · exact False.elim ((by decide : (0 : Fin 4) ≠ 2) h02)
    · exact False.elim ((by decide : (0 : Fin 4) ≠ 3) h03)
    · exact False.elim (h00 rfl)
    · exact False.elim ((by decide : (0 : Fin 4) ≠ 1) h01)
    · exfalso
      have hsnd := congrArg Prod.snd heq
      rcases cdStep_snd_mem v hv23 with h | h <;> rw [← hsnd] at h <;> simp at h
  · rintro (rfl | rfl | rfl) <;> simp

private lemma isaacs_adj_b_iff {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (v : Fin k × Fin 4) :
    (isaacsSnark k).Adj (i, 1) v ↔ v = (i, 0) ∨ v = (nextIdx i, 1) ∨ v = (prevIdx i, 1) := by
  change isaacsAdj (i, 1) v = true ↔ _
  simp only [isaacsAdj, isaacsDirAdj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨_, ((⟨⟨_, h10⟩, _⟩ | ⟨⟨_, hv1⟩, hvnext⟩) | ⟨h12 | h13, _⟩) |
        ((⟨⟨h1, hv0⟩, _⟩ | ⟨⟨hv1, _⟩, hinext⟩) | ⟨hv23, heq⟩)⟩
    · exact False.elim ((by decide : (1 : Fin 4) ≠ 0) h10)
    · right; left; exact Prod.ext hvnext hv1
    · exact False.elim ((by decide : (1 : Fin 4) ≠ 2) h12)
    · exact False.elim ((by decide : (1 : Fin 4) ≠ 3) h13)
    · left; exact Prod.ext h1 hv0
    · right; right
      have hvprev : v.1 = prevIdx i := by rw [hinext, prevIdx_nextIdx]
      exact Prod.ext hvprev hv1
    · exfalso
      have hsnd := congrArg Prod.snd heq
      rcases cdStep_snd_mem v hv23 with h | h <;> rw [← hsnd] at h <;> simp at h
  · rintro (rfl | rfl | rfl)
    · simp
    · simp [(nextIdx_ne_self hk i).symm]
    · simp [(prevIdx_ne_self hk i).symm, nextIdx_prevIdx]

private lemma isaacs_adj_cd_iff {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (t : Fin 4) (ht : t = 2 ∨ t = 3)
    (v : Fin k × Fin 4) :
    (isaacsSnark k).Adj (i, t) v ↔ v = (i, 0) ∨ v = cdStep (i, t) ∨ v = cdPrev (i, t) := by
  change isaacsAdj (i, t) v = true ↔ _
  simp only [isaacsAdj, isaacsDirAdj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> decide
  have ht1 : t ≠ 1 := by rcases ht with rfl | rfl <;> decide
  constructor
  · rintro ⟨_, ((⟨⟨_, h0⟩, _⟩ | ⟨⟨h1, _⟩, _⟩) | ⟨_, hvstep⟩) |
        ((⟨⟨h1, hv0⟩, _⟩ | ⟨⟨_, h1⟩, _⟩) | ⟨hv23, heq⟩)⟩
    · exact False.elim (ht0 h0)
    · exact False.elim (ht1 h1)
    · right; left; exact hvstep
    · left; exact Prod.ext h1 hv0
    · exact False.elim (ht1 h1)
    · right; right
      have := congrArg cdPrev heq
      rw [cdPrev_cdStep v hv23] at this
      exact this.symm
  · rintro (rfl | rfl | rfl)
    · simp [ht0]
    · refine ⟨fun h => nextIdx_ne_self hk i (by rw [← cdStep_fst (i, t)]; exact (congrArg Prod.fst h).symm),
        Or.inl (Or.inr ⟨ht, rfl⟩)⟩
    · refine ⟨fun h => prevIdx_ne_self hk i (by rw [← cdPrev_fst (i, t)]; exact (congrArg Prod.fst h).symm),
        Or.inr (Or.inr ⟨cdPrev_snd_mem (i, t) ht, (cdStep_cdPrev (i, t) ht).symm⟩)⟩

lemma isaacs_isCubic {k : ℕ} (hk : 3 ≤ k) : IsCubic (isaacsSnark k) := by
  intro ⟨i, t⟩
  rw [← card_neighborFinset_eq_degree]
  fin_cases t
  · change ((isaacsSnark k).neighborFinset (i, 0)).card = 3
    have hnbr : (isaacsSnark k).neighborFinset (i, 0) = {(i, 1), (i, 2), (i, 3)} := by
      ext v; simp [mem_neighborFinset, isaacs_adj_a_iff]
    rw [hnbr, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · change ((isaacsSnark k).neighborFinset (i, 1)).card = 3
    have hnbr : (isaacsSnark k).neighborFinset (i, 1) = {(i, 0), (nextIdx i, 1), (prevIdx i, 1)} := by
      ext v; simp [mem_neighborFinset, isaacs_adj_b_iff (by omega : 2 ≤ k)]
    have hnp : (nextIdx i, (1 : Fin 4)) ≠ (prevIdx i, 1) :=
      fun h => nextIdx_ne_prevIdx hk i (congrArg Prod.fst h)
    rw [hnbr, Finset.card_insert_of_notMem (by simp), Finset.card_pair hnp]
  · change ((isaacsSnark k).neighborFinset (i, 2)).card = 3
    have hnbr : (isaacsSnark k).neighborFinset (i, 2) = {(i, 0), cdStep (i, 2), cdPrev (i, 2)} := by
      ext v; simp [mem_neighborFinset, isaacs_adj_cd_iff (by omega : 2 ≤ k) i 2 (Or.inl rfl)]
    have h0step : (i, (0 : Fin 4)) ≠ cdStep (i, 2) := fun h => by
      have hs := congrArg Prod.snd h
      rcases cdStep_snd_mem (i, 2) (Or.inl rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h'
    have h0prev : (i, (0 : Fin 4)) ≠ cdPrev (i, 2) := fun h => by
      have hs := congrArg Prod.snd h
      rcases cdPrev_snd_mem (i, 2) (Or.inl rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h'
    have hsp : cdStep (i, 2) ≠ cdPrev (i, 2) := fun h =>
      nextIdx_ne_prevIdx hk i (by rw [← cdStep_fst (i, 2), ← cdPrev_fst (i, 2)]; exact congrArg Prod.fst h)
    rw [hnbr, Finset.card_insert_of_notMem (by simp [h0step, h0prev]), Finset.card_pair hsp]
  · change ((isaacsSnark k).neighborFinset (i, 3)).card = 3
    have hnbr : (isaacsSnark k).neighborFinset (i, 3) = {(i, 0), cdStep (i, 3), cdPrev (i, 3)} := by
      ext v; simp [mem_neighborFinset, isaacs_adj_cd_iff (by omega : 2 ≤ k) i 3 (Or.inr rfl)]
    have h0step : (i, (0 : Fin 4)) ≠ cdStep (i, 3) := fun h => by
      have hs := congrArg Prod.snd h
      rcases cdStep_snd_mem (i, 3) (Or.inr rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h'
    have h0prev : (i, (0 : Fin 4)) ≠ cdPrev (i, 3) := fun h => by
      have hs := congrArg Prod.snd h
      rcases cdPrev_snd_mem (i, 3) (Or.inr rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h'
    have hsp : cdStep (i, 3) ≠ cdPrev (i, 3) := fun h =>
      nextIdx_ne_prevIdx hk i (by rw [← cdStep_fst (i, 3), ← cdPrev_fst (i, 3)]; exact congrArg Prod.fst h)
    rw [hnbr, Finset.card_insert_of_notMem (by simp [h0step, h0prev]), Finset.card_pair hsp]

/-! ### Step 1: 3-Connectivity of `J_k` (`k ≥ 5`) -/

/-- Any nontrivial 2-partition of a cycle `Fin m` (`m ≥ 3`) crosses at least two distinct cycle edges. -/
private lemma two_cut_edges_of_fin_cycle (m : ℕ) (hm : 3 ≤ m)
    (P : Fin m → Prop) [DecidablePred P]
    (hT : ∃ x : Fin m, P x) (hF : ∃ y : Fin m, ¬ P y) :
    ∃ a b : Fin m, P a ∧ ¬ P (nextIdx a) ∧ ¬ P b ∧ P (nextIdx b) ∧
      s(a, nextIdx a) ≠ s(b, nextIdx b) := by
  classical
  obtain ⟨x, hx⟩ := hT
  obtain ⟨y, hy⟩ := hF
  have horbit : ∀ u v : Fin m, ∃ d : ℕ, nextIdx^[d] u = v := by
    intro u v
    refine ⟨(v.val + m - u.val) % m, Fin.ext ?_⟩
    rw [nextIdx_iterate]
    have hu := u.isLt; have hv := v.isLt
    by_cases hle : u.val ≤ v.val
    · rw [show v.val + m - u.val = (v.val - u.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : v.val - u.val < m),
        show u.val + (v.val - u.val) = v.val by omega, Nat.mod_eq_of_lt hv]
    · rw [Nat.mod_eq_of_lt (by omega : v.val + m - u.val < m),
        show u.val + (v.val + m - u.val) = v.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  have hex1 : ∃ d : ℕ, ¬ P (nextIdx^[d] x) := by
    obtain ⟨d, hd⟩ := horbit x y; exact ⟨d, hd ▸ hy⟩
  let d1 := Nat.find hex1
  have hd1_spec : ¬ P (nextIdx^[d1] x) := Nat.find_spec hex1
  have hd1_pos : 0 < d1 := by
    by_contra h0
    have hd10 : d1 = 0 := by omega
    rw [hd10, Function.iterate_zero_apply] at hd1_spec
    exact hd1_spec hx
  let a := nextIdx^[d1 - 1] x
  have ha : P a := by
    have hlt : d1 - 1 < d1 := by omega
    exact not_not.mp (Nat.find_min hex1 hlt)
  have ha' : ¬ P (nextIdx a) := by
    have : nextIdx a = nextIdx^[d1] x := by
      dsimp only [a]; rw [← Function.iterate_succ_apply' nextIdx (d1 - 1) x, show (d1 - 1).succ = d1 by omega]
    rw [this]; exact hd1_spec
  have hex2 : ∃ d : ℕ, P (nextIdx^[d] y) := by
    obtain ⟨d, hd⟩ := horbit y x; exact ⟨d, hd ▸ hx⟩
  let d2 := Nat.find hex2
  have hd2_spec : P (nextIdx^[d2] y) := Nat.find_spec hex2
  have hd2_pos : 0 < d2 := by
    by_contra h0
    have hd20 : d2 = 0 := by omega
    rw [hd20, Function.iterate_zero_apply] at hd2_spec
    exact hy hd2_spec
  let b := nextIdx^[d2 - 1] y
  have hb : ¬ P b := Nat.find_min hex2 (by omega)
  have hb' : P (nextIdx b) := by
    have : nextIdx b = nextIdx^[d2] y := by
      dsimp only [b]; rw [← Function.iterate_succ_apply' nextIdx (d2 - 1) y, show (d2 - 1).succ = d2 by omega]
    rw [this]; exact hd2_spec
  refine ⟨a, b, ha, ha', hb, hb', ?_⟩
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hab, _⟩ | ⟨hab', ha'b⟩
  · exact hb (hab ▸ ha)
  · have h2 : nextIdx (nextIdx b) = b := by rw [← hab', ha'b]
    have hprev : nextIdx b = prevIdx b := by
      have := congrArg prevIdx h2
      rwa [prevIdx_nextIdx] at this
    exact nextIdx_ne_prevIdx hm b hprev

/-- Bijective parameterization of the `2k`-cycle `C_CD` by `Fin (2 * k)`. -/
private def cdVert {k : ℕ} (t : Fin (2 * k)) : Fin k × Fin 4 :=
  if h : t.val < k then (⟨t.val, h⟩, 2)
  else (⟨t.val - k, by have := t.isLt; omega⟩, 3)

private lemma cdVert_injective {k : ℕ} : Function.Injective (@cdVert k) := by
  intro s t hst
  dsimp only [cdVert] at hst
  split at hst <;> split at hst
  · exact Fin.ext (congrArg (fun p : Fin k × Fin 4 => p.1.val) hst)
  · exact False.elim ((by decide : (2 : Fin 4) ≠ 3) (congrArg Prod.snd hst))
  · exact False.elim ((by decide : (3 : Fin 4) ≠ 2) (congrArg Prod.snd hst))
  · have h1 := congrArg (fun p : Fin k × Fin 4 => p.1.val) hst
    dsimp only at h1
    have hs := s.isLt; have ht := t.isLt
    exact Fin.ext (by omega)

private lemma cdVert_snd {k : ℕ} (t : Fin (2 * k)) : (cdVert t).2 = 2 ∨ (cdVert t).2 = 3 := by
  dsimp only [cdVert]; split <;> simp

private lemma cdVert_step {k : ℕ} (hk : 2 ≤ k) (t : Fin (2 * k)) :
    cdStep (cdVert t) = cdVert (nextIdx t) := by
  have ht := t.isLt
  dsimp only [cdVert, cdStep, nextIdx]
  by_cases h1 : t.val + 1 < k
  · have htk : t.val < k := by omega
    simp only [htk, h1, dite_true, ite_true, Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * k),
      Nat.mod_eq_of_lt h1]
  · by_cases h2 : t.val < k
    · have hlast : t.val + 1 = k := by omega
      have hnotlt : ¬ (t.val + 1) % (2 * k) < k := by
        rw [hlast, Nat.mod_eq_of_lt (by omega : k < 2 * k)]; omega
      simp only [h2, h1, hnotlt, dite_true, dite_false, ite_false]
      apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [hlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega : k < 2 * k), Nat.sub_self]
      · rfl
    · by_cases h3 : t.val + 1 < 2 * k
      · have hsub : t.val - k + 1 < k := by omega
        have hmod : (t.val + 1) % (2 * k) = t.val + 1 := Nat.mod_eq_of_lt h3
        have hnotlt : ¬ (t.val + 1) % (2 * k) < k := by omega
        simp only [h2, hsub, hnotlt, dite_false, ite_true]
        apply Prod.ext
        · apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt hsub, hmod]; omega
        · rfl
      · have hlast : t.val + 1 = 2 * k := by omega
        have hsub : ¬ t.val - k + 1 < k := by omega
        have hmod : (t.val + 1) % (2 * k) = 0 := by rw [hlast, Nat.mod_self]
        have hlt0 : (t.val + 1) % (2 * k) < k := by omega
        simp only [h2, hsub, hlt0, dite_false, dite_true, ite_false]
        apply Prod.ext
        · apply Fin.ext; dsimp only
          rw [show t.val - k + 1 = k by omega, Nat.mod_self, hmod]
        · rfl

private lemma cdVert_adj {k : ℕ} (hk : 2 ≤ k) (t : Fin (2 * k)) :
    (isaacsSnark k).Adj (cdVert t) (cdVert (nextIdx t)) := by
  rw [← cdVert_step hk t]
  rcases h : cdVert t with ⟨i, s⟩
  have hs : s = 2 ∨ s = 3 := by
    have := cdVert_snd t; rwa [h] at this
  exact (isaacs_adj_cd_iff hk i s hs _).mpr (Or.inr (Or.inl rfl))

lemma isaacs_is3Connected {k : ℕ} (hk : 5 ≤ k) : Is3Connected (isaacsSnark k) := by
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hcard : 4 ≤ Fintype.card (Fin k × Fin 4) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  rw [prop1_cubic_kappa_eq_lambda (isaacsSnark k) (isaacs_isCubic hk3) hcard,
    isEdgeConnected_three_iff_edgeCut]
  intro U hUne hUnuniv
  by_contra hlt3
  push Not at hlt3
  -- Helper: check if `U` splits the `C_B` cycle or the `C_CD` cycle.
  by_cases hsplitB : (∃ i : Fin k, (i, (1 : Fin 4)) ∈ U) ∧ (∃ j : Fin k, (j, (1 : Fin 4)) ∉ U)
  · obtain ⟨a, b, ha, ha', hb, hb', hab_ne⟩ :=
      two_cut_edges_of_fin_cycle k hk3 (fun i => (i, (1 : Fin 4)) ∈ U) hsplitB.1 hsplitB.2
    let e1 : Sym2 (Fin k × Fin 4) := s((a, 1), (nextIdx a, 1))
    let e2 : Sym2 (Fin k × Fin 4) := s((b, 1), (nextIdx b, 1))
    have he1 : e1 ∈ edgeCut (isaacsSnark k) U :=
      mk_mem_edgeCut ((isaacs_adj_b_iff hk2 a _).mpr (Or.inr (Or.inl rfl))) ha ha'
    have he2 : e2 ∈ edgeCut (isaacsSnark k) U := by
      have := mk_mem_edgeCut ((isaacs_adj_b_iff hk2 b _).mpr (Or.inr (Or.inl rfl))).symm hb' hb
      rwa [Sym2.eq_swap] at this
    have he12 : e1 ≠ e2 := by
      intro heq
      apply hab_ne
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    -- Any non-`C_B` edge in `edgeCut` produces a 3rd cut edge, contradicting `card < 3`.
    have hno_nonB : ∀ u v : Fin k × Fin 4, (isaacsSnark k).Adj u v →
        (u.2 ≠ 1 ∨ v.2 ≠ 1) → (u ∈ U ↔ v ∈ U) := by
      intro u v huv hnotB
      have hne_e : ∀ w : Fin k, s(u, v) ≠ s((w, (1 : Fin 4)), (nextIdx w, 1)) := by
        intro w heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rcases hnotB with hu1 | hv1
          · exact hu1 (congrArg Prod.snd hu)
          · exact hv1 (congrArg Prod.snd hv)
        · rcases hnotB with hu1 | hv1
          · exact hu1 (congrArg Prod.snd hu)
          · exact hv1 (congrArg Prod.snd hv)
      constructor <;> intro hm
      · by_contra hnv
        have he3 : s(u, v) ∈ edgeCut (isaacsSnark k) U := mk_mem_edgeCut huv hm hnv
        have hsub : ({e1, e2, s(u, v)} : Finset _) ⊆ edgeCut (isaacsSnark k) U := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        have hnot1 : e1 ∉ ({e2, s(u, v)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨he12, (hne_e a).symm⟩
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair (hne_e b).symm] at hle
        omega
      · by_contra hnu
        have he3 : s(v, u) ∈ edgeCut (isaacsSnark k) U := mk_mem_edgeCut huv.symm hm hnu
        have he3' : s(u, v) ∈ edgeCut (isaacsSnark k) U := by rwa [Sym2.eq_swap] at he3
        have hsub : ({e1, e2, s(u, v)} : Finset _) ⊆ edgeCut (isaacsSnark k) U := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        have hnot1 : e1 ∉ ({e2, s(u, v)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨he12, (hne_e a).symm⟩
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair (hne_e b).symm] at hle
        omega
    -- Therefore `(i, 1) ∈ U ↔ (i, 0) ∈ U ↔ (i, 2) ∈ U`, so `U` also splits `C_CD`, contradiction!
    have h12_iff : ∀ i : Fin k, (i, (1 : Fin 4)) ∈ U ↔ (i, (2 : Fin 4)) ∈ U := by
      intro i
      have h10 := hno_nonB (i, 0) (i, 1) ((isaacs_adj_a_iff i _).mpr (Or.inl rfl)) (Or.inl (by simp))
      have h20 := hno_nonB (i, 0) (i, 2) ((isaacs_adj_a_iff i _).mpr (Or.inr (Or.inl rfl))) (Or.inl (by simp))
      exact h10.symm.trans h20
    obtain ⟨i0, hi0⟩ := hsplitB.1
    obtain ⟨j0, hj0⟩ := hsplitB.2
    have hTcd : ∃ t : Fin (2 * k), cdVert t ∈ U := by
      refine ⟨⟨i0.val, by have := i0.isLt; omega⟩, ?_⟩
      dsimp only [cdVert]; simp only [i0.isLt, dite_true]
      exact (h12_iff i0).mp hi0
    have hFcd : ∃ t : Fin (2 * k), cdVert t ∉ U := by
      refine ⟨⟨j0.val, by have := j0.isLt; omega⟩, ?_⟩
      dsimp only [cdVert]; simp only [j0.isLt, dite_true]
      exact fun h => hj0 ((h12_iff j0).mpr h)
    obtain ⟨t, _, ht, ht', _, _, _⟩ :=
      two_cut_edges_of_fin_cycle (2 * k) (by omega) (fun s => cdVert s ∈ U) hTcd hFcd
    have hne1 : (cdVert t).2 ≠ 1 := by rcases cdVert_snd t with h | h <;> rw [h] <;> decide
    exact ht' ((hno_nonB _ _ (cdVert_adj hk2 t) (Or.inl hne1)).mp ht)
  · by_cases hsplitCD : (∃ t : Fin (2 * k), cdVert t ∈ U) ∧ (∃ s : Fin (2 * k), cdVert s ∉ U)
    · obtain ⟨a, b, ha, ha', hb, hb', hab_ne⟩ :=
        two_cut_edges_of_fin_cycle (2 * k) (by omega) (fun t => cdVert t ∈ U) hsplitCD.1 hsplitCD.2
      let e1 : Sym2 (Fin k × Fin 4) := s(cdVert a, cdVert (nextIdx a))
      let e2 : Sym2 (Fin k × Fin 4) := s(cdVert b, cdVert (nextIdx b))
      have he1 : e1 ∈ edgeCut (isaacsSnark k) U := mk_mem_edgeCut (cdVert_adj hk2 a) ha ha'
      have he2 : e2 ∈ edgeCut (isaacsSnark k) U := by
        have := mk_mem_edgeCut (cdVert_adj hk2 b).symm hb' hb
        rwa [Sym2.eq_swap] at this
      have he12 : e1 ≠ e2 := by
        intro heq
        apply hab_ne
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨cdVert_injective h1, cdVert_injective h2⟩
        · exact Or.inr ⟨cdVert_injective h1, cdVert_injective h2⟩
      have hno_nonCD : ∀ u v : Fin k × Fin 4, (isaacsSnark k).Adj u v →
          (u.2 = 0 ∨ v.2 = 0 ∨ u.2 = 1 ∨ v.2 = 1) → (u ∈ U ↔ v ∈ U) := by
        intro u v huv hnotCD
        have hne_e : ∀ w : Fin (2 * k), s(u, v) ≠ s(cdVert w, cdVert (nextIdx w)) := by
          intro w heq
          have hcd_ne01 : ∀ z : Fin (2 * k), (cdVert z).2 ≠ 0 ∧ (cdVert z).2 ≠ 1 := by
            intro z; rcases cdVert_snd z with h | h <;> rw [h] <;> decide
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rcases hnotCD with hu0 | hv0 | hu1 | hv1
            · exact (hcd_ne01 w).1 (hu ▸ hu0)
            · exact (hcd_ne01 (nextIdx w)).1 (hv ▸ hv0)
            · exact (hcd_ne01 w).2 (hu ▸ hu1)
            · exact (hcd_ne01 (nextIdx w)).2 (hv ▸ hv1)
          · rcases hnotCD with hu0 | hv0 | hu1 | hv1
            · exact (hcd_ne01 (nextIdx w)).1 (hu ▸ hu0)
            · exact (hcd_ne01 w).1 (hv ▸ hv0)
            · exact (hcd_ne01 (nextIdx w)).2 (hu ▸ hu1)
            · exact (hcd_ne01 w).2 (hv ▸ hv1)
        constructor <;> intro hm
        · by_contra hnv
          have he3 : s(u, v) ∈ edgeCut (isaacsSnark k) U := mk_mem_edgeCut huv hm hnv
          have hsub : ({e1, e2, s(u, v)} : Finset _) ⊆ edgeCut (isaacsSnark k) U := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          have hnot1 : e1 ∉ ({e2, s(u, v)} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨he12, (hne_e a).symm⟩
          rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair (hne_e b).symm] at hle
          omega
        · by_contra hnu
          have he3 : s(v, u) ∈ edgeCut (isaacsSnark k) U := mk_mem_edgeCut huv.symm hm hnu
          have he3' : s(u, v) ∈ edgeCut (isaacsSnark k) U := by rwa [Sym2.eq_swap] at he3
          have hsub : ({e1, e2, s(u, v)} : Finset _) ⊆ edgeCut (isaacsSnark k) U := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          have hnot1 : e1 ∉ ({e2, s(u, v)} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨he12, (hne_e a).symm⟩
          rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair (hne_e b).symm] at hle
          omega
      -- Every `cdVert t` has same `U`-membership as `((cdVert t).1, 1)`, so `U` splits `C_B`!
      have hcd_b : ∀ t : Fin (2 * k), cdVert t ∈ U ↔ ((cdVert t).1, (1 : Fin 4)) ∈ U := by
        intro t
        have h10 := hno_nonCD ((cdVert t).1, 0) ((cdVert t).1, 1)
          ((isaacs_adj_a_iff _ _).mpr (Or.inl rfl)) (Or.inl rfl)
        rcases cdVert_snd t with h2 | h3
        · have heq : cdVert t = ((cdVert t).1, 2) := Prod.ext rfl h2
          rw [heq]
          have h20 := hno_nonCD ((cdVert t).1, 0) ((cdVert t).1, 2)
            ((isaacs_adj_a_iff _ _).mpr (Or.inr (Or.inl rfl))) (Or.inl rfl)
          exact h20.symm.trans h10
        · have heq : cdVert t = ((cdVert t).1, 3) := Prod.ext rfl h3
          rw [heq]
          have h30 := hno_nonCD ((cdVert t).1, 0) ((cdVert t).1, 3)
            ((isaacs_adj_a_iff _ _).mpr (Or.inr (Or.inr rfl))) (Or.inl rfl)
          exact h30.symm.trans h10
      obtain ⟨t0, ht0⟩ := hsplitCD.1
      obtain ⟨s0, hs0⟩ := hsplitCD.2
      exact hsplitB ⟨⟨(cdVert t0).1, (hcd_b t0).mp ht0⟩,
        ⟨(cdVert s0).1, fun h => hs0 ((hcd_b s0).mpr h)⟩⟩
    · -- Neither `C_B` nor `C_CD` is split by `U`.
      have hB_unif : (∀ i : Fin k, (i, (1 : Fin 4)) ∈ U) ∨ (∀ i : Fin k, (i, (1 : Fin 4)) ∉ U) := by
        by_contra h
        push Not at h
        exact hsplitB ⟨h.2, h.1⟩
      have hCD_unif : (∀ t : Fin (2 * k), cdVert t ∈ U) ∨ (∀ t : Fin (2 * k), cdVert t ∉ U) := by
        by_contra h
        push Not at h
        exact hsplitCD ⟨h.2, h.1⟩
      have hcd_all : ∀ (S : Finset (Fin k × Fin 4)),
          (∀ t : Fin (2 * k), cdVert t ∈ S) →
          ∀ i : Fin k, (i, (2 : Fin 4)) ∈ S ∧ (i, (3 : Fin 4)) ∈ S := by
        intro S hall i
        constructor
        · have := hall ⟨i.val, by have := i.isLt; omega⟩
          dsimp only [cdVert] at this; simp only [i.isLt, dite_true] at this; exact this
        · have := hall ⟨i.val + k, by have := i.isLt; omega⟩
          dsimp only [cdVert] at this
          have hnotlt : ¬ i.val + k < k := by omega
          simp only [hnotlt, dite_false] at this
          have heq : (⟨i.val + k - k, by have := i.isLt; omega⟩ : Fin k) = i :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at this
      have hcd_none : ∀ (S : Finset (Fin k × Fin 4)),
          (∀ t : Fin (2 * k), cdVert t ∉ S) →
          ∀ i : Fin k, (i, (2 : Fin 4)) ∉ S ∧ (i, (3 : Fin 4)) ∉ S := by
        intro S hnone i
        constructor
        · have := hnone ⟨i.val, by have := i.isLt; omega⟩
          dsimp only [cdVert] at this; simp only [i.isLt, dite_true] at this; exact this
        · have := hnone ⟨i.val + k, by have := i.isLt; omega⟩
          dsimp only [cdVert] at this
          have hnotlt : ¬ i.val + k < k := by omega
          simp only [hnotlt, dite_false] at this
          have heq : (⟨i.val + k - k, by have := i.isLt; omega⟩ : Fin k) = i :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at this
      -- Handle the 4 uniform combinations cleanly (using `U` or `Uᶜ`, which have the same edge cut).
      have hsep_contra : ∀ (S : Finset (Fin k × Fin 4)),
          (edgeCut (isaacsSnark k) S).card < 3 →
          (∀ i : Fin k, (i, (1 : Fin 4)) ∈ S) →
          (∀ i : Fin k, (i, (2 : Fin 4)) ∉ S) → False := by
        intro S hcardS hallB hnoneC
        let f : Fin k → Sym2 (Fin k × Fin 4) := fun i =>
          if (i, (0 : Fin 4)) ∈ S then s((i, 0), (i, 2)) else s((i, 0), (i, 1))
        have hf_mem : ∀ i : Fin k, f i ∈ edgeCut (isaacsSnark k) S := by
          intro i
          dsimp only [f]
          split_ifs with h0
          · exact mk_mem_edgeCut ((isaacs_adj_a_iff i _).mpr (Or.inr (Or.inl rfl))) h0 (hnoneC i)
          · have := mk_mem_edgeCut ((isaacs_adj_a_iff i _).mpr (Or.inl rfl)).symm (hallB i) h0
            rwa [Sym2.eq_swap] at this
        have hf_inj : Function.Injective f := by
          intro i j hij
          dsimp only [f] at hij
          split_ifs at hij <;> rw [Sym2.eq_iff] at hij <;> rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact congrArg Prod.fst h1
          · exact False.elim ((by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h1))
          · exact congrArg Prod.fst h1
          · exact False.elim ((by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd h1))
          · exact congrArg Prod.fst h1
          · exact False.elim ((by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h1))
          · exact congrArg Prod.fst h1
          · exact False.elim ((by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd h1))
        have hsub : (Finset.univ : Finset (Fin k)).image f ⊆ edgeCut (isaacsSnark k) S :=
          Finset.image_subset_iff.mpr (fun i _ => hf_mem i)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hle
        omega
      have hall_contra : ∀ (S : Finset (Fin k × Fin 4)),
          (edgeCut (isaacsSnark k) S).card < 3 →
          Sᶜ.Nonempty →
          (∀ i : Fin k, (i, (1 : Fin 4)) ∈ S) →
          (∀ i : Fin k, (i, (2 : Fin 4)) ∈ S ∧ (i, (3 : Fin 4)) ∈ S) → False := by
        intro S hcardS hSnuniv hallB hallCD
        obtain ⟨⟨i, t⟩, hw_compl⟩ := hSnuniv
        have hw : (i, t) ∉ S := Finset.mem_compl.mp hw_compl
        have ht0 : t = 0 := by
          fin_cases t
          · rfl
          · exact False.elim (hw (hallB i))
          · exact False.elim (hw (hallCD i).1)
          · exact False.elim (hw (hallCD i).2)
        subst ht0
        have he1 : s((i, (1 : Fin 4)), (i, 0)) ∈ edgeCut (isaacsSnark k) S :=
          mk_mem_edgeCut ((isaacs_adj_a_iff i _).mpr (Or.inl rfl)).symm (hallB i) hw
        have he2 : s((i, (2 : Fin 4)), (i, 0)) ∈ edgeCut (isaacsSnark k) S :=
          mk_mem_edgeCut ((isaacs_adj_a_iff i _).mpr (Or.inr (Or.inl rfl))).symm (hallCD i).1 hw
        have he3 : s((i, (3 : Fin 4)), (i, 0)) ∈ edgeCut (isaacsSnark k) S :=
          mk_mem_edgeCut ((isaacs_adj_a_iff i _).mpr (Or.inr (Or.inr rfl))).symm (hallCD i).2 hw
        have h12 : s((i, (1 : Fin 4)), (i, 0)) ≠ s((i, (2 : Fin 4)), (i, 0)) := by
          intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            have hs := congrArg Prod.snd h' <;> simp at hs
        have h13 : s((i, (1 : Fin 4)), (i, 0)) ≠ s((i, (3 : Fin 4)), (i, 0)) := by
          intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            have hs := congrArg Prod.snd h' <;> simp at hs
        have h23 : s((i, (2 : Fin 4)), (i, 0)) ≠ s((i, (3 : Fin 4)), (i, 0)) := by
          intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            have hs := congrArg Prod.snd h' <;> simp at hs
        have hsub : ({s((i, (1 : Fin 4)), (i, 0)), s((i, (2 : Fin 4)), (i, 0)),
            s((i, (3 : Fin 4)), (i, 0))} : Finset _) ⊆ edgeCut (isaacsSnark k) S := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hle
        omega
      rcases hB_unif with hallB | hnoneB <;> rcases hCD_unif with hallCD | hnoneCD
      · exact hall_contra U hlt3 hUnuniv hallB (hcd_all U hallCD)
      · exact hsep_contra U hlt3 hallB (fun i => (hcd_none U hnoneCD i).1)
      · have hcardC : (edgeCut (isaacsSnark k) Uᶜ).card < 3 := by rwa [edgeCut_compl]
        exact hsep_contra Uᶜ hcardC
          (fun i => Finset.mem_compl.mpr (hnoneB i))
          (fun i h => (Finset.mem_compl.mp h) (hcd_all U hallCD i).1)
      · have hcardC : (edgeCut (isaacsSnark k) Uᶜ).card < 3 := by rwa [edgeCut_compl]
        have hCnuniv : (Uᶜ)ᶜ.Nonempty := by simpa using hUne
        exact hall_contra Uᶜ hcardC hCnuniv
          (fun i => Finset.mem_compl.mpr (hnoneB i))
          (fun i => ⟨Finset.mem_compl.mpr (hcd_none U hnoneCD i).1,
            Finset.mem_compl.mpr (hcd_none U hnoneCD i).2⟩)

/-! ### Step 2: Non-3-Edge-Colorability of `J_k` (Klein Four-Group Petal Invariant) -/

private def toK4 : Fin 3 → Bool × Bool
  | 0 => (true, false)
  | 1 => (false, true)
  | 2 => (true, true)

private def k4Xor (p q : Bool × Bool) : Bool × Bool :=
  (xor p.1 q.1, xor p.2 q.2)

private def tripleSum (a b c : Fin 3) : Bool × Bool :=
  k4Xor (toK4 a) (k4Xor (toK4 b) (toK4 c))

private def tripleParity (a b c : Fin 3) : Bool :=
  (a == 0 && b == 1 && c == 2) ||
  (a == 1 && b == 2 && c == 0) ||
  (a == 2 && b == 0 && c == 1)

private def repColor (a b c : Fin 3) : Fin 3 :=
  if a == b then a else c

private def repBit (a b c : Fin 3) : Bool :=
  match tripleSum a b c with
  | (true, false) => repColor a b c == 1
  | _ => repColor a b c == 0

/-- Boolean checker for the local proper 3-edge-coloring transition across one petal `V_i`. -/
private def petalStepBool (a b c a' b' c' : Fin 3) : Bool :=
  (List.finRange 3).any (fun sb =>
    (List.finRange 3).any (fun sc =>
      (List.finRange 3).any (fun sd =>
        (sb != a) && (sb != a') && (a != a') &&
        (sc != b) && (sc != b') && (b != b') &&
        (sd != c) && (sd != c') && (c != c') &&
        (sb != sc) && (sb != sd) && (sc != sd))))

/-- Local proper 3-edge-coloring transition across one petal `V_i` of `J_k`. -/
private def PetalStep (a b c a' b' c' : Fin 3) : Prop :=
  ∃ sb sc sd : Fin 3,
    sb ≠ a ∧ sb ≠ a' ∧ a ≠ a' ∧
    sc ≠ b ∧ sc ≠ b' ∧ b ≠ b' ∧
    sd ≠ c ∧ sd ≠ c' ∧ c ≠ c' ∧
    sb ≠ sc ∧ sb ≠ sd ∧ sc ≠ sd

private lemma petalStep_toBool {a b c a' b' c' : Fin 3} (h : PetalStep a b c a' b' c') :
    petalStepBool a b c a' b' c' = true := by
  obtain ⟨sb, sc, sd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  simp only [petalStepBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    bne_iff_ne]
  exact ⟨sb, sc, sd, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩⟩

private lemma petalStep_sum (a b c a' b' c' : Fin 3) (h : PetalStep a b c a' b' c') :
    tripleSum a' b' c' = tripleSum a b c := by
  have hb := petalStep_toBool h
  clear h
  revert a b c a' b' c' hb; decide

private lemma petalStep_parity (a b c a' b' c' : Fin 3) (h : PetalStep a b c a' b' c')
    (hs : tripleSum a b c = (false, false)) :
    tripleParity a' b' c' = tripleParity a b c := by
  have hb := petalStep_toBool h
  clear h
  revert a b c a' b' c' hb hs; decide

private lemma swap_flips_parity (a b c : Fin 3) (hs : tripleSum a b c = (false, false)) :
    tripleParity a c b ≠ tripleParity a b c := by
  revert a b c hs; decide

private lemma petalStep_repBit (a b c a' b' c' : Fin 3) (h : PetalStep a b c a' b' c')
    (hs : tripleSum a b c ≠ (false, false)) :
    repBit a' b' c' = !(repBit a b c) := by
  have hb := petalStep_toBool h
  clear h
  revert a b c a' b' c' hb hs; decide

private lemma swap_preserves_repBit (a b c : Fin 3) (hs : tripleSum a b c ≠ (false, false)) :
    repBit a c b = repBit a b c := by
  revert a b c hs; decide

lemma isaacs_not_3ec {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) :
    ¬ HasProper3EdgeColoring (isaacsSnark k) := by
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  rintro ⟨C, hprop⟩
  have hne_col : ∀ u v w : Fin k × Fin 4,
      (huv : (isaacsSnark k).Adj u v) → (huw : (isaacsSnark k).Adj u w) → v ≠ w →
      C.get u v huv ≠ C.get u w huw := fun _ _ _ huv huw hvw => hprop huv huw hvw
  -- Outgoing edge colors `(x i, y i, z i)` leaving petal `i` to petal `i + 1`.
  have hb_adj : ∀ i : Fin k, (isaacsSnark k).Adj (i, 1) (nextIdx i, 1) :=
    fun i => (isaacs_adj_b_iff hk2 i _).mpr (Or.inr (Or.inl rfl))
  have hc_adj : ∀ i : Fin k, (isaacsSnark k).Adj (i, 2) (cdStep (i, 2)) :=
    fun i => (isaacs_adj_cd_iff hk2 i 2 (Or.inl rfl) _).mpr (Or.inr (Or.inl rfl))
  have hd_adj : ∀ i : Fin k, (isaacsSnark k).Adj (i, 3) (cdStep (i, 3)) :=
    fun i => (isaacs_adj_cd_iff hk2 i 3 (Or.inr rfl) _).mpr (Or.inr (Or.inl rfl))
  let x : Fin k → Fin 3 := fun i => C.get (i, 1) (nextIdx i, 1) (hb_adj i)
  let y : Fin k → Fin 3 := fun i => C.get (i, 2) (cdStep (i, 2)) (hc_adj i)
  let z : Fin k → Fin 3 := fun i => C.get (i, 3) (cdStep (i, 3)) (hd_adj i)
  let last : Fin k := ⟨k - 1, by omega⟩
  -- Sequence `T j` (`0 ≤ j ≤ k`): `T 0` is the twisted triple entering petal `0`,
  -- and `T (j + 1)` is the outgoing triple leaving petal `j`.
  let T : (j : ℕ) → j ≤ k → Fin 3 × Fin 3 × Fin 3 := fun j hj =>
    if h0 : j = 0 then (x last, z last, y last)
    else
      let idx : Fin k := ⟨j - 1, by omega⟩
      (x idx, y idx, z idx)
  -- Each petal `j` (`j < k`) satisfies `PetalStep (T j) (T (j + 1))`.
  have hstep : ∀ (j : ℕ) (hj : j < k),
      let p := T j (by omega)
      let q := T (j + 1) (by omega)
      PetalStep p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
    intro j hj
    let idx : Fin k := ⟨j, hj⟩
    have hab : (isaacsSnark k).Adj (idx, 0) (idx, 1) := (isaacs_adj_a_iff idx _).mpr (Or.inl rfl)
    have hac : (isaacsSnark k).Adj (idx, 0) (idx, 2) := (isaacs_adj_a_iff idx _).mpr (Or.inr (Or.inl rfl))
    have had : (isaacsSnark k).Adj (idx, 0) (idx, 3) := (isaacs_adj_a_iff idx _).mpr (Or.inr (Or.inr rfl))
    have hpb : (isaacsSnark k).Adj (idx, 1) (prevIdx idx, 1) :=
      (isaacs_adj_b_iff hk2 idx _).mpr (Or.inr (Or.inr rfl))
    have hpc : (isaacsSnark k).Adj (idx, 2) (cdPrev (idx, 2)) :=
      (isaacs_adj_cd_iff hk2 idx 2 (Or.inl rfl) _).mpr (Or.inr (Or.inr rfl))
    have hpd : (isaacsSnark k).Adj (idx, 3) (cdPrev (idx, 3)) :=
      (isaacs_adj_cd_iff hk2 idx 3 (Or.inr rfl) _).mpr (Or.inr (Or.inr rfl))
    -- Match `(T j)` with the incoming edge colors at `(idx, 1), (idx, 2), (idx, 3)`.
    have hT_next : T (j + 1) (by omega) = (x idx, y idx, z idx) := by
      dsimp only [T]
      simp only [Nat.add_one_ne_zero, dite_false]
      rfl
    have hT_prev : T j (by omega) =
        (C.get (idx, 1) (prevIdx idx, 1) hpb,
         C.get (idx, 2) (cdPrev (idx, 2)) hpc,
         C.get (idx, 3) (cdPrev (idx, 3)) hpd) := by
      have hget_eq : ∀ {u₁ v₁ u₂ v₂ : Fin k × Fin 4}
          (h1 : (isaacsSnark k).Adj u₁ v₁) (h2 : (isaacsSnark k).Adj u₂ v₂),
          u₁ = u₂ → v₁ = v₂ → C.get u₁ v₁ h1 = C.get u₂ v₂ h2 := by
        intro u₁ v₁ u₂ v₂ h1 h2 hu hv; subst hu hv; rfl
      by_cases hj0 : j = 0
      · subst hj0
        dsimp only [T]
        simp only [dite_true]
        have hprev0 : prevIdx idx = last := by
          apply Fin.ext; dsimp only [prevIdx, idx, last]
          rw [zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
        have hnext_last : nextIdx last = idx := by
          rw [← hprev0, nextIdx_prevIdx]
        have hstep_last2 : cdStep (last, 2) = (idx, 3) := by
          dsimp only [cdStep]
          have hnotlt : ¬ last.val + 1 < k := by dsimp [last]; omega
          simp only [hnotlt, ite_false, hnext_last]; rfl
        have hstep_last3 : cdStep (last, 3) = (idx, 2) := by
          dsimp only [cdStep]
          have hnotlt : ¬ last.val + 1 < k := by dsimp [last]; omega
          simp only [hnotlt, ite_false, hnext_last]; rfl
        have hprev_02 : cdPrev (idx, 2) = (last, 3) := by
          rw [← hstep_last3, cdPrev_cdStep _ (Or.inr rfl)]
        have hprev_03 : cdPrev (idx, 3) = (last, 2) := by
          rw [← hstep_last2, cdPrev_cdStep _ (Or.inl rfl)]
        apply Prod.ext
        · dsimp only [x]
          rw [C.get_comm (nextIdx last, 1) (last, 1)]
          exact hget_eq _ _ (Prod.ext hnext_last rfl) (Prod.ext hprev0.symm rfl)
        · apply Prod.ext
          · dsimp only [z]
            rw [C.get_comm (cdStep (last, 3)) (last, 3)]
            exact hget_eq _ _ hstep_last3 hprev_02.symm
          · dsimp only [y]
            rw [C.get_comm (cdStep (last, 2)) (last, 2)]
            exact hget_eq _ _ hstep_last2 hprev_03.symm
      · dsimp only [T]
        simp only [hj0, dite_false]
        let prev : Fin k := ⟨j - 1, by omega⟩
        have hprev_eq : prevIdx idx = prev := by
          apply Fin.ext; dsimp only [prevIdx, idx, prev]
          rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : j - 1 < k)]
        have hnext_prev : nextIdx prev = idx := by
          rw [← hprev_eq, nextIdx_prevIdx]
        have hprev_lt : prev.val + 1 < k := by dsimp [prev]; omega
        have hstep_prev2 : cdStep (prev, 2) = (idx, 2) := by
          dsimp only [cdStep]; simp only [hprev_lt, ite_true, hnext_prev]
        have hstep_prev3 : cdStep (prev, 3) = (idx, 3) := by
          dsimp only [cdStep]; simp only [hprev_lt, ite_true, hnext_prev]
        have hprev_i2 : cdPrev (idx, 2) = (prev, 2) := by
          rw [← hstep_prev2, cdPrev_cdStep _ (Or.inl rfl)]
        have hprev_i3 : cdPrev (idx, 3) = (prev, 3) := by
          rw [← hstep_prev3, cdPrev_cdStep _ (Or.inr rfl)]
        apply Prod.ext
        · dsimp only [x]
          rw [C.get_comm (nextIdx prev, 1) (prev, 1)]
          exact hget_eq _ _ (Prod.ext hnext_prev rfl) (Prod.ext hprev_eq.symm rfl)
        · apply Prod.ext
          · dsimp only [y]
            rw [C.get_comm (cdStep (prev, 2)) (prev, 2)]
            exact hget_eq _ _ hstep_prev2 hprev_i2.symm
          · dsimp only [z]
            rw [C.get_comm (cdStep (prev, 3)) (prev, 3)]
            exact hget_eq _ _ hstep_prev3 hprev_i3.symm
    dsimp only
    rw [hT_next, hT_prev]
    refine ⟨C.get (idx, 0) (idx, 1) hab, C.get (idx, 0) (idx, 2) hac, C.get (idx, 0) (idx, 3) had,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [C.get_comm (idx, 1) (idx, 0)]
      exact hne_col (idx, 1) (idx, 0) (prevIdx idx, 1) hab.symm hpb (by simp)
    · rw [C.get_comm (idx, 1) (idx, 0)]
      exact hne_col (idx, 1) (idx, 0) (nextIdx idx, 1) hab.symm (hb_adj idx) (by simp)
    · exact hne_col (idx, 1) (prevIdx idx, 1) (nextIdx idx, 1) hpb (hb_adj idx)
        (fun h => (nextIdx_ne_prevIdx hk3 idx).symm (congrArg Prod.fst h))
    · rw [C.get_comm (idx, 2) (idx, 0)]
      exact hne_col (idx, 2) (idx, 0) (cdPrev (idx, 2)) hac.symm hpc (fun h => by
        have hs := congrArg Prod.snd h
        rcases cdPrev_snd_mem (idx, 2) (Or.inl rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h')
    · rw [C.get_comm (idx, 2) (idx, 0)]
      exact hne_col (idx, 2) (idx, 0) (cdStep (idx, 2)) hac.symm (hc_adj idx) (fun h => by
        have hs := congrArg Prod.snd h
        rcases cdStep_snd_mem (idx, 2) (Or.inl rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h')
    · exact hne_col (idx, 2) (cdPrev (idx, 2)) (cdStep (idx, 2)) hpc (hc_adj idx) (fun h =>
        (nextIdx_ne_prevIdx hk3 idx).symm (by
          rw [← cdStep_fst (idx, 2), ← cdPrev_fst (idx, 2)]; exact congrArg Prod.fst h))
    · rw [C.get_comm (idx, 3) (idx, 0)]
      exact hne_col (idx, 3) (idx, 0) (cdPrev (idx, 3)) had.symm hpd (fun h => by
        have hs := congrArg Prod.snd h
        rcases cdPrev_snd_mem (idx, 3) (Or.inr rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h')
    · rw [C.get_comm (idx, 3) (idx, 0)]
      exact hne_col (idx, 3) (idx, 0) (cdStep (idx, 3)) had.symm (hd_adj idx) (fun h => by
        have hs := congrArg Prod.snd h
        rcases cdStep_snd_mem (idx, 3) (Or.inr rfl) with h' | h' <;> rw [← hs] at h' <;> simp at h')
    · exact hne_col (idx, 3) (cdPrev (idx, 3)) (cdStep (idx, 3)) hpd (hd_adj idx) (fun h =>
        (nextIdx_ne_prevIdx hk3 idx).symm (by
          rw [← cdStep_fst (idx, 3), ← cdPrev_fst (idx, 3)]; exact congrArg Prod.fst h))
    · exact hne_col (idx, 0) (idx, 1) (idx, 2) hab hac (by simp)
    · exact hne_col (idx, 0) (idx, 1) (idx, 3) hab had (by simp)
    · exact hne_col (idx, 0) (idx, 2) (idx, 3) hac had (by simp)
  -- Track `tripleSum` invariance along `j = 0, ..., k`.
  have hsum_inv : ∀ (j : ℕ) (hj : j ≤ k),
      tripleSum (T j hj).1 (T j hj).2.1 (T j hj).2.2 =
      tripleSum (T 0 (Nat.zero_le k)).1 (T 0 (Nat.zero_le k)).2.1 (T 0 (Nat.zero_le k)).2.2 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hsm := petalStep_sum _ _ _ _ _ _ (hstep m (by omega))
      exact hsm.trans (ih (by omega))
  have hTk : T k (le_refl k) = (x last, y last, z last) := by
    dsimp only [T]
    have hne0 : k ≠ 0 := by omega
    simp only [hne0, dite_false]
    rfl
  have hT0 : T 0 (Nat.zero_le k) = (x last, z last, y last) := by
    dsimp only [T]; simp only [dite_true]
  by_cases hs0 : tripleSum (T 0 (Nat.zero_le k)).1 (T 0 (Nat.zero_le k)).2.1
      (T 0 (Nat.zero_le k)).2.2 = (false, false)
  · -- Case 1: `s = 0`, orientation parity is preserved across all `k` petals.
    have hpar_inv : ∀ (j : ℕ) (hj : j ≤ k),
        tripleParity (T j hj).1 (T j hj).2.1 (T j hj).2.2 =
        tripleParity (T 0 (Nat.zero_le k)).1 (T 0 (Nat.zero_le k)).2.1
          (T 0 (Nat.zero_le k)).2.2 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hs_m : tripleSum (T m (by omega)).1 (T m (by omega)).2.1 (T m (by omega)).2.2 =
            (false, false) := (hsum_inv m (by omega)).trans hs0
        exact (petalStep_parity _ _ _ _ _ _ (hstep m (by omega)) hs_m).trans (ih (by omega))
    have hpar_k := hpar_inv k (le_refl k)
    rw [hTk, hT0] at hpar_k
    rw [hT0] at hs0
    exact swap_flips_parity (x last) (z last) (y last) hs0 hpar_k
  · -- Case 2: `s ≠ 0`, `repBit` toggles at every petal; odd `k` flips it, contradicting swap invariance.
    have hrep_inv : ∀ (j : ℕ) (hj : j ≤ k),
        repBit (T j hj).1 (T j hj).2.1 (T j hj).2.2 =
        if j % 2 = 0 then repBit (T 0 (Nat.zero_le k)).1 (T 0 (Nat.zero_le k)).2.1
            (T 0 (Nat.zero_le k)).2.2
        else !(repBit (T 0 (Nat.zero_le k)).1 (T 0 (Nat.zero_le k)).2.1
            (T 0 (Nat.zero_le k)).2.2) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hs_m : tripleSum (T m (by omega)).1 (T m (by omega)).2.1 (T m (by omega)).2.2 ≠
            (false, false) := fun h => hs0 ((hsum_inv m (by omega)).symm.trans h)
        rw [petalStep_repBit _ _ _ _ _ _ (hstep m (by omega)) hs_m, ih (by omega)]
        by_cases hmod : m % 2 = 0
        · have hmod' : (m + 1) % 2 ≠ 0 := by omega
          simp [hmod, hmod']
        · have hmod' : (m + 1) % 2 = 0 := by omega
          simp [hmod, hmod']
    have hrep_k := hrep_inv k (le_refl k)
    obtain ⟨r, hr⟩ := hodd
    have hmodk : k % 2 ≠ 0 := by omega
    simp only [hmodk, ite_false] at hrep_k
    rw [hTk, hT0] at hrep_k
    rw [hT0] at hs0
    have hswap := swap_preserves_repBit (x last) (z last) (y last) hs0
    rw [hswap] at hrep_k
    cases h : repBit (x last) (z last) (y last) <;> simp [h] at hrep_k

/-! ### Step 3: Exact Vertex Cover Number `τ(J_k) = 2k + 1` -/

/-- Explicit maximum independent set of size `2k - 1` in `J_k` (`k` odd):
`{b_i, c_i, d_i}` for even `i < k - 1`, and `{a_i}` for odd `i` and `i = k - 1`. -/
def isaacsMaxIndep (k : ℕ) : Finset (Fin k × Fin 4) :=
  Finset.univ.filter (fun v : Fin k × Fin 4 =>
    if v.1.val % 2 = 0 ∧ v.1.val + 1 < k then v.2 ≠ 0 else v.2 = 0)

/-- Explicit minimum vertex cover of size `2k + 1` in `J_k` (`k` odd): complement of `isaacsMaxIndep k`. -/
def isaacsMinCover (k : ℕ) : Finset (Fin k × Fin 4) :=
  (isaacsMaxIndep k)ᶜ

private lemma isaacsMaxIndep_isIndepSet {k : ℕ} (hk : 3 ≤ k) :
    (isaacsSnark k).IsIndepSet (isaacsMaxIndep k : Set (Fin k × Fin 4)) := by
  have hk2 : 2 ≤ k := by omega
  intro u hu v hv _ huv
  simp only [Finset.mem_coe, isaacsMaxIndep, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hnext_not_even : ∀ i : Fin k, i.val % 2 = 0 ∧ i.val + 1 < k →
      ¬ ((nextIdx i).val % 2 = 0 ∧ (nextIdx i).val + 1 < k) := by
    intro i ⟨heven, hlt⟩ ⟨heven', _⟩
    dsimp only [nextIdx] at heven'
    rw [Nat.mod_eq_of_lt hlt] at heven'
    omega
  have hprev_not_even : ∀ i : Fin k, i.val % 2 = 0 ∧ i.val + 1 < k →
      ¬ ((prevIdx i).val % 2 = 0 ∧ (prevIdx i).val + 1 < k) := by
    intro i ⟨heven, hlt⟩ ⟨heven', hlt'⟩
    dsimp only [prevIdx] at heven' hlt'
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hlt'
      omega
    · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at heven'
      omega
  rcases u with ⟨i, t⟩
  dsimp only at hu
  fin_cases t
  · -- `u = (i, 0) ∈ I`, so `¬ (i % 2 = 0 ∧ i + 1 < k)`.
    have hnot : ¬ (i.val % 2 = 0 ∧ i.val + 1 < k) := by
      intro h; rw [ite_eq_left h] at hu; exact hu rfl
    rcases (isaacs_adj_a_iff i v).mp huv with rfl | rfl | rfl <;>
      dsimp only at hv <;> rw [ite_eq_right hnot] at hv <;> exact absurd hv (by decide)
  · -- `u = (i, 1) ∈ I`, so `i % 2 = 0 ∧ i + 1 < k`.
    have hev : i.val % 2 = 0 ∧ i.val + 1 < k := by
      by_contra h; rw [ite_eq_right h] at hu; exact absurd hu (by decide)
    rcases (isaacs_adj_b_iff hk2 i v).mp huv with rfl | rfl | rfl
    · dsimp only at hv; rw [ite_eq_left hev] at hv; exact hv rfl
    · dsimp only at hv; rw [ite_eq_right (hnext_not_even i hev)] at hv; exact absurd hv (by decide)
    · dsimp only at hv; rw [ite_eq_right (hprev_not_even i hev)] at hv; exact absurd hv (by decide)
  · have hev : i.val % 2 = 0 ∧ i.val + 1 < k := by
      by_contra h; rw [ite_eq_right h] at hu; exact absurd hu (by decide)
    rcases (isaacs_adj_cd_iff hk2 i 2 (Or.inl rfl) v).mp huv with rfl | rfl | rfl
    · dsimp only at hv; rw [ite_eq_left hev] at hv; exact hv rfl
    · rw [cdStep_fst] at hv
      rw [ite_eq_right (hnext_not_even i hev)] at hv
      rcases cdStep_snd_mem (i, 2) (Or.inl rfl) with h | h <;> rw [hv] at h <;> simp at h
    · rw [cdPrev_fst] at hv
      rw [ite_eq_right (hprev_not_even i hev)] at hv
      rcases cdPrev_snd_mem (i, 2) (Or.inl rfl) with h | h <;> rw [hv] at h <;> simp at h
  · have hev : i.val % 2 = 0 ∧ i.val + 1 < k := by
      by_contra h; rw [ite_eq_right h] at hu; exact absurd hu (by decide)
    rcases (isaacs_adj_cd_iff hk2 i 3 (Or.inr rfl) v).mp huv with rfl | rfl | rfl
    · dsimp only at hv; rw [ite_eq_left hev] at hv; exact hv rfl
    · rw [cdStep_fst] at hv
      rw [ite_eq_right (hnext_not_even i hev)] at hv
      rcases cdStep_snd_mem (i, 3) (Or.inr rfl) with h | h <;> rw [hv] at h <;> simp at h
    · rw [cdPrev_fst] at hv
      rw [ite_eq_right (hprev_not_even i hev)] at hv
      rcases cdPrev_snd_mem (i, 3) (Or.inr rfl) with h | h <;> rw [hv] at h <;> simp at h

private lemma isaacsMaxIndep_card {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    (isaacsMaxIndep k).card = 2 * k - 1 := by
  obtain ⟨m, rfl⟩ := hodd
  let evens : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter (fun i : Fin (2 * m + 1) => i.val % 2 = 0 ∧ i.val + 1 < 2 * m + 1)
  have hevens_card : evens.card = m := by
    have hbij : evens.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij
        (fun i hi => ⟨i.val / 2, by
          simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega⟩) ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i hi j hj hij
        simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have hdiv := congrArg Fin.val hij
        dsimp only at hdiv
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨2 * j.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    simpa using hbij
  have hpart : (isaacsMaxIndep (2 * m + 1)).card =
      ∑ i : Fin (2 * m + 1),
        ((isaacsMaxIndep (2 * m + 1)).filter (fun v => v.1 = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro v ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  have hfiber : ∀ i : Fin (2 * m + 1),
      ((isaacsMaxIndep (2 * m + 1)).filter (fun v => v.1 = i)).card =
        if i ∈ evens then 3 else 1 := by
    intro i
    by_cases hi : i ∈ evens
    · have hcond : i.val % 2 = 0 ∧ i.val + 1 < 2 * m + 1 := by
        simpa [evens] using hi
      have hset : (isaacsMaxIndep (2 * m + 1)).filter (fun v => v.1 = i) =
          {(i, 1), (i, 2), (i, 3)} := by
        ext ⟨j, t⟩
        simp only [isaacsMaxIndep, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hmem, rfl⟩
          rw [ite_eq_left hcond] at hmem
          fin_cases t
          · exact False.elim (hmem rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            simp [hcond]
      rw [hset, ite_eq_left hi, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
    · have hcond : ¬ (i.val % 2 = 0 ∧ i.val + 1 < 2 * m + 1) := by
        simpa [evens] using hi
      have hset : (isaacsMaxIndep (2 * m + 1)).filter (fun v => v.1 = i) = {(i, 0)} := by
        ext ⟨j, t⟩
        simp only [isaacsMaxIndep, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hmem, rfl⟩
          rw [ite_eq_right hcond] at hmem
          exact ⟨rfl, hmem⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by rw [ite_eq_right hcond], rfl⟩
      rw [hset, ite_eq_right hi, Finset.card_singleton]
  rw [hpart, Finset.sum_congr rfl (fun i _ => hfiber i), Finset.sum_ite,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hf1 : (Finset.univ.filter (fun i : Fin (2 * m + 1) => i ∈ evens)).card = m := by
    have : Finset.univ.filter (fun i : Fin (2 * m + 1) => i ∈ evens) = evens := by ext i; simp
    rw [this, hevens_card]
  have hf2 : (Finset.univ.filter (fun i : Fin (2 * m + 1) => i ∉ evens)).card = m + 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := fun i => i ∈ evens)
    rw [hf1, Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  rw [hf1, hf2]
  omega

lemma isaacsMinCover_props {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    (isaacsSnark k).IsVertexCover (isaacsMinCover k : Set (Fin k × Fin 4)) ∧
    (isaacsMinCover k).card = 2 * k + 1 := by
  have hind := isaacsMaxIndep_isIndepSet hk
  have hvc : (isaacsSnark k).IsVertexCover (isaacsMinCover k : Set (Fin k × Fin 4)) := by
    rw [← isIndepSet_compl_iff_isVertexCover]
    simpa [isaacsMinCover] using hind
  have hcard : (isaacsMinCover k).card = 2 * k + 1 := by
    rw [isaacsMinCover, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      isaacsMaxIndep_card hk hodd]
    omega
  exact ⟨hvc, hcard⟩

lemma isaacs_vertexCoverNum {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) :
    (isaacsSnark k).vertexCoverNum = (2 * k + 1 : ℕ) := by
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hcub := isaacs_isCubic hk3
  obtain ⟨hvc_min, hcard_min⟩ := isaacsMinCover_props hk3 hodd
  apply le_antisymm
  · calc (isaacsSnark k).vertexCoverNum
        ≤ (isaacsMinCover k : Set (Fin k × Fin 4)).encard := hvc_min.vertexCoverNum_le
      _ = ((isaacsMinCover k).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ = ((2 * k + 1 : ℕ) : ℕ∞) := by rw [hcard_min]
  · obtain ⟨s, hs_card, hs_vc⟩ := vertexCoverNum_exists (isaacsSnark k)
    classical
    let S : Finset (Fin k × Fin 4) := s.toFinset
    have hs_eq : (S : Set (Fin k × Fin 4)) = s := Set.coe_toFinset s
    rw [← hs_card, ← hs_eq, Set.encard_coe_eq_coe_finsetCard]
    suffices hle : 2 * k + 1 ≤ S.card by exact_mod_cast hle
    let I : Finset (Fin k × Fin 4) := Sᶜ
    have hI_ind : (isaacsSnark k).IsIndepSet (I : Set (Fin k × Fin 4)) := by
      have hvcS : (isaacsSnark k).IsVertexCover (S : Set (Fin k × Fin 4)) := hs_eq.symm ▸ hs_vc
      rw [← isIndepSet_compl_iff_isVertexCover] at hvcS
      simpa [I] using hvcS
    have hIS_card : I.card + S.card = 4 * k := by
      have h : I.card + S.card = Fintype.card (Fin k × Fin 4) := Finset.card_compl_add_card S
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
      omega
    -- Double-count edges between `I` and `S`.
    let E_IS : Finset ((Fin k × Fin 4) × (Fin k × Fin 4)) :=
      (I ×ˢ S).filter (fun p => (isaacsSnark k).Adj p.1 p.2)
    have hE_left : E_IS.card = 3 * I.card := by
      have hpart : E_IS.card = ∑ u ∈ I, (E_IS.filter (fun p => p.1 = u)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, E_IS, Finset.mem_product]
          exact ⟨fun h => ⟨p.1, h.1.1, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p ha hb
          simp only [Finset.mem_filter] at ha hb; exact hab (ha.2.symm.trans hb.2)
      rw [hpart]
      have hterm : ∀ u ∈ I, (E_IS.filter (fun p => p.1 = u)).card = 3 := by
        intro u hu
        have hbij : (E_IS.filter (fun p => p.1 = u)).card = ((isaacsSnark k).neighborFinset u).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, E_IS, Finset.mem_product] at hp
            rw [mem_neighborFinset, ← hp.2]; exact hp.1.2
          · intro p₁ hp₁ p₂ hp₂ h2
            simp only [Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
          · intro v hv
            rw [mem_neighborFinset] at hv
            have hvS : v ∈ S := by
              by_contra hvnot
              have hvI : v ∈ I := Finset.mem_compl.mpr hvnot
              exact hI_ind hu hvI hv.ne hv
            exact ⟨(u, v), by simp [E_IS, hu, hvS, hv], rfl⟩
        rw [hbij, card_neighborFinset_eq_degree, hcub u]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hE_right : E_IS.card =
        ∑ v ∈ S, (I.filter (fun u => (isaacsSnark k).Adj u v)).card := by
      have hpart : E_IS.card = ∑ v ∈ S, (E_IS.filter (fun p => p.2 = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, E_IS, Finset.mem_product]
          exact ⟨fun h => ⟨p.2, h.1.2, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p ha hb
          simp only [Finset.mem_filter] at ha hb; exact hab (ha.2.symm.trans hb.2)
      rw [hpart]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, E_IS, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.1.1, hp.2 ▸ hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h1
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h1 (hp₁.2.trans hp₂.2.symm)
      · intro u hu
        simp only [Finset.mem_filter] at hu
        exact ⟨(u, v), by simp [E_IS, hu.1, hv, hu.2], rfl⟩
    have hterm_le : ∀ v ∈ S, (I.filter (fun u => (isaacsSnark k).Adj u v)).card ≤
        ((isaacsSnark k).neighborFinset v).card := by
      intro v _
      refine Finset.card_le_card (fun u hu => ?_)
      simp only [Finset.mem_filter] at hu
      exact (mem_neighborFinset _ _ _).mpr hu.2.symm
    have hsum_le : E_IS.card ≤ 3 * S.card := by
      rw [hE_right]
      calc ∑ v ∈ S, (I.filter (fun u => (isaacsSnark k).Adj u v)).card
          ≤ ∑ v ∈ S, ((isaacsSnark k).neighborFinset v).card := Finset.sum_le_sum hterm_le
        _ = ∑ _v ∈ S, 3 := Finset.sum_congr rfl (fun v _ => by
            rw [card_neighborFinset_eq_degree, hcub v])
        _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hI_le : I.card ≤ 2 * k := by omega
    by_cases hI_eq : I.card = 2 * k
    · -- Equality forces `I` and `S` to be a bipartition of `J_k`, contradicting the odd cycle `C_B`!
      exfalso
      have hS_eq : S.card = 2 * k := by omega
      have hsum_eq : ∑ v ∈ S, (I.filter (fun u => (isaacsSnark k).Adj u v)).card =
          ∑ v ∈ S, ((isaacsSnark k).neighborFinset v).card := by
        rw [← hE_right, hE_left, hI_eq]
        have h3S : ∑ v ∈ S, ((isaacsSnark k).neighborFinset v).card = 3 * S.card := by
          rw [Finset.sum_congr rfl (fun v _ => by rw [card_neighborFinset_eq_degree, hcub v]),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h3S, hS_eq]
      have hS_ind : ∀ v ∈ S, ∀ u, (isaacsSnark k).Adj v u → u ∈ I := by
        intro v hv u hvu
        have heq_v := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq v hv
        have hsub : I.filter (fun w => (isaacsSnark k).Adj w v) ⊆ (isaacsSnark k).neighborFinset v := by
          intro w hw; simp only [Finset.mem_filter] at hw
          exact (mem_neighborFinset _ _ _).mpr hw.2.symm
        have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq_v.symm)
        have hu_mem : u ∈ I.filter (fun w => (isaacsSnark k).Adj w v) :=
          hset_eq.symm ▸ (mem_neighborFinset _ _ _).mpr hvu
        exact (Finset.mem_filter.mp hu_mem).1
      have hbip : ∀ u v : Fin k × Fin 4, (isaacsSnark k).Adj u v → (u ∈ I ↔ v ∉ I) := by
        intro u v huv
        constructor
        · intro hu hv; exact hI_ind hu hv huv.ne huv
        · intro hvnot
          have hvS : v ∈ S := by simpa [I] using hvnot
          exact hS_ind v hvS u huv.symm
      -- Trace alternation along the odd `k`-cycle `C_B`.
      let b0 : Fin k × Fin 4 := (⟨0, by omega⟩, 1)
      have halt : ∀ (j : ℕ) (hj : j < k),
          ((⟨j, hj⟩ : Fin k), (1 : Fin 4)) ∈ I ↔ (if j % 2 = 0 then b0 ∈ I else b0 ∉ I) := by
        intro j
        induction j with
        | zero => intro _; simp [b0]
        | succ m ih =>
          intro hm
          have hadj : (isaacsSnark k).Adj ((⟨m, by omega⟩ : Fin k), 1) ((⟨m + 1, hm⟩ : Fin k), 1) := by
            have hnx : nextIdx (⟨m, by omega⟩ : Fin k) = ⟨m + 1, hm⟩ := by
              apply Fin.ext; dsimp only [nextIdx]; rw [Nat.mod_eq_of_lt hm]
            rw [← hnx]
            exact (isaacs_adj_b_iff hk2 _ _).mpr (Or.inr (Or.inl rfl))
          have hstep := hbip _ _ hadj
          have ihm := ih (by omega)
          by_cases hmod : m % 2 = 0
          · have hmod' : (m + 1) % 2 ≠ 0 := by omega
            simp only [hmod, ite_true] at ihm
            simp only [hmod', ite_false]
            tauto
          · have hmod' : (m + 1) % 2 = 0 := by omega
            simp only [hmod, ite_false] at ihm
            simp only [hmod', ite_true]
            tauto
      have hlast := halt (k - 1) (by omega)
      obtain ⟨r, hr⟩ := hodd
      have hmod_last : (k - 1) % 2 = 0 := by omega
      simp only [hmod_last, ite_true] at hlast
      have hwrap : (isaacsSnark k).Adj ((⟨k - 1, by omega⟩ : Fin k), 1) b0 := by
        have hnx : nextIdx (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only [nextIdx]
          rw [show k - 1 + 1 = k by omega, Nat.mod_self]
        change (isaacsSnark k).Adj _ (⟨0, by omega⟩, 1)
        rw [← hnx]
        exact (isaacs_adj_b_iff hk2 _ _).mpr (Or.inr (Or.inl rfl))
      have hcontra := hbip _ _ hwrap
      tauto
    · omega

/-! ### Lemma 6 and Theorem 5: Truncated Isaacs Flower Snarks -/

/-- Lemma 6: For every odd `k ≥ 5`, the Isaacs flower snark `J_k` is cubic, 3-connected,
not 3-edge-colorable, and has vertex cover number `2 * k + 1`. -/
theorem lemma6_isaacs_props (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    IsCubic (isaacsSnark k) ∧ Is3Connected (isaacsSnark k) ∧
    ¬ HasProper3EdgeColoring (isaacsSnark k) ∧
    (isaacsSnark k).vertexCoverNum = (2 * k + 1 : ℕ) :=
  ⟨isaacs_isCubic (by omega), isaacs_is3Connected hk,
   isaacs_not_3ec hk hodd, isaacs_vertexCoverNum hk hodd⟩

/-- Theorem 5 (General Vertex Covers): For every odd `k ≥ 5` and every vertex cover `S` of `J_k`,
the partial truncation `Tr_S(J_k)` is a 3-connected simple cubic graph of order `4 * k + 2 * S.card`
that admits no MED decomposition. -/
theorem theorem5_truncated_isaacs (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k)
    (S : Finset (Fin k × Fin 4)) (hS : (isaacsSnark k).IsVertexCover (S : Set _)) :
    let G := partialTrunc (isaacsSnark k) S
    Fintype.card (TruncVert S) = 4 * k + 2 * S.card ∧
    (haveI := Classical.decRel G.Adj; IsCubic G) ∧
    Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G := by
  classical
  dsimp only
  obtain ⟨hcubJ, h3J, hnot3ecJ, _⟩ := lemma6_isaacs_props k hk hodd
  obtain ⟨hcard, hcub, h3, h3ec, htc, _⟩ := lemma2_partialTrunc_props (isaacsSnark k) hcubJ S
  have hcard' : Fintype.card (TruncVert S) = 4 * k + 2 * S.card := by
    rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have htc' : IsTriangleCovering (partialTrunc (isaacsSnark k) S) := htc hS
  have hnotMED : ¬ HasMED (partialTrunc (isaacsSnark k) S) := fun hmed =>
    hnot3ecJ (h3ec.mp ((theorem1_triangle_covering_dichotomy _ hcub htc').mp hmed))
  exact ⟨hcard', hcub, h3 h3J, htc', hnotMED⟩

/-- Theorem 5 (Explicit Orders `8k + 2` and `12k`): Choosing a minimum vertex cover `S_min`
(`|S_min| = 2k + 1`) and the full vertex set (`|V(J_k)| = 4k`) yields 3-connected simple cubic
graphs on `Fin (8 * k + 2)` and `Fin (12 * k)` admitting no MED decomposition. -/
theorem theorem5_isaacs_min_and_full (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    (∃ G : SimpleGraph (Fin (8 * k + 2)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) ∧
    (∃ G : SimpleGraph (Fin (12 * k)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) := by
  classical
  constructor
  · obtain ⟨hvc, hScard⟩ := isaacsMinCover_props (by omega : 3 ≤ k) hodd
    obtain ⟨hcard, hcub, h3, _, hnotMED⟩ :=
      theorem5_truncated_isaacs k hk hodd (isaacsMinCover k) hvc
    have hcard_eq : Fintype.card (TruncVert (isaacsMinCover k)) = 8 * k + 2 := by
      rw [hcard, hScard]; omega
    let e := Fintype.equivFinOfCardEq hcard_eq
    let G := transportGraph e (partialTrunc (isaacsSnark k) (isaacsMinCover k))
    let iso := transportGraphIso e (partialTrunc (isaacsSnark k) (isaacsMinCover k))
    refine ⟨G, (isCubic_iff_dec G _ _).mp ((isCubic_iso_iff iso).mp hcub),
      (is3Connected_iso_iff iso).mp h3,
      fun h => hnotMED ((hasMED_iso_iff iso).mpr h)⟩
  · have hvc : (isaacsSnark k).IsVertexCover ((Finset.univ : Finset (Fin k × Fin 4)) : Set _) := by
      intro _ _ _; exact Or.inl (Finset.mem_univ _)
    obtain ⟨hcard, hcub, h3, _, hnotMED⟩ :=
      theorem5_truncated_isaacs k hk hodd Finset.univ hvc
    have hcard_eq : Fintype.card (TruncVert (Finset.univ : Finset (Fin k × Fin 4))) = 12 * k := by
      rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
    let e := Fintype.equivFinOfCardEq hcard_eq
    let G := transportGraph e (partialTrunc (isaacsSnark k) Finset.univ)
    let iso := transportGraphIso e (partialTrunc (isaacsSnark k) Finset.univ)
    refine ⟨G, (isCubic_iff_dec G _ _).mp ((isCubic_iso_iff iso).mp hcub),
      (is3Connected_iso_iff iso).mp h3,
      fun h => hnotMED ((hasMED_iso_iff iso).mpr h)⟩

end CranstonWestMED
