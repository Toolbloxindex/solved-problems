import DairykoEntropy.Basic

/-!
# Theorem 3: Simplex-Ball `l_alpha` Theorem and Conjecture 3.3 on `alpha in [2, inf]`

Provides a complete, self-contained proof of Conjecture 3.3 of Dairyko et al. (2017) for all
connected graphs `G` on `n >= 3` vertices and all `alpha in [2, inf]`, with exact equality
characterization `G ≃g K_{1, n-1}`:

1. Self-contained proof of Dairyko et al. Theorem 3.8 (`tr2_le_star_and_eq_iff`):
   `sum_i p_i(G)^2 <= (n + 2) / (4 (n - 1)) = tr_2(K_{1, n-1})`, proved from spanning trees via
   `sum (d_v - 1)^2 <= (n - 2)^2` and edge-addition induction using `d_u + d_v <= m`.
2. Simplex-Ball `l_alpha`-Maximization Lemma (`simplexBall_max_rpow`) for all `alpha > 2`:
   over `{q in Delta_N : sum q_i^2 <= C}` with `C in (1/N, 1)`, `sum q_i^alpha` is uniquely
   (up to permutation) maximized by the full-support two-level vector `(x_N, y_N, ..., y_N)`.
   Uses explicit trigonometric circle perturbations in 3 coordinates (avoiding abstract
   Lagrange multiplier or manifold machinery) and strict monotonicity `Phi'(t) > 0`.
3. `theorem3_conjecture3_3_ge_two`: `graphRenyiEntropy alpha (starGraph n) <= graphRenyiEntropy alpha G`
   for all connected `G` on `n >= 3` vertices and all `alpha >= 2`, with equality iff `G ≃g starGraph n`.
-/

namespace DairykoEntropy

open scoped BigOperators Topology
open SimpleGraph Finset Real Filter

/-! ## Section 1: Self-Contained Proof of Dairyko et al. Theorem 3.8 (`alpha = 2`) -/

/-- For any tree `T` on `n >= 3` vertices, `sum d_v^2 + 2(n - 1) <= (n + 2)(n - 1)`,
with equality iff `T ≃g starGraph n`. -/
lemma tree_trace_sq_le_star {n : ℕ} (hn : 3 ≤ n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    (∑ v : Fin n, (T.degree v : ℝ) ^ 2) + 2 * ((n - 1 : ℕ) : ℝ) ≤
      ((n : ℝ) + 2) * ((n - 1 : ℕ) : ℝ) ∧
    ((∑ v : Fin n, (T.degree v : ℝ) ^ 2) + 2 * ((n - 1 : ℕ) : ℝ) =
      ((n : ℝ) + 2) * ((n - 1 : ℕ) : ℝ) → Nonempty (T ≃g starGraph n)) := by
  have hm : T.edgeFinset.card = n - 1 := by
    have h1 := hT.card_edgeFinset
    rw [Fintype.card_fin] at h1
    omega
  have hdeg_pos : ∀ v : Fin n, 1 ≤ T.degree v := by
    intro v
    have hex : ∃ u : Fin n, u ≠ v := by
      by_cases hv : v.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => hv (congrArg Fin.val h).symm⟩
    rcases hex with ⟨u, huv⟩
    have hreach : T.Reachable v u := hT.connected.preconnected v u
    rcases hreach with ⟨p⟩
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T v _).mpr hadj⟩
  have hsum_deg : ∑ v : Fin n, T.degree v = 2 * (n - 1) := by
    rw [T.sum_degrees_eq_twice_card_edges, hm]
  let x : Fin n → ℕ := fun v => T.degree v - 1
  have hsum_x : ∑ v : Fin n, x v = n - 2 := by
    have h1 : ∑ v : Fin n, (x v + 1) = ∑ v : Fin n, T.degree v :=
      Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hdeg_pos v)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
      hsum_deg] at h1
    omega
  have hsq_le : ∑ v : Fin n, (x v) ^ 2 ≤ (∑ v : Fin n, x v) ^ 2 := by
    have hdiff : (∑ v : Fin n, x v) ^ 2 =
        (∑ v : Fin n, (x v) ^ 2) + ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, x v * x u := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      calc ∑ v : Fin n, ∑ u : Fin n, x v * x u
          = ∑ v : Fin n, (x v * x v + ∑ u ∈ Finset.univ.erase v, x v * x u) :=
              Finset.sum_congr rfl fun v _ => (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
        _ = (∑ v : Fin n, (x v) ^ 2) + ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, x v * x u := by
              rw [Finset.sum_add_distrib]; simp [sq]
    omega
  have hsum_d_sq_nat : ∑ v : Fin n, (T.degree v) ^ 2 + 2 * (n - 1) =
      ∑ v : Fin n, (x v) ^ 2 + (5 * n - 6) := by
    have h1 : ∀ v : Fin n, (T.degree v) ^ 2 = (x v) ^ 2 + 2 * x v + 1 := by
      intro v
      have hd : T.degree v = x v + 1 := (Nat.sub_add_cancel (hdeg_pos v)).symm
      rw [hd]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_x, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one]
    omega
  have hnat_bound : ∑ v : Fin n, (T.degree v) ^ 2 + 2 * (n - 1) ≤ (n + 2) * (n - 1) := by
    rw [hsum_d_sq_nat]
    have h2 : (n - 2) ^ 2 + (5 * n - 6) = (n + 2) * (n - 1) := by
      zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 6 ≤ 5 * n by omega]
      ring
    rw [hsum_x] at hsq_le
    omega
  constructor
  · exact_mod_cast hnat_bound
  · intro heq
    have hnat_eq : ∑ v : Fin n, (T.degree v) ^ 2 + 2 * (n - 1) = (n + 2) * (n - 1) := by
      exact_mod_cast heq
    have hsq_eq : ∑ v : Fin n, (x v) ^ 2 = (∑ v : Fin n, x v) ^ 2 := by
      rw [hsum_d_sq_nat] at hnat_eq
      have h2 : (n - 2) ^ 2 + (5 * n - 6) = (n + 2) * (n - 1) := by
        zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 6 ≤ 5 * n by omega]
        ring
      rw [hsum_x]; omega
    -- Hence all cross terms x v * x u (u != v) vanish!
    have hcross_zero : ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, x v * x u = 0 := by
      have hdiff : (∑ v : Fin n, x v) ^ 2 =
          (∑ v : Fin n, (x v) ^ 2) + ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, x v * x u := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        calc ∑ v : Fin n, ∑ u : Fin n, x v * x u
            = ∑ v : Fin n, (x v * x v + ∑ u ∈ Finset.univ.erase v, x v * x u) :=
                Finset.sum_congr rfl fun v _ => (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
          _ = (∑ v : Fin n, (x v) ^ 2) + ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, x v * x u := by
                rw [Finset.sum_add_distrib]; simp [sq]
      omega
    -- Since sum x = n - 2 >= 1, some c has x c > 0; then all u != c have x u = 0, so x c = n - 2!
    have hex_c : ∃ c : Fin n, 0 < x c := by
      by_contra h
      push Not at h
      have hz : ∀ v : Fin n, x v = 0 := fun v => Nat.eq_zero_of_le_zero (h v)
      simp [hz] at hsum_x
      omega
    rcases hex_c with ⟨c, hxc⟩
    have hothers : ∀ u : Fin n, u ≠ c → x u = 0 := by
      intro u huc
      have h1 := Finset.sum_eq_zero_iff.mp hcross_zero c (Finset.mem_univ c)
      have h2 := Finset.sum_eq_zero_iff.mp h1 u (Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩)
      exact (mul_eq_zero.mp h2).resolve_left (by omega)
    have hxc_val : x c = n - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at hsum_x
      have h0 : ∑ u ∈ Finset.univ.erase c, x u = 0 :=
        Finset.sum_eq_zero fun u hu => hothers u (Finset.mem_erase.mp hu).1
      omega
    have hdeg_c : T.degree c = n - 1 := by
      have := hdeg_pos c; dsimp [x] at hxc_val; omega
    -- A vertex of degree n - 1 in a graph with n - 1 edges gives T ≃g starGraph n
    have hnb_c : T.neighborFinset c = Finset.univ.erase c := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset T c u).mp hu).ne.symm, Finset.mem_univ u⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin,
          SimpleGraph.card_neighborFinset_eq_degree, hdeg_c]
    have hinc_eq : T.incidenceFinset c = T.edgeFinset :=
      Finset.eq_of_subset_of_card_le (fun e he =>
        SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_incidenceFinset T c e).mp he).1)
        (by rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg_c, hm])
    have hT_iff : ∀ u v : Fin n, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c) := by
      intro u v
      constructor
      · intro huv
        have hmem : s(u, v) ∈ T.incidenceFinset c := by
          rw [hinc_eq]; exact SimpleGraph.mem_edgeFinset.mpr huv
        have hc : c ∈ s(u, v) := ((SimpleGraph.mem_incidenceFinset T c _).mp hmem).2
        rcases Sym2.mem_iff.mp hc with rfl | rfl
        · exact Or.inl ⟨rfl, huv.ne.symm⟩
        · exact Or.inr ⟨rfl, huv.ne⟩
      · rintro (⟨hu, hne⟩ | ⟨hv, hne⟩)
        · rw [hu]; exact (SimpleGraph.mem_neighborFinset T c v).mp (by rw [hnb_c]; simp [hne])
        · rw [hv]; exact ((SimpleGraph.mem_neighborFinset T c u).mp (by rw [hnb_c]; simp [hne])).symm
    let σ : Equiv.Perm (Fin n) := Equiv.swap c ⟨0, by omega⟩
    refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ }⟩
    intro u v
    rw [hT_iff]
    change ((σ u).1 = 0 ∧ (σ v).1 ≠ 0) ∨ ((σ v).1 = 0 ∧ (σ u).1 ≠ 0) ↔
      (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)
    have hiff : ∀ z : Fin n, (σ z).1 = 0 ↔ z = c := by
      intro z
      have h1 : (σ z).1 = 0 ↔ σ z = ⟨0, by omega⟩ :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [h1]
      exact ⟨fun h => by simpa [σ] using congrArg σ h, fun h => by subst h; simp [σ]⟩
    simp only [ne_eq, hiff]

/-- Adding a non-edge `{u, v}` to a connected graph `H` on `n >= 3` vertices preserves
`(n - 1)(sum d^2 + 2m) <= (n + 2) m^2` and makes it STRICT! -/
lemma edge_add_trace_sq_strict {n : ℕ} (hn : 3 ≤ n)
    (H G : SimpleGraph (Fin n)) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hconn : H.Connected) {u v : Fin n} (huv : u ≠ v) (hnot : ¬H.Adj u v)
    (hG : G = H ⊔ SimpleGraph.fromEdgeSet {s(u, v)})
    (hle : (n - 1 : ℕ) * ((∑ w : Fin n, (H.degree w) ^ 2) + 2 * H.edgeFinset.card) ≤
      (n + 2) * (H.edgeFinset.card) ^ 2) :
    (n - 1 : ℕ) * ((∑ w : Fin n, (G.degree w) ^ 2) + 2 * G.edgeFinset.card) <
      (n + 2) * (G.edgeFinset.card) ^ 2 := by
  have hm_ge : n - 1 ≤ H.edgeFinset.card := card_edgeFinset_ge_of_connected H hconn
  have hdeg_sum_le : H.degree u + H.degree v ≤ H.edgeFinset.card := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
    have hdisj : Disjoint (H.incidenceFinset u) (H.incidenceFinset v) := by
      rw [Finset.disjoint_left]
      intro e heu hev
      have h1 := (SimpleGraph.mem_incidenceFinset H u e).mp heu
      have h2 := (SimpleGraph.mem_incidenceFinset H v e).mp hev
      have heq : e = s(u, v) := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp h1.2 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp h2.2 with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv
      rw [heq] at h1
      exact hnot h1.1
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card fun e he => ?_
    rcases Finset.mem_union.mp he with heu | hev
    · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_incidenceFinset H u e).mp heu).1
    · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_incidenceFinset H v e).mp hev).1
  have hG_adj : ∀ a b : Fin n, G.Adj a b ↔ H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    rw [hG]
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h1 | h2, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
  have hG_edges : G.edgeFinset = insert s(u, v) H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Sym2.eq_iff]
      change G.Adj a b ↔ (a = u ∧ b = v ∨ a = v ∧ b = u) ∨ H.Adj a b
      rw [hG_adj a b]; tauto
  have hG_card : G.edgeFinset.card = H.edgeFinset.card + 1 := by
    rw [hG_edges, Finset.card_insert_of_notMem (by simp [hnot])]
  have hG_deg : ∀ w : Fin n, G.degree w = H.degree w + (if w = u ∨ w = v then 1 else 0) := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hwu : w = u
    · subst hwu
      have hnb : G.neighborFinset w = insert v (H.neighborFinset w) := by
        ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG_adj]
        constructor
        · rintro (h | ⟨_, rfl⟩ | ⟨h1, _⟩)
          · exact Or.inr h
          · exact Or.inl rfl
          · exact absurd h1 huv
        · rintro (rfl | h)
          · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
          · exact Or.inl h
      rw [hnb, Finset.card_insert_of_notMem (by simp [hnot])]
      simp
    · by_cases hwv : w = v
      · subst hwv
        have hnb : G.neighborFinset w = insert u (H.neighborFinset w) := by
          ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG_adj]
          constructor
          · rintro (h | ⟨h1, _⟩ | ⟨_, rfl⟩)
            · exact Or.inr h
            · exact absurd h1.symm huv
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
            · exact Or.inl h
        rw [hnb, Finset.card_insert_of_notMem (by simp [SimpleGraph.adj_comm, hnot])]
        simp
      · have hnb : G.neighborFinset w = H.neighborFinset w := by
          ext z; simp only [SimpleGraph.mem_neighborFinset, hG_adj, hwu, hwv, false_and, or_false]
        rw [hnb]; simp [hwu, hwv]
  have hsum_deg_sq : ∑ w : Fin n, (G.degree w) ^ 2 =
      (∑ w : Fin n, (H.degree w) ^ 2) + 2 * (H.degree u + H.degree v) + 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (G.degree w) ^ 2 =
        ∑ w ∈ (Finset.univ.erase u).erase v, (H.degree w) ^ 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
      have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [hG_deg w]; simp [h1, h2]
    rw [hrest, hG_deg u, hG_deg v]
    simp only [true_or, or_true, ↓reduceIte]
    have hH_split : ∑ w : Fin n, (H.degree w) ^ 2 =
        (H.degree u) ^ 2 + ((H.degree v) ^ 2 + ∑ w ∈ (Finset.univ.erase u).erase v, (H.degree w) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    rw [hH_split]
    ring
  rw [hsum_deg_sq, hG_card]
  -- (n - 1)(sum d_H^2 + 2(d_u + d_v) + 2 + 2(m + 1)) <= (n + 2) m^2 + (n - 1)(2m + 4) < (n + 2)(m + 1)^2
  set m := H.edgeFinset.card
  set S := ∑ w : Fin n, (H.degree w) ^ 2
  have hstep1 : (n - 1) * (S + 2 * (H.degree u + H.degree v) + 2 + 2 * (m + 1)) ≤
      (n - 1) * (S + 2 * m) + (n - 1) * (2 * m + 4) := by
    have : S + 2 * (H.degree u + H.degree v) + 2 + 2 * (m + 1) ≤ (S + 2 * m) + (2 * m + 4) := by omega
    calc (n - 1) * (S + 2 * (H.degree u + H.degree v) + 2 + 2 * (m + 1))
        ≤ (n - 1) * ((S + 2 * m) + (2 * m + 4)) := Nat.mul_le_mul_left _ this
      _ = (n - 1) * (S + 2 * m) + (n - 1) * (2 * m + 4) := Nat.mul_add _ _ _
  have hstep2 : (n - 1) * (2 * m + 4) < (n + 2) * (2 * m + 1) := by
    zify [show 1 ≤ n by omega] at hm_ge ⊢
    nlinarith
  have hstep3 : (n + 2) * m ^ 2 + (n + 2) * (2 * m + 1) = (n + 2) * (m + 1) ^ 2 := by ring
  omega

/-- **Dairyko et al. (2017) Theorem 3.8** (proved completely from first principles):
Every connected graph `G` on `n >= 3` vertices satisfies `tr_2(G) <= tr_2(K_{1, n-1}) = (n + 2) / (4 (n - 1))`,
with equality iff `G ≃g K_{1, n-1}`. -/
theorem tr2_le_star_and_eq_iff {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ∑ i : Fin (n - 1), (rhoEigPos G i) ^ 2 ≤ ((n : ℝ) + 2) / (4 * ((n : ℝ) - 1)) ∧
    (∑ i : Fin (n - 1), (rhoEigPos G i) ^ 2 = ((n : ℝ) + 2) / (4 * ((n : ℝ) - 1)) ↔
      Nonempty (G ≃g starGraph n)) := by
  -- Strong induction on k = G.edgeFinset.card - (n - 1)
  have hmain : ∀ k : ℕ, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → H.edgeFinset.card = (n - 1) + k →
      (n - 1 : ℕ) * ((∑ w : Fin n, (H.degree w) ^ 2) + 2 * H.edgeFinset.card) ≤
        (n + 2) * (H.edgeFinset.card) ^ 2 ∧
      ((n - 1 : ℕ) * ((∑ w : Fin n, (H.degree w) ^ 2) + 2 * H.edgeFinset.card) =
        (n + 2) * (H.edgeFinset.card) ^ 2 → Nonempty (H ≃g starGraph n)) := by
    intro k
    induction k with
    | zero =>
      intro H _ hHconn hHm
      simp only [add_zero] at hHm
      have hHT : H.IsTree := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hHconn, ?_⟩
        have hedge : Nat.card H.edgeSet = H.edgeFinset.card := by
          rw [Nat.card_eq_fintype_card]; simp [SimpleGraph.edgeFinset]
        rw [hedge, hHm, Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      obtain ⟨hle_r, heq_r⟩ := tree_trace_sq_le_star hn H hHT
      rw [hHm]
      have hle_nat : (∑ w : Fin n, (H.degree w) ^ 2) + 2 * (n - 1) ≤ (n + 2) * (n - 1) := by
        exact_mod_cast hle_r
      constructor
      · calc (n - 1) * ((∑ w : Fin n, (H.degree w) ^ 2) + 2 * (n - 1))
            ≤ (n - 1) * ((n + 2) * (n - 1)) := Nat.mul_le_mul_left _ hle_nat
          _ = (n + 2) * (n - 1) ^ 2 := by ring
      · intro heq_nat
        have h1 : (n - 1) * ((∑ w : Fin n, (H.degree w) ^ 2) + 2 * (n - 1)) =
            (n - 1) * ((n + 2) * (n - 1)) := by rw [heq_nat]; ring
        have h2 : (∑ w : Fin n, (H.degree w) ^ 2) + 2 * (n - 1) = (n + 2) * (n - 1) :=
          Nat.eq_of_mul_eq_mul_left (by omega) h1
        exact heq_r (by exact_mod_cast h2)
    | succ k ih =>
      intro H _ hHconn hHm
      -- Pick a spanning tree T <= H, and an edge e in E(H) \ E(T); delete e to get connected H'
      obtain ⟨T, hTle, hT⟩ := hHconn.exists_isTree_le
      classical
      have hT_card : T.edgeFinset.card = n - 1 := by
        have h1 := hT.card_edgeFinset
        rw [Fintype.card_fin] at h1
        omega
      have hsub : T.edgeFinset ⊆ H.edgeFinset := by
        intro e he
        induction e using Sym2.ind with
        | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hTle (SimpleGraph.mem_edgeFinset.mp he))
      have hex_e : ∃ e ∈ H.edgeFinset, e ∉ T.edgeFinset := by
        by_contra h
        push Not at h
        have : H.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card h
        omega
      rcases hex_e with ⟨e, heH, heT⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv_adj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
        have huv_ne : u ≠ v := huv_adj.ne
        set H' : SimpleGraph (Fin n) := H.deleteEdges {s(u, v)}
        have hTH' : T ≤ H' := by
          intro a b hab
          refine ⟨hTle hab, ?_⟩
          intro hmem
          have heq : s(a, b) = s(u, v) := Set.mem_singleton_iff.mp hmem.1
          exact heT (heq ▸ SimpleGraph.mem_edgeFinset.mpr hab)
        have hH'_conn : H'.Connected := hT.connected.mono hTH'
        have hH'_not : ¬H'.Adj u v := by simp [H', SimpleGraph.deleteEdges_adj]
        have hH'_edges : H'.edgeFinset = H.edgeFinset.erase s(u, v) := by
          ext x
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, H',
            SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        have hH'_card : H'.edgeFinset.card = (n - 1) + k := by
          rw [hH'_edges, Finset.card_erase_of_mem heH, hHm]; omega
        have hH_eq : H = H' ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
          ext a b
          simp only [SimpleGraph.sup_adj, H', SimpleGraph.deleteEdges_adj,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
          constructor
          · intro hab
            by_cases h1 : s(a, b) = s(u, v)
            · exact Or.inr ⟨h1, hab.ne⟩
            · exact Or.inl ⟨hab, h1⟩
          · rintro (⟨hab, _⟩ | ⟨heq, _⟩)
            · exact hab
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv_adj
              · exact huv_adj.symm
        have hlt := edge_add_trace_sq_strict hn H' H hH'_conn huv_ne hH'_not hH_eq
          (ih H' hH'_conn hH'_card).1
        exact ⟨le_of_lt hlt, fun heq => absurd heq (ne_of_lt hlt)⟩
  have hm_ge := card_edgeFinset_ge_of_connected G hconn
  obtain ⟨hle_nat, heq_nat⟩ := hmain (G.edgeFinset.card - (n - 1)) G hconn (Nat.add_sub_of_le hm_ge).symm
  have hdiv : ∑ i : Fin (n - 1), (rhoEigPos G i) ^ 2 =
      ((∑ w : Fin n, (G.degree w : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ)) /
        (4 * (G.edgeFinset.card : ℝ) ^ 2) := by
    unfold rhoEigPos
    simp_rw [div_pow]
    rw [← Finset.sum_div, sum_lapEigPos_sq_eq (by omega)]
    ring
  rw [hdiv]
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected (by omega) G hconn)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hle_real : ((n : ℝ) - 1) * ((∑ w : Fin n, (G.degree w : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ)) ≤
      ((n : ℝ) + 2) * (G.edgeFinset.card : ℝ) ^ 2 := by
    rw [← hn1_cast]
    exact_mod_cast hle_nat
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · constructor
    · intro heq
      rw [div_eq_div_iff (by positivity) (by positivity)] at heq
      have hreal_eq : ((n - 1 : ℕ) : ℝ) * ((∑ w : Fin n, (G.degree w : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ)) =
          ((n : ℝ) + 2) * (G.edgeFinset.card : ℝ) ^ 2 := by
        rw [hn1_cast]; linarith
      exact heq_nat (by exact_mod_cast hreal_eq)
    · rintro ⟨e⟩
      have hrho_eq : ∑ i : Fin (n - 1), (rhoEigPos G i) ^ 2 =
          ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold rhoEigPos lapEigPos
        rw [lapEig_eq_of_iso e, card_edgeFinset_eq_of_iso e]
      rw [← hdiv, hrho_eq, sum_rhoEigPos_sq_star (by omega)]

/-! ## Section 2: Simplex-Ball `l_alpha`-Maximization Lemma (`alpha > 2`) -/

/-- Smaller level `y(t)` for the two-level vector `(x(t), y(t), ..., y(t))` of continuous
support size `t > 1/C` with sum `1` and sum of squares `C in (1/t, 1)`. -/
noncomputable def sbY (C t : ℝ) : ℝ :=
  (1 - Real.sqrt ((t * C - 1) / (t - 1))) / t

/-- Larger level `x(t) = 1 - (t - 1) y(t)`. -/
noncomputable def sbX (C t : ℝ) : ℝ :=
  1 - (t - 1) * sbY C t

/-- Two-level `l_alpha` power sum `Phi(t) = x(t)^alpha + (t - 1) y(t)^alpha`. -/
noncomputable def sbPhi (C α t : ℝ) : ℝ :=
  (sbX C t) ^ α + (t - 1) * (sbY C t) ^ α

lemma sb_basic {C t : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (ht : 1 < t * C) :
    1 < t ∧ 0 < sbY C t ∧ sbY C t < sbX C t ∧
    sbX C t + (t - 1) * sbY C t = 1 ∧
    (sbX C t) ^ 2 + (t - 1) * (sbY C t) ^ 2 = C := by
  have ht1 : 1 < t := by nlinarith
  have ht0 : 0 < t := by linarith
  have htm1 : 0 < t - 1 := by linarith
  set s := Real.sqrt ((t * C - 1) / (t - 1))
  have harg_pos : 0 < (t * C - 1) / (t - 1) := div_pos (by linarith) htm1
  have harg_lt1 : (t * C - 1) / (t - 1) < 1 := (div_lt_one htm1).mpr (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr harg_pos
  have hs_lt1 : s < 1 := by
    have := Real.sqrt_lt_sqrt (le_of_lt harg_pos) harg_lt1
    simpa [s] using this
  have hs_sq : s ^ 2 = (t * C - 1) / (t - 1) := Real.sq_sqrt (le_of_lt harg_pos)
  have hy_pos : 0 < sbY C t := div_pos (by linarith) ht0
  have hxy : sbX C t - sbY C t = s := by
    unfold sbX sbY
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    field_simp [ht_ne]
    ring
  refine ⟨ht1, hy_pos, by linarith, by unfold sbX; ring, ?_⟩
  have hx_eq : sbX C t = (1 + (t - 1) * s) / t := by
    unfold sbX sbY
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    field_simp [ht_ne]; ring
  have hy_eq : sbY C t = (1 - s) / t := rfl
  rw [hx_eq, hy_eq]
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have htm1_ne : t - 1 ≠ 0 := ne_of_gt htm1
  calc ((1 + (t - 1) * s) / t) ^ 2 + (t - 1) * ((1 - s) / t) ^ 2
      = (1 + (t - 1) * s ^ 2) / t := by field_simp [ht_ne]; ring
    _ = (1 + (t - 1) * ((t * C - 1) / (t - 1))) / t := by rw [hs_sq]
    _ = C := by field_simp [ht_ne, htm1_ne]; ring

/-- Auxiliary monotonicity polynomial `h_alpha(r) = alpha r^(alpha - 1) - 2(alpha - 1) r + (alpha - 2) > 0`
for `alpha > 2` and `r > 1`. -/
lemma sbH_pos {α r : ℝ} (hα : 2 < α) (hr : 1 < r) :
    0 < α * r ^ (α - 1) - 2 * (α - 1) * r + (α - 2) := by
  let h : ℝ → ℝ := fun u => α * u ^ (α - 1) - 2 * (α - 1) * u + (α - 2)
  have hderiv : ∀ u ∈ Set.Icc (1 : ℝ) r,
      HasDerivAt h ((α - 1) * (α * u ^ (α - 2) - 2)) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hd1 : HasDerivAt (fun v : ℝ => α * v ^ (α - 1)) (α * ((α - 1) * u ^ (α - 1 - 1))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu0) (p := α - 1)).const_mul α
    have hd2 : HasDerivAt (fun v : ℝ => 2 * (α - 1) * v) (2 * (α - 1)) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * (α - 1))
    refine ((hd1.fun_sub hd2).add_const (α - 2)).congr_deriv ?_
    have hexp : α - 1 - 1 = α - 2 := by ring
    rw [hexp]; ring
  have hstrict : StrictMonoOn h (Set.Icc 1 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 1 r)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hmem := interior_subset hu
      have hu1 : 1 < u := by rw [interior_Icc] at hu; exact hu.1
      rw [(hderiv u hmem).deriv]
      have hpow : 1 < u ^ (α - 2) := Real.one_lt_rpow hu1 (by linarith)
      exact mul_pos (by linarith) (by nlinarith)
  have h1 : h 1 = 0 := by dsimp [h]; rw [Real.one_rpow]; ring
  have hlt := hstrict (Set.left_mem_Icc.mpr (le_of_lt hr)) (Set.right_mem_Icc.mpr (le_of_lt hr)) hr
  rw [h1] at hlt
  exact hlt

/-- Strict monotonicity of `t -> sbPhi C alpha t` on `(1 / C, inf)` for `alpha > 2` and `0 < C < 1`. -/
lemma sbPhi_strictMonoOn {C α : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hα : 2 < α) :
    StrictMonoOn (sbPhi C α) (Set.Ioi (1 / C)) := by
  have hderiv : ∀ t ∈ Set.Ioi (1 / C),
      HasDerivAt (sbPhi C α)
        (((sbY C t) ^ α / (2 * (sbX C t / sbY C t - 1))) *
          (α * (sbX C t / sbY C t) ^ (α - 1) - 2 * (α - 1) * (sbX C t / sbY C t) + (α - 2))) t := by
    intro t ht
    have htC : 1 < t * C := (div_lt_iff₀ hC0).mp ht
    obtain ⟨ht1, hy_pos, hy_lt_x, hsum, hsq⟩ := sb_basic hC0 hC1 htC
    have ht0 : 0 < t := by linarith
    have htm1 : 0 < t - 1 := by linarith
    have hx_pos : 0 < sbX C t := by linarith
    have hxy_pos : 0 < sbX C t - sbY C t := by linarith
    set s := Real.sqrt ((t * C - 1) / (t - 1))
    have harg_pos : 0 < (t * C - 1) / (t - 1) := div_pos (by linarith) htm1
    have hs_pos : 0 < s := Real.sqrt_pos.mpr harg_pos
    have hs_eq : sbX C t - sbY C t = s := by
      unfold sbX sbY; field_simp [ne_of_gt ht0]; ring
    -- Derivative of u(t) = (t*C - 1) / (t - 1) is (1 - C) / (t - 1)^2
    have hdu : HasDerivAt (fun v : ℝ => (v * C - 1) / (v - 1)) ((1 - C) / (t - 1) ^ 2) t := by
      have h1 : HasDerivAt (fun v : ℝ => v * C - 1) C t := by
        simpa using ((hasDerivAt_id t).mul_const C).sub_const 1
      have h2 : HasDerivAt (fun v : ℝ => v - 1) 1 t := (hasDerivAt_id t).sub_const 1
      exact (h1.div h2 (ne_of_gt htm1)).congr_deriv (by field_simp [ne_of_gt htm1]; ring)
    have hds : HasDerivAt (fun v : ℝ => Real.sqrt ((v * C - 1) / (v - 1)))
        (((1 - C) / (t - 1) ^ 2) / (2 * s)) t :=
      hdu.sqrt (ne_of_gt harg_pos)
    -- Compute y'(t) and x'(t):
    -- Key identity: (t - 1) * y'(t) = - y * (2x - y) / (2 (x - y)) and x'(t) = y^2 / (2 (x - y))
    have hdy_raw : HasDerivAt (sbY C)
        (((-(((1 - C) / (t - 1) ^ 2) / (2 * s))) * t - (1 - s) * 1) / t ^ 2) t := by
      unfold sbY
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub hds).fun_div (hasDerivAt_id t) (ne_of_gt ht0)).congr_deriv
        (by dsimp [s]; ring)
    have hs_sq : s ^ 2 = (t * C - 1) / (t - 1) := Real.sq_sqrt (le_of_lt harg_pos)
    have h1mC : 1 - C = (t - 1) * (1 - s ^ 2) / t := by
      rw [hs_sq]; field_simp [ne_of_gt ht0, ne_of_gt htm1]; ring
    have hy_def : sbY C t = (1 - s) / t := rfl
    have hx_def : sbX C t = (1 + (t - 1) * s) / t := by
      unfold sbX sbY; field_simp [ne_of_gt ht0]; ring
    have hdy : HasDerivAt (sbY C) (-(sbY C t * (2 * sbX C t - sbY C t)) / (2 * (t - 1) * (sbX C t - sbY C t))) t := by
      refine hdy_raw.congr_deriv ?_
      rw [hs_eq, hy_def, hx_def, h1mC]
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have htm1_ne : t - 1 ≠ 0 := ne_of_gt htm1
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      field_simp [ht_ne, htm1_ne, hs_ne]
      ring
    have hdx : HasDerivAt (sbX C) ((sbY C t) ^ 2 / (2 * (sbX C t - sbY C t))) t := by
      have hd_prod : HasDerivAt (fun v : ℝ => (v - 1) * sbY C v)
          (1 * sbY C t + (t - 1) * (-(sbY C t * (2 * sbX C t - sbY C t)) / (2 * (t - 1) * (sbX C t - sbY C t)))) t :=
        ((hasDerivAt_id t).sub_const 1).mul hdy
      have hd_x : HasDerivAt (sbX C)
          (0 - (1 * sbY C t + (t - 1) * (-(sbY C t * (2 * sbX C t - sbY C t)) / (2 * (t - 1) * (sbX C t - sbY C t))))) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub hd_prod
      refine hd_x.congr_deriv ?_
      have htm1_ne : t - 1 ≠ 0 := ne_of_gt htm1
      have hxy_ne : sbX C t - sbY C t ≠ 0 := ne_of_gt hxy_pos
      field_simp [htm1_ne, hxy_ne]
      ring
    -- Now differentiate sbPhi C α t = (sbX C t)^α + (t - 1) * (sbY C t)^α
    have hd_xpow : HasDerivAt (fun v : ℝ => (sbX C v) ^ α)
        (α * (sbX C t) ^ (α - 1) * ((sbY C t) ^ 2 / (2 * (sbX C t - sbY C t)))) t :=
      (hdx.rpow_const (Or.inl (ne_of_gt hx_pos))).congr_deriv (by ring)
    have hd_ypow : HasDerivAt (fun v : ℝ => (sbY C v) ^ α)
        (α * (sbY C t) ^ (α - 1) * (-(sbY C t * (2 * sbX C t - sbY C t)) / (2 * (t - 1) * (sbX C t - sbY C t)))) t :=
      (hdy.rpow_const (Or.inl (ne_of_gt hy_pos))).congr_deriv (by ring)
    have hd_term2 : HasDerivAt (fun v : ℝ => (v - 1) * (sbY C v) ^ α)
        (1 * (sbY C t) ^ α + (t - 1) * (α * (sbY C t) ^ (α - 1) *
          (-(sbY C t * (2 * sbX C t - sbY C t)) / (2 * (t - 1) * (sbX C t - sbY C t))))) t :=
      ((hasDerivAt_id t).sub_const 1).mul hd_ypow
    refine (hd_xpow.fun_add hd_term2).congr_deriv ?_
    set x := sbX C t
    set y := sbY C t
    set r := x / y
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    have htm1_ne : t - 1 ≠ 0 := ne_of_gt htm1
    have hxy_ne : x - y ≠ 0 := ne_of_gt hxy_pos
    have hr1_ne : r - 1 ≠ 0 := by
      dsimp [r]; rw [div_sub_one hy_ne]; exact div_ne_zero hxy_ne hy_ne
    have hx_eq_ry : x = r * y := by dsimp [r]; field_simp [hy_ne]
    have hx_rpow : x ^ (α - 1) = r ^ (α - 1) * y ^ (α - 1) := by
      rw [hx_eq_ry, Real.mul_rpow (div_nonneg (le_of_lt hx_pos) (le_of_lt hy_pos)) (le_of_lt hy_pos)]
    have hy_mul : y ^ (α - 1) * y = y ^ α := by
      conv_rhs => rw [show α = (α - 1) + 1 by ring]
      rw [Real.rpow_add hy_pos, Real.rpow_one]
    have hy_mul2 : y ^ (α - 1) * y ^ 2 = y ^ α * y := by
      rw [sq, ← mul_assoc, hy_mul]
    rw [hx_rpow]
    -- Rewrite everything in terms of y^α, y, r
    have h1 : α * (r ^ (α - 1) * y ^ (α - 1)) * (y ^ 2 / (2 * (x - y))) =
        α * r ^ (α - 1) * (y ^ α * y) / (2 * (x - y)) := by
      rw [← hy_mul2]; ring
    have h2 : (t - 1) * (α * y ^ (α - 1) * (-(y * (2 * x - y)) / (2 * (t - 1) * (x - y)))) =
        -(α * y ^ α * (2 * x - y)) / (2 * (x - y)) := by
      have hy1 : y ^ (α - 1) * y = y ^ α := hy_mul
      calc (t - 1) * (α * y ^ (α - 1) * (-(y * (2 * x - y)) / (2 * (t - 1) * (x - y))))
          = -((t - 1) * (α * (y ^ (α - 1) * y) * (2 * x - y))) / (2 * (t - 1) * (x - y)) := by ring
        _ = -((t - 1) * (α * y ^ α * (2 * x - y))) / (2 * (t - 1) * (x - y)) := by rw [hy1]
        _ = -(α * y ^ α * (2 * x - y)) / (2 * (x - y)) := by field_simp [htm1_ne, hxy_ne]
    rw [h1, h2, one_mul, hx_eq_ry]
    field_simp [hy_ne, hr1_ne, show r * y - y ≠ 0 by rw [← hx_eq_ry]; exact hxy_ne]
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi (1 / C))
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hderiv t ht).deriv]
    have htC : 1 < t * C := (div_lt_iff₀ hC0).mp ht
    obtain ⟨_, hy_pos, hy_lt_x, _, _⟩ := sb_basic hC0 hC1 htC
    have hr1 : 1 < sbX C t / sbY C t := (one_lt_div hy_pos).mpr hy_lt_x
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hy_pos α) (by linarith)) (sbH_pos hα hr1)

/-- Elementary 1D second-derivative test: if `f` has `f'(0) = 0` and `f''(0) > 0` on a
neighborhood of `0`, then `0` is NOT a local maximum of `f`. -/
lemma not_isLocalMax_of_deriv_zero_second_pos {f f' : ℝ → ℝ} {f''0 : ℝ}
    (hf : ∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt f (f' θ) θ)
    (hf'0 : f' 0 = 0)
    (hf'' : HasDerivAt f' f''0 0)
    (hf''_pos : 0 < f''0) :
    ¬ IsLocalMax f 0 := by
  intro hmax
  -- Since f'(0) = 0 and f''(0) > 0, f'(θ) > 0 on (0, δ) for some δ > 0
  have hsl := hasDerivAt_iff_tendsto_slope.mp hf''
  have hpos_slope : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), 0 < slope f' 0 θ :=
    hsl.eventually (lt_mem_nhds hf''_pos)
  rw [eventually_nhdsWithin_iff] at hpos_slope
  have hall : ∀ᶠ θ in 𝓝 (0 : ℝ),
      (θ ≠ 0 → 0 < slope f' 0 θ) ∧ HasDerivAt f (f' θ) θ ∧ f θ ≤ f 0 :=
    hpos_slope.and (hf.and hmax)
  rcases Metric.eventually_nhds_iff.mp hall with ⟨δ, hδ, hball⟩
  set ε := δ / 2
  have hε0 : 0 < ε := div_pos hδ two_pos
  have hmem_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) ε, dist θ 0 < δ := by
    intro θ hθ; rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
    exact lt_of_le_of_lt hθ.2 (half_lt_self hδ)
  -- By MVT on [0, ε], there is c in (0, ε) with f'(c) = (f ε - f 0) / ε <= 0
  have hcont : ContinuousOn f (Set.Icc 0 ε) :=
    fun θ hθ => (hball (hmem_Icc θ hθ)).2.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 ε) :=
    fun θ hθ => (hball (hmem_Icc θ (Set.Ioo_subset_Icc_self hθ))).2.1.differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope f hε0 hcont hdiff
  have hc_ball := hball (hmem_Icc c (Set.Ioo_subset_Icc_self hc))
  have hfc_pos : 0 < f' c := by
    have hsc := hc_ball.1 (ne_of_gt hc.1)
    rw [slope_def_field, hf'0, sub_zero, sub_zero] at hsc
    exact (div_pos_iff_of_pos_right hc.1).mp hsc
  have hfe_le : f ε ≤ f 0 := (hball (hmem_Icc ε ⟨le_of_lt hε0, le_refl ε⟩)).2.2
  rw [hc_ball.2.1.deriv] at hderiv_c
  have hle0 : (f ε - f 0) / (ε - 0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Compact feasible simplex-ball set `{p in Delta_N : sum p_i^2 <= C}`. -/
def simplexBallSet (N : ℕ) (C : ℝ) : Set (Fin N → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ (∑ i : Fin N, p i = 1) ∧ (∑ i : Fin N, (p i) ^ 2 ≤ C)}

/-- Step 1 of Simplex-Ball Lemma: any maximizer of `sum p_i^alpha` on `simplexBallSet N C`
with `C < 1` and `alpha > 2` saturates the `l_2` constraint `sum p_i^2 = C`. -/
lemma simplexBall_step1_active {N : ℕ} {C α : ℝ} (hC_hi : C < 1) (hα : 2 < α)
    {p : Fin N → ℝ} (hpK : p ∈ simplexBallSet N C)
    (hpMax : IsMaxOn (fun q => ∑ i : Fin N, (q i) ^ α) (simplexBallSet N C) p) :
    ∑ i : Fin N, (p i) ^ 2 = C := by
  rcases hpK with ⟨hp_nn, hp_sum, hp_sq⟩
  by_contra hne
  have hlt : ∑ i : Fin N, (p i) ^ 2 < C := lt_of_le_of_ne hp_sq hne
  have hex2 : ∃ i j : Fin N, i ≠ j ∧ 0 < p i ∧ 0 < p j := by
    have hex1 : ∃ i : Fin N, 0 < p i := by
      by_contra h; push Not at h
      have hz : ∀ i, p i = 0 := fun i => le_antisymm (h i) (hp_nn i)
      simp [hz] at hp_sum
    rcases hex1 with ⟨i, hi⟩
    have hpi_lt1 : p i < 1 := by
      by_contra hge; push Not at hge
      have h1 : 1 ≤ (p i) ^ 2 := by nlinarith
      have h2 : (p i) ^ 2 ≤ ∑ k : Fin N, (p k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ i)
      linarith
    have hrest_pos : 0 < ∑ k ∈ Finset.univ.erase i, p k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hp_sum
      linarith
    have hexj : ∃ j ∈ Finset.univ.erase i, 0 < p j := by
      by_contra h; push Not at h
      have : ∑ k ∈ Finset.univ.erase i, p k ≤ 0 := Finset.sum_nonpos h
      linarith
    rcases hexj with ⟨j, hj, hpj⟩
    exact ⟨i, j, (Finset.mem_erase.mp hj).1.symm, hi, hpj⟩
  rcases hex2 with ⟨i, j, hij, hpi, hpj⟩
  have hordered : ∃ a b : Fin N, a ≠ b ∧ 0 < p b ∧ p b ≤ p a := by
    rcases le_total (p j) (p i) with h | h
    · exact ⟨i, j, hij, hpj, h⟩
    · exact ⟨j, i, hij.symm, hpi, h⟩
  rcases hordered with ⟨a, b, hab, hpb, hba⟩
  set gap := C - ∑ k : Fin N, (p k) ^ 2
  have hgap : 0 < gap := by linarith
  set ε := min (p b / 2) (gap / (2 * (p a - p b) + 2 * p b + 2))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hgap (by linarith))
  have hε_le_pb : ε ≤ p b / 2 := min_le_left _ _
  have hε_le_gap : ε ≤ gap / (2 * (p a - p b) + 2 * p b + 2) := min_le_right _ _
  let p' : Fin N → ℝ := fun k => if k = a then p a + ε else if k = b then p b - ε else p k
  have hp'_K : p' ∈ simplexBallSet N C := by
    refine ⟨fun k => by dsimp [p']; split_ifs <;> linarith [hp_nn k], ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, p' k =
          ∑ k ∈ (Finset.univ.erase a).erase b, p k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have h1 : k ≠ b := (Finset.mem_erase.mp hk).1
        have h2 : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [p', h1, h2]
      rw [hrest]
      have hpa' : p' a = p a + ε := by simp [p']
      have hpb' : p' b = p b - ε := by simp [p', hab.symm]
      rw [hpa', hpb']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)] at hp_sum
      linarith
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, (p' k) ^ 2 =
          ∑ k ∈ (Finset.univ.erase a).erase b, (p k) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have h1 : k ≠ b := (Finset.mem_erase.mp hk).1
        have h2 : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [p', h1, h2]
      rw [hrest]
      have hpa' : p' a = p a + ε := by simp [p']
      have hpb' : p' b = p b - ε := by simp [p', hab.symm]
      rw [hpa', hpb']
      have horig : ∑ k : Fin N, (p k) ^ 2 =
          (p a) ^ 2 + ((p b) ^ 2 + ∑ k ∈ (Finset.univ.erase a).erase b, (p k) ^ 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hinc : 2 * ε * (p a - p b) + 2 * ε ^ 2 ≤ gap := by
        have hden_pos : 0 < 2 * (p a - p b) + 2 * p b + 2 := by linarith
        have h1 : ε * (2 * (p a - p b) + 2 * p b + 2) ≤ gap := (le_div_iff₀ hden_pos).mp hε_le_gap
        have h2 : 2 * ε ^ 2 ≤ ε * (2 * p b + 2) := by nlinarith
        nlinarith
      linarith
  have hFp_lt : ∑ k : Fin N, (p k) ^ α < ∑ k : Fin N, (p' k) ^ α := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, (p' k) ^ α =
        ∑ k ∈ (Finset.univ.erase a).erase b, (p k) ^ α := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : k ≠ b := (Finset.mem_erase.mp hk).1
      have h2 : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [p', h1, h2]
    rw [hrest]
    have hpa' : p' a = p a + ε := by simp [p']
    have hpb' : p' b = p b - ε := by simp [p', hab.symm]
    rw [hpa', hpb']
    have hmvt1 : ∃ c₁ ∈ Set.Ioo (p a) (p a + ε),
        α * c₁ ^ (α - 1) = ((p a + ε) ^ α - (p a) ^ α) / ((p a + ε) - p a) := by
      have hdiff : ∀ z ∈ Set.Icc (p a) (p a + ε), HasDerivAt (fun t : ℝ => t ^ α) (α * z ^ (α - 1)) z :=
        fun z hz => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hz.1]))
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ α) (by linarith : p a < p a + ε)
        (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hdiff z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
      exact ⟨c, hc, by rwa [(hdiff c (Set.Ioo_subset_Icc_self hc)).deriv] at hdc⟩
    have hmvt2 : ∃ c₂ ∈ Set.Ioo (p b - ε) (p b),
        α * c₂ ^ (α - 1) = ((p b) ^ α - (p b - ε) ^ α) / (p b - (p b - ε)) := by
      have hdiff : ∀ z ∈ Set.Icc (p b - ε) (p b), HasDerivAt (fun t : ℝ => t ^ α) (α * z ^ (α - 1)) z :=
        fun z hz => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hz.1]))
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ α) (by linarith : p b - ε < p b)
        (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hdiff z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
      exact ⟨c, hc, by rwa [(hdiff c (Set.Ioo_subset_Icc_self hc)).deriv] at hdc⟩
    rcases hmvt1 with ⟨c₁, hc₁, hdc₁⟩
    rcases hmvt2 with ⟨c₂, hc₂, hdc₂⟩
    have hc_lt : c₂ < c₁ := by linarith [hc₁.1, hc₂.2]
    have hpow_lt : c₂ ^ (α - 1) < c₁ ^ (α - 1) :=
      Real.rpow_lt_rpow (by linarith [hc₂.1]) hc_lt (by linarith)
    have hslope_lt : ((p b) ^ α - (p b - ε) ^ α) / ε < ((p a + ε) ^ α - (p a) ^ α) / ε := by
      have h1 : p a + ε - p a = ε := by ring
      have h2 : p b - (p b - ε) = ε := by ring
      rw [h1] at hdc₁; rw [h2] at hdc₂
      nlinarith
    have hdiff_lt : (p b) ^ α - (p b - ε) ^ α < (p a + ε) ^ α - (p a) ^ α :=
      (div_lt_div_iff_of_pos_right hε_pos).mp hslope_lt
    linarith
  exact absurd (hpMax hp'_K) (not_le_of_gt hFp_lt)

/-- Step 2 of Simplex-Ball Lemma: any maximizer takes at most two distinct positive values,
proved via an explicit 3-coordinate trigonometric circle keeping sum and sum-of-squares constant. -/
lemma simplexBall_step2_two_levels {N : ℕ} {C α : ℝ} (hα : 2 < α)
    {p : Fin N → ℝ} (hpK : p ∈ simplexBallSet N C)
    (hpMax : IsMaxOn (fun q => ∑ i : Fin N, (q i) ^ α) (simplexBallSet N C) p)
    {i j k : Fin N} (hpk : 0 < p k) (hkj : p k < p j) (hji : p j < p i) :
    False := by
  rcases hpK with ⟨hp_nn, hp_sum, hp_sq⟩
  have hij : i ≠ j := fun h => ne_of_gt hji (by rw [h])
  have hjk : j ≠ k := fun h => ne_of_gt hkj (by rw [h])
  have hik : i ≠ k := fun h => ne_of_gt (lt_trans hkj hji) (by rw [h])
  set a := p i; set b := p j; set c := p k
  set m := (a + b + c) / 3
  set u₁ := a - m; set u₂ := b - m; set u₃ := c - m
  set s3 := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set v₁ := (b - c) / s3; set v₂ := (c - a) / s3; set v₃ := (a - b) / s3
  let γ₁ : ℝ → ℝ := fun θ => m + Real.cos θ * u₁ + Real.sin θ * v₁
  let γ₂ : ℝ → ℝ := fun θ => m + Real.cos θ * u₂ + Real.sin θ * v₂
  let γ₃ : ℝ → ℝ := fun θ => m + Real.cos θ * u₃ + Real.sin θ * v₃
  have hγ_sum : ∀ θ : ℝ, γ₁ θ + γ₂ θ + γ₃ θ = a + b + c := by
    intro θ; dsimp [γ₁, γ₂, γ₃, u₁, u₂, u₃, v₁, v₂, v₃, m]; ring
  have hγ_sq : ∀ θ : ℝ, (γ₁ θ) ^ 2 + (γ₂ θ) ^ 2 + (γ₃ θ) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro θ
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hs3_ne : s3 ≠ 0 := ne_of_gt hs3_pos
    have hv_norm : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by
      dsimp [v₁, v₂, v₃, u₁, u₂, u₃, m]
      field_simp [hs3_ne]; rw [hs3_sq]; ring
    have huv_orth : u₁ * v₁ + u₂ * v₂ + u₃ * v₃ = 0 := by
      dsimp [v₁, v₂, v₃, u₁, u₂, u₃, m]; field_simp [hs3_ne]; ring
    have hu_sum : u₁ + u₂ + u₃ = 0 := by dsimp [u₁, u₂, u₃, m]; ring
    have hv_sum : v₁ + v₂ + v₃ = 0 := by dsimp [v₁, v₂, v₃]; field_simp [hs3_ne]; ring
    have h3m : 3 * m ^ 2 + (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) = a ^ 2 + b ^ 2 + c ^ 2 := by
      dsimp [u₁, u₂, u₃, m]; ring
    dsimp [γ₁, γ₂, γ₃]
    calc (m + Real.cos θ * u₁ + Real.sin θ * v₁) ^ 2 +
          (m + Real.cos θ * u₂ + Real.sin θ * v₂) ^ 2 +
          (m + Real.cos θ * u₃ + Real.sin θ * v₃) ^ 2
        = 3 * m ^ 2 + 2 * m * Real.cos θ * (u₁ + u₂ + u₃) + 2 * m * Real.sin θ * (v₁ + v₂ + v₃) +
          2 * Real.cos θ * Real.sin θ * (u₁ * v₁ + u₂ * v₂ + u₃ * v₃) +
          Real.cos θ ^ 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) +
          Real.sin θ ^ 2 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by ring
      _ = 3 * m ^ 2 + (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by
          rw [hu_sum, hv_sum, huv_orth, hv_norm]; ring
      _ = a ^ 2 + b ^ 2 + c ^ 2 := by rw [hcs, one_mul, h3m]
  have h01 : γ₁ 0 = a := by dsimp [γ₁, u₁, m]; simp
  have h02 : γ₂ 0 = b := by dsimp [γ₂, u₂, m]; simp
  have h03 : γ₃ 0 = c := by dsimp [γ₃, u₃, m]; simp
  let f : ℝ → ℝ := fun θ => (γ₁ θ) ^ α + (γ₂ θ) ^ α + (γ₃ θ) ^ α
  have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hmem_k : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  have hf_max : IsLocalMax f 0 := by
    have hpos_ev : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < γ₁ θ ∧ 0 < γ₂ θ ∧ 0 < γ₃ θ := by
      have hc1 : Continuous γ₁ := (continuous_const.add (Real.continuous_cos.mul continuous_const)).add (Real.continuous_sin.mul continuous_const)
      have hc2 : Continuous γ₂ := (continuous_const.add (Real.continuous_cos.mul continuous_const)).add (Real.continuous_sin.mul continuous_const)
      have hc3 : Continuous γ₃ := (continuous_const.add (Real.continuous_cos.mul continuous_const)).add (Real.continuous_sin.mul continuous_const)
      exact (hc1.continuousAt.eventually (lt_mem_nhds (by rw [h01]; linarith))).and
        ((hc2.continuousAt.eventually (lt_mem_nhds (by rw [h02]; linarith))).and
         (hc3.continuousAt.eventually (lt_mem_nhds (by rw [h03]; linarith))))
    filter_upwards [hpos_ev] with θ ⟨h1, h2, h3⟩
    let p' : Fin N → ℝ := fun r => if r = i then γ₁ θ else if r = j then γ₂ θ else if r = k then γ₃ θ else p r
    have hi' : p' i = γ₁ θ := by simp [p']
    have hj' : p' j = γ₂ θ := by simp [p', hij.symm]
    have hk' : p' k = γ₃ θ := by simp [p', hik.symm, hjk.symm]
    have hp'_K : p' ∈ simplexBallSet N C := by
      refine ⟨fun r => by dsimp [p']; split_ifs <;> linarith [hp_nn r], ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
        have hrest : ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, p' r =
            ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, p r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
          have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          simp [p', h1', h2', h3']
        rw [hrest, hi', hj', hk']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hp_sum
        linarith [hγ_sum θ]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
        have hrest : ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p' r) ^ 2 =
            ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p r) ^ 2 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
          have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          simp [p', h1', h2', h3']
        rw [hrest, hi', hj', hk']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hp_sq
        linarith [hγ_sq θ]
    have hF_le : ∑ r : Fin N, (p' r) ^ α ≤ ∑ r : Fin N, (p r) ^ α := hpMax hp'_K
    have hsplit_p : ∑ r : Fin N, (p r) ^ α =
        a ^ α + (b ^ α + (c ^ α + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p r) ^ α)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
    have hsplit_p' : ∑ r : Fin N, (p' r) ^ α =
        (γ₁ θ) ^ α + ((γ₂ θ) ^ α + ((γ₃ θ) ^ α + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p r) ^ α)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k, hi', hj', hk']
      congr 3
      refine Finset.sum_congr rfl fun r hr => ?_
      have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
      have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
      simp [p', h1', h2', h3']
    rw [hsplit_p, hsplit_p'] at hF_le
    dsimp [f]; rw [h01, h02, h03]; linarith
  have hd_γ : ∀ (u v : ℝ), HasDerivAt (fun θ : ℝ => m + Real.cos θ * u + Real.sin θ * v) v 0 := by
    intro u v
    exact (((hasDerivAt_const (0 : ℝ) m).fun_add ((Real.hasDerivAt_cos 0).mul_const u)).fun_add
      ((Real.hasDerivAt_sin 0).mul_const v)).congr_deriv (by simp)
  have hd_f : HasDerivAt f (α * a ^ (α - 1) * v₁ + α * b ^ (α - 1) * v₂ + α * c ^ (α - 1) * v₃) 0 := by
    have h1 : HasDerivAt γ₁ v₁ 0 := hd_γ u₁ v₁
    have h2 : HasDerivAt γ₂ v₂ 0 := hd_γ u₂ v₂
    have h3 : HasDerivAt γ₃ v₃ 0 := hd_γ u₃ v₃
    have hd1 : HasDerivAt (fun θ => (γ₁ θ) ^ α) (α * a ^ (α - 1) * v₁) 0 :=
      (h1.rpow_const (Or.inl (by rw [h01]; linarith))).congr_deriv (by rw [h01]; ring)
    have hd2 : HasDerivAt (fun θ => (γ₂ θ) ^ α) (α * b ^ (α - 1) * v₂) 0 :=
      (h2.rpow_const (Or.inl (by rw [h02]; linarith))).congr_deriv (by rw [h02]; ring)
    have hd3 : HasDerivAt (fun θ => (γ₃ θ) ^ α) (α * c ^ (α - 1) * v₃) 0 :=
      (h3.rpow_const (Or.inl (by rw [h03]; linarith))).congr_deriv (by rw [h03]; ring)
    exact (hd1.fun_add hd2).fun_add hd3
  have hderiv0 : α * a ^ (α - 1) * v₁ + α * b ^ (α - 1) * v₂ + α * c ^ (α - 1) * v₃ = 0 :=
    hf_max.hasDerivAt_eq_zero hd_f
  have hmvt_ab : ∃ ξ₁ ∈ Set.Ioo b a, (α - 1) * ξ₁ ^ (α - 2) = (a ^ (α - 1) - b ^ (α - 1)) / (a - b) := by
    have hdiff : ∀ z ∈ Set.Icc b a, HasDerivAt (fun t : ℝ => t ^ (α - 1)) ((α - 1) * z ^ (α - 2)) z := by
      intro z hz
      have hzp : 0 < z := by linarith [hz.1]
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hzp)) (p := α - 1)).congr_deriv
        (by rw [show α - 1 - 1 = α - 2 by ring])
    obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (α - 1)) hji
      (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hdiff z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
    exact ⟨ξ, hξ, by rwa [(hdiff ξ (Set.Ioo_subset_Icc_self hξ)).deriv] at hdξ⟩
  have hmvt_bc : ∃ ξ₂ ∈ Set.Ioo c b, (α - 1) * ξ₂ ^ (α - 2) = (b ^ (α - 1) - c ^ (α - 1)) / (b - c) := by
    have hdiff : ∀ z ∈ Set.Icc c b, HasDerivAt (fun t : ℝ => t ^ (α - 1)) ((α - 1) * z ^ (α - 2)) z := by
      intro z hz
      have hzp : 0 < z := by linarith [hz.1]
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hzp)) (p := α - 1)).congr_deriv
        (by rw [show α - 1 - 1 = α - 2 by ring])
    obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (α - 1)) hkj
      (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hdiff z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
    exact ⟨ξ, hξ, by rwa [(hdiff ξ (Set.Ioo_subset_Icc_self hξ)).deriv] at hdξ⟩
  rcases hmvt_ab with ⟨ξ₁, hξ₁, hdξ₁⟩
  rcases hmvt_bc with ⟨ξ₂, hξ₂, hdξ₂⟩
  have hslope_lt : (b ^ (α - 1) - c ^ (α - 1)) / (b - c) < (a ^ (α - 1) - b ^ (α - 1)) / (a - b) := by
    rw [← hdξ₁, ← hdξ₂]
    have hlt_pow : ξ₂ ^ (α - 2) < ξ₁ ^ (α - 2) :=
      Real.rpow_lt_rpow (by linarith [hξ₂.1]) (lt_trans hξ₂.2 hξ₁.1) (by linarith)
    nlinarith
  have hcross : (b ^ (α - 1) - c ^ (α - 1)) * (a - b) < (a ^ (α - 1) - b ^ (α - 1)) * (b - c) :=
    (div_lt_div_iff₀ (by linarith) (by linarith)).mp hslope_lt
  have hval_pos : 0 < α * a ^ (α - 1) * v₁ + α * b ^ (α - 1) * v₂ + α * c ^ (α - 1) * v₃ := by
    have heq : α * a ^ (α - 1) * v₁ + α * b ^ (α - 1) * v₂ + α * c ^ (α - 1) * v₃ =
        (α / s3) * ((a ^ (α - 1) - b ^ (α - 1)) * (b - c) - (b ^ (α - 1) - c ^ (α - 1)) * (a - b)) := by
      dsimp [v₁, v₂, v₃]; field_simp [ne_of_gt hs3_pos]; ring
    rw [heq]
    exact mul_pos (div_pos (by linarith) hs3_pos) (by linarith)
  linarith

/-- Step 3 of Simplex-Ball Lemma: the largest value `x` has multiplicity 1 (for both `y > 0`
and `y = 0`), proved via the explicit 3-coordinate circle through `(x, x, y)`. -/
lemma simplexBall_step3_unique_max {N : ℕ} {C α : ℝ} (hα : 2 < α)
    {p : Fin N → ℝ} (hpK : p ∈ simplexBallSet N C)
    (hpMax : IsMaxOn (fun q => ∑ i : Fin N, (q i) ^ α) (simplexBallSet N C) p)
    {i j k : Fin N} (hij : i ≠ j) (hpij : p i = p j) (hpki : p k < p i) :
    False := by
  rcases hpK with ⟨hp_nn, hp_sum, hp_sq⟩
  have hik : i ≠ k := fun h => ne_of_lt hpki (by rw [h])
  have hjk : j ≠ k := fun h => ne_of_lt (hpij ▸ hpki) (by rw [h])
  set x := p i
  set y := p k
  have hx_pos : 0 < x := lt_of_le_of_lt (hp_nn k) hpki
  have hy_nn : 0 ≤ y := hp_nn k
  set d := (x - y) / 3
  have hd_pos : 0 < d := div_pos (sub_pos.mpr hpki) (by norm_num)
  set m := (2 * x + y) / 3
  set s3 := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let γ₁ : ℝ → ℝ := fun θ => m + d * Real.cos θ + s3 * d * Real.sin θ
  let γ₂ : ℝ → ℝ := fun θ => m + d * Real.cos θ - s3 * d * Real.sin θ
  let γ₃ : ℝ → ℝ := fun θ => m - 2 * d * Real.cos θ
  have hγ_sum : ∀ θ : ℝ, γ₁ θ + γ₂ θ + γ₃ θ = 2 * x + y := by
    intro θ; dsimp [γ₁, γ₂, γ₃, m]; ring
  have hγ_sq : ∀ θ : ℝ, (γ₁ θ) ^ 2 + (γ₂ θ) ^ 2 + (γ₃ θ) ^ 2 = 2 * x ^ 2 + y ^ 2 := by
    intro θ
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    dsimp [γ₁, γ₂, γ₃]
    have h1 : (m + d * Real.cos θ + s3 * d * Real.sin θ) ^ 2 +
        (m + d * Real.cos θ - s3 * d * Real.sin θ) ^ 2 + (m - 2 * d * Real.cos θ) ^ 2 =
        3 * m ^ 2 + 6 * d ^ 2 * Real.cos θ ^ 2 + 2 * s3 ^ 2 * d ^ 2 * Real.sin θ ^ 2 := by ring
    rw [h1, hs3_sq]
    have h2 : 3 * m ^ 2 + 6 * d ^ 2 * Real.cos θ ^ 2 + 2 * 3 * d ^ 2 * Real.sin θ ^ 2 =
        3 * m ^ 2 + 6 * d ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    rw [h2, hcs, mul_one]; dsimp [m, d]; ring
  have hγ₃_nn : ∀ θ : ℝ, y ≤ γ₃ θ := by
    intro θ
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    dsimp [γ₃, m, d]; nlinarith
  have hγ1_0 : γ₁ 0 = x := by dsimp [γ₁, m, d]; simp; ring
  have hγ2_0 : γ₂ 0 = x := by dsimp [γ₂, m, d]; simp; ring
  have hγ3_0 : γ₃ 0 = y := by dsimp [γ₃, m, d]; simp; ring
  have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hmem_k : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  have hpos12 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < γ₁ θ ∧ 0 < γ₂ θ := by
    have hc1 : Continuous γ₁ := (continuous_const.add (continuous_const.mul Real.continuous_cos)).add (continuous_const.mul Real.continuous_sin)
    have hc2 : Continuous γ₂ := (continuous_const.add (continuous_const.mul Real.continuous_cos)).sub (continuous_const.mul Real.continuous_sin)
    exact (hc1.continuousAt.eventually (lt_mem_nhds (by rw [hγ1_0]; exact hx_pos))).and
      (hc2.continuousAt.eventually (lt_mem_nhds (by rw [hγ2_0]; exact hx_pos)))
  have hf_max : IsLocalMax (fun θ => (γ₁ θ) ^ α + (γ₂ θ) ^ α + (γ₃ θ) ^ α) 0 := by
    filter_upwards [hpos12] with θ ⟨h1, h2⟩
    let p' : Fin N → ℝ := fun r => if r = i then γ₁ θ else if r = j then γ₂ θ else if r = k then γ₃ θ else p r
    have hi' : p' i = γ₁ θ := by simp [p']
    have hj' : p' j = γ₂ θ := by simp [p', hij.symm]
    have hk' : p' k = γ₃ θ := by simp [p', hik.symm, hjk.symm]
    have hp'_K : p' ∈ simplexBallSet N C := by
      refine ⟨fun r => by dsimp [p']; split_ifs <;> linarith [hp_nn r, hγ₃_nn θ], ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
        have hrest : ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, p' r =
            ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, p r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
          have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          simp [p', h1', h2', h3']
        rw [hrest, hi', hj', hk']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hp_sum
        linarith [hγ_sum θ, hpij]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
        have hrest : ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p' r) ^ 2 =
            ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p r) ^ 2 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
          have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          simp [p', h1', h2', h3']
        rw [hrest, hi', hj', hk']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hp_sq
        have hpi_sq : (p i) ^ 2 = x ^ 2 := rfl
        have hpj_sq : (p j) ^ 2 = x ^ 2 := by rw [← hpij]
        have hpk_sq : (p k) ^ 2 = y ^ 2 := rfl
        rw [hpi_sq, hpj_sq, hpk_sq] at hp_sq
        linarith [hγ_sq θ]
    have hF_le : ∑ r : Fin N, (p' r) ^ α ≤ ∑ r : Fin N, (p r) ^ α := hpMax hp'_K
    have hsplit_p : ∑ r : Fin N, (p r) ^ α =
        x ^ α + (x ^ α + (y ^ α + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p r) ^ α)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
      change x ^ α + ((p j) ^ α + (y ^ α + _)) = _
      rw [← hpij]
    have hsplit_p' : ∑ r : Fin N, (p' r) ^ α =
        (γ₁ θ) ^ α + ((γ₂ θ) ^ α + ((γ₃ θ) ^ α + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, (p r) ^ α)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k, hi', hj', hk']
      congr 3
      refine Finset.sum_congr rfl fun r hr => ?_
      have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
      have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
      simp [p', h1', h2', h3']
    rw [hsplit_p, hsplit_p'] at hF_le
    change (γ₁ θ) ^ α + (γ₂ θ) ^ α + (γ₃ θ) ^ α ≤ (γ₁ 0) ^ α + (γ₂ 0) ^ α + (γ₃ 0) ^ α
    rw [hγ1_0, hγ2_0, hγ3_0]; linarith
  let γ₁' : ℝ → ℝ := fun θ => -d * Real.sin θ + s3 * d * Real.cos θ
  let γ₂' : ℝ → ℝ := fun θ => -d * Real.sin θ - s3 * d * Real.cos θ
  let γ₃' : ℝ → ℝ := fun θ => 2 * d * Real.sin θ
  have hdγ1 : ∀ θ, HasDerivAt γ₁ (γ₁' θ) θ := fun θ =>
    (((hasDerivAt_const θ m).fun_add ((Real.hasDerivAt_cos θ).const_mul d)).fun_add
      ((Real.hasDerivAt_sin θ).const_mul (s3 * d))).congr_deriv (by dsimp [γ₁']; ring)
  have hdγ2 : ∀ θ, HasDerivAt γ₂ (γ₂' θ) θ := fun θ =>
    (((hasDerivAt_const θ m).fun_add ((Real.hasDerivAt_cos θ).const_mul d)).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul (s3 * d))).congr_deriv (by dsimp [γ₂']; ring)
  have hdγ3 : ∀ θ, HasDerivAt γ₃ (γ₃' θ) θ := fun θ =>
    ((hasDerivAt_const θ m).fun_sub ((Real.hasDerivAt_cos θ).const_mul (2 * d))).congr_deriv
      (by dsimp [γ₃']; ring)
  have hdγ1' : HasDerivAt γ₁' (-d) 0 :=
    (((Real.hasDerivAt_sin 0).const_mul (-d)).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (s3 * d))).congr_deriv (by simp)
  have hdγ2' : HasDerivAt γ₂' (-d) 0 :=
    (((Real.hasDerivAt_sin 0).const_mul (-d)).fun_sub
      ((Real.hasDerivAt_cos 0).const_mul (s3 * d))).congr_deriv (by simp)
  have hdγ3' : HasDerivAt γ₃' (2 * d) 0 :=
    ((Real.hasDerivAt_sin 0).const_mul (2 * d)).congr_deriv (by simp)
  by_cases hy0 : y = 0
  · have hg_max : IsLocalMax (fun θ => (γ₁ θ) ^ α + (γ₂ θ) ^ α) 0 := by
      filter_upwards [hf_max] with θ hle
      have h3nn : 0 ≤ (γ₃ θ) ^ α := Real.rpow_nonneg (by linarith [hγ₃_nn θ]) α
      have h30 : (γ₃ 0) ^ α = 0 := by rw [hγ3_0, hy0, Real.zero_rpow (by linarith)]
      have hle' : (γ₁ θ) ^ α + (γ₂ θ) ^ α + (γ₃ θ) ^ α ≤ (γ₁ 0) ^ α + (γ₂ 0) ^ α + (γ₃ 0) ^ α := hle
      change (γ₁ θ) ^ α + (γ₂ θ) ^ α ≤ (γ₁ 0) ^ α + (γ₂ 0) ^ α
      linarith
    let g' : ℝ → ℝ := fun θ => α * (γ₁ θ) ^ (α - 1) * γ₁' θ + α * (γ₂ θ) ^ (α - 1) * γ₂' θ
    have hdg : ∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt (fun t => (γ₁ t) ^ α + (γ₂ t) ^ α) (g' θ) θ := by
      filter_upwards [hpos12] with θ ⟨h1, h2⟩
      exact (((hdγ1 θ).rpow_const (Or.inl (ne_of_gt h1))).fun_add
        ((hdγ2 θ).rpow_const (Or.inl (ne_of_gt h2)))).congr_deriv (by dsimp [g']; ring)
    have hg'0 : g' 0 = 0 := by dsimp [g', γ₁', γ₂']; rw [hγ1_0, hγ2_0]; simp
    have hdg' : HasDerivAt g' (2 * α * d * x ^ (α - 1) * (α - 2)) 0 := by
      have hd1a : HasDerivAt (fun θ => α * (γ₁ θ) ^ (α - 1))
          (α * ((α - 1) * x ^ (α - 2) * (s3 * d))) 0 :=
        (((hdγ1 0).rpow_const (Or.inl (by rw [hγ1_0]; exact ne_of_gt hx_pos))).const_mul α).congr_deriv
          (by rw [hγ1_0]; dsimp [γ₁']; simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add,
            show α - 1 - 1 = α - 2 by ring]; ring)
      have hd2a : HasDerivAt (fun θ => α * (γ₂ θ) ^ (α - 1))
          (α * ((α - 1) * x ^ (α - 2) * (-(s3 * d)))) 0 :=
        (((hdγ2 0).rpow_const (Or.inl (by rw [hγ2_0]; exact ne_of_gt hx_pos))).const_mul α).congr_deriv
          (by rw [hγ2_0]; dsimp [γ₂']; simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub,
            show α - 1 - 1 = α - 2 by ring]; ring)
      refine ((hd1a.mul hdγ1').fun_add (hd2a.mul hdγ2')).congr_deriv ?_
      rw [hγ1_0, hγ2_0]; dsimp [γ₁', γ₂']
      simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add, zero_sub]
      have h3d : 3 * d = x := by dsimp [d]; rw [hy0]; ring
      have hx_pow : x * x ^ (α - 2) = x ^ (α - 1) := by
        conv_rhs => rw [show α - 1 = 1 + (α - 2) by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      calc α * ((α - 1) * x ^ (α - 2) * (s3 * d)) * (s3 * d) + α * x ^ (α - 1) * -d +
            (α * ((α - 1) * x ^ (α - 2) * -(s3 * d)) * -(s3 * d) + α * x ^ (α - 1) * -d)
          = 2 * α * d * ((α - 1) * (s3 ^ 2 * d) * x ^ (α - 2) - x ^ (α - 1)) := by ring
        _ = 2 * α * d * ((α - 1) * (3 * d) * x ^ (α - 2) - x ^ (α - 1)) := by rw [hs3_sq]
        _ = 2 * α * d * ((α - 1) * (x * x ^ (α - 2)) - x ^ (α - 1)) := by rw [h3d]; ring
        _ = 2 * α * d * x ^ (α - 1) * (α - 2) := by rw [hx_pow]; ring
    have hpos_g'' : 0 < 2 * α * d * x ^ (α - 1) * (α - 2) := by
      have hxpow : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx_pos _
      have hα2 : 0 < α - 2 := by linarith
      positivity
    exact not_isLocalMax_of_deriv_zero_second_pos hdg hg'0 hdg' hpos_g'' hg_max
  · have hy_pos : 0 < y := lt_of_le_of_ne hy_nn (Ne.symm hy0)
    let f' : ℝ → ℝ := fun θ =>
      α * (γ₁ θ) ^ (α - 1) * γ₁' θ + α * (γ₂ θ) ^ (α - 1) * γ₂' θ + α * (γ₃ θ) ^ (α - 1) * γ₃' θ
    have hdf : ∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt (fun t => (γ₁ t) ^ α + (γ₂ t) ^ α + (γ₃ t) ^ α) (f' θ) θ := by
      filter_upwards [hpos12] with θ ⟨h1, h2⟩
      have h3 : 0 < γ₃ θ := lt_of_lt_of_le hy_pos (hγ₃_nn θ)
      exact ((((hdγ1 θ).rpow_const (Or.inl (ne_of_gt h1))).fun_add
        ((hdγ2 θ).rpow_const (Or.inl (ne_of_gt h2)))).fun_add
        ((hdγ3 θ).rpow_const (Or.inl (ne_of_gt h3)))).congr_deriv (by dsimp [f']; ring)
    have hf'0 : f' 0 = 0 := by dsimp [f', γ₁', γ₂', γ₃']; rw [hγ1_0, hγ2_0, hγ3_0]; simp
    have hdf' : HasDerivAt f'
        (2 * α * d * ((α - 1) * (x - y) * x ^ (α - 2) - (x ^ (α - 1) - y ^ (α - 1)))) 0 := by
      have hd1a : HasDerivAt (fun θ => α * (γ₁ θ) ^ (α - 1))
          (α * ((α - 1) * x ^ (α - 2) * (s3 * d))) 0 :=
        (((hdγ1 0).rpow_const (Or.inl (by rw [hγ1_0]; exact ne_of_gt hx_pos))).const_mul α).congr_deriv
          (by rw [hγ1_0]; dsimp [γ₁']; simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add,
            show α - 1 - 1 = α - 2 by ring]; ring)
      have hd2a : HasDerivAt (fun θ => α * (γ₂ θ) ^ (α - 1))
          (α * ((α - 1) * x ^ (α - 2) * (-(s3 * d)))) 0 :=
        (((hdγ2 0).rpow_const (Or.inl (by rw [hγ2_0]; exact ne_of_gt hx_pos))).const_mul α).congr_deriv
          (by rw [hγ2_0]; dsimp [γ₂']; simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub,
            show α - 1 - 1 = α - 2 by ring]; ring)
      have hd3a : HasDerivAt (fun θ => α * (γ₃ θ) ^ (α - 1)) 0 0 :=
        (((hdγ3 0).rpow_const (Or.inl (by rw [hγ3_0]; exact ne_of_gt hy_pos))).const_mul α).congr_deriv
          (by rw [hγ3_0]; dsimp [γ₃']; simp)
      refine (((hd1a.mul hdγ1').fun_add (hd2a.mul hdγ2')).fun_add (hd3a.mul hdγ3')).congr_deriv ?_
      rw [hγ1_0, hγ2_0, hγ3_0]; dsimp [γ₁', γ₂', γ₃']
      simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add, zero_sub]
      have h3d : 3 * d = x - y := by dsimp [d]; ring
      calc α * ((α - 1) * x ^ (α - 2) * (s3 * d)) * (s3 * d) + α * x ^ (α - 1) * -d +
            (α * ((α - 1) * x ^ (α - 2) * -(s3 * d)) * -(s3 * d) + α * x ^ (α - 1) * -d) +
            α * y ^ (α - 1) * (2 * d)
          = 2 * α * d * ((α - 1) * (s3 ^ 2 * d) * x ^ (α - 2) - (x ^ (α - 1) - y ^ (α - 1))) := by ring
        _ = 2 * α * d * ((α - 1) * (3 * d) * x ^ (α - 2) - (x ^ (α - 1) - y ^ (α - 1))) := by rw [hs3_sq]
        _ = 2 * α * d * ((α - 1) * (x - y) * x ^ (α - 2) - (x ^ (α - 1) - y ^ (α - 1))) := by rw [h3d]
    have hmvt : ∃ ξ ∈ Set.Ioo y x,
        (α - 1) * ξ ^ (α - 2) = (x ^ (α - 1) - y ^ (α - 1)) / (x - y) := by
      have hdiff : ∀ z ∈ Set.Icc y x, HasDerivAt (fun t : ℝ => t ^ (α - 1)) ((α - 1) * z ^ (α - 2)) z := by
        intro z hz
        have hzp : 0 < z := lt_of_lt_of_le hy_pos hz.1
        exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hzp)) (p := α - 1)).congr_deriv
          (by rw [show α - 1 - 1 = α - 2 by ring])
      obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (α - 1)) hpki
        (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hdiff z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
      exact ⟨ξ, hξ, by rwa [(hdiff ξ (Set.Ioo_subset_Icc_self hξ)).deriv] at hdξ⟩
    rcases hmvt with ⟨ξ, hξ, hdξ⟩
    have hξ_lt : ξ ^ (α - 2) < x ^ (α - 2) :=
      Real.rpow_lt_rpow (by linarith [hξ.1]) hξ.2 (by linarith)
    have hbrack : 0 < (α - 1) * (x - y) * x ^ (α - 2) - (x ^ (α - 1) - y ^ (α - 1)) := by
      have heq : x ^ (α - 1) - y ^ (α - 1) = (α - 1) * ξ ^ (α - 2) * (x - y) := by
        rw [hdξ, div_mul_cancel₀ _ (by linarith)]
      rw [heq]
      have : 0 < (α - 1) * (x - y) * (x ^ (α - 2) - ξ ^ (α - 2)) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    have hf''_pos : 0 < 2 * α * d * ((α - 1) * (x - y) * x ^ (α - 2) - (x ^ (α - 1) - y ^ (α - 1))) :=
      mul_pos (by positivity) hbrack
    exact not_isLocalMax_of_deriv_zero_second_pos hdf hf'0 hdf' hf''_pos hf_max

/-- **Simplex-Ball `l_alpha`-Maximization Lemma**:
For `N >= 2`, `C in (1/N, 1)`, `alpha > 2`, and any `q : Fin N -> R` with `q >= 0`, `sum q = 1`,
and `sum q^2 <= C`, we have `sum q_i^alpha <= sbPhi C alpha N`, with equality iff `q` has one
entry equal to `sbX C N` and `N - 1` entries equal to `sbY C N`. -/
theorem simplexBall_max_rpow {N : ℕ} (hN : 2 ≤ N) {C α : ℝ}
    (hC_lo : 1 / (N : ℝ) < C) (hC_hi : C < 1) (hα : 2 < α)
    (q : Fin N → ℝ) (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin N, q i = 1)
    (hq_sq : ∑ i : Fin N, (q i) ^ 2 ≤ C) :
    ∑ i : Fin N, (q i) ^ α ≤ sbPhi C α N ∧
    (∑ i : Fin N, (q i) ^ α = sbPhi C α N →
      ∃ i₀ : Fin N, q i₀ = sbX C N ∧ ∀ j ≠ i₀, q j = sbY C N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hC0 : 0 < C := lt_trans (div_pos one_pos hNpos) hC_lo
  have hNC : 1 < (N : ℝ) * C := by
    have := (div_lt_iff₀ hNpos).mp hC_lo
    linarith
  obtain ⟨_, hyN_pos, hyN_lt_xN, hsumN, hsqN⟩ := sb_basic hC0 hC_hi hNC
  let F : (Fin N → ℝ) → ℝ := fun p => ∑ i : Fin N, (p i) ^ α
  let qHat : Fin N → ℝ := fun i => if i.1 = 0 then sbX C N else sbY C N
  have hqHat_K : qHat ∈ simplexBallSet N C := by
    refine ⟨fun i => by dsimp [qHat]; split_ifs <;> linarith, ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      have h0 : qHat ⟨0, by omega⟩ = sbX C N := by simp [qHat]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), qHat i = ((N : ℝ) - 1) * sbY C N := by
        have : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), qHat i = sbY C N := by
          intro i hi
          have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [qHat, hne]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [h0, hrest, hsumN]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      have h0 : (qHat ⟨0, by omega⟩) ^ 2 = (sbX C N) ^ 2 := by simp [qHat]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (qHat i) ^ 2 =
          ((N : ℝ) - 1) * (sbY C N) ^ 2 := by
        have : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (qHat i) ^ 2 = (sbY C N) ^ 2 := by
          intro i hi
          have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [qHat, hne]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [h0, hrest, hsqN]
  have hFqHat : F qHat = sbPhi C α N := by
    dsimp [F, sbPhi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
    have h0 : (qHat ⟨0, by omega⟩) ^ α = (sbX C N) ^ α := by simp [qHat]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (qHat i) ^ α =
        ((N : ℝ) - 1) * (sbY C N) ^ α := by
      have : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (qHat i) ^ α = (sbY C N) ^ α := by
        intro i hi
        have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [qHat, hne]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [h0, hrest]
  have hchar : ∀ p ∈ simplexBallSet N C, IsMaxOn F (simplexBallSet N C) p →
      ∃ i₀ : Fin N, p i₀ = sbX C N ∧ ∀ j ≠ i₀, p j = sbY C N := by
    intro p hpK hpMax
    have hp_sq_eq := simplexBall_step1_active hC_hi hα hpK hpMax
    rcases hpK with ⟨hp_nn, hp_sum, hp_sq⟩
    have hpK' : p ∈ simplexBallSet N C := ⟨hp_nn, hp_sum, hp_sq⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ p ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set x := p i₀
    have hex_lt : ∃ k : Fin N, p k < x := by
      by_contra h; push Not at h
      have hall : ∀ k : Fin N, p k = x := fun k => le_antisymm (hi₀_max k (Finset.mem_univ k)) (h k)
      have hx_eq : (N : ℝ) * x = 1 := by simpa [hall, Finset.sum_const, nsmul_eq_mul] using hp_sum
      have hsq_eq' : (N : ℝ) * x ^ 2 = C := by simpa [hall, Finset.sum_const, nsmul_eq_mul] using hp_sq_eq
      have h1 : C = 1 / (N : ℝ) := by
        have hxN : x = 1 / (N : ℝ) := by field_simp [ne_of_gt hNpos]; linarith
        rw [← hsq_eq', hxN]; field_simp [ne_of_gt hNpos]
      linarith
    rcases hex_lt with ⟨k₀, hk₀⟩
    have hlt_x : ∀ j : Fin N, j ≠ i₀ → p j < x := by
      intro j hji
      exact lt_of_le_of_ne (hi₀_max j (Finset.mem_univ j))
        (fun heq => simplexBall_step3_unique_max hα hpK' hpMax hji.symm heq.symm hk₀)
    have hx_lt1 : x < 1 := by
      by_contra hge; push Not at hge
      have h1 : 1 ≤ x ^ 2 := by nlinarith
      have h2 : x ^ 2 ≤ ∑ r : Fin N, (p r) ^ 2 :=
        Finset.single_le_sum (fun r _ => sq_nonneg (p r)) (Finset.mem_univ i₀)
      linarith
    have hex_pos : ∃ j₁ : Fin N, j₁ ≠ i₀ ∧ 0 < p j₁ := by
      have hrest : 0 < ∑ r ∈ Finset.univ.erase i₀, p r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hp_sum; linarith
      by_contra h; push Not at h
      have : ∑ r ∈ Finset.univ.erase i₀, p r ≤ 0 :=
        Finset.sum_nonpos fun r hr => h r (Finset.mem_erase.mp hr).1
      linarith
    rcases hex_pos with ⟨j₁, hj₁_ne, hj₁_pos⟩
    set y := p j₁
    have hy_lt_x : y < x := hlt_x j₁ hj₁_ne
    have hpos_eq_y : ∀ j : Fin N, j ≠ i₀ → 0 < p j → p j = y := by
      intro j hji hpj
      rcases lt_trichotomy (p j) y with hlt | heq | hgt
      · exact absurd (simplexBall_step2_two_levels hα hpK' hpMax hpj hlt hy_lt_x) id
      · exact heq
      · exact absurd (simplexBall_step2_two_levels hα hpK' hpMax hj₁_pos hgt (hlt_x j hji)) id
    let S : Finset (Fin N) := Finset.univ.filter (fun j => 0 < p j)
    have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hj₁_S : j₁ ∈ S.erase i₀ :=
      Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_pos⟩⟩
    have hk_ge2 : 2 ≤ S.card := by
      have h1 : 1 ≤ (S.erase i₀).card := Finset.card_pos.mpr ⟨j₁, hj₁_S⟩
      rw [Finset.card_erase_of_mem hi₀_S] at h1
      omega
    have hk_leN : S.card ≤ N := by
      calc S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
        _ = N := Finset.card_fin N
    set k := S.card
    have hsum_xy : x + ((k : ℝ) - 1) * y = 1 := by
      have h1 : ∑ j ∈ S, p j = 1 := by
        rw [← hp_sum]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
        have : ¬0 < p j := fun h => hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        linarith [hp_nn j]
      rw [← Finset.add_sum_erase _ _ hi₀_S] at h1
      have hrest : ∑ j ∈ S.erase i₀, p j = ((k : ℝ) - 1) * y := by
        have heq : ∀ j ∈ S.erase i₀, p j = y := fun j hj =>
          hpos_eq_y j (Finset.mem_erase.mp hj).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hi₀_S, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hsq_xy : x ^ 2 + ((k : ℝ) - 1) * y ^ 2 = C := by
      have h1 : ∑ j ∈ S, (p j) ^ 2 = C := by
        rw [← hp_sq_eq]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
        have : p j = 0 := le_antisymm (not_lt.mp fun h => hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (hp_nn j)
        rw [this, zero_pow two_ne_zero]
      rw [← Finset.add_sum_erase _ _ hi₀_S] at h1
      have hrest : ∑ j ∈ S.erase i₀, (p j) ^ 2 = ((k : ℝ) - 1) * y ^ 2 := by
        have heq : ∀ j ∈ S.erase i₀, (p j) ^ 2 = y ^ 2 := fun j hj => by
          rw [hpos_eq_y j (Finset.mem_erase.mp hj).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hi₀_S, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hkC : 1 < (k : ℝ) * C := by
      have hdiff : (k : ℝ) * C - 1 = ((k : ℝ) - 1) * (x - y) ^ 2 := by
        have h1 : (k : ℝ) * C - 1 = (k : ℝ) * (x ^ 2 + ((k : ℝ) - 1) * y ^ 2) - (x + ((k : ℝ) - 1) * y) ^ 2 := by
          rw [hsq_xy, hsum_xy]; ring
        rw [h1]; ring
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
        linarith
      nlinarith [sq_pos_of_pos (sub_pos.mpr hy_lt_x)]
    have hy_eq : y = sbY C k := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
        linarith
      have hquad : (1 - (k : ℝ) * y) ^ 2 = ((k : ℝ) * C - 1) / ((k : ℝ) - 1) := by
        have h1 : ((k : ℝ) - 1) * (1 - (k : ℝ) * y) ^ 2 = (k : ℝ) * C - 1 := by
          have hx_sub : x = 1 - ((k : ℝ) - 1) * y := by linarith
          rw [← hsq_xy, hx_sub]; ring
        exact (eq_div_iff (ne_of_gt hkm1)).mpr (by linarith)
      have h1mky : 0 < 1 - (k : ℝ) * y := by linarith
      have hsqrt : 1 - (k : ℝ) * y = Real.sqrt (((k : ℝ) * C - 1) / ((k : ℝ) - 1)) := by
        rw [← hquad, Real.sqrt_sq (le_of_lt h1mky)]
      unfold sbY
      field_simp [ne_of_gt hk_pos]
      linarith
    have hx_eq : x = sbX C k := by
      unfold sbX
      rw [← hy_eq]
      linarith
    have hFp_eq : F p = sbPhi C α k := by
      dsimp [F, sbPhi]
      have h1 : ∑ j : Fin N, (p j) ^ α = ∑ j ∈ S, (p j) ^ α := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_).symm
        have : p j = 0 := le_antisymm (not_lt.mp fun h => hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (hp_nn j)
        rw [this, Real.zero_rpow (by linarith)]
      rw [h1, ← Finset.add_sum_erase _ _ hi₀_S]
      have hrest : ∑ j ∈ S.erase i₀, (p j) ^ α = ((k : ℝ) - 1) * y ^ α := by
        have heq : ∀ j ∈ S.erase i₀, (p j) ^ α = y ^ α := fun j hj => by
          rw [hpos_eq_y j (Finset.mem_erase.mp hj).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hi₀_S, Nat.cast_sub (by omega), Nat.cast_one]
      change x ^ α + ∑ j ∈ S.erase i₀, (p j) ^ α = _
      rw [hrest, hx_eq, hy_eq]
    have hk_eqN : k = N := by
      by_contra hne
      have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_ne hk_leN hne)
      have hmono := sbPhi_strictMonoOn hC0 hC_hi hα
        ((div_lt_iff₀ hC0).mpr hkC) ((div_lt_iff₀ hC0).mpr hNC) hk_lt
      have hle : F qHat ≤ F p := hpMax hqHat_K
      linarith
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hk_eqN)
    refine ⟨i₀, ?_, fun j hji => ?_⟩
    · change x = sbX C N; rw [hx_eq, hk_eqN]
    · have hjS : j ∈ S := by rw [hS_univ]; exact Finset.mem_univ j
      rw [hpos_eq_y j hji (Finset.mem_filter.mp hjS).2, hy_eq, hk_eqN]
  have hK_compact : IsCompact (simplexBallSet N C) := by
    have hclosed : IsClosed (simplexBallSet N C) := by
      have h1 : IsClosed {p : Fin N → ℝ | ∀ i, 0 ≤ p i} := by
        have heq : {p : Fin N → ℝ | ∀ i, 0 ≤ p i} = ⋂ i : Fin N, {p : Fin N → ℝ | 0 ≤ p i} := by
          ext p; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {p : Fin N → ℝ | ∑ i : Fin N, p i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {p : Fin N → ℝ | ∑ i : Fin N, (p i) ^ 2 ≤ C} :=
        isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
      exact h1.inter (h2.inter h3)
    have hbdd : Bornology.IsBounded (simplexBallSet N C) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin N → ℝ)]
      refine ⟨1, fun p hp => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_of_nonneg (hp.1 i)]
      have hle : p i ≤ ∑ k : Fin N, p k :=
        Finset.single_le_sum (fun k _ => hp.1 k) (Finset.mem_univ i)
      linarith [hp.2.1]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hF_cont : ContinuousOn F (simplexBallSet N C) := by
    refine Continuous.continuousOn ?_
    exact continuous_finsetSum _ fun i _ =>
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α)).comp (continuous_apply i)
  obtain ⟨pStar, hpStar_K, hpStar_max⟩ := hK_compact.exists_isMaxOn ⟨qHat, hqHat_K⟩ hF_cont
  obtain ⟨iStar, hiStar_x, hiStar_y⟩ := hchar pStar hpStar_K hpStar_max
  have hFpStar : F pStar = sbPhi C α N := by
    dsimp [F, sbPhi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar), hiStar_x]
    have hrest : ∑ j ∈ Finset.univ.erase iStar, (pStar j) ^ α = ((N : ℝ) - 1) * (sbY C N) ^ α := by
      have : ∀ j ∈ Finset.univ.erase iStar, (pStar j) ^ α = (sbY C N) ^ α := fun j hj => by
        rw [hiStar_y j (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hrest]
  have hqK : q ∈ simplexBallSet N C := ⟨hq_nn, hq_sum, hq_sq⟩
  have hq_le : F q ≤ sbPhi C α N := hFpStar ▸ hpStar_max hqK
  refine ⟨hq_le, fun hq_eq => ?_⟩
  have hq_max : IsMaxOn F (simplexBallSet N C) q := fun p hp => by
    change F p ≤ F q
    have h1 : F p ≤ F pStar := hpStar_max hp
    have h2 : F q = sbPhi C α N := hq_eq
    linarith
  exact hchar q hqK hq_max

/-! ## Section 3: Theorem 3 (Conjecture 3.3 for All Connected Graphs on `alpha in [2, inf)`) -/

/-- Exact identification of the Simplex-Ball optimizer at `C_*(n) = (n + 2) / (4 (n - 1))`
with the normalized positive spectrum of the star `K_{1, n-1}`. -/
lemma sb_star_values {n : ℕ} (hn : 3 ≤ n) :
    let C := ((n : ℝ) + 2) / (4 * ((n : ℝ) - 1))
    sbY C ((n - 1 : ℕ) : ℝ) = 1 / (2 * ((n : ℝ) - 1)) ∧
    sbX C ((n - 1 : ℕ) : ℝ) = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
  have hN_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set C := ((n : ℝ) + 2) / (4 * ((n : ℝ) - 1))
  have harg : (((n - 1 : ℕ) : ℝ) * C - 1) / (((n - 1 : ℕ) : ℝ) - 1) = (1 / 2) ^ 2 := by
    rw [hN_eq]; dsimp [C]
    have h1 : ((n : ℝ) - 1) * (((n : ℝ) + 2) / (4 * ((n : ℝ) - 1))) - 1 = ((n : ℝ) - 2) / 4 := by
      field_simp [ne_of_gt hn1_pos]; ring
    have h2 : ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 := by ring
    rw [h1, h2]
    field_simp [ne_of_gt hn2_pos]
    norm_num
  have hsqrt : Real.sqrt ((((n - 1 : ℕ) : ℝ) * C - 1) / (((n - 1 : ℕ) : ℝ) - 1)) = 1 / 2 := by
    rw [harg, Real.sqrt_sq (by norm_num)]
  have hy : sbY C ((n - 1 : ℕ) : ℝ) = 1 / (2 * ((n : ℝ) - 1)) := by
    unfold sbY; rw [hsqrt, hN_eq]
    field_simp [ne_of_gt hn1_pos]; norm_num
  have hx : sbX C ((n - 1 : ℕ) : ℝ) = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
    unfold sbX; rw [hy, hN_eq]
    field_simp [ne_of_gt hn1_pos]; ring
  exact ⟨hy, hx⟩

/-- **Theorem 3 (Complete Proof of Conjecture 3.3 for All Connected Graphs on `alpha in [2, inf)`)**:
For every connected graph `G` on `n >= 3` vertices and every real `alpha >= 2`,
`graphRenyiEntropy alpha (starGraph n) <= graphRenyiEntropy alpha G`,
with equality if and only if `G ≃g starGraph n`.
(Together with `graphMinEntropy_ge_star` at `alpha = inf`, this resolves Conjecture 3.3
for all connected graphs across the entire interval `alpha in [2, inf]`.) -/
theorem theorem3_conjecture3_3_ge_two {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 2 ≤ α)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected) :
    graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α G ∧
    (graphRenyiEntropy α G = graphRenyiEntropy α (starGraph n) ↔
      Nonempty (G ≃g starGraph n)) := by
  have hn0 : 0 < n := by omega
  have hα0 : 0 < α := by linarith
  have hα1 : α ≠ 1 := by linarith
  have h1mα : 1 - α < 0 := by linarith
  have hstar_sum : ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α =
      ((n : ℝ) / (2 * ((n : ℝ) - 1))) ^ α +
      (((n - 1 : ℕ) : ℝ) - 1) * (1 / (2 * ((n : ℝ) - 1))) ^ α := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1)))]
    have hm_star : (starGraph n).edgeFinset.card = n - 1 := starGraph_card_edgeFinset hn0
    have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h0 : rhoEigPos (starGraph n) ⟨0, by omega⟩ = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
      unfold rhoEigPos lapEigPos
      rw [lapEig_starGraph_all (by omega), hm_star, hn1_eq]
      simp [starSpectrum]
    have hrest : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)),
        rhoEigPos (starGraph n) i = 1 / (2 * ((n : ℝ) - 1)) := by
      intro i hi
      have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hlt : i.1 + 1 ≠ n := by have := i.isLt; omega
      unfold rhoEigPos lapEigPos
      rw [lapEig_starGraph_all (by omega), hm_star, hn1_eq]
      simp [starSpectrum, hne0, hlt]
    rw [h0, Finset.sum_congr rfl (fun i hi => by rw [hrest i hi]), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  -- Reduce to comparing sum (rhoEigPos G i)^α <= sum (rhoEigPos (starGraph n) i)^α
  have hpow_bound : ∑ i : Fin (n - 1), (rhoEigPos G i) ^ α ≤
      ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α ∧
      (∑ i : Fin (n - 1), (rhoEigPos G i) ^ α =
        ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α → Nonempty (G ≃g starGraph n)) := by
    by_cases hα2 : α = 2
    · subst hα2
      have hrew : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          ∑ i : Fin (n - 1), (rhoEigPos H i) ^ (2 : ℝ) = ∑ i : Fin (n - 1), (rhoEigPos H i) ^ 2 :=
        fun H _ => Finset.sum_congr rfl fun i _ => Real.rpow_two _
      rw [hrew G, hrew (starGraph n), sum_rhoEigPos_sq_star (by omega)]
      obtain ⟨hle, heq⟩ := tr2_le_star_and_eq_iff hn G hconn
      exact ⟨hle, heq.mp⟩
    · have hα_gt2 : 2 < α := lt_of_le_of_ne hα (Ne.symm hα2)
      set C := ((n : ℝ) + 2) / (4 * ((n : ℝ) - 1))
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hN_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hC_lo : 1 / ((n - 1 : ℕ) : ℝ) < C := by
        rw [hN_cast]; dsimp [C]
        rw [div_lt_div_iff₀ hn1_pos (by positivity)]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hC_hi : C < 1 := by
        dsimp [C]; rw [div_lt_one (by positivity)]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have htr2 := (tr2_le_star_and_eq_iff hn G hconn).1
      have hq_nn : ∀ i : Fin (n - 1), 0 ≤ rhoEigPos G i := fun i =>
        le_of_lt (div_pos (lapEig_pos_of_connected G hconn i)
          (mul_pos two_pos (Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected (by omega) G hconn))))
      obtain ⟨hle_sb, heq_sb⟩ := simplexBall_max_rpow (by omega : 2 ≤ n - 1) hC_lo hC_hi hα_gt2
        (rhoEigPos G) hq_nn (sum_rhoEigPos_eq_one (by omega) G hconn) htr2
      obtain ⟨hy_star, hx_star⟩ := sb_star_values hn
      have hphi_eq : sbPhi C α ((n - 1 : ℕ) : ℝ) = ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α := by
        unfold sbPhi; rw [hx_star, hy_star, hstar_sum]
      rw [hphi_eq] at hle_sb heq_sb
      refine ⟨hle_sb, fun heq => ?_⟩
      obtain ⟨i₀, hi₀_x, _⟩ := heq_sb heq
      -- Since rhoEig G is antitone and rhoEigPos G i₀ = n / (2(n - 1)), rhoEig G 0 >= n / (2(n - 1))!
      have hrho0_ge : (n : ℝ) / (2 * ((n : ℝ) - 1)) ≤ rhoEig G ⟨0, hn0⟩ := by
        calc (n : ℝ) / (2 * ((n : ℝ) - 1))
            = rhoEigPos G i₀ := by rw [hi₀_x, hx_star]
          _ = rhoEig G ⟨i₀.1, by omega⟩ := rfl
          _ ≤ rhoEig G ⟨0, hn0⟩ := rhoEig_antitone G (Nat.zero_le i₀.1)
      have hrho0_star : rhoEig (starGraph n) ⟨0, hn0⟩ = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
        unfold rhoEig
        rw [lapEig_starGraph_all (by omega), starGraph_card_edgeFinset hn0, hN_cast]
        simp [starSpectrum]
      have hmin := graphMinEntropy_ge_star (by omega) G hconn
      have hrho_pos : 0 < rhoEig G ⟨0, hn0⟩ :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hn0) (by positivity)) hrho0_ge
      have hmin_le : graphMinEntropy hn0 G ≤ graphMinEntropy hn0 (starGraph n) := by
        rw [graphMinEntropy_eq hn0 G, graphMinEntropy_eq hn0 (starGraph n), hrho0_star]
        exact neg_le_neg (log2_le_log2 (div_pos (Nat.cast_pos.mpr hn0) (by positivity)) hrho0_ge)
      exact hmin.2.mp (le_antisymm hmin_le hmin.1)
  -- Convert power-sum inequality to Renyi alpha-entropy inequality (1 / (1 - α) < 0 flips order!)
  rw [graphRenyiEntropy_eq_pos hn0 α (starGraph n), graphRenyiEntropy_eq_pos hn0 α G,
    renyiEntropy_pos_alpha hα0 hα1, renyiEntropy_pos_alpha hα0 hα1]
  have hG_pos : 0 < ∑ i : Fin (n - 1), (rhoEigPos G i) ^ α :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
      (div_pos (lapEig_pos_of_connected G hconn i)
        (mul_pos two_pos (Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected (by omega) G hconn)))) α)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hS_pos : 0 < ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α :=
    lt_of_lt_of_le hG_pos hpow_bound.1
  have hcoeff_neg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos h1mα
  constructor
  · exact mul_le_mul_of_nonpos_left (log2_le_log2 hG_pos hpow_bound.1) (le_of_lt hcoeff_neg)
  · constructor
    · intro heq
      have hlog_eq : log2 (∑ i : Fin (n - 1), (rhoEigPos G i) ^ α) =
          log2 (∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α) :=
        mul_left_cancel₀ (ne_of_lt hcoeff_neg) heq
      have hsum_eq := log2_strictMonoOn.injOn hG_pos hS_pos hlog_eq
      exact hpow_bound.2 hsum_eq
    · rintro ⟨e⟩
      have := graphRenyiEntropy_eq_of_iso α e
      rw [graphRenyiEntropy_eq_pos hn0 α G, graphRenyiEntropy_eq_pos hn0 α (starGraph n),
        renyiEntropy_pos_alpha hα0 hα1, renyiEntropy_pos_alpha hα0 hα1] at this
      exact this

end DairykoEntropy
