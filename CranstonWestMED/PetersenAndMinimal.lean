module

public import CranstonWestMED.TriangleExclusion
public import CranstonWestMED.Truncation

/-!
# The Petersen Graph, Minimal Counterexample `G₂₂`, Theorem 4, and Theorem 2

Formalizes:
- Explicit `Fin 10` Petersen graph `petGraph` with fast kernel-verified proofs of cubicity,
  3-connectivity, triangle-freeness, non-3-edge-colorability, edge-transitivity, and the
  Cranston-West Figure 1 MED decomposition (`pet_fig1_med`).
- Explicit computable `Fin 22` counterexample `G22` isomorphic to `partialTrunc petGraph S₆`
  (`g22_counterexample`: cubic, 3-connected, triangle-covering, `¬ HasMED G22`, disproving
  Cranston-West Conjecture 9).
- Theorem 4 (`theorem4_pet_partial_truncations` and `theorem4_pet_counts`): exact characterization
  of all `2¹⁰ = 1,024` partial truncations of `petGraph` (`76` vertex covers fail MED, `948`
  non-covers admit MED).
- Theorem 2 (`theorem2_all_even_counterexamples`): infinite family of 3-connected simple cubic
  graphs admitting no MED decomposition for every even integer `n ≥ 22` via the `+6`
  full-triangle truncation step.
-/

@[expose] public section

namespace CranstonWestMED

open SimpleGraph

/-! ### Explicit Petersen Graph on `Fin 10` -/

/-- The 3 neighbors of each vertex in the standard Petersen graph:
outer 5-cycle `0-1-2-3-4-0`, inner pentagram `5-7-9-6-8-5`, spokes `i-(i+5)`. -/
def petNbrs : Fin 10 → List (Fin 10)
  | ⟨0, _⟩ => [1, 4, 5]
  | ⟨1, _⟩ => [0, 2, 6]
  | ⟨2, _⟩ => [1, 3, 7]
  | ⟨3, _⟩ => [2, 4, 8]
  | ⟨4, _⟩ => [3, 0, 9]
  | ⟨5, _⟩ => [0, 7, 8]
  | ⟨6, _⟩ => [1, 8, 9]
  | ⟨7, _⟩ => [2, 5, 9]
  | ⟨8, _⟩ => [3, 5, 6]
  | ⟨9, _⟩ => [4, 6, 7]

/-- Decidable adjacency predicate for `petGraph`. -/
def petAdj (u v : Fin 10) : Bool :=
  (petNbrs u).contains v

lemma petAdj_symm : ∀ u v : Fin 10, petAdj u v = true → petAdj v u = true := by
  decide

lemma petAdj_irrefl : ∀ u : Fin 10, ¬ (petAdj u u = true) := by
  decide

/-- The Petersen graph on `Fin 10`. -/
def petGraph : SimpleGraph (Fin 10) where
  Adj u v := petAdj u v = true
  symm := ⟨fun u v h => petAdj_symm u v h⟩
  loopless := ⟨fun u h => petAdj_irrefl u h⟩

instance instDecidableRelPetGraph : DecidableRel petGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (petAdj u v = true))

lemma pet_isCubic : IsCubic petGraph := by
  intro v
  fin_cases v <;> decide

lemma pet_cliqueFree : petGraph.CliqueFree 3 := by
  have hno : ∀ a b c : Fin 10, ¬ (petAdj a b = true ∧ petAdj a c = true ∧ petAdj b c = true) := by
    decide
  intro s hs
  obtain ⟨hcliq, hcard⟩ := hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 : petAdj a b = true := hcliq (by simp) (by simp) hab
  have h2 : petAdj a c = true := hcliq (by simp) (by simp) hac
  have h3 : petAdj b c = true := hcliq (by simp) (by simp) hbc
  exact hno a b c ⟨h1, h2, h3⟩

/-! ### Fast Kernel Proof of `Is3Connected petGraph` -/

private def petRoot (x y : Fin 10) : Fin 10 :=
  if (0 : Fin 10) ≠ x ∧ (0 : Fin 10) ≠ y then 0
  else if (1 : Fin 10) ≠ x ∧ (1 : Fin 10) ≠ y then 1
  else 2

private lemma petRoot_ne (x y : Fin 10) : petRoot x y ≠ x ∧ petRoot x y ≠ y := by
  revert x y; decide

private def petStepList (x y : Fin 10) (cur : List (Fin 10)) : List (Fin 10) :=
  (List.finRange 10).filter (fun v =>
    cur.contains v || (v != x && v != y && (petNbrs v).any (fun u => cur.contains u)))

private def petReachList (x y : Fin 10) : ℕ → List (Fin 10)
  | 0 => [petRoot x y]
  | n + 1 => petStepList x y (petReachList x y n)

private lemma petReachList_covers :
    ∀ x y v : Fin 10, v ≠ x → v ≠ y → (petReachList x y 5).contains v = true := by
  decide

private lemma petReachList_sound (x y : Fin 10) (n : ℕ) :
    ∀ v : Fin 10, (petReachList x y n).contains v = true →
      ∃ hv : v ∈ (({x, y} : Finset (Fin 10))ᶜ : Set (Fin 10)),
        (petGraph.induce (({x, y} : Finset (Fin 10))ᶜ : Set (Fin 10))).Reachable
          ⟨petRoot x y, by
            have hr := petRoot_ne x y
            simp [Set.mem_compl_iff, hr.1, hr.2]⟩
          ⟨v, hv⟩ := by
  induction n with
  | zero =>
    intro v hv
    simp only [petReachList, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at hv
    subst hv
    have hr := petRoot_ne x y
    exact ⟨by simp [Set.mem_compl_iff, hr.1, hr.2], Reachable.refl _⟩
  | succ k ih =>
    intro v hv
    simp only [petReachList, petStepList, List.contains_eq_mem, List.mem_filter,
      List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
      decide_eq_true_eq] at hv
    rcases hv with hprev | ⟨⟨hvx, hvy⟩, hany⟩
    · exact ih v (by simpa [List.contains_eq_mem] using hprev)
    · rw [List.any_eq_true] at hany
      obtain ⟨u, hu_nbr, hu_cur⟩ := hany
      obtain ⟨hu_mem, hreach_u⟩ := ih u (by simpa [List.contains_eq_mem] using hu_cur)
      have hv_mem : v ∈ (({x, y} : Finset (Fin 10))ᶜ : Set (Fin 10)) := by
        simp [Set.mem_compl_iff, hvx, hvy]
      have huv_adj : petGraph.Adj u v := by
        have hvu : petAdj v u = true := by
          simp only [petAdj, List.contains_eq_mem, decide_eq_true_eq]
          exact hu_nbr
        exact petAdj_symm v u hvu
      exact ⟨hv_mem, hreach_u.trans (show (petGraph.induce _).Adj ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ from huv_adj).reachable⟩

lemma pet_is3Connected : Is3Connected petGraph := by
  refine ⟨by decide, fun S hS => ?_⟩
  -- For any `S` with `S.card ≤ 2`, either `S = ∅` or `S = {x, y}` for some `x, y : Fin 10`.
  have hS012 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  have hpair_conn : ∀ x y : Fin 10, (petGraph.induce (({x, y} : Finset (Fin 10))ᶜ : Set (Fin 10))).Connected := by
    intro x y
    have hr := petRoot_ne x y
    have hr_mem : petRoot x y ∈ (({x, y} : Finset (Fin 10))ᶜ : Set (Fin 10)) := by
      simp [Set.mem_compl_iff, hr.1, hr.2]
    have : Nonempty (({x, y} : Finset (Fin 10))ᶜ : Set (Fin 10)) := ⟨⟨petRoot x y, hr_mem⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha_ne : a.1 ≠ x ∧ a.1 ≠ y := by
      have ha := a.2; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at ha; exact ha
    have hb_ne : b.1 ≠ x ∧ b.1 ≠ y := by
      have hb := b.2; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hb; exact hb
    obtain ⟨_, hra⟩ := petReachList_sound x y 5 a.1 (petReachList_covers x y a.1 ha_ne.1 ha_ne.2)
    obtain ⟨_, hrb⟩ := petReachList_sound x y 5 b.1 (petReachList_covers x y b.1 hb_ne.1 hb_ne.2)
    exact hra.symm.trans hrb
  rcases hS012 with h0 | h1 | h2
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    subst hSe
    have h0_mem : (0 : Fin 10) ∈ ((∅ : Finset (Fin 10))ᶜ : Set (Fin 10)) := by simp
    have : Nonempty ((∅ : Finset (Fin 10))ᶜ : Set (Fin 10)) := ⟨⟨0, h0_mem⟩⟩
    refine ⟨fun a b => ?_⟩
    -- Lift reachability from `{0, 0}ᶜ` into `∅ᶜ`, and connect `0` via `0 ~ 1`.
    have h1_mem : (1 : Fin 10) ∈ ((∅ : Finset (Fin 10))ᶜ : Set (Fin 10)) := by simp
    have hreach1 : ∀ u : ((∅ : Finset (Fin 10))ᶜ : Set (Fin 10)),
        (petGraph.induce ((∅ : Finset (Fin 10))ᶜ : Set (Fin 10))).Reachable ⟨1, h1_mem⟩ u := by
      intro u
      by_cases hu0 : u.1 = 0
      · have heq : u = ⟨0, h0_mem⟩ := Subtype.ext hu0
        rw [heq]
        have h10 : petGraph.Adj 1 0 := by decide
        exact (show (petGraph.induce _).Adj ⟨1, h1_mem⟩ ⟨0, h0_mem⟩ from h10).reachable
      · have h1_sub : (1 : Fin 10) ∈ (({0, 0} : Finset (Fin 10))ᶜ : Set (Fin 10)) := by decide
        have hu_sub : u.1 ∈ (({0, 0} : Finset (Fin 10))ᶜ : Set (Fin 10)) := by simp [hu0]
        obtain ⟨p⟩ := (hpair_conn 0 0).preconnected ⟨1, h1_sub⟩ ⟨u.1, hu_sub⟩
        let f : petGraph.induce (({0, 0} : Finset (Fin 10))ᶜ : Set (Fin 10)) →g
            petGraph.induce ((∅ : Finset (Fin 10))ᶜ : Set (Fin 10)) :=
          ⟨fun z => ⟨z.1, by simp⟩, fun h => h⟩
        exact ⟨p.map f⟩
    exact (hreach1 a).symm.trans (hreach1 b)
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hpair : ({x, x} : Finset (Fin 10)) = {x} := by simp
    rw [← hpair]
    exact hpair_conn x x
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
    exact hpair_conn x y

/-! ### Fast Kernel Proof of `¬ HasProper3EdgeColoring petGraph` -/

private def thirdFin3 (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private lemma thirdFin3_unique {a b c : Fin 3} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    c = thirdFin3 a b := by
  revert a b c hca hcb hab; decide

/-- Whether the spoke colors `(s0, s1, s2, s3, s4)` extend to a valid outer 5-cycle coloring. -/
private def hasValidOuter (s0 s1 s2 s3 s4 : Fin 3) : Bool :=
  (List.finRange 3).any (fun o0 =>
    let o1 := thirdFin3 o0 s1
    let o2 := thirdFin3 o1 s2
    let o3 := thirdFin3 o2 s3
    let o4 := thirdFin3 o3 s4
    (o0 != s0) && (o0 != s1) && (o1 != s2) && (o2 != s3) && (o3 != s4) &&
      (o4 != s0) && (o4 != o0))

/-- Whether the spoke colors `(s0, s1, s2, s3, s4)` extend to a valid inner pentagram coloring. -/
private def hasValidInner (s0 s1 s2 s3 s4 : Fin 3) : Bool :=
  (List.finRange 3).any (fun n0 =>
    let n1 := thirdFin3 n0 s2
    let n2 := thirdFin3 n1 s4
    let n3 := thirdFin3 n2 s1
    let n4 := thirdFin3 n3 s3
    (n0 != s0) && (n0 != s2) && (n1 != s4) && (n2 != s1) && (n3 != s3) &&
      (n4 != s0) && (n4 != n0))

private lemma no_pet_spoke_coloring :
    ∀ s0 s1 s2 s3 s4 : Fin 3,
      ¬ (hasValidOuter s0 s1 s2 s3 s4 = true ∧ hasValidInner s0 s1 s2 s3 s4 = true) := by
  decide

lemma pet_not_3ec : ¬ HasProper3EdgeColoring petGraph := by
  rintro ⟨c, hc⟩
  have hadj : ∀ u v : Fin 10, petAdj u v = true → petGraph.Adj u v := fun _ _ h => h
  let s0 := c.get 0 5 (by decide)
  let s1 := c.get 1 6 (by decide)
  let s2 := c.get 2 7 (by decide)
  let s3 := c.get 3 8 (by decide)
  let s4 := c.get 4 9 (by decide)
  -- Outer 5-cycle edges: `0-1-2-3-4-0`.
  let o0 := c.get 0 1 (by decide)
  let o1 := c.get 1 2 (by decide)
  let o2 := c.get 2 3 (by decide)
  let o3 := c.get 3 4 (by decide)
  let o4 := c.get 4 0 (by decide)
  have ho0_s0 : o0 ≠ s0 := hc (by decide) (by decide) (by decide)
  have ho0_s1 : o0 ≠ s1 := by
    have h := hc (show petGraph.Adj 1 0 by decide) (show petGraph.Adj 1 6 by decide) (by decide)
    rw [EdgeLabeling.get_comm 0 1] at h; exact h
  have ho1_eq : o1 = thirdFin3 o0 s1 := by
    have h1 : o1 ≠ o0 := by
      have h := hc (show petGraph.Adj 1 2 by decide) (show petGraph.Adj 1 0 by decide) (by decide)
      rw [EdgeLabeling.get_comm 0 1] at h; exact h
    have h2 : o1 ≠ s1 := hc (by decide) (by decide) (by decide)
    exact thirdFin3_unique h1 h2 ho0_s1
  have ho1_s2 : o1 ≠ s2 := by
    have h := hc (show petGraph.Adj 2 1 by decide) (show petGraph.Adj 2 7 by decide) (by decide)
    rw [EdgeLabeling.get_comm 1 2] at h; exact h
  have ho2_eq : o2 = thirdFin3 o1 s2 := by
    have h1 : o2 ≠ o1 := by
      have h := hc (show petGraph.Adj 2 3 by decide) (show petGraph.Adj 2 1 by decide) (by decide)
      rw [EdgeLabeling.get_comm 1 2] at h; exact h
    have h2 : o2 ≠ s2 := hc (by decide) (by decide) (by decide)
    exact thirdFin3_unique h1 h2 ho1_s2
  have ho2_s3 : o2 ≠ s3 := by
    have h := hc (show petGraph.Adj 3 2 by decide) (show petGraph.Adj 3 8 by decide) (by decide)
    rw [EdgeLabeling.get_comm 2 3] at h; exact h
  have ho3_eq : o3 = thirdFin3 o2 s3 := by
    have h1 : o3 ≠ o2 := by
      have h := hc (show petGraph.Adj 3 4 by decide) (show petGraph.Adj 3 2 by decide) (by decide)
      rw [EdgeLabeling.get_comm 2 3] at h; exact h
    have h2 : o3 ≠ s3 := hc (by decide) (by decide) (by decide)
    exact thirdFin3_unique h1 h2 ho2_s3
  have ho3_s4 : o3 ≠ s4 := by
    have h := hc (show petGraph.Adj 4 3 by decide) (show petGraph.Adj 4 9 by decide) (by decide)
    rw [EdgeLabeling.get_comm 3 4] at h; exact h
  have ho4_eq : o4 = thirdFin3 o3 s4 := by
    have h1 : o4 ≠ o3 := by
      have h := hc (show petGraph.Adj 4 0 by decide) (show petGraph.Adj 4 3 by decide) (by decide)
      rw [EdgeLabeling.get_comm 3 4] at h; exact h
    have h2 : o4 ≠ s4 := hc (by decide) (by decide) (by decide)
    exact thirdFin3_unique h1 h2 ho3_s4
  have ho4_s0 : o4 ≠ s0 := by
    have h := hc (show petGraph.Adj 0 4 by decide) (show petGraph.Adj 0 5 by decide) (by decide)
    rw [EdgeLabeling.get_comm 4 0] at h; exact h
  have ho4_o0 : o4 ≠ o0 := by
    have h := hc (show petGraph.Adj 0 4 by decide) (show petGraph.Adj 0 1 by decide) (by decide)
    rw [EdgeLabeling.get_comm 4 0] at h; exact h
  have houter : hasValidOuter s0 s1 s2 s3 s4 = true := by
    rw [hasValidOuter, List.any_eq_true]
    refine ⟨o0, List.mem_finRange o0, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne]
    rw [← ho1_eq, ← ho2_eq, ← ho3_eq, ← ho4_eq]
    exact ⟨⟨⟨⟨⟨⟨ho0_s0, ho0_s1⟩, ho1_s2⟩, ho2_s3⟩, ho3_s4⟩, ho4_s0⟩, ho4_o0⟩
  -- Inner pentagram edges: `5-7-9-6-8-5`.
  let n0 := c.get 5 7 (by decide)
  let n1 := c.get 7 9 (by decide)
  let n2 := c.get 9 6 (by decide)
  let n3 := c.get 6 8 (by decide)
  let n4 := c.get 8 5 (by decide)
  have hn0_s0 : n0 ≠ s0 := by
    have h := hc (show petGraph.Adj 5 7 by decide) (show petGraph.Adj 5 0 by decide) (by decide)
    rw [EdgeLabeling.get_comm 0 5] at h; exact h
  have hn0_s2 : n0 ≠ s2 := by
    have h := hc (show petGraph.Adj 7 5 by decide) (show petGraph.Adj 7 2 by decide) (by decide)
    rw [EdgeLabeling.get_comm 5 7, EdgeLabeling.get_comm 2 7] at h; exact h
  have hn1_eq : n1 = thirdFin3 n0 s2 := by
    have h1 : n1 ≠ n0 := by
      have h := hc (show petGraph.Adj 7 9 by decide) (show petGraph.Adj 7 5 by decide) (by decide)
      rw [EdgeLabeling.get_comm 5 7] at h; exact h
    have h2 : n1 ≠ s2 := by
      have h := hc (show petGraph.Adj 7 9 by decide) (show petGraph.Adj 7 2 by decide) (by decide)
      rw [EdgeLabeling.get_comm 2 7] at h; exact h
    exact thirdFin3_unique h1 h2 hn0_s2
  have hn1_s4 : n1 ≠ s4 := by
    have h := hc (show petGraph.Adj 9 7 by decide) (show petGraph.Adj 9 4 by decide) (by decide)
    rw [EdgeLabeling.get_comm 7 9, EdgeLabeling.get_comm 4 9] at h; exact h
  have hn2_eq : n2 = thirdFin3 n1 s4 := by
    have h1 : n2 ≠ n1 := by
      have h := hc (show petGraph.Adj 9 6 by decide) (show petGraph.Adj 9 7 by decide) (by decide)
      rw [EdgeLabeling.get_comm 7 9] at h; exact h
    have h2 : n2 ≠ s4 := by
      have h := hc (show petGraph.Adj 9 6 by decide) (show petGraph.Adj 9 4 by decide) (by decide)
      rw [EdgeLabeling.get_comm 4 9] at h; exact h
    exact thirdFin3_unique h1 h2 hn1_s4
  have hn2_s1 : n2 ≠ s1 := by
    have h := hc (show petGraph.Adj 6 9 by decide) (show petGraph.Adj 6 1 by decide) (by decide)
    rw [EdgeLabeling.get_comm 9 6, EdgeLabeling.get_comm 1 6] at h; exact h
  have hn3_eq : n3 = thirdFin3 n2 s1 := by
    have h1 : n3 ≠ n2 := by
      have h := hc (show petGraph.Adj 6 8 by decide) (show petGraph.Adj 6 9 by decide) (by decide)
      rw [EdgeLabeling.get_comm 9 6] at h; exact h
    have h2 : n3 ≠ s1 := by
      have h := hc (show petGraph.Adj 6 8 by decide) (show petGraph.Adj 6 1 by decide) (by decide)
      rw [EdgeLabeling.get_comm 1 6] at h; exact h
    exact thirdFin3_unique h1 h2 hn2_s1
  have hn3_s3 : n3 ≠ s3 := by
    have h := hc (show petGraph.Adj 8 6 by decide) (show petGraph.Adj 8 3 by decide) (by decide)
    rw [EdgeLabeling.get_comm 6 8, EdgeLabeling.get_comm 3 8] at h; exact h
  have hn4_eq : n4 = thirdFin3 n3 s3 := by
    have h1 : n4 ≠ n3 := by
      have h := hc (show petGraph.Adj 8 5 by decide) (show petGraph.Adj 8 6 by decide) (by decide)
      rw [EdgeLabeling.get_comm 6 8] at h; exact h
    have h2 : n4 ≠ s3 := by
      have h := hc (show petGraph.Adj 8 5 by decide) (show petGraph.Adj 8 3 by decide) (by decide)
      rw [EdgeLabeling.get_comm 3 8] at h; exact h
    exact thirdFin3_unique h1 h2 hn3_s3
  have hn4_s0 : n4 ≠ s0 := by
    have h := hc (show petGraph.Adj 5 8 by decide) (show petGraph.Adj 5 0 by decide) (by decide)
    rw [EdgeLabeling.get_comm 8 5, EdgeLabeling.get_comm 0 5] at h; exact h
  have hn4_n0 : n4 ≠ n0 := by
    have h := hc (show petGraph.Adj 5 8 by decide) (show petGraph.Adj 5 7 by decide) (by decide)
    rw [EdgeLabeling.get_comm 8 5] at h; exact h
  have hinner : hasValidInner s0 s1 s2 s3 s4 = true := by
    rw [hasValidInner, List.any_eq_true]
    refine ⟨n0, List.mem_finRange n0, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne]
    rw [← hn1_eq, ← hn2_eq, ← hn3_eq, ← hn4_eq]
    exact ⟨⟨⟨⟨⟨⟨hn0_s0, hn0_s2⟩, hn1_s4⟩, hn2_s1⟩, hn3_s3⟩, hn4_s0⟩, hn4_n0⟩
  exact no_pet_spoke_coloring s0 s1 s2 s3 s4 ⟨houter, hinner⟩

/-- Combined Petersen graph structural properties. -/
theorem pet_props :
    IsCubic petGraph ∧ Is3Connected petGraph ∧ petGraph.CliqueFree 3 ∧
    ¬ HasProper3EdgeColoring petGraph :=
  ⟨pet_isCubic, pet_is3Connected, pet_cliqueFree, pet_not_3ec⟩

/-! ### Edge-Transitivity of `petGraph` -/

private def petRotFn : Fin 10 → Fin 10
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 8 | ⟨8, _⟩ => 9 | ⟨9, _⟩ => 5

private def petRotInvFn : Fin 10 → Fin 10
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 9 | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 6 | ⟨8, _⟩ => 7 | ⟨9, _⟩ => 8

private def petFlipFn : Fin 10 → Fin 10
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 9 | ⟨8, _⟩ => 8 | ⟨9, _⟩ => 7

private def petToSpokeFn : Fin 10 → Fin 10
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 6 | ⟨8, _⟩ => 2 | ⟨9, _⟩ => 9

private def petToInnerFn : Fin 10 → Fin 10
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 9 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 6

private def mkPetAuto (f g : Fin 10 → Fin 10)
    (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x)
    (hm : ∀ x y, petAdj (f x) (f y) = petAdj x y) : petGraph ≃g petGraph where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr
  map_rel_iff' := by intro x y; change petAdj (f x) (f y) = true ↔ petAdj x y = true; rw [hm]

private def petRot : petGraph ≃g petGraph :=
  mkPetAuto petRotFn petRotInvFn (by decide) (by decide) (by decide)

private def petFlip : petGraph ≃g petGraph :=
  mkPetAuto petFlipFn petFlipFn (by decide) (by decide) (by decide)

private def petToSpoke : petGraph ≃g petGraph :=
  mkPetAuto petToSpokeFn petToSpokeFn (by decide) (by decide) (by decide)

private def petToInner : petGraph ≃g petGraph :=
  mkPetAuto petToInnerFn petToInnerFn (by decide) (by decide) (by decide)

private def petRotPow : ℕ → (petGraph ≃g petGraph)
  | 0 => RelIso.refl _
  | k + 1 => (petRotPow k).trans petRot

/-- Directed edge-transitivity of `petGraph`: any directed edge `(u, v)` is the image of `(0, 1)`
under an automorphism of `petGraph`. -/
theorem pet_edge_transitive :
    ∀ u v : Fin 10, petGraph.Adj u v → ∃ φ : petGraph ≃g petGraph, φ 0 = u ∧ φ 1 = v := by
  intro u v huv
  -- Check all 30 directed edges explicitly using compositions of our 4 generators.
  let autos : List (petGraph ≃g petGraph) :=
    [petRotPow 0, petRotPow 1, petRotPow 2, petRotPow 3, petRotPow 4,
     petFlip.trans (petRotPow 0), petFlip.trans (petRotPow 1), petFlip.trans (petRotPow 2),
     petFlip.trans (petRotPow 3), petFlip.trans (petRotPow 4),
     petToSpoke.trans (petRotPow 0), petToSpoke.trans (petRotPow 1), petToSpoke.trans (petRotPow 2),
     petToSpoke.trans (petRotPow 3), petToSpoke.trans (petRotPow 4),
     (petFlip.trans petToSpoke).trans (petRotPow 0), (petFlip.trans petToSpoke).trans (petRotPow 1),
     (petFlip.trans petToSpoke).trans (petRotPow 2), (petFlip.trans petToSpoke).trans (petRotPow 3),
     (petFlip.trans petToSpoke).trans (petRotPow 4),
     petToInner.trans (petRotPow 0), petToInner.trans (petRotPow 1), petToInner.trans (petRotPow 2),
     petToInner.trans (petRotPow 3), petToInner.trans (petRotPow 4),
     (petFlip.trans petToInner).trans (petRotPow 0), (petFlip.trans petToInner).trans (petRotPow 1),
     (petFlip.trans petToInner).trans (petRotPow 2), (petFlip.trans petToInner).trans (petRotPow 3),
     (petFlip.trans petToInner).trans (petRotPow 4)]
  have hex : ∀ u v : Fin 10, petAdj u v = true →
      autos.any (fun φ => φ 0 == u && φ 1 == v) = true := by
    decide
  have h := hex u v huv
  rw [List.any_eq_true] at h
  obtain ⟨φ, _, hφ⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hφ
  exact ⟨φ, hφ.1, hφ.2⟩

/-! ### Cranston-West Figure 1 MED Decomposition of `petGraph` -/

/-- Matching `G₁` of the Figure 1 MED of `petGraph`: `{3-8, 7-9}`. -/
def petG1Adj (u v : Fin 10) : Bool :=
  (u == 3 && v == 8) || (u == 8 && v == 3) || (u == 7 && v == 9) || (u == 9 && v == 7)

/-- 8-cycle `G₂` of the Figure 1 MED of `petGraph`: `2-3-4-9-6-8-5-7-2`. -/
def petG2Adj (u v : Fin 10) : Bool :=
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 4 && v == 9) || (u == 9 && v == 4) ||
  (u == 9 && v == 6) || (u == 6 && v == 9) ||
  (u == 6 && v == 8) || (u == 8 && v == 6) ||
  (u == 8 && v == 5) || (u == 5 && v == 8) ||
  (u == 5 && v == 7) || (u == 7 && v == 5) ||
  (u == 7 && v == 2) || (u == 2 && v == 7)

/-- Double-star `G₃` of the Figure 1 MED of `petGraph`: center edge `0-1`, leaves `{2, 4, 5, 6}`. -/
def petG3Adj (u v : Fin 10) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 0 && v == 4) || (u == 4 && v == 0) ||
  (u == 0 && v == 5) || (u == 5 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 1 && v == 6) || (u == 6 && v == 1)

def petG1 : SimpleGraph (Fin 10) where
  Adj u v := petG1Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

def petG2 : SimpleGraph (Fin 10) where
  Adj u v := petG2Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

def petG3 : SimpleGraph (Fin 10) where
  Adj u v := petG3Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel petG1.Adj := fun u v => inferInstanceAs (Decidable (petG1Adj u v = true))
instance : DecidableRel petG2.Adj := fun u v => inferInstanceAs (Decidable (petG2Adj u v = true))
instance : DecidableRel petG3.Adj := fun u v => inferInstanceAs (Decidable (petG3Adj u v = true))

private lemma isolated_comp_supp {V : Type*} (G : SimpleGraph V) (x : V)
    (hx : ∀ y, ¬ G.Adj x y) : (G.connectedComponentMk x).supp = {x} := by
  ext y
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p⟩
    cases p.reverse with
    | nil => rfl
    | cons h _ => exact False.elim (hx _ h)
  · rintro rfl; exact Reachable.refl _

private lemma petG1_isMatching : IsMatchingGraph petG1 := by
  intro v; fin_cases v <;> decide

private lemma petG2_isEvenCycleUnion : IsEvenCycleUnion petG2 := by
  have hG2_deg : ∀ v : Fin 10, petG2.degree v = 0 ∨ petG2.degree v = 2 := by
    intro v; fin_cases v <;> decide
  have hG2_reach2 : ∀ v : Fin 10, v ≠ 0 → v ≠ 1 → petG2.Reachable 2 v := by
    have h23 : petG2.Adj 2 3 := by decide
    have h34 : petG2.Adj 3 4 := by decide
    have h49 : petG2.Adj 4 9 := by decide
    have h96 : petG2.Adj 9 6 := by decide
    have h68 : petG2.Adj 6 8 := by decide
    have h85 : petG2.Adj 8 5 := by decide
    have h57 : petG2.Adj 5 7 := by decide
    intro v hv0 hv1
    fin_cases v
    · exact False.elim (hv0 rfl)
    · exact False.elim (hv1 rfl)
    · exact Reachable.refl 2
    · exact h23.reachable
    · exact h23.reachable.trans h34.reachable
    · exact h23.reachable.trans (h34.reachable.trans (h49.reachable.trans
        (h96.reachable.trans (h68.reachable.trans h85.reachable))))
    · exact h23.reachable.trans (h34.reachable.trans (h49.reachable.trans h96.reachable))
    · exact h23.reachable.trans (h34.reachable.trans (h49.reachable.trans
        (h96.reachable.trans (h68.reachable.trans (h85.reachable.trans h57.reachable)))))
    · exact h23.reachable.trans (h34.reachable.trans (h49.reachable.trans
        (h96.reachable.trans h68.reachable)))
    · exact h23.reachable.trans (h34.reachable.trans h49.reachable)
  have hG2_isol0 : ∀ y : Fin 10, ¬ petG2.Adj 0 y := by decide
  have hG2_isol1 : ∀ y : Fin 10, ¬ petG2.Adj 1 y := by decide
  have hG2_supp2 : (petG2.connectedComponentMk 2).supp = ({2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) := by
    ext y
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hr
      have hy0 : y ≠ 0 := by
        rintro rfl
        have h2in : (2 : Fin 10) ∈ (petG2.connectedComponentMk 0).supp := by
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hr.symm
        rw [isolated_comp_supp petG2 0 hG2_isol0, Set.mem_singleton_iff] at h2in
        exact absurd h2in (by decide)
      have hy1 : y ≠ 1 := by
        rintro rfl
        have h2in : (2 : Fin 10) ∈ (petG2.connectedComponentMk 1).supp := by
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hr.symm
        rw [isolated_comp_supp petG2 1 hG2_isol1, Set.mem_singleton_iff] at h2in
        exact absurd h2in (by decide)
      fin_cases y <;> simp_all
    · intro hy
      have hne0 : y ≠ 0 := by rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne1 : y ≠ 1 := by rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hG2_reach2 y hne0 hne1).symm
  refine ⟨(isCycles_iff_degree_zero_or_two petG2).mpr hG2_deg, fun c => ?_⟩
  refine ConnectedComponent.ind (fun v hv => ?_) c
  by_cases hv0 : v = 0
  · subst hv0; rw [isolated_comp_supp petG2 0 hG2_isol0, Set.ncard_singleton] at hv
    exact False.elim (hv rfl)
  · by_cases hv1 : v = 1
    · subst hv1; rw [isolated_comp_supp petG2 1 hG2_isol1, Set.ncard_singleton] at hv
      exact False.elim (hv rfl)
    · have hceq : petG2.connectedComponentMk v = petG2.connectedComponentMk 2 :=
        ConnectedComponent.eq.mpr (hG2_reach2 v hv0 hv1).symm
      rw [hceq, hG2_supp2, Set.ncard_coe_finset]
      exact ⟨4, by decide⟩

private def petG3F6 : Fin 6 → Fin 10
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 6

private def petG3G6 : Fin 10 → Fin 6
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 4 | _ => 5

private def petG3Graph6 : SimpleGraph (Fin 6) where
  Adj i j := petG3Adj (petG3F6 i) (petG3F6 j) = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

private instance : DecidableRel petG3Graph6.Adj :=
  fun i j => inferInstanceAs (Decidable (petG3Adj (petG3F6 i) (petG3F6 j) = true))

private lemma petG3Graph6_edge_card : petG3Graph6.edgeFinset.card = 5 := by
  decide

private lemma petG3_isIndepDoubleStars :
    IsIndepDoubleStars petGraph petG3 ∧ ∀ v : Fin 10, petG3.degree v = 3 ↔ v = 0 ∨ v = 1 := by
  have hG3_deg : ∀ v : Fin 10, petG3.degree v = 0 ∨ petG3.degree v = 1 ∨ petG3.degree v = 3 := by
    intro v; fin_cases v <;> decide
  have hG3_ctr : ∀ v : Fin 10, petG3.degree v = 3 ↔ v = 0 ∨ v = 1 := by
    intro v; fin_cases v <;> decide
  have hG3_isol : ∀ x : Fin 10, x ∈ ({3, 7, 8, 9} : Finset (Fin 10)) →
      ∀ y : Fin 10, ¬ petG3.Adj x y := by
    decide
  have hG3_reach0 : ∀ v : Fin 10, v ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 10)) →
      petG3.Reachable 0 v := by
    have h01 : petG3.Adj 0 1 := by decide
    have h04 : petG3.Adj 0 4 := by decide
    have h05 : petG3.Adj 0 5 := by decide
    have h12 : petG3.Adj 1 2 := by decide
    have h16 : petG3.Adj 1 6 := by decide
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h04.reachable
    · exact h05.reachable
    · exact h01.reachable.trans h16.reachable
  have hG3_supp0 : (petG3.connectedComponentMk 0).supp = ({0, 1, 2, 4, 5, 6} : Finset (Fin 10)) := by
    ext y
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe]
    constructor
    · intro hr
      by_contra hnot
      have his : y ∈ ({3, 7, 8, 9} : Finset (Fin 10)) := by
        fin_cases y <;> simp_all
      have h0in : (0 : Fin 10) ∈ (petG3.connectedComponentMk y).supp := by
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hr.symm
      rw [isolated_comp_supp petG3 y (hG3_isol y his), Set.mem_singleton_iff] at h0in
      subst h0in
      exact absurd his (by decide)
    · intro hy; exact (hG3_reach0 y hy).symm
  have hG3_tree0 : (petG3.connectedComponentMk 0).toSimpleGraph.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨(petG3.connectedComponentMk 0).connected_toSimpleGraph, ?_⟩
    let c := petG3.connectedComponentMk 0
    have hf6_mem : ∀ i : Fin 6, petG3F6 i ∈ c.supp := by
      intro i; rw [hG3_supp0]; fin_cases i <;> decide
    have hleft6 : ∀ i : Fin 6, petG3G6 (petG3F6 i) = i := by decide
    have hright6 : ∀ y : Fin 10, y ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 10)) →
        petG3F6 (petG3G6 y) = y := by decide
    let eq6 : Fin 6 ≃ c :=
      { toFun := fun i => ⟨petG3F6 i, hf6_mem i⟩
        invFun := fun x => petG3G6 x.1
        left_inv := hleft6
        right_inv := by
          intro x
          apply Subtype.ext
          have hx : x.1 ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 10)) := by
            have h := x.2; change x.1 ∈ c.supp at h; rwa [hG3_supp0] at h
          exact hright6 x.1 hx }
    let iso6 : petG3Graph6 ≃g c.toSimpleGraph :=
      { toEquiv := eq6
        map_rel_iff' := fun {_ _} => Iff.rfl }
    have hcard_v : Nat.card c = 6 := by
      rw [Nat.card_congr eq6.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_e : Nat.card c.toSimpleGraph.edgeSet = 5 := by
      let edgeEqv : petG3Graph6.edgeSet ≃ c.toSimpleGraph.edgeSet :=
        { toFun := fun e => ⟨Sym2.map iso6 e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with
            | _ a b => exact iso6.map_rel_iff.mpr he⟩
          invFun := fun e => ⟨Sym2.map iso6.symm e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with
            | _ a b => exact iso6.symm.map_rel_iff.mpr he⟩
          left_inv := fun ⟨e, _⟩ => by
            apply Subtype.ext
            induction e using Sym2.ind with
            | _ a b => simp
          right_inv := fun ⟨e, _⟩ => by
            apply Subtype.ext
            induction e using Sym2.ind with
            | _ a b => simp }
      rw [Nat.card_congr edgeEqv.symm, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      exact petG3Graph6_edge_card
    rw [hcard_e, hcard_v]
  refine ⟨⟨hG3_deg, fun c => ?_, ?_⟩, hG3_ctr⟩
  · refine ConnectedComponent.ind (fun v hv => ?_) c
    by_cases hv6 : v ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 10))
    · have hceq : petG3.connectedComponentMk v = petG3.connectedComponentMk 0 :=
        ConnectedComponent.eq.mpr (hG3_reach0 v hv6).symm
      rw [hceq]
      refine ⟨hG3_tree0, ?_, 0, 1, by rw [hG3_supp0]; decide, by rw [hG3_supp0]; decide,
        by decide, by decide, by decide, ?_⟩
      · rw [hG3_supp0, Set.ncard_coe_finset]; decide
      · intro w hw hw0 hw1
        rw [hG3_supp0, Finset.mem_coe] at hw
        fin_cases w <;> simp_all <;> decide
    · exfalso
      have his : v ∈ ({3, 7, 8, 9} : Finset (Fin 10)) := by fin_cases v <;> simp_all
      rw [isolated_comp_supp petG3 v (hG3_isol v his), Set.ncard_singleton] at hv
      omega
  · intro x hx y hy hxy hadj
    change petG3.degree x = 1 at hx
    change petG3.degree y = 1 at hy
    have hleaf : ∀ u : Fin 10, petG3.degree u = 1 → u ∈ ({2, 4, 5, 6} : Finset (Fin 10)) := by
      intro u hu; fin_cases u <;> revert hu <;> decide
    have hx' := hleaf x hx
    have hy' := hleaf y hy
    have hindep : ∀ a b : Fin 10, a ∈ ({2, 4, 5, 6} : Finset (Fin 10)) →
        b ∈ ({2, 4, 5, 6} : Finset (Fin 10)) → ¬ petAdj a b = true := by
      decide
    exact hindep x y hx' hy' hadj

/-- Cranston-West Figure 1 MED decomposition of the Petersen graph, centered on `{0, 1}`. -/
theorem pet_fig1_med :
    IsMEDDecomp petGraph petG1 petG2 petG3 ∧
    ∀ v : Fin 10, petG3.degree v = 3 ↔ v = 0 ∨ v = 1 := by
  have hsup : petG1 ⊔ petG2 ⊔ petG3 = petGraph := by
    ext u v
    change ((petG1Adj u v = true ∨ petG2Adj u v = true) ∨ petG3Adj u v = true) ↔ petAdj u v = true
    revert u v; decide
  have h12 : Disjoint petG1 petG2 := by
    rw [SimpleGraph.disjoint_left]; intro u v h1 h2; revert u v h1 h2; decide
  have h13 : Disjoint petG1 petG3 := by
    rw [SimpleGraph.disjoint_left]; intro u v h1 h3; revert u v h1 h3; decide
  have h23 : Disjoint petG2 petG3 := by
    rw [SimpleGraph.disjoint_left]; intro u v h2 h3; revert u v h2 h3; decide
  exact ⟨⟨hsup, h12, h13, h23, petG1_isMatching, petG2_isEvenCycleUnion,
    petG3_isIndepDoubleStars.1⟩, petG3_isIndepDoubleStars.2⟩

/-! ### Explicit Minimal Counterexample `G₂₂` on `Fin 22` -/

/-- Minimum vertex cover `S₆ = {1, 3, 4, 5, 6, 7}` of `petGraph` (complement `{0, 2, 8, 9}`). -/
def petMinCover : Finset (Fin 10) := {1, 3, 4, 5, 6, 7}

lemma petMinCover_isVertexCover : petGraph.IsVertexCover (petMinCover : Set (Fin 10)) := by
  have h : ∀ u v : Fin 10, petAdj u v = true → u ∈ petMinCover ∨ v ∈ petMinCover := by decide
  intro u v huv; exact h u v huv

/-- Explicit computable neighbor bijection `Fin 3 → Fin 10` at each vertex of `petGraph`. -/
def petNbrAt (v : Fin 10) (i : Fin 3) : Fin 10 :=
  match v, i with
  | ⟨0, _⟩, 0 => 1 | ⟨0, _⟩, 1 => 4 | ⟨0, _⟩, 2 => 5
  | ⟨1, _⟩, 0 => 0 | ⟨1, _⟩, 1 => 2 | ⟨1, _⟩, 2 => 6
  | ⟨2, _⟩, 0 => 1 | ⟨2, _⟩, 1 => 3 | ⟨2, _⟩, 2 => 7
  | ⟨3, _⟩, 0 => 2 | ⟨3, _⟩, 1 => 4 | ⟨3, _⟩, 2 => 8
  | ⟨4, _⟩, 0 => 3 | ⟨4, _⟩, 1 => 0 | ⟨4, _⟩, 2 => 9
  | ⟨5, _⟩, 0 => 0 | ⟨5, _⟩, 1 => 7 | ⟨5, _⟩, 2 => 8
  | ⟨6, _⟩, 0 => 1 | ⟨6, _⟩, 1 => 8 | ⟨6, _⟩, 2 => 9
  | ⟨7, _⟩, 0 => 2 | ⟨7, _⟩, 1 => 5 | ⟨7, _⟩, 2 => 9
  | ⟨8, _⟩, 0 => 3 | ⟨8, _⟩, 1 => 5 | ⟨8, _⟩, 2 => 6
  | ⟨9, _⟩, 0 => 4 | ⟨9, _⟩, 1 => 6 | ⟨9, _⟩, 2 => 7

lemma petNbrAt_bijective (v : Fin 10) :
    Function.Injective (petNbrAt v) ∧
    (∀ i : Fin 3, petGraph.Adj v (petNbrAt v i)) ∧
    (∀ u : Fin 10, petGraph.Adj v u → ∃ i : Fin 3, petNbrAt v i = u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij; revert v i j hij; decide
  · intro i; revert v i; decide
  · intro u hu; revert v u hu; decide

/-- Explicit decoding of `Fin 22` into `(petVertex, Option (Fin 3))` representing `Tr_{S₆}(Pet)`:
`0..3` are untouched vertices `{0, 2, 8, 9}`; `4..21` are the 6 triangles replacing `{1, 3, 4, 5, 6, 7}`. -/
def g22Decode : Fin 22 → Fin 10 × Option (Fin 3)
  | ⟨0, _⟩ => (0, none) | ⟨1, _⟩ => (2, none) | ⟨2, _⟩ => (8, none) | ⟨3, _⟩ => (9, none)
  | ⟨4, _⟩ => (1, some 0) | ⟨5, _⟩ => (1, some 1) | ⟨6, _⟩ => (1, some 2)
  | ⟨7, _⟩ => (3, some 0) | ⟨8, _⟩ => (3, some 1) | ⟨9, _⟩ => (3, some 2)
  | ⟨10, _⟩ => (4, some 0) | ⟨11, _⟩ => (4, some 1) | ⟨12, _⟩ => (4, some 2)
  | ⟨13, _⟩ => (5, some 0) | ⟨14, _⟩ => (5, some 1) | ⟨15, _⟩ => (5, some 2)
  | ⟨16, _⟩ => (6, some 0) | ⟨17, _⟩ => (6, some 1) | ⟨18, _⟩ => (6, some 2)
  | ⟨19, _⟩ => (7, some 0) | ⟨20, _⟩ => (7, some 1) | _ => (7, some 2)

def g22SlotOk (v : Fin 10) (slot : Option (Fin 3)) (target : Fin 10) : Bool :=
  match slot with
  | none => true
  | some i => petNbrAt v i == target

/-- Computable adjacency relation of the minimal 22-vertex counterexample `G₂₂`. -/
def g22Adj (x y : Fin 22) : Bool :=
  let (vx, sx) := g22Decode x
  let (vy, sy) := g22Decode y
  (vx == vy && x != y) ||
  (vx != vy && petAdj vx vy && g22SlotOk vx sx vy && g22SlotOk vy sy vx)

lemma g22Adj_symm : ∀ x y : Fin 22, g22Adj x y = true → g22Adj y x = true := by
  decide

lemma g22Adj_irrefl : ∀ x : Fin 22, ¬ (g22Adj x x = true) := by
  decide

/-- Explicit 22-vertex 3-connected simple cubic counterexample `G₂₂ = Tr_{S₆}(Pet)`. -/
def G22 : SimpleGraph (Fin 22) where
  Adj x y := g22Adj x y = true
  symm := ⟨fun x y h => g22Adj_symm x y h⟩
  loopless := ⟨fun x h => g22Adj_irrefl x h⟩

instance instDecidableRelG22 : DecidableRel G22.Adj := fun x y =>
  inferInstanceAs (Decidable (g22Adj x y = true))

/-- Explicit graph isomorphism `G22 ≃g partialTrunc petGraph petMinCover`. -/
noncomputable def g22IsoPartialTrunc : G22 ≃g partialTrunc petGraph petMinCover := by
  classical
  -- For each `v : Fin 10`, align `petNbrAt v` with `cubicNbrEquiv petGraph v`.
  have hperm : ∀ v : Fin 10, ∃ σ : Equiv.Perm (Fin 3),
      ∀ i : Fin 3, cubicNbrEquiv petGraph v (σ i) = petNbrAt v i := by
    intro v
    have hc := cubicNbrEquiv_bijective pet_isCubic v
    have hp := petNbrAt_bijective v
    let toF : Fin 3 → Fin 3 := fun i => (hc.2.2 (petNbrAt v i) (hp.2.1 i)).choose
    let invF : Fin 3 → Fin 3 := fun j => (hp.2.2 (cubicNbrEquiv petGraph v j) (hc.2.1 j)).choose
    have hto : ∀ i, cubicNbrEquiv petGraph v (toF i) = petNbrAt v i :=
      fun i => (hc.2.2 (petNbrAt v i) (hp.2.1 i)).choose_spec.1
    have hinv : ∀ j, petNbrAt v (invF j) = cubicNbrEquiv petGraph v j :=
      fun j => (hp.2.2 (cubicNbrEquiv petGraph v j) (hc.2.1 j)).choose_spec
    exact ⟨{ toFun := toF, invFun := invF,
             left_inv := fun i => hp.1 ((hinv (toF i)).trans (hto i)),
             right_inv := fun j => hc.1 ((hto (invF j)).trans (hinv j)) }, hto⟩
  let σ : Fin 10 → Equiv.Perm (Fin 3) := fun v => (hperm v).choose
  have hσ : ∀ v i, cubicNbrEquiv petGraph v (σ v i) = petNbrAt v i :=
    fun v => (hperm v).choose_spec
  let toT : Fin 22 → TruncVert petMinCover := fun x =>
    let p := g22Decode x
    if hv : p.1 ∈ petMinCover then mkTruncIn p.1 hv (σ p.1 (p.2.getD 0))
    else mkTruncOut p.1 hv
  let enc : Fin 10 → Option (Fin 3) → Fin 22 := fun v s =>
    match v, s with
    | ⟨0, _⟩, _ => 0 | ⟨2, _⟩, _ => 1 | ⟨8, _⟩, _ => 2 | ⟨9, _⟩, _ => 3
    | ⟨1, _⟩, some 0 => 4 | ⟨1, _⟩, some 1 => 5 | ⟨1, _⟩, _ => 6
    | ⟨3, _⟩, some 0 => 7 | ⟨3, _⟩, some 1 => 8 | ⟨3, _⟩, _ => 9
    | ⟨4, _⟩, some 0 => 10 | ⟨4, _⟩, some 1 => 11 | ⟨4, _⟩, _ => 12
    | ⟨5, _⟩, some 0 => 13 | ⟨5, _⟩, some 1 => 14 | ⟨5, _⟩, _ => 15
    | ⟨6, _⟩, some 0 => 16 | ⟨6, _⟩, some 1 => 17 | ⟨6, _⟩, _ => 18
    | ⟨7, _⟩, some 0 => 19 | ⟨7, _⟩, some 1 => 20 | ⟨7, _⟩, _ => 21
  let ofT : TruncVert petMinCover → Fin 22 := fun y =>
    if hy : y.1 ∈ petMinCover then
      enc y.1 (some ((σ y.1).symm (cast (ite_eq_left hy) y.2)))
    else
      enc y.1 none
  have hdec_enc_none : ∀ v : Fin 10, v ∉ petMinCover → g22Decode (enc v none) = (v, none) := by
    decide
  have hdec_enc_some : ∀ (v : Fin 10) (i : Fin 3), v ∈ petMinCover →
      g22Decode (enc v (some i)) = (v, some i) := by
    decide
  have henc_dec : ∀ x : Fin 22, enc (g22Decode x).1 (g22Decode x).2 = x := by decide
  have hmem_iff : ∀ x : Fin 22, (g22Decode x).1 ∈ petMinCover →
      (g22Decode x).2 = some ((g22Decode x).2.getD 0) := by
    decide
  have hnotmem_iff : ∀ x : Fin 22, (g22Decode x).1 ∉ petMinCover →
      (g22Decode x).2 = none := by
    decide
  have htoT_fst : ∀ x : Fin 22, (toT x).1 = (g22Decode x).1 := by
    intro x
    dsimp only [toT]
    by_cases hv : (g22Decode x).1 ∈ petMinCover <;> simp [hv, mkTruncIn, mkTruncOut]
  have htoT_slot : ∀ x : Fin 22, ∀ target : Fin 10,
      slotMatches petGraph petMinCover (toT x) target ↔
      g22SlotOk (g22Decode x).1 (g22Decode x).2 target = true := by
    intro x target
    dsimp only [toT]
    by_cases hv : (g22Decode x).1 ∈ petMinCover
    · simp only [hv, dite_true, slotMatches_mkTruncIn, hσ]
      rw [hmem_iff x hv]
      simp [g22SlotOk]
    · simp only [hv, dite_false]
      rw [hnotmem_iff x hv]
      exact ⟨fun _ => rfl, fun _ => slotMatches_mkTruncOut _ _⟩
  have htoT_eq : ∀ (x : Fin 22) (v : Fin 10) (s : Option (Fin 3)), g22Decode x = (v, s) →
      toT x = if hv : v ∈ petMinCover then mkTruncIn v hv (σ v (s.getD 0)) else mkTruncOut v hv := by
    intro x v s h
    dsimp only [toT]
    rw [h]
  have hleft : Function.LeftInverse ofT toT := by
    intro x
    by_cases hv : (g22Decode x).1 ∈ petMinCover
    · have hto : toT x = mkTruncIn (g22Decode x).1 hv (σ (g22Decode x).1 ((g22Decode x).2.getD 0)) := by
        dsimp only [toT]; rw [dite_eq_left hv]
      rw [hto]
      dsimp only [ofT, mkTruncIn]
      rw [dite_eq_left hv]
      simp only [cast_cast, cast_eq, Equiv.symm_apply_apply]
      rw [← hmem_iff x hv]
      exact henc_dec x
    · have hto : toT x = mkTruncOut (g22Decode x).1 hv := by
        dsimp only [toT]; rw [dite_eq_right hv]
      rw [hto]
      dsimp only [ofT, mkTruncOut]
      rw [dite_eq_right hv, ← hnotmem_iff x hv]
      exact henc_dec x
  have hright : Function.RightInverse ofT toT := by
    intro y
    dsimp only [ofT]
    by_cases hy : y.1 ∈ petMinCover
    · rw [dite_eq_left hy]
      set j := (σ y.1).symm (cast (ite_eq_left hy) y.2)
      rw [htoT_eq _ _ _ (hdec_enc_some y.1 j hy)]
      simp only [hy, dite_true, Option.getD_some]
      dsimp only [j]
      rw [Equiv.apply_symm_apply]
      exact (truncVert_eq_mkTruncIn y hy).symm
    · rw [dite_eq_right hy]
      rw [htoT_eq _ _ _ (hdec_enc_none y.1 hy)]
      simp only [hy, dite_false]
      exact (truncVert_eq_mkTruncOut y hy).symm
  refine
    { toFun := toT
      invFun := ofT
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := ?_ }
  intro x y
  change ((toT x).1 = (toT y).1 ∧ toT x ≠ toT y) ∨
      ((toT x).1 ≠ (toT y).1 ∧ petGraph.Adj (toT x).1 (toT y).1 ∧
        slotMatches petGraph petMinCover (toT x) (toT y).1 ∧
        slotMatches petGraph petMinCover (toT y) (toT x).1) ↔
      g22Adj x y = true
  rw [htoT_fst x, htoT_fst y, htoT_slot x, htoT_slot y]
  have hinj : toT x ≠ toT y ↔ x ≠ y := hleft.injective.ne_iff
  rw [hinj]
  dsimp only [g22Adj]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  tauto

/-- Main Disproof of Cranston-West Conjecture 9: `G₂₂` is a 3-connected simple cubic
triangle-covering graph on 22 vertices that admits no MED decomposition. -/
theorem g22_counterexample :
    IsCubic G22 ∧ Is3Connected G22 ∧ IsTriangleCovering G22 ∧ ¬ HasMED G22 := by
  classical
  have hL2 := lemma2_partialTrunc_props petGraph pet_isCubic petMinCover
  obtain ⟨_, hcubP, h3P, h3ecP, htcP, _⟩ := hL2
  have hcub : IsCubic G22 :=
    (isCubic_iff_dec G22 _ _).mp ((isCubic_iso_iff g22IsoPartialTrunc).mpr hcubP)
  have h3 : Is3Connected G22 :=
    (is3Connected_iso_iff g22IsoPartialTrunc).mpr (h3P pet_is3Connected)
  have htc : IsTriangleCovering G22 :=
    (isTriangleCovering_iso_iff g22IsoPartialTrunc).mpr (htcP petMinCover_isVertexCover)
  have hnot3ec : ¬ HasProper3EdgeColoring G22 := fun h =>
    pet_not_3ec (h3ecP.mp ((hasProper3EdgeColoring_iso_iff g22IsoPartialTrunc).mp h))
  have hnotMED : ¬ HasMED G22 := fun h =>
    hnot3ec ((theorem1_triangle_covering_dichotomy G22 hcub htc).mp h)
  exact ⟨hcub, h3, htc, hnotMED⟩

/-! ### Theorem 4: Complete Classification of All 1,024 Partial Truncations of `petGraph` -/

/-- Theorem 4 (Characterization): A partial truncation `Tr_S(Pet)` admits a MED decomposition
if and only if `S` is NOT a vertex cover of `petGraph`. -/
theorem theorem4_pet_partial_truncations (S : Finset (Fin 10)) :
    HasMED (partialTrunc petGraph S) ↔ ¬ petGraph.IsVertexCover (S : Set (Fin 10)) := by
  classical
  constructor
  · intro hmed hvc
    obtain ⟨_, hcub, _, h3ec, htc, _⟩ := lemma2_partialTrunc_props petGraph pet_isCubic S
    have hcol : HasProper3EdgeColoring (partialTrunc petGraph S) :=
      (theorem1_triangle_covering_dichotomy (partialTrunc petGraph S) hcub (htc hvc)).mp hmed
    exact pet_not_3ec (h3ec.mp hcol)
  · intro hnotvc
    have hex : ∃ u v : Fin 10, petGraph.Adj u v ∧ u ∉ S ∧ v ∉ S := by
      by_contra h
      push Not at h
      apply hnotvc
      intro u v huv
      by_cases hu : u ∈ S
      · exact Or.inl hu
      · exact Or.inr (h u v huv hu)
    obtain ⟨u, v, huv, huS, hvS⟩ := hex
    obtain ⟨φ, hφ0, hφ1⟩ := pet_edge_transitive u v huv
    obtain ⟨hmed0, hctr0⟩ := pet_fig1_med
    obtain ⟨hmedφ, hdegφ⟩ := isMEDDecomp_transport φ hmed0
    refine lemma3_partialTrunc_lifting petGraph pet_isCubic _ _ _ hmedφ S ?_
    intro w hwS hdeg3
    rw [hdegφ w, hctr0 (φ.symm w)] at hdeg3
    rcases hdeg3 with h0 | h1
    · have hwu : w = u := by rw [← hφ0, ← h0, φ.apply_symm_apply]
      exact huS (hwu ▸ hwS)
    · have hwv : w = v := by rw [← hφ1, ← h1, φ.apply_symm_apply]
      exact hvS (hwv ▸ hwS)

/-- Fast 15-edge bitmask vertex-cover checker for `Fin 1024`. -/
private def petEdgeList : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
   (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

private def isPetCoverMask (m : Fin 1024) : Bool :=
  petEdgeList.all (fun e => m.val.testBit e.1.val || m.val.testBit e.2.val)

private def maskToFinset10 (m : Fin 1024) : Finset (Fin 10) :=
  Finset.univ.filter (fun i : Fin 10 => m.val.testBit i.val = true)

private def finset10ToMask (S : Finset (Fin 10)) : Fin 1024 :=
  ⟨∑ i ∈ S, 2 ^ i.val, by
    have hle : ∑ i ∈ S, 2 ^ i.val ≤ ∑ i : Fin 10, 2 ^ i.val :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have htot : (∑ i : Fin 10, 2 ^ i.val) = 1023 := by decide
    omega⟩

private lemma testBit_two_pow_add_of_false {a m k : ℕ} (hm : m.testBit a = false) :
    (2 ^ a + m).testBit k = (decide (a = k) || m.testBit k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq] at hm ⊢
  have hmod0 : m / 2 ^ a % 2 = 0 := by
    by_contra hne
    have h1 : m / 2 ^ a % 2 = 1 := by omega
    simp [h1] at hm
  by_cases hlt : k < a
  · have hpow : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by rw [← Nat.pow_add]; congr 1; omega
    have heven : 2 ∣ 2 ^ (a - k) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := heven
    rw [hpow, ht, show 2 ^ k * (2 * t) + m = 2 ^ k * (2 * t) + m from rfl,
      Nat.mul_add_div (Nat.two_pow_pos k)]
    have hne : a ≠ k := by omega
    simp only [hne, decide_false, Bool.false_or]
    have : (2 * t + m / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by omega
    rw [this]
  · by_cases heq : a = k
    · subst heq
      rw [show 2 ^ a + m = 2 ^ a * 1 + m by rw [mul_one], Nat.mul_add_div (Nat.two_pow_pos a)]
      simp only [decide_true, Bool.true_or, decide_eq_true_eq]
      omega
    · have hgt : a + 1 ≤ k := by omega
      simp only [heq, decide_false, Bool.false_or]
      set q := m / 2 ^ (a + 1)
      set r := m % 2 ^ a
      have hm_eq : m = 2 ^ (a + 1) * q + r := by
        have hdiv : m / 2 ^ a = 2 * q := by
          have : q = (m / 2 ^ a) / 2 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          omega
        have hdm := Nat.div_add_mod m (2 ^ a)
        rw [hdiv] at hdm
        rw [Nat.pow_succ, mul_assoc]
        omega
      have hr : r < 2 ^ a := Nat.mod_lt m (Nat.two_pow_pos a)
      have hpow : 2 ^ k = 2 ^ (a + 1) * 2 ^ (k - (a + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv1 : (2 ^ a + m) / 2 ^ (a + 1) = q := by
        rw [hm_eq, show 2 ^ a + (2 ^ (a + 1) * q + r) = 2 ^ (a + 1) * q + (2 ^ a + r) by omega,
          Nat.mul_add_div (Nat.two_pow_pos (a + 1))]
        have hlt2 : 2 ^ a + r < 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
        rw [Nat.div_eq_of_lt hlt2, add_zero]
      have hdiv_eq : (2 ^ a + m) / 2 ^ k = m / 2 ^ k := by
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1]
      rw [hdiv_eq]

private lemma testBit_sum_pow2_gen (S : Finset (Fin 10)) :
    ∀ k : ℕ, (∑ j ∈ S, 2 ^ j.val).testBit k = decide (∃ h : k < 10, ⟨k, h⟩ ∈ S) := by
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp
  | insert a T ha ih =>
    intro k
    have hm : (∑ j ∈ T, 2 ^ j.val).testBit a.val = false := by
      rw [ih a.val]
      simp [ha]
    rw [Finset.sum_insert ha, testBit_two_pow_add_of_false hm, ih k]
    by_cases hak : a.val = k
    · subst hak
      simp only [decide_true, Bool.true_or]
      symm
      rw [decide_eq_true_eq]
      exact ⟨a.isLt, Finset.mem_insert_self a T⟩
    · simp only [hak, decide_false, Bool.false_or]
      congr 1
      apply propext
      constructor
      · rintro ⟨hk, hmem⟩; exact ⟨hk, Finset.mem_insert_of_mem hmem⟩
      · rintro ⟨hk, hmem⟩
        rcases Finset.mem_insert.mp hmem with heq | hmemT
        · exfalso; exact hak (congrArg Fin.val heq.symm)
        · exact ⟨hk, hmemT⟩

private lemma testBit_sum_pow2 (S : Finset (Fin 10)) (i : Fin 10) :
    (∑ j ∈ S, 2 ^ j.val).testBit i.val = decide (i ∈ S) := by
  rw [testBit_sum_pow2_gen S i.val]
  congr 1
  apply propext
  exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨i.isLt, hm⟩⟩

private def fin1024EquivFinset10 : Fin 1024 ≃ Finset (Fin 10) where
  toFun := maskToFinset10
  invFun := finset10ToMask
  left_inv := by
    intro m
    apply Fin.ext
    dsimp only [finset10ToMask, maskToFinset10]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_sum_pow2_gen]
    by_cases hk : k < 10
    · simp only [hk, exists_true_left, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hm : m.val.testBit k <;> simp
    · have hfalse : m.val.testBit k = false := by
        apply Nat.testBit_lt_two_pow
        have h10 : 1024 ≤ 2 ^ k := by
          have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
      rw [hfalse]
      simp [hk]
  right_inv := by
    intro S
    ext i
    simp only [maskToFinset10, finset10ToMask, Finset.mem_filter, Finset.mem_univ, true_and,
      testBit_sum_pow2, decide_eq_true_eq]

private lemma isPetCoverMask_iff (m : Fin 1024) :
    isPetCoverMask m = true ↔ petGraph.IsVertexCover (maskToFinset10 m : Set (Fin 10)) := by
  have hEdgeList : ∀ u v : Fin 10, petAdj u v = true ↔
      ((u, v) ∈ petEdgeList ∨ (v, u) ∈ petEdgeList) := by
    decide
  simp only [isPetCoverMask, List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro hall u v huv
    change petAdj u v = true at huv
    rw [hEdgeList] at huv
    rcases huv with hmem | hmem
    · have := hall (u, v) hmem
      rcases this with h1 | h2
      · left; simp [maskToFinset10, h1]
      · right; simp [maskToFinset10, h2]
    · have := hall (v, u) hmem
      rcases this with h1 | h2
      · right; simp [maskToFinset10, h1]
      · left; simp [maskToFinset10, h2]
  · intro hvc e he
    have hadj : petGraph.Adj e.1 e.2 := (hEdgeList e.1 e.2).mpr (Or.inl he)
    rcases hvc hadj with h1 | h2
    · left; simpa [maskToFinset10] using h1
    · right; simpa [maskToFinset10] using h2

private def countCovers32 (hi : Fin 32) : ℕ :=
  (List.finRange 32).countP (fun lo : Fin 32 =>
    isPetCoverMask ⟨32 * hi.val + lo.val, by omega⟩)

private lemma sum_countCovers32 :
    ((List.finRange 32).map countCovers32).sum = 76 := by
  decide

private lemma pet_cover_mask_card :
    (Finset.univ.filter (fun m : Fin 1024 => isPetCoverMask m = true)).card = 76 := by
  let S32 : Finset (Fin 32 × Fin 32) :=
    Finset.univ.filter (fun p : Fin 32 × Fin 32 =>
      isPetCoverMask ⟨32 * p.1.val + p.2.val, by omega⟩ = true)
  have hbij : (Finset.univ.filter (fun m : Fin 1024 => isPetCoverMask m = true)).card = S32.card := by
    refine Finset.card_bij
      (fun m _ => (⟨m.val / 32, by omega⟩, ⟨m.val % 32, by omega⟩)) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S32] at hm ⊢
      have heq : (⟨32 * (m.val / 32) + m.val % 32, by omega⟩ : Fin 1024) = m :=
        Fin.ext (by dsimp only; omega)
      rwa [heq]
    · intro m₁ _ m₂ _ h
      have h1 : m₁.val / 32 = m₂.val / 32 := congrArg (fun p : Fin 32 × Fin 32 => p.1.val) h
      have h2 : m₁.val % 32 = m₂.val % 32 := congrArg (fun p : Fin 32 × Fin 32 => p.2.val) h
      exact Fin.ext (by omega)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S32] at hp
      refine ⟨⟨32 * p.1.val + p.2.val, by omega⟩, by simp [hp], ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  have hS32_sum : S32.card = ∑ hi : Fin 32, countCovers32 hi := by
    have hpart : S32.card = ∑ hi : Fin 32, (S32.filter (fun p => p.1 = hi)).card := by
      rw [← Finset.card_biUnion]
      · apply congrArg Finset.card
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hp => ⟨p.1, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro p ha hb
        simp only [Finset.mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    rw [hpart]
    refine Finset.sum_congr rfl (fun hi _ => ?_)
    have hfilt : (S32.filter (fun p => p.1 = hi)).card =
        (Finset.univ.filter (fun lo : Fin 32 =>
          isPetCoverMask ⟨32 * hi.val + lo.val, by omega⟩ = true)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S32] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro lo hlo
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlo
        exact ⟨(hi, lo), by simp only [S32, Finset.mem_filter, Finset.mem_univ, hlo, and_self], rfl⟩
    rw [hfilt, countCovers32, List.countP_eq_length_filter]
    have hnodup : (List.finRange 32).Nodup := List.nodup_finRange 32
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    apply congrArg Finset.card
    ext lo
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      List.mem_finRange]
  have hsum_list : (∑ hi : Fin 32, countCovers32 hi) =
      ((List.finRange 32).map countCovers32).sum := by
    rw [← List.sum_toFinset _ (List.nodup_finRange 32)]
    apply congrArg (fun s => ∑ hi ∈ s, countCovers32 hi)
    ext hi
    simp only [Finset.mem_univ, List.mem_toFinset, List.mem_finRange]
  rw [hbij, hS32_sum, hsum_list, sum_countCovers32]

/-- Theorem 4 (Exact Enumeration): Among all `2¹⁰ = 1,024` partial truncations `Tr_S(Pet)`,
exactly `76` fail to have a MED (the vertex covers of `Pet`) and `948` admit a MED. -/
theorem theorem4_pet_counts :
    let covers := Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (¬ HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))
    let meds := Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))
    covers.card = 76 ∧ meds.card = 948 := by
  classical
  dsimp only
  have hcard_covers :
      (Finset.univ.filter (fun S : Finset (Fin 10) =>
        @decide (¬ HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))).card = 76 := by
    rw [← pet_cover_mask_card]
    refine Finset.card_bij (fun S _ => fin1024EquivFinset10.symm S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hS ⊢
      rw [isPetCoverMask_iff]
      change petGraph.IsVertexCover (fin1024EquivFinset10 (fin1024EquivFinset10.symm S) : Set (Fin 10))
      rw [fin1024EquivFinset10.apply_symm_apply]
      by_contra hnotvc
      exact hS ((theorem4_pet_partial_truncations S).mpr hnotvc)
    · intro S₁ _ S₂ _ heq
      exact fin1024EquivFinset10.symm.injective heq
    · intro m hm
      refine ⟨fin1024EquivFinset10 m, ?_, fin1024EquivFinset10.symm_apply_apply m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hm ⊢
      have hvc : petGraph.IsVertexCover (maskToFinset10 m : Set (Fin 10)) :=
        (isPetCoverMask_iff m).mp hm
      intro hmed
      exact ((theorem4_pet_partial_truncations (maskToFinset10 m)).mp hmed) hvc
  have hsum :
      (Finset.univ.filter (fun S : Finset (Fin 10) =>
        @decide (HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))).card +
      (Finset.univ.filter (fun S : Finset (Fin 10) =>
        @decide (¬ HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))).card = 1024 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin 10))))
      (p := fun S : Finset (Fin 10) => HasMED (partialTrunc petGraph S))
    have hcard_tot : (Finset.univ : Finset (Finset (Fin 10))).card = 1024 := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      decide
    have heq1 :
        Finset.univ.filter (fun S : Finset (Fin 10) =>
          @decide (HasMED (partialTrunc petGraph S)) (Classical.propDecidable _)) =
        Finset.univ.filter (fun S : Finset (Fin 10) => HasMED (partialTrunc petGraph S)) := by
      ext S; simp
    have heq2 :
        Finset.univ.filter (fun S : Finset (Fin 10) =>
          @decide (¬ HasMED (partialTrunc petGraph S)) (Classical.propDecidable _)) =
        Finset.univ.filter (fun S : Finset (Fin 10) => ¬ HasMED (partialTrunc petGraph S)) := by
      ext S; simp
    rw [heq1, heq2, hsplit, hcard_tot]
  exact ⟨hcard_covers, by omega⟩

/-! ### Theorem 2: Infinite Family of 3-Connected Cubic Counterexamples of Every Even Order `n ≥ 22` -/

private lemma mkTruncIn_ne {V : Type*} [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S)
    {p q : Fin 3} (hpq : p ≠ q) : mkTruncIn v hv p ≠ mkTruncIn v hv q := by
  intro heq
  apply hpq
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  have h3 := congrArg (cast (ite_eq_left hv)) h2
  simpa using h3

/-- Inductive invariant for Theorem 2: a 3-connected simple cubic triangle-covering non-3-edge-colorable
graph on `Fin n` that contains at least one explicit triangle. -/
private def GoodCounterexample (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n),
    haveI := Classical.decRel G.Adj
    IsCubic G ∧ Is3Connected G ∧ IsTriangleCovering G ∧
    ¬ HasProper3EdgeColoring G ∧
    ∃ a b c : Fin n, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

private lemma goodCounterexample_of_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (h3 : Is3Connected G) (htc : IsTriangleCovering G)
    (hnot3ec : ¬ HasProper3EdgeColoring G)
    (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (n : ℕ) (hcard : Fintype.card V = n) :
    GoodCounterexample n := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin n) := transportGraph e G
  let iso : G ≃g H := transportGraphIso e G
  refine ⟨H, ?_, ?_, ?_, ?_, e a, e b, e c,
    iso.map_rel_iff.mpr hab, iso.map_rel_iff.mpr hac, iso.map_rel_iff.mpr hbc⟩
  · exact (isCubic_iff_dec H _ _).mp ((isCubic_iso_iff iso).mp hcub)
  · exact (is3Connected_iso_iff iso).mp h3
  · exact (isTriangleCovering_iso_iff iso).mp htc
  · intro hcol; exact hnot3ec ((hasProper3EdgeColoring_iso_iff iso).mpr hcol)

private lemma goodCounterexample_pet_cover (S : Finset (Fin 10))
    (hsub : petMinCover ⊆ S) (n : ℕ) (hn : 10 + 2 * S.card = n) :
    GoodCounterexample n := by
  classical
  obtain ⟨_, hcub, h3, h3ec, htc, _⟩ := lemma2_partialTrunc_props petGraph pet_isCubic S
  have hvc : petGraph.IsVertexCover (S : Set (Fin 10)) := fun u v huv => by
    rcases petMinCover_isVertexCover huv with hu | hv
    · exact Or.inl (hsub hu)
    · exact Or.inr (hsub hv)
  have h1S : (1 : Fin 10) ∈ S := hsub (by decide : (1 : Fin 10) ∈ petMinCover)
  let a := mkTruncIn (1 : Fin 10) h1S 0
  let b := mkTruncIn (1 : Fin 10) h1S 1
  let c := mkTruncIn (1 : Fin 10) h1S 2
  have hab : (partialTrunc petGraph S).Adj a b := Or.inl ⟨rfl, mkTruncIn_ne h1S (by decide)⟩
  have hac : (partialTrunc petGraph S).Adj a c := Or.inl ⟨rfl, mkTruncIn_ne h1S (by decide)⟩
  have hbc : (partialTrunc petGraph S).Adj b c := Or.inl ⟨rfl, mkTruncIn_ne h1S (by decide)⟩
  have hcard : Fintype.card (TruncVert S) = n := by
    rw [card_truncVert, Fintype.card_fin]; exact hn
  exact goodCounterexample_of_iso (partialTrunc petGraph S) hcub (h3 pet_is3Connected)
    (htc hvc) (fun h => pet_not_3ec (h3ec.mp h)) a b c hab hac hbc n hcard

/-- `+6` full-triangle truncation step: truncating all three vertices of a triangle in a
3-connected simple cubic triangle-covering non-3-edge-colorable graph preserves all invariants
and adds `6` vertices. -/
private lemma goodCounterexample_step6 (n : ℕ) (hn : 5 ≤ n) (hG : GoodCounterexample n) :
    GoodCounterexample (n + 6) := by
  classical
  obtain ⟨G, hcub, h3, htc, hnot3ec, a, b, c, hab, hac, hbc⟩ := hG
  let T : Finset (Fin n) := {a, b, c}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc.ne]
  obtain ⟨_, hcub', h3', h3ec', _, _⟩ := lemma2_partialTrunc_props G hcub T
  have hmkIn_tri : ∀ (v : Fin n) (hv : v ∈ T) (i : Fin 3),
      InTriangle (partialTrunc G T) (mkTruncIn v hv i) := by
    intro v hv i
    have hpair : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨j, k, hji, hki, hjk⟩ := hpair
    exact ⟨mkTruncIn v hv j, mkTruncIn v hv k,
      Or.inl ⟨rfl, mkTruncIn_ne hv hji.symm⟩,
      Or.inl ⟨rfl, mkTruncIn_ne hv hki.symm⟩,
      Or.inl ⟨rfl, mkTruncIn_ne hv hjk⟩⟩
  have htc' : IsTriangleCovering (partialTrunc G T) := by
    intro x y hxy
    by_cases hxT : x.1 ∈ T
    · left
      rw [truncVert_eq_mkTruncIn x hxT]
      exact hmkIn_tri x.1 hxT _
    · by_cases hyT : y.1 ∈ T
      · right
        rw [truncVert_eq_mkTruncIn y hyT]
        exact hmkIn_tri y.1 hyT _
      · have hGxy : G.Adj x.1 y.1 := by
          rcases hxy with ⟨h1, hne⟩ | ⟨_, hadj, _, _⟩
          · exfalso
            apply hne
            rcases x with ⟨vx, fx⟩
            rcases y with ⟨vy, fy⟩
            dsimp only at h1 hxT hyT
            subst h1
            exact (truncVert_eq_mkTruncOut ⟨vx, fx⟩ hxT).trans
              (truncVert_eq_mkTruncOut ⟨vx, fy⟩ hyT).symm
          · exact hadj
        have hlift_tri : ∀ z : TruncVert T, (hz : z.1 ∉ T) → InTriangle G z.1 →
            InTriangle (partialTrunc G T) z := by
          intro z hz ⟨p, q, hzp, hzq, hpq⟩
          have hdisj : ∀ w : Fin n, w ∈ ({z.1, p, q} : Finset (Fin n)) → w ∉ T := by
            intro w hw hwT
            have hT_eq : ({z.1, p, q} : Finset (Fin n)) = T := by
              have hcard5 : 5 ≤ Fintype.card (Fin n) := by simpa using hn
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              have htri_eq : ∀ u₁ u₂ v₁ v₂ : Fin n,
                  G.Adj w u₁ → G.Adj w u₂ → G.Adj u₁ u₂ →
                  G.Adj w v₁ → G.Adj w v₂ → G.Adj v₁ v₂ →
                  ({w, u₁, u₂} : Finset (Fin n)) = {w, v₁, v₂} :=
                fun _ _ _ _ => lemma4b_disjoint_triangles G hcub h3 hcard5
              have hset1 : ∃ u₁ u₂, G.Adj w u₁ ∧ G.Adj w u₂ ∧ G.Adj u₁ u₂ ∧
                  ({z.1, p, q} : Finset (Fin n)) = {w, u₁, u₂} := by
                rcases hw with rfl | rfl | rfl
                · exact ⟨p, q, hzp, hzq, hpq, rfl⟩
                · exact ⟨z.1, q, hzp.symm, hpq, hzq, by ext u; simp [or_comm, or_left_comm]⟩
                · exact ⟨z.1, p, hzq.symm, hpq.symm, hzp, by ext u; simp [or_comm, or_left_comm]⟩
              have hset2 : ∃ v₁ v₂, G.Adj w v₁ ∧ G.Adj w v₂ ∧ G.Adj v₁ v₂ ∧
                  (T : Finset (Fin n)) = {w, v₁, v₂} := by
                rcases hwT with rfl | rfl | rfl
                · exact ⟨b, c, hab, hac, hbc, rfl⟩
                · exact ⟨a, c, hab.symm, hbc, hac, by ext u; simp [T, or_comm, or_left_comm]⟩
                · exact ⟨a, b, hac.symm, hbc.symm, hab, by ext u; simp [T, or_comm, or_left_comm]⟩
              obtain ⟨u₁, u₂, hu1, hu2, hu12, hs1⟩ := hset1
              obtain ⟨v₁, v₂, hv1, hv2, hv12, hs2⟩ := hset2
              rw [hs1, hs2]
              exact htri_eq u₁ u₂ v₁ v₂ hu1 hu2 hu12 hv1 hv2 hv12
            have hzT : z.1 ∈ T := (Finset.ext_iff.mp hT_eq z.1).mp (Finset.mem_insert_self z.1 {p, q})
            exact hz hzT
          have hpT : p ∉ T := hdisj p (by simp)
          have hqT : q ∉ T := hdisj q (by simp)
          rw [truncVert_eq_mkTruncOut z hz]
          refine ⟨mkTruncOut p hpT, mkTruncOut q hqT, ?_, ?_, ?_⟩
          · exact Or.inr ⟨hzp.ne, hzp, slotMatches_mkTruncOut _ _, slotMatches_mkTruncOut _ _⟩
          · exact Or.inr ⟨hzq.ne, hzq, slotMatches_mkTruncOut _ _, slotMatches_mkTruncOut _ _⟩
          · exact Or.inr ⟨hpq.ne, hpq, slotMatches_mkTruncOut _ _, slotMatches_mkTruncOut _ _⟩
        rcases htc hGxy with hx_tri | hy_tri
        · exact Or.inl (hlift_tri x hxT hx_tri)
        · exact Or.inr (hlift_tri y hyT hy_tri)
  have haT : a ∈ T := Finset.mem_insert_self a {b, c}
  have hcard : Fintype.card (TruncVert T) = n + 6 := by
    rw [card_truncVert, Fintype.card_fin, hTcard]
  exact goodCounterexample_of_iso (partialTrunc G T) hcub' (h3' h3) htc'
    (fun h => hnot3ec (h3ec'.mp h))
    (mkTruncIn a haT 0) (mkTruncIn a haT 1) (mkTruncIn a haT 2)
    (Or.inl ⟨rfl, mkTruncIn_ne haT (by decide)⟩)
    (Or.inl ⟨rfl, mkTruncIn_ne haT (by decide)⟩)
    (Or.inl ⟨rfl, mkTruncIn_ne haT (by decide)⟩)
    (n + 6) hcard

/-- Theorem 2: For every even integer `n ≥ 22`, there exists a 3-connected simple cubic
triangle-covering graph `G` on `Fin n` that admits no MED decomposition. -/
theorem theorem2_all_even_counterexamples (n : ℕ) (hn : 22 ≤ n) (heven : Even n) :
    ∃ G : SimpleGraph (Fin n),
      haveI := Classical.decRel G.Adj
      IsCubic G ∧ Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G := by
  classical
  have hgood_all : ∀ m : ℕ, GoodCounterexample (22 + 2 * m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 =>
        exact goodCounterexample_pet_cover petMinCover (Finset.Subset.refl _) 22 (by decide)
      | 1 =>
        exact goodCounterexample_pet_cover (insert 0 petMinCover)
          (Finset.subset_insert _ _) 24 (by decide)
      | 2 =>
        exact goodCounterexample_pet_cover (insert 2 (insert 0 petMinCover))
          (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)) 26 (by decide)
      | k + 3 =>
        have hstep := goodCounterexample_step6 (22 + 2 * k) (by omega) (ih k (by omega))
        have heq : 22 + 2 * k + 6 = 22 + 2 * (k + 3) := by omega
        exact heq ▸ hstep
  obtain ⟨r, hr⟩ := heven
  have hm : ∃ m : ℕ, n = 22 + 2 * m := ⟨r - 11, by omega⟩
  obtain ⟨m, rfl⟩ := hm
  obtain ⟨G, hcub, h3, htc, hnot3ec, _⟩ := hgood_all m
  refine ⟨G, hcub, h3, htc, fun hmed => ?_⟩
  exact hnot3ec ((theorem1_triangle_covering_dichotomy G hcub htc).mp hmed)

end CranstonWestMED
