import ChenZwickerEF1.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# The 8-Vertex, 12-Edge Graph `G8` (`G_8^+`)

This module defines the counterexample graph `G_8^+` (`G8`) on vertex set
`V8 = {a, b, c, u, v, la, lb, lc}` and establishes:

* Exact vertex count (`Fintype.card V8 = 8`), edge count (`G8.edgeFinset.card = 12`), and
  global connectivity (`G8.Connected`).
* Hub/leaf/arm indexing over `Fin 3` (`hub`, `leaf`, `arm`, `thirdArm`).
* Exact algebraic connectivity characterization (`isConnected_G8_iff`).
* The `S_3` arm-permutation automorphism group (`armAut : Equiv.Perm (Fin 3) → (G8 ≃g G8)`).
* The unified arm-complement matching theorem (`exists_arm_matching`) and its corollaries
  for `n = 5` Phase 1 (`hall1_dichotomy`), `n = 5` Phase 2 (`hall2_adj_pair`, `hall2_dichotomy`),
  and `n = 6` (`hall_n6_dichotomy`).
-/

namespace ChenZwickerEF1

/-- The eight vertices of `G_8^+`: hubs `a, b, c`, connectors `u, v`, and leaves `la, lb, lc`. -/
inductive V8 : Type
  | a | b | c | u | v | la | lb | lc
  deriving DecidableEq, Repr

/-- Explicit equivalence `V8 ≃ Fin 8`. -/
def v8EquivFin8 : V8 ≃ Fin 8 where
  toFun
    | .a  => ⟨0, by decide⟩
    | .b  => ⟨1, by decide⟩
    | .c  => ⟨2, by decide⟩
    | .u  => ⟨3, by decide⟩
    | .v  => ⟨4, by decide⟩
    | .la => ⟨5, by decide⟩
    | .lb => ⟨6, by decide⟩
    | .lc => ⟨7, by decide⟩
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
    | ⟨3, _⟩ => .u
    | ⟨4, _⟩ => .v
    | ⟨5, _⟩ => .la
    | ⟨6, _⟩ => .lb
    | ⟨7, _⟩ => .lc
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype V8 := Fintype.ofEquiv (Fin 8) v8EquivFin8.symm

instance : Nonempty V8 := ⟨.a⟩

theorem card_V8 : Fintype.card V8 = 8 := by
  rw [Fintype.card_congr v8EquivFin8, Fintype.card_fin]

/-- Boolean adjacency matrix of `G_8^+` (12 undirected edges). -/
def adjG8 : V8 → V8 → Bool
  | .a, .b | .b, .a | .b, .c | .c, .b | .a, .c | .c, .a => true
  | .u, .a | .a, .u | .u, .b | .b, .u | .u, .c | .c, .u => true
  | .v, .a | .a, .v | .v, .b | .b, .v | .v, .c | .c, .v => true
  | .la, .a | .a, .la | .lb, .b | .b, .lb | .lc, .c | .c, .lc => true
  | _, _ => false

/-- The 8-vertex, 12-edge graph `G_8^+`. -/
def G8 : SimpleGraph V8 where
  Adj x y := adjG8 x y = true
  symm := ⟨fun x y => by cases x <;> cases y <;> simp [adjG8]⟩
  loopless := ⟨fun x => by cases x <;> simp [adjG8]⟩

instance : DecidableRel G8.Adj := fun x y =>
  inferInstanceAs (Decidable (adjG8 x y = true))

/-- Hub vertices indexed by `Fin 3`. -/
def hub : Fin 3 → V8
  | ⟨0, _⟩ => .a
  | ⟨1, _⟩ => .b
  | ⟨2, _⟩ => .c

/-- Leaf vertices indexed by `Fin 3`. -/
def leaf : Fin 3 → V8
  | ⟨0, _⟩ => .la
  | ⟨1, _⟩ => .lb
  | ⟨2, _⟩ => .lc

/-- Arm `i` is the hub-leaf pair `{hub i, leaf i}`. -/
def arm (i : Fin 3) : Finset V8 := {hub i, leaf i}

/-- The hub triangle `H = {a, b, c}`. -/
def hubSet : Finset V8 := {.a, .b, .c}

/-- The leaf set `{la, lb, lc}`. -/
def leafSet : Finset V8 := {.la, .lb, .lc}

/-- The central connector set `{u, v}`. -/
def connSet : Finset V8 := {.u, .v}

/-- Given two distinct arm indices `i ≠ j` in `Fin 3`, return the remaining third arm index. -/
def thirdArm (i j : Fin 3) : Fin 3 :=
  if i = 0 then (if j = 1 then 2 else 1)
  else if i = 1 then (if j = 0 then 2 else 0)
  else (if j = 0 then 1 else 0)

lemma thirdArm_ne_left {i j : Fin 3} (h : i ≠ j) : thirdArm i j ≠ i := by
  fin_cases i <;> fin_cases j <;> simp_all [thirdArm]

lemma thirdArm_ne_right {i j : Fin 3} (h : i ≠ j) : thirdArm i j ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [thirdArm]

lemma eq_or_eq_or_eq_thirdArm {i j k : Fin 3} (h : i ≠ j) :
    k = i ∨ k = j ∨ k = thirdArm i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdArm]

lemma hub_injective : Function.Injective hub := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hub]

lemma leaf_injective : Function.Injective leaf := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [leaf]

lemma hub_ne_leaf (i j : Fin 3) : hub i ≠ leaf j := by
  fin_cases i <;> fin_cases j <;> decide

lemma hub_ne_u (i : Fin 3) : hub i ≠ .u := by fin_cases i <;> decide
lemma hub_ne_v (i : Fin 3) : hub i ≠ .v := by fin_cases i <;> decide
lemma leaf_ne_u (i : Fin 3) : leaf i ≠ .u := by fin_cases i <;> decide
lemma leaf_ne_v (i : Fin 3) : leaf i ≠ .v := by fin_cases i <;> decide

lemma arm_card (i : Fin 3) : (arm i).card = 2 := by
  fin_cases i <;> decide

lemma arm_disjoint {i j : Fin 3} (h : i ≠ j) : Disjoint (arm i) (arm j) := by
  fin_cases i <;> fin_cases j <;> simp_all [arm, hub, leaf]

lemma hubSet_card : hubSet.card = 3 := by decide

lemma mem_hubSet_iff {x : V8} : x ∈ hubSet ↔ ∃ i : Fin 3, x = hub i := by
  cases x
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by decide⟩
  · simp [hubSet]; intro i; fin_cases i <;> decide
  · simp [hubSet]; intro i; fin_cases i <;> decide
  · simp [hubSet]; intro i; fin_cases i <;> decide
  · simp [hubSet]; intro i; fin_cases i <;> decide
  · simp [hubSet]; intro i; fin_cases i <;> decide

lemma hub_mem_hubSet (i : Fin 3) : hub i ∈ hubSet :=
  mem_hubSet_iff.mpr ⟨i, rfl⟩

lemma adj_hub_hub {i j : Fin 3} (h : i ≠ j) : G8.Adj (hub i) (hub j) := by
  fin_cases i <;> fin_cases j <;> simp_all [G8, adjG8, hub]

lemma adj_hub_leaf (i : Fin 3) : G8.Adj (hub i) (leaf i) := by
  fin_cases i <;> decide

lemma adj_leaf_hub (i : Fin 3) : G8.Adj (leaf i) (hub i) :=
  (adj_hub_leaf i).symm

lemma adj_u_hub (i : Fin 3) : G8.Adj .u (hub i) := by
  fin_cases i <;> decide

lemma adj_v_hub (i : Fin 3) : G8.Adj .v (hub i) := by
  fin_cases i <;> decide

lemma adj_hub_u (i : Fin 3) : G8.Adj (hub i) .u := (adj_u_hub i).symm
lemma adj_hub_v (i : Fin 3) : G8.Adj (hub i) .v := (adj_v_hub i).symm

lemma adj_leaf_iff (i : Fin 3) (x : V8) : G8.Adj (leaf i) x ↔ x = hub i := by
  fin_cases i <;> cases x <;> decide

lemma not_adj_outside_hubSet {x y : V8} (hx : x ∉ hubSet) (hy : y ∉ hubSet) :
    ¬ G8.Adj x y := by
  cases x <;> cases y <;> simp_all [G8, adjG8, hubSet]

/-- Exact edge count of `G_8^+`: 12 edges. -/
theorem card_edgeFinset_G8 : G8.edgeFinset.card = 12 := by
  have hdeg : ∑ x : V8, G8.degree x = 2 * G8.edgeFinset.card :=
    G8.sum_degrees_eq_twice_card_edges
  have hsum : ∑ x : V8, G8.degree x = 24 := by decide
  omega

/-- Global connectivity of `G_8^+`. -/
theorem G8_connected : G8.Connected := by
  refine ⟨fun x y => ?_⟩
  have hto_a : ∀ z : V8, G8.Reachable z V8.a := by
    intro z
    cases z with
    | a => exact SimpleGraph.Reachable.refl V8.a
    | b => exact SimpleGraph.Adj.reachable (by decide : G8.Adj .b .a)
    | c => exact SimpleGraph.Adj.reachable (by decide : G8.Adj .c .a)
    | u => exact SimpleGraph.Adj.reachable (by decide : G8.Adj .u .a)
    | v => exact SimpleGraph.Adj.reachable (by decide : G8.Adj .v .a)
    | la => exact SimpleGraph.Adj.reachable (by decide : G8.Adj .la .a)
    | lb =>
      exact (SimpleGraph.Adj.reachable (by decide : G8.Adj .lb .b)).trans
        (SimpleGraph.Adj.reachable (by decide : G8.Adj .b .a))
    | lc =>
      exact (SimpleGraph.Adj.reachable (by decide : G8.Adj .lc .c)).trans
        (SimpleGraph.Adj.reachable (by decide : G8.Adj .c .a))
  exact (hto_a x).trans (hto_a y).symm

/-- Exact algebraic characterization of connected subsets of `G_8^+`:
a subset `S` is connected iff `|S| ≤ 1`, or `S` meets the hub triangle `{a, b, c}` and
contains the hub of every leaf in `S`. -/
theorem isConnected_G8_iff (S : Finset V8) :
    IsConnected G8 S ↔
      S.card ≤ 1 ∨
      ((S ∩ hubSet).Nonempty ∧
       (V8.la ∈ S → V8.a ∈ S) ∧
       (V8.lb ∈ S → V8.b ∈ S) ∧
       (V8.lc ∈ S → V8.c ∈ S)) := by
  constructor
  · intro hconn
    by_cases hle : S.card ≤ 1
    · exact Or.inl hle
    · right
      have hge2 : 1 < S.card := by omega
      have hhub : (S ∩ hubSet).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hge2
        obtain ⟨z, hz, hadj⟩ := hconn.exists_adj_of_ne hx hy hne
        have hxH : x ∉ hubSet := fun h => by
          have : x ∈ S ∩ hubSet := Finset.mem_inter.mpr ⟨hx, h⟩
          simp [hempty] at this
        have hzH : z ∉ hubSet := fun h => by
          have : z ∈ S ∩ hubSet := Finset.mem_inter.mpr ⟨hz, h⟩
          simp [hempty] at this
        exact not_adj_outside_hubSet hxH hzH hadj
      have hleaf : ∀ i : Fin 3, leaf i ∈ S → hub i ∈ S := by
        intro i hli
        obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hge2
        have hex : ∃ w ∈ S, leaf i ≠ w := by
          by_cases h1 : leaf i = x
          · exact ⟨y, hy, h1 ▸ hne⟩
          · exact ⟨x, hx, h1⟩
        obtain ⟨w, hw, hne'⟩ := hex
        obtain ⟨z, hz, hadj⟩ := hconn.exists_adj_of_ne hli hw hne'
        have hz_eq : z = hub i := (adj_leaf_iff i z).mp hadj
        exact hz_eq ▸ hz
      exact ⟨hhub, hleaf 0, hleaf 1, hleaf 2⟩
  · rintro (hle | ⟨⟨h₀, hh₀⟩, hla, hlb, hlc⟩)
    · exact isConnected_of_card_le_one G8 hle
    · have hh₀S : h₀ ∈ S := (Finset.mem_inter.mp hh₀).1
      have hh₀H : h₀ ∈ hubSet := (Finset.mem_inter.mp hh₀).2
      have hreach_h₀ : ∀ (x : (S : Set V8)),
          (G8.induce (S : Set V8)).Reachable x ⟨h₀, hh₀S⟩ := by
        intro ⟨x, hx⟩
        have hstep_hub : ∀ (h : V8) (hh : h ∈ S), h ∈ hubSet →
            (G8.induce (S : Set V8)).Reachable ⟨h, hh⟩ ⟨h₀, hh₀S⟩ := by
          intro h hh hH
          by_cases heq : h = h₀
          · subst heq; exact SimpleGraph.Reachable.refl _
          · have hadj : G8.Adj h h₀ := by
              obtain ⟨i, rfl⟩ := mem_hubSet_iff.mp hH
              obtain ⟨j, rfl⟩ := mem_hubSet_iff.mp hh₀H
              exact adj_hub_hub fun hij => heq (congrArg hub hij)
            have hind : (G8.induce (S : Set V8)).Adj ⟨h, hh⟩ ⟨h₀, hh₀S⟩ := hadj
            exact hind.reachable
        cases x with
        | a => exact hstep_hub .a hx (by decide)
        | b => exact hstep_hub .b hx (by decide)
        | c => exact hstep_hub .c hx (by decide)
        | u =>
          have hadj : G8.Adj .u h₀ := by
            obtain ⟨j, rfl⟩ := mem_hubSet_iff.mp hh₀H
            exact adj_u_hub j
          have hind : (G8.induce (S : Set V8)).Adj ⟨.u, hx⟩ ⟨h₀, hh₀S⟩ := hadj
          exact hind.reachable
        | v =>
          have hadj : G8.Adj .v h₀ := by
            obtain ⟨j, rfl⟩ := mem_hubSet_iff.mp hh₀H
            exact adj_v_hub j
          have hind : (G8.induce (S : Set V8)).Adj ⟨.v, hx⟩ ⟨h₀, hh₀S⟩ := hadj
          exact hind.reachable
        | la =>
          have haS : V8.a ∈ S := hla hx
          have hadj : G8.Adj .la .a := by decide
          have hind : (G8.induce (S : Set V8)).Adj ⟨.la, hx⟩ ⟨.a, haS⟩ := hadj
          exact hind.reachable.trans (hstep_hub .a haS (by decide))
        | lb =>
          have hbS : V8.b ∈ S := hlb hx
          have hadj : G8.Adj .lb .b := by decide
          have hind : (G8.induce (S : Set V8)).Adj ⟨.lb, hx⟩ ⟨.b, hbS⟩ := hadj
          exact hind.reachable.trans (hstep_hub .b hbS (by decide))
        | lc =>
          have hcS : V8.c ∈ S := hlc hx
          have hadj : G8.Adj .lc .c := by decide
          have hind : (G8.induce (S : Set V8)).Adj ⟨.lc, hx⟩ ⟨.c, hcS⟩ := hadj
          exact hind.reachable.trans (hstep_hub .c hcS (by decide))
      intro x y
      exact (hreach_h₀ x).trans (hreach_h₀ y).symm

lemma card_le_one_of_disjoint_hubSet {S : Finset V8}
    (hconn : IsConnected G8 S) (hdisj : Disjoint S hubSet) : S.card ≤ 1 := by
  rcases (isConnected_G8_iff S).mp hconn with hle | ⟨⟨x, hx⟩, _⟩
  · exact hle
  · exfalso
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hdisj hx.1 hx.2

lemma isConnected_G8_of_hub {S : Finset V8} {i : Fin 3}
    (hi : hub i ∈ S)
    (hla : V8.la ∈ S → V8.a ∈ S)
    (hlb : V8.lb ∈ S → V8.b ∈ S)
    (hlc : V8.lc ∈ S → V8.c ∈ S) :
    IsConnected G8 S := by
  rw [isConnected_G8_iff]
  right
  exact ⟨⟨hub i, Finset.mem_inter.mpr ⟨hi, hub_mem_hubSet i⟩⟩, hla, hlb, hlc⟩

lemma isConnected_arm (i : Fin 3) : IsConnected G8 (arm i) :=
  isConnected_pair_of_adj (adj_hub_leaf i)

lemma isOuter_arm_hub (i : Fin 3) : IsOuter G8 (arm i) (hub i) := by
  refine ⟨by simp [arm], ?_⟩
  have herase : (arm i).erase (hub i) = {leaf i} := by
    fin_cases i <;> decide
  rw [herase]
  exact isConnected_singleton G8 (leaf i)

lemma isOuter_arm_leaf (i : Fin 3) : IsOuter G8 (arm i) (leaf i) := by
  refine ⟨by simp [arm], ?_⟩
  have herase : (arm i).erase (leaf i) = {hub i} := by
    fin_cases i <;> decide
  rw [herase]
  exact isConnected_singleton G8 (hub i)

/-- The `S_3` arm-permutation action on `V8`, fixing `u` and `v`. -/
def armPerm (σ : Equiv.Perm (Fin 3)) : V8 → V8
  | .a  => hub (σ 0)
  | .b  => hub (σ 1)
  | .c  => hub (σ 2)
  | .u  => .u
  | .v  => .v
  | .la => leaf (σ 0)
  | .lb => leaf (σ 1)
  | .lc => leaf (σ 2)

lemma armPerm_hub (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    armPerm σ (hub i) = hub (σ i) := by
  fin_cases i <;> rfl

lemma armPerm_leaf (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    armPerm σ (leaf i) = leaf (σ i) := by
  fin_cases i <;> rfl

lemma armPerm_comp (σ τ : Equiv.Perm (Fin 3)) (x : V8) :
    armPerm σ (armPerm τ x) = armPerm (σ * τ) x := by
  cases x with
  | a => exact armPerm_hub σ (τ 0)
  | b => exact armPerm_hub σ (τ 1)
  | c => exact armPerm_hub σ (τ 2)
  | u => rfl
  | v => rfl
  | la => exact armPerm_leaf σ (τ 0)
  | lb => exact armPerm_leaf σ (τ 1)
  | lc => exact armPerm_leaf σ (τ 2)

lemma armPerm_one (x : V8) : armPerm 1 x = x := by
  cases x <;> rfl

/-- Graph automorphism of `G_8^+` permuting the three arms according to `σ ∈ S_3`. -/
def armAut (σ : Equiv.Perm (Fin 3)) : G8 ≃g G8 where
  toFun := armPerm σ
  invFun := armPerm σ⁻¹
  left_inv x := by rw [armPerm_comp, inv_mul_cancel, armPerm_one]
  right_inv x := by rw [armPerm_comp, mul_inv_cancel, armPerm_one]
  map_rel_iff' := by
    intro x y
    have hcase : ∀ p q : V8, G8.Adj (armPerm σ p) (armPerm σ q) ↔ G8.Adj p q := by
      intro p q
      cases p <;> cases q <;>
        simp only [armPerm]
      all_goals
        first
        | exact ⟨fun h => absurd h (G8.loopless.irrefl _), fun h => absurd h (G8.loopless.irrefl _)⟩
        | exact ⟨fun _ => by decide, fun _ => adj_hub_hub (by intro h; exact absurd (σ.injective h) (by decide))⟩
        | exact ⟨fun _ => by decide, fun _ => adj_hub_u _⟩
        | exact ⟨fun _ => by decide, fun _ => adj_u_hub _⟩
        | exact ⟨fun _ => by decide, fun _ => adj_hub_v _⟩
        | exact ⟨fun _ => by decide, fun _ => adj_v_hub _⟩
        | exact ⟨fun _ => by decide, fun _ => adj_hub_leaf _⟩
        | exact ⟨fun _ => by decide, fun _ => adj_leaf_hub _⟩
        | exact ⟨fun h => by
            exfalso
            have h1 := (adj_leaf_iff _ _).mp h
            exact absurd (σ.injective (hub_injective h1.symm)) (by decide),
          fun h => by exfalso; exact absurd h (by decide)⟩
        | exact ⟨fun h => by
            exfalso
            have h1 := (adj_leaf_iff _ _).mp h.symm
            exact absurd (σ.injective (hub_injective h1.symm)) (by decide),
          fun h => by exfalso; exact absurd h (by decide)⟩
        | exact ⟨fun h => by
            exfalso
            have h1 := (adj_leaf_iff _ _).mp h
            exact absurd h1 (by first | exact (hub_ne_u _).symm | exact (hub_ne_v _).symm | exact (hub_ne_leaf _ _).symm),
          fun h => by exfalso; exact absurd h (by decide)⟩
        | exact ⟨fun h => by
            exfalso
            have h1 := (adj_leaf_iff _ _).mp h.symm
            exact absurd h1 (by first | exact (hub_ne_u _).symm | exact (hub_ne_v _).symm),
          fun h => by exfalso; exact absurd h (by decide)⟩
    exact hcase x y

lemma armAut_hub (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    armAut σ (hub i) = hub (σ i) := armPerm_hub σ i

lemma armAut_leaf (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    armAut σ (leaf i) = leaf (σ i) := armPerm_leaf σ i

lemma armAut_u (σ : Equiv.Perm (Fin 3)) : armAut σ .u = .u := rfl
lemma armAut_v (σ : Equiv.Perm (Fin 3)) : armAut σ .v = .v := rfl

lemma armAut_arm (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (arm i).map (armAut σ).toEquiv.toEmbedding = arm (σ i) := by
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, arm,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩
    · exact Or.inl (armAut_hub σ i)
    · exact Or.inr (armAut_leaf σ i)
  · rintro (rfl | rfl)
    · exact ⟨hub i, Or.inl rfl, armAut_hub σ i⟩
    · exact ⟨leaf i, Or.inr rfl, armAut_leaf σ i⟩

/-!
## Unified Arm-Complement Matching Theorem

For any subset `I ⊆ Fin 3` of allowed arms, let `V_I := connSet ∪ ⋃ i ∈ I, arm i`.
If `R ⊆ V_I` satisfies `|R| ≤ |I|` and `R` contains no complete arm `arm i` (`i ∈ I`),
then there is an explicit injective matching `f` mapping every `r ∈ R` to an adjacent
vertex `f r ∈ V_I \ R`:
* `hub i ↦ leaf i`
* `leaf i ↦ hub i`
* `u, v ↦ hub j` for distinct arms `j ∈ I` disjoint from `R`.

This single 40-line structural theorem immediately yields:
* Lemma 5.2 (`n = 5` Phase 1 Hall dichotomy: `I = univ`, `|R| = 3`)
* Lemma 5.3(b) (`n = 5` Phase 2 Hall dichotomy: `I = univ.erase h₁`, `|R| = 2`)
* `n = 6` Hall dichotomy (`I = univ`, `|R| = 2`)
-/

/-- The allowed vertex set `V_I = {u, v} ∪ ⋃ i ∈ I, arm i` for a set of arms `I ⊆ Fin 3`. -/
def armRegion (I : Finset (Fin 3)) : Finset V8 :=
  connSet ∪ I.biUnion arm

lemma mem_armRegion_iff (I : Finset (Fin 3)) (x : V8) :
    x ∈ armRegion I ↔ x = .u ∨ x = .v ∨ ∃ i ∈ I, x ∈ arm i := by
  simp [armRegion, connSet]

lemma armRegion_univ : armRegion Finset.univ = Finset.univ := by
  ext x
  simp only [mem_armRegion_iff, Finset.mem_univ, true_and, iff_true]
  cases x with
  | u => exact Or.inl rfl
  | v => exact Or.inr (Or.inl rfl)
  | a => exact Or.inr (Or.inr ⟨0, by decide⟩)
  | b => exact Or.inr (Or.inr ⟨1, by decide⟩)
  | c => exact Or.inr (Or.inr ⟨2, by decide⟩)
  | la => exact Or.inr (Or.inr ⟨0, by decide⟩)
  | lb => exact Or.inr (Or.inr ⟨1, by decide⟩)
  | lc => exact Or.inr (Or.inr ⟨2, by decide⟩)

lemma armRegion_erase (h₁ : Fin 3) :
    armRegion (Finset.univ.erase h₁) = Finset.univ \ arm h₁ := by
  ext x
  fin_cases h₁ <;> cases x <;> decide

/-- Unified Arm-Complement Matching Theorem on `G_8^+`. -/
theorem exists_arm_matching (I : Finset (Fin 3)) (R : Finset V8)
    (hRsub : R ⊆ armRegion I) (hRcard : R.card ≤ I.card)
    (hnoArm : ∀ i ∈ I, ¬ arm i ⊆ R) :
    ∃ f : V8 → V8,
      (∀ r ∈ R, f r ∈ armRegion I ∧ f r ∉ R ∧ G8.Adj r (f r)) ∧
      Set.InjOn f (R : Set V8) := by
  let A_hit : Finset (Fin 3) := I.filter fun i => (R ∩ arm i).Nonempty
  let A_free : Finset (Fin 3) := I.filter fun i => Disjoint (arm i) R
  have hpartI : A_hit.card + A_free.card = I.card := by
    have hdisj : Disjoint A_hit A_free := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      rcases h1 with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp h2 hx.2 hx.1
    have hunion : A_hit ∪ A_free = I := by
      ext i
      simp only [A_hit, A_free, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        by_cases hne : (R ∩ arm i).Nonempty
        · exact Or.inl ⟨hi, hne⟩
        · right
          refine ⟨hi, ?_⟩
          rw [Finset.disjoint_right]
          intro x hxR hxA
          exact hne ⟨x, Finset.mem_inter.mpr ⟨hxR, hxA⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Count `R \ connSet` via `A_hit`
  have hR_nonconn_eq : R \ connSet = A_hit.biUnion (fun i => R ∩ arm i) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter, A_hit, Finset.mem_filter]
    constructor
    · rintro ⟨hxR, hxC⟩
      rcases (mem_armRegion_iff I x).mp (hRsub hxR) with rfl | rfl | ⟨i, hiI, hxi⟩
      · exact absurd (by decide : V8.u ∈ connSet) hxC
      · exact absurd (by decide : V8.v ∈ connSet) hxC
      · exact ⟨i, ⟨hiI, ⟨x, Finset.mem_inter.mpr ⟨hxR, hxi⟩⟩⟩, hxR, hxi⟩
    · rintro ⟨i, ⟨_, _⟩, hxR, hxi⟩
      refine ⟨hxR, ?_⟩
      intro hxC
      have hxC' : x = .u ∨ x = .v := by simpa [connSet] using hxC
      have hxi' : x = hub i ∨ x = leaf i := by simpa [arm] using hxi
      rcases hxC' with rfl | rfl <;> rcases hxi' with h | h
      · exact hub_ne_u i h.symm
      · exact leaf_ne_u i h.symm
      · exact hub_ne_v i h.symm
      · exact leaf_ne_v i h.symm
  have hcard_inter_one : ∀ i ∈ A_hit, (R ∩ arm i).card = 1 := by
    intro i hi
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hne : (R ∩ arm i).Nonempty := (Finset.mem_filter.mp hi).2
    have hlt2 : (R ∩ arm i).card < 2 := by
      have hle2 : (R ∩ arm i).card ≤ (arm i).card := Finset.card_le_card Finset.inter_subset_right
      rw [arm_card i] at hle2
      by_contra hge2
      have heq2 : (R ∩ arm i).card = (arm i).card := by rw [arm_card i]; omega
      have hsub : arm i ⊆ R ∩ arm i := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega) |>.symm.subset
      exact hnoArm i hiI (hsub.trans Finset.inter_subset_left)
    have hpos : 0 < (R ∩ arm i).card := Finset.card_pos.mpr hne
    omega
  have hcard_nonconn : (R \ connSet).card = A_hit.card := by
    rw [hR_nonconn_eq, Finset.card_biUnion]
    · calc
        ∑ i ∈ A_hit, (R ∩ arm i).card = ∑ _i ∈ A_hit, 1 := Finset.sum_congr rfl hcard_inter_one
        _ = A_hit.card := by simp
    · intro i _ j _ hij
      exact (arm_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard_R : R.card = (R ∩ connSet).card + (R \ connSet).card := by
    have := Finset.card_sdiff_add_card_inter R connSet
    omega
  have hconn_le_free : (R ∩ connSet).card ≤ A_free.card := by omega
  -- Extract injective assignment `g : V8 → Fin 3` for `R ∩ connSet` into `A_free`
  have hex_g : ∃ g : V8 → Fin 3,
      (∀ w ∈ R ∩ connSet, g w ∈ A_free) ∧
      Set.InjOn g ((R ∩ connSet : Finset V8) : Set V8) := by
    by_cases hu : V8.u ∈ R
    · by_cases hv : V8.v ∈ R
      · have h2 : 2 ≤ A_free.card := by
          have hsub : ({V8.u, V8.v} : Finset V8) ⊆ R ∩ connSet := by
            intro x hx
            rcases (by simpa using hx : x = .u ∨ x = .v) with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hu, by decide⟩
            · exact Finset.mem_inter.mpr ⟨hv, by decide⟩
          have hc : ({V8.u, V8.v} : Finset V8).card = 2 := by decide
          have := Finset.card_le_card hsub
          omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A_free.card)
        refine ⟨fun w => if w = .u then j₁ else j₂, ?_, ?_⟩
        · intro w hw
          have hwC : w = .u ∨ w = .v := by simpa [connSet] using (Finset.mem_inter.mp hw).2
          rcases hwC with rfl | rfl
          · simpa using hj₁
          · simpa using hj₂
        · intro x hx y hy hxy
          have hxC : x = .u ∨ x = .v := by simpa [connSet] using (Finset.mem_inter.mp hx).2
          have hyC : y = .u ∨ y = .v := by simpa [connSet] using (Finset.mem_inter.mp hy).2
          rcases hxC with rfl | rfl <;> rcases hyC with rfl | rfl
          · rfl
          · exfalso; exact hne (by simpa using hxy)
          · exfalso; exact hne (by simpa using hxy.symm)
          · rfl
      · have h1 : 1 ≤ A_free.card := by
          have hu' : V8.u ∈ R ∩ connSet := Finset.mem_inter.mpr ⟨hu, by decide⟩
          have := Finset.card_pos.mpr ⟨V8.u, hu'⟩
          omega
        obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < A_free.card)
        refine ⟨fun _ => j₁, fun _ _ => hj₁, ?_⟩
        intro x hx y hy _
        have hxR := (Finset.mem_inter.mp hx).1
        have hyR := (Finset.mem_inter.mp hy).1
        have hxC : x = .u ∨ x = .v := by simpa [connSet] using (Finset.mem_inter.mp hx).2
        have hyC : y = .u ∨ y = .v := by simpa [connSet] using (Finset.mem_inter.mp hy).2
        rcases hxC with rfl | rfl
        · rcases hyC with rfl | rfl
          · rfl
          · exact absurd hyR hv
        · exact absurd hxR hv
    · by_cases hv : V8.v ∈ R
      · have h1 : 1 ≤ A_free.card := by
          have hv' : V8.v ∈ R ∩ connSet := Finset.mem_inter.mpr ⟨hv, by decide⟩
          have := Finset.card_pos.mpr ⟨V8.v, hv'⟩
          omega
        obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < A_free.card)
        refine ⟨fun _ => j₁, fun _ _ => hj₁, ?_⟩
        intro x hx y hy _
        have hxR := (Finset.mem_inter.mp hx).1
        have hyR := (Finset.mem_inter.mp hy).1
        have hxC : x = .u ∨ x = .v := by simpa [connSet] using (Finset.mem_inter.mp hx).2
        have hyC : y = .u ∨ y = .v := by simpa [connSet] using (Finset.mem_inter.mp hy).2
        rcases hxC with rfl | rfl
        · exact absurd hxR hu
        · rcases hyC with rfl | rfl
          · exact absurd hyR hu
          · rfl
      · refine ⟨fun _ => 0, ?_, ?_⟩
        · intro w hw
          exfalso
          have hwR := (Finset.mem_inter.mp hw).1
          have hwC : w = .u ∨ w = .v := by simpa [connSet] using (Finset.mem_inter.mp hw).2
          rcases hwC with rfl | rfl <;> contradiction
        · intro x hx
          exfalso
          have hxR := (Finset.mem_inter.mp hx).1
          have hxC : x = .u ∨ x = .v := by simpa [connSet] using (Finset.mem_inter.mp hx).2
          rcases hxC with rfl | rfl <;> contradiction
  obtain ⟨g, hg_mem, hg_inj⟩ := hex_g
  -- Define the matching function `f : V8 → V8`
  let f : V8 → V8 := fun r =>
    match r with
    | .a => .la
    | .b => .lb
    | .c => .lc
    | .la => .a
    | .lb => .b
    | .lc => .c
    | .u => hub (g .u)
    | .v => hub (g .v)
  -- Helper: arm-membership for `hub` and `leaf` in `R`
  have hhub_in_I : ∀ i : Fin 3, hub i ∈ R → i ∈ I := by
    intro i hiR
    rcases (mem_armRegion_iff I (hub i)).mp (hRsub hiR) with h | h | ⟨j, hjI, hmem⟩
    · exact absurd h (hub_ne_u i)
    · exact absurd h (hub_ne_v i)
    · have hij : i = j := by
        rcases (by simpa [arm] using hmem : hub i = hub j ∨ hub i = leaf j) with h1 | h2
        · exact hub_injective h1
        · exact absurd h2 (hub_ne_leaf i j)
      exact hij ▸ hjI
  have hleaf_in_I : ∀ i : Fin 3, leaf i ∈ R → i ∈ I := by
    intro i hiR
    rcases (mem_armRegion_iff I (leaf i)).mp (hRsub hiR) with h | h | ⟨j, hjI, hmem⟩
    · exact absurd h (leaf_ne_u i)
    · exact absurd h (leaf_ne_v i)
    · have hij : i = j := by
        rcases (by simpa [arm] using hmem : leaf i = hub j ∨ leaf i = leaf j) with h1 | h2
        · exact absurd h1.symm (hub_ne_leaf j i)
        · exact leaf_injective h2
      exact hij ▸ hjI
  have hleaf_not_R : ∀ i : Fin 3, hub i ∈ R → leaf i ∉ R := by
    intro i hiR hlR
    apply hnoArm i (hhub_in_I i hiR)
    intro z hz
    rcases (by simpa [arm] using hz : z = hub i ∨ z = leaf i) with rfl | rfl
    · exact hiR
    · exact hlR
  have hhub_not_R : ∀ i : Fin 3, leaf i ∈ R → hub i ∉ R := by
    intro i hlR hiR
    exact hleaf_not_R i hiR hlR
  refine ⟨f, ?_, ?_⟩
  · intro r hr
    cases r with
    | a =>
      have h0I : (0 : Fin 3) ∈ I := hhub_in_I 0 hr
      exact ⟨(mem_armRegion_iff I .la).mpr (Or.inr (Or.inr ⟨0, h0I, by decide⟩)),
        hleaf_not_R 0 hr, adj_hub_leaf 0⟩
    | b =>
      have h1I : (1 : Fin 3) ∈ I := hhub_in_I 1 hr
      exact ⟨(mem_armRegion_iff I .lb).mpr (Or.inr (Or.inr ⟨1, h1I, by decide⟩)),
        hleaf_not_R 1 hr, adj_hub_leaf 1⟩
    | c =>
      have h2I : (2 : Fin 3) ∈ I := hhub_in_I 2 hr
      exact ⟨(mem_armRegion_iff I .lc).mpr (Or.inr (Or.inr ⟨2, h2I, by decide⟩)),
        hleaf_not_R 2 hr, adj_hub_leaf 2⟩
    | la =>
      have h0I : (0 : Fin 3) ∈ I := hleaf_in_I 0 hr
      exact ⟨(mem_armRegion_iff I .a).mpr (Or.inr (Or.inr ⟨0, h0I, by decide⟩)),
        hhub_not_R 0 hr, adj_leaf_hub 0⟩
    | lb =>
      have h1I : (1 : Fin 3) ∈ I := hleaf_in_I 1 hr
      exact ⟨(mem_armRegion_iff I .b).mpr (Or.inr (Or.inr ⟨1, h1I, by decide⟩)),
        hhub_not_R 1 hr, adj_leaf_hub 1⟩
    | lc =>
      have h2I : (2 : Fin 3) ∈ I := hleaf_in_I 2 hr
      exact ⟨(mem_armRegion_iff I .c).mpr (Or.inr (Or.inr ⟨2, h2I, by decide⟩)),
        hhub_not_R 2 hr, adj_leaf_hub 2⟩
    | u =>
      have huC : V8.u ∈ R ∩ connSet := Finset.mem_inter.mpr ⟨hr, by decide⟩
      have hgu : g .u ∈ A_free := hg_mem .u huC
      have hguI : g .u ∈ I := (Finset.mem_filter.mp hgu).1
      have hguD : Disjoint (arm (g .u)) R := (Finset.mem_filter.mp hgu).2
      refine ⟨(mem_armRegion_iff I (hub (g .u))).mpr (Or.inr (Or.inr ⟨g .u, hguI, by simp [arm]⟩)),
        ?_, adj_u_hub (g .u)⟩
      exact Finset.disjoint_left.mp hguD (by simp [f, arm])
    | v =>
      have hvC : V8.v ∈ R ∩ connSet := Finset.mem_inter.mpr ⟨hr, by decide⟩
      have hgv : g .v ∈ A_free := hg_mem .v hvC
      have hgvI : g .v ∈ I := (Finset.mem_filter.mp hgv).1
      have hgvD : Disjoint (arm (g .v)) R := (Finset.mem_filter.mp hgv).2
      refine ⟨(mem_armRegion_iff I (hub (g .v))).mpr (Or.inr (Or.inr ⟨g .v, hgvI, by simp [arm]⟩)),
        ?_, adj_v_hub (g .v)⟩
      exact Finset.disjoint_left.mp hgvD (by simp [f, arm])
  · intro x hx y hy hxy
    have hnot_free : ∀ (i : Fin 3) (w : V8), leaf i ∈ R → w ∈ R ∩ connSet → hub i ≠ hub (g w) := by
      intro i w hli hwC heq
      have hig : i = g w := hub_injective heq
      have hgwD : Disjoint (arm (g w)) R := (Finset.mem_filter.mp (hg_mem w hwC)).2
      exact Finset.disjoint_left.mp hgwD (by rw [← hig]; simp [arm]) hli
    have hne_la : ∀ i : Fin 3, V8.la ≠ hub i := fun i => (hub_ne_leaf i 0).symm
    have hne_lb : ∀ i : Fin 3, V8.lb ≠ hub i := fun i => (hub_ne_leaf i 1).symm
    have hne_lc : ∀ i : Fin 3, V8.lc ≠ hub i := fun i => (hub_ne_leaf i 2).symm
    cases x <;> cases y <;> simp only [f] at hxy
    all_goals
      first
      | rfl
      | (exfalso; exact absurd hxy (by decide))
      | (exfalso; exact hne_la _ hxy)
      | (exfalso; exact hne_lb _ hxy)
      | (exfalso; exact hne_lc _ hxy)
      | (exfalso; exact hne_la _ hxy.symm)
      | (exfalso; exact hne_lb _ hxy.symm)
      | (exfalso; exact hne_lc _ hxy.symm)
      | (exact hg_inj (Finset.mem_inter.mpr ⟨hx, by decide⟩)
          (Finset.mem_inter.mpr ⟨hy, by decide⟩) (hub_injective hxy))
      | (exfalso; exact hnot_free 0 _ hx (Finset.mem_inter.mpr ⟨hy, by decide⟩) hxy)
      | (exfalso; exact hnot_free 1 _ hx (Finset.mem_inter.mpr ⟨hy, by decide⟩) hxy)
      | (exfalso; exact hnot_free 2 _ hx (Finset.mem_inter.mpr ⟨hy, by decide⟩) hxy)
      | (exfalso; exact hnot_free 0 _ hy (Finset.mem_inter.mpr ⟨hx, by decide⟩) hxy.symm)
      | (exfalso; exact hnot_free 1 _ hy (Finset.mem_inter.mpr ⟨hx, by decide⟩) hxy.symm)
      | (exfalso; exact hnot_free 2 _ hy (Finset.mem_inter.mpr ⟨hx, by decide⟩) hxy.symm)

/-- Phase 1 Hall dichotomy on `G_8^+` (paper Lemma 5.2): any 3-subset `R` of `V8` either
admits an injective matching into `V8 \ R` or contains a complete arm `arm h`. -/
theorem hall1_dichotomy (R : Finset V8) (hR : R.card = 3) :
    (∃ f : V8 → V8,
      (∀ r ∈ R, f r ∉ R ∧ G8.Adj r (f r)) ∧
      Set.InjOn f (R : Set V8)) ∨
    (∃ h : Fin 3, arm h ⊆ R) := by
  by_cases harm : ∃ h : Fin 3, arm h ⊆ R
  · exact Or.inr harm
  · left
    push Not at harm
    have hsub : R ⊆ armRegion Finset.univ := by rw [armRegion_univ]; exact Finset.subset_univ R
    obtain ⟨f, hf, hinj⟩ := exists_arm_matching Finset.univ R hsub (by simp [hR]) (fun i _ => harm i)
    exact ⟨f, fun r hr => ⟨(hf r hr).2.1, (hf r hr).2.2⟩, hinj⟩

/-- Phase 2 adjacency pair lemma (paper Lemma 5.3(a)): for any arm `arm h₁` and any vertex
`z₂ ∈ V8 \ arm h₁`, there exist two distinct vertices `x, y ∈ (V8 \ arm h₁) \ {z₂}` such that
`G8.Adj x z₂` and `G8.Adj y (hub h₁)`. -/
theorem hall2_adj_pair (h₁ : Fin 3) (z₂ : V8) (hz₂ : z₂ ∉ arm h₁) :
    ∃ x y : V8,
      x ∉ arm h₁ ∧ y ∉ arm h₁ ∧ x ≠ z₂ ∧ y ≠ z₂ ∧ x ≠ y ∧
      G8.Adj x z₂ ∧ G8.Adj y (hub h₁) := by
  fin_cases h₁ <;> cases z₂
  all_goals first
    | (exfalso; exact hz₂ (by decide))
    | exact ⟨.b, .c, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.c, .b, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.a, .c, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.c, .a, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.a, .b, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.b, .a, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.u, .c, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.u, .b, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨.u, .a, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Phase 2 Hall dichotomy on `G_8^+` (paper Lemma 5.3(b)): for any arm `arm h₁` and any
2-subset `R₂ ⊆ V8 \ arm h₁`, either `R₂` admits an injective matching into `(V8 \ arm h₁) \ R₂`,
or `R₂ = arm h₂` for some `h₂ ≠ h₁`. -/
theorem hall2_dichotomy (h₁ : Fin 3) (R₂ : Finset V8)
    (hR₂disj : Disjoint R₂ (arm h₁)) (hR₂card : R₂.card = 2) :
    (∃ f : V8 → V8,
      (∀ r ∈ R₂, f r ∉ arm h₁ ∧ f r ∉ R₂ ∧ G8.Adj r (f r)) ∧
      Set.InjOn f (R₂ : Set V8)) ∨
    (∃ h₂ : Fin 3, h₂ ≠ h₁ ∧ R₂ = arm h₂) := by
  by_cases harm : ∃ h₂ : Fin 3, h₂ ≠ h₁ ∧ arm h₂ ⊆ R₂
  · right
    rcases harm with ⟨h₂, hne, hsub⟩
    refine ⟨h₂, hne, ?_⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hR₂card, arm_card])).symm
  · left
    push Not at harm
    let I : Finset (Fin 3) := Finset.univ.erase h₁
    have hIcard : I.card = 2 := by
      simp [I, Finset.card_erase_of_mem]
    have hRsub : R₂ ⊆ armRegion I := by
      rw [armRegion_erase]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hR₂disj hx⟩
    obtain ⟨f, hf, hinj⟩ :=
      exists_arm_matching I R₂ hRsub (by omega)
        (fun i hi => harm i (Finset.mem_erase.mp hi).1)
    refine ⟨f, fun r hr => ?_, hinj⟩
    have hmem := (hf r hr).1
    rw [armRegion_erase, Finset.mem_sdiff] at hmem
    exact ⟨hmem.2, (hf r hr).2.1, (hf r hr).2.2⟩

/-- `n = 6` Hall dichotomy on `G_8^+`: any 2-subset `R` of `V8` either admits an injective
matching into `V8 \ R` or equals a complete arm `arm h`. -/
theorem hall_n6_dichotomy (R : Finset V8) (hR : R.card = 2) :
    (∃ f : V8 → V8,
      (∀ r ∈ R, f r ∉ R ∧ G8.Adj r (f r)) ∧
      Set.InjOn f (R : Set V8)) ∨
    (∃ h : Fin 3, R = arm h) := by
  by_cases harm : ∃ h : Fin 3, arm h ⊆ R
  · right
    rcases harm with ⟨h, hsub⟩
    exact ⟨h, (Finset.eq_of_subset_of_card_le hsub (by rw [hR, arm_card])).symm⟩
  · left
    push Not at harm
    have hsub : R ⊆ armRegion Finset.univ := by rw [armRegion_univ]; exact Finset.subset_univ R
    obtain ⟨f, hf, hinj⟩ := exists_arm_matching Finset.univ R hsub (by simp [hR]) (fun i _ => harm i)
    exact ⟨f, fun r hr => ⟨(hf r hr).2.1, (hf r hr).2.2⟩, hinj⟩

/-- Every vertex in `V8 \ arm h₁` has a neighbor inside `V8 \ arm h₁`. -/
theorem exists_neighbor_outside_arm (h₁ : Fin 3) (x : V8) (hx : x ∉ arm h₁) :
    ∃ y : V8, y ∉ arm h₁ ∧ y ≠ x ∧ G8.Adj x y := by
  obtain ⟨y, _, hyA, _, hyx, _, _, hadj, _⟩ := hall2_adj_pair h₁ x hx
  exact ⟨y, hyA, hyx, hadj.symm⟩

/-- Every vertex in `V8` has an explicit adjacent neighbor. -/
def neighborG8 : V8 → V8
  | .a => .b
  | .b => .a
  | .c => .a
  | .u => .a
  | .v => .a
  | .la => .a
  | .lb => .b
  | .lc => .c

lemma adj_neighborG8 (x : V8) : G8.Adj x (neighborG8 x) := by
  cases x <;> decide

lemma neighborG8_ne (x : V8) : neighborG8 x ≠ x := by
  cases x <;> decide

end ChenZwickerEF1
