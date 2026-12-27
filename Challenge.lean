module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Quantitative resolution of the Crawford-Kahrl-Nerem-Cummins-Gedeon Conjecture 4.15

This challenge module specifies all four labeled edge-colored graph models
(undirected/directed x loopless/looped), their `S_n`-quotient unlabeled ensembles,
vertex duplication `dupVertex`, distinguishability `Distinguishable`, distinguishability
number `Dnum`, empirical label distribution `empDist`, expected distinguishability
`expectedD`, distinguishability deviation `distDev`, and the sets `U_n` (`inUn`) and
`U_n^pt` (`inUnPt`) from Crawford-Kahrl, Nerem, Cummins, and Gedeon
(*J. Theor. Biol.* 541, 2022, 111092, Conjecture 4.15), then states Corollary 4.12,
Theorem 1(a)-(c) (variable-`p_G` monotonicity counterexamples and unbounded bipartite
collapse), Theorem 2 (quantitative resolution across all 8 models for `n ≥ 74` and `q ≥ 2`),
Corollary 1 (pointwise deviation decrease), and concrete non-vacuity controls from
[the manuscript](https://doi.org/10.5281/zenodo.25327555).
-/

@[expose] public section

set_option warn.sorry false

namespace CrawfordKahrlGedeon

open Finset BigOperators

/-- The four labeled graph models: undirected/directed x loopless/looped. -/
inductive GraphModel : Type
  | undirLoopless
  | undirLooped
  | dirLoopless
  | dirLooped
  deriving DecidableEq, Repr

/-- Exact admissible edge-slot type `S` of cardinality `M(m, n)` on vertex set `Fin n`. -/
abbrev Slot (m : GraphModel) (n : ℕ) : Type :=
  match m with
  | .undirLoopless => {e : Sym2 (Fin n) // ¬ e.IsDiag}
  | .undirLooped   => Sym2 (Fin n)
  | .dirLoopless   => {e : Fin n × Fin n // e.1 ≠ e.2}
  | .dirLooped     => Fin n × Fin n

instance instDecidableEqSlot (m : GraphModel) (n : ℕ) : DecidableEq (Slot m n) :=
  match m with
  | .undirLoopless => inferInstance
  | .undirLooped   => inferInstance
  | .dirLoopless   => inferInstance
  | .dirLooped     => inferInstance

instance instFintypeSlot (m : GraphModel) (n : ℕ) : Fintype (Slot m n) :=
  match m with
  | .undirLoopless => inferInstance
  | .undirLooped   => inferInstance
  | .dirLoopless   => inferInstance
  | .dirLooped     => inferInstance

/-- An edge-labeled graph in model `m` on `Fin n` with alphabet `Fin q`. -/
abbrev LGraph (m : GraphModel) (n q : ℕ) : Type :=
  Slot m n → Option (Fin q)

/-- Present edge set `E(G) ⊆ Slot m n`. -/
def edgeSet {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Finset (Slot m n) :=
  Finset.univ.filter fun e => (G e).isSome

/-- Vertex projection collapsing the fresh duplicate `Fin.last n` onto `d : Fin n`. -/
def collapseVert {n : ℕ} (d : Fin n) (i : Fin (n + 1)) : Fin n :=
  if h : i.val < n then ⟨i.val, h⟩ else d

/-- Exact vertex duplication `D_d(G)` (CKNCG Def. 4.6) across all 4 graph models. -/
def dupVertex {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    LGraph m (n + 1) q :=
  match m with
  | .undirLoopless => fun e =>
      let e' := e.1.map (collapseVert d)
      if h : e'.IsDiag then none else G ⟨e', h⟩
  | .undirLooped => fun e => G (e.map (collapseVert d))
  | .dirLoopless => fun e =>
      let u' := collapseVert d e.1.1
      let v' := collapseVert d e.1.2
      if h : u' = v' then none else G ⟨(u', v'), h⟩
  | .dirLooped => fun e => G (collapseVert d e.1, collapseVert d e.2)

/-- Pairwise distinguishability relation on `Fin n` (CKNCG Def. 4.7). -/
def Distinguishable {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) : Prop :=
  u ≠ v ∧
  match m with
  | .undirLoopless => ∃ (k : Fin n) (huk : ¬ (s(u, k)).IsDiag) (hvk : ¬ (s(v, k)).IsDiag)
      (a b : Fin q), G ⟨s(u, k), huk⟩ = some a ∧ G ⟨s(v, k), hvk⟩ = some b ∧ a ≠ b
  | .undirLooped => ∃ (k : Fin n) (a b : Fin q),
      G s(u, k) = some a ∧ G s(v, k) = some b ∧ a ≠ b
  | .dirLoopless =>
      (∃ (k : Fin n) (huk : u ≠ k) (hvk : v ≠ k) (a b : Fin q),
        G ⟨(u, k), huk⟩ = some a ∧ G ⟨(v, k), hvk⟩ = some b ∧ a ≠ b) ∨
      (∃ (k : Fin n) (hku : k ≠ u) (hkv : k ≠ v) (a b : Fin q),
        G ⟨(k, u), hku⟩ = some a ∧ G ⟨(k, v), hkv⟩ = some b ∧ a ≠ b)
  | .dirLooped =>
      (∃ (k : Fin n) (a b : Fin q), G (u, k) = some a ∧ G (v, k) = some b ∧ a ≠ b) ∨
      (∃ (k : Fin n) (a b : Fin q), G (k, u) = some a ∧ G (k, v) = some b ∧ a ≠ b)

/-- Auxiliary undirected distinguishability graph `D(G)` (CKNCG Def. 4.11). -/
def distGraph {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : SimpleGraph (Fin n) where
  Adj := Distinguishable G
  symm := ⟨fun _ _ h => ⟨h.1.symm, match m, G, h.2 with
    | .undirLoopless, _, ⟨k, huk, hvk, a, b, ha, hb, hab⟩ => ⟨k, hvk, huk, b, a, hb, ha, hab.symm⟩
    | .undirLooped, _, ⟨k, a, b, ha, hb, hab⟩ => ⟨k, b, a, hb, ha, hab.symm⟩
    | .dirLoopless, _, Or.inl ⟨k, huk, hvk, a, b, ha, hb, hab⟩ =>
        Or.inl ⟨k, hvk, huk, b, a, hb, ha, hab.symm⟩
    | .dirLoopless, _, Or.inr ⟨k, hku, hkv, a, b, ha, hb, hab⟩ =>
        Or.inr ⟨k, hkv, hku, b, a, hb, ha, hab.symm⟩
    | .dirLooped, _, Or.inl ⟨k, a, b, ha, hb, hab⟩ => Or.inl ⟨k, b, a, hb, ha, hab.symm⟩
    | .dirLooped, _, Or.inr ⟨k, a, b, ha, hb, hab⟩ => Or.inr ⟨k, b, a, hb, ha, hab.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Distinguishability number `D(G) := ω(D(G))` (CKNCG Def. 4.13). -/
noncomputable def Dnum {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℕ :=
  (distGraph G).cliqueNum

/-- Empirical label count `N_a(G)`. -/
def labelCount {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (a : Fin q) : ℕ :=
  (Finset.univ.filter fun e : Slot m n => G e = some a).card

/-- Empirical edge-label distribution `p_G(a) = N_a(G) / |E(G)|`. -/
noncomputable def empDist {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (a : Fin q) : ℝ :=
  (labelCount G a : ℝ) / ((edgeSet G).card : ℝ)

/-- Relabeled graph `G_r = (V, E, l_r)` on the fixed edge set `edgeSet G`. -/
def relabelGraph {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (lr : {e : Slot m n // e ∈ edgeSet G} → Fin q) : LGraph m n q :=
  fun e => if h : e ∈ edgeSet G then some (lr ⟨e, h⟩) else none

/-- Product probability weight `P_G(l_r) = ∏_{e ∈ E(G)} p_G(l_r(e))`. -/
noncomputable def relabelProb {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (lr : {e : Slot m n // e ∈ edgeSet G} → Fin q) : ℝ :=
  ∏ e : {e : Slot m n // e ∈ edgeSet G}, empDist G (lr e)

/-- Expected distinguishability `⟨D(G)⟩` (CKNCG Def. 4.14; `1` if `E(G) = ∅`). -/
noncomputable def expectedD {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℝ :=
  if (edgeSet G).Nonempty then
    ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q,
      relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ)
  else 1

/-- Distinguishability deviation `Δ(G) := D(G) - ⟨D(G)⟩`. -/
noncomputable def distDev {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℝ :=
  (Dnum G : ℝ) - expectedD G

/-- Conjecture 4.15 condition `G ∈ U_n`: average expected distinguishability increases. -/
def inUn {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  (1 / (n : ℝ)) * ∑ d : Fin n, expectedD (dupVertex G d) - expectedD G > 0

/-- Stronger pointwise condition `G ∈ U_n^pt`: every vertex duplication pushes `⟨D⟩` above `n`. -/
def inUnPt {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  ∀ d : Fin n, expectedD (dupVertex G d) > (n : ℝ) ∧ (n : ℝ) ≥ expectedD G

/-- Action of `π : Perm (Fin n)` on `Slot m n`. -/
def slotAct {m : GraphModel} {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Slot m n) : Slot m n :=
  match m, e with
  | .undirLoopless, e =>
      ⟨e.1.map π, fun h => e.2 ((Sym2.isDiag_map π.injective).mp h)⟩
  | .undirLooped, e => e.map π
  | .dirLoopless, e => ⟨(π e.1.1, π e.1.2), fun h => e.2 (π.injective h)⟩
  | .dirLooped, e => (π e.1, π e.2)

instance instMulActionSlot (m : GraphModel) (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Slot m n) where
  smul := slotAct
  one_smul := fun e => match m, e with
    | .undirLoopless, e =>
        Subtype.ext (Eq.trans (congrArg (fun f => Sym2.map f e.1) Equiv.Perm.coe_one)
          (congrFun Sym2.map_id e.1))
    | .undirLooped, e =>
        Eq.trans (congrArg (fun f => Sym2.map f e) Equiv.Perm.coe_one)
          (congrFun Sym2.map_id e)
    | .dirLoopless, _ => rfl
    | .dirLooped, _ => rfl
  mul_smul := fun π₁ π₂ e => match m, e with
    | .undirLoopless, e =>
        Subtype.ext (Eq.trans (congrArg (fun f => Sym2.map f e.1) (Equiv.Perm.coe_mul π₁ π₂))
          (Sym2.map_map (g := π₁) (f := π₂) e.1).symm)
    | .undirLooped, e =>
        Eq.trans (congrArg (fun f => Sym2.map f e) (Equiv.Perm.coe_mul π₁ π₂))
          (Sym2.map_map (g := π₁) (f := π₂) e).symm
    | .dirLoopless, _ => rfl
    | .dirLooped, _ => rfl

/-- Left action of `S_n` on `LGraph m n q`: `(π • G) e = G (slotAct π⁻¹ e)`. -/
def smulGraph {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n)) (G : LGraph m n q) :
    LGraph m n q :=
  fun e => G (slotAct π⁻¹ e)

instance instMulActionLGraph (m : GraphModel) (n q : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (LGraph m n q) where
  smul := smulGraph
  one_smul G := funext fun e =>
    congrArg G (Eq.trans (congrArg (fun σ => slotAct σ e) inv_one)
      ((instMulActionSlot m n).one_smul e))
  mul_smul π₁ π₂ G := funext fun e =>
    congrArg G (Eq.trans (congrArg (fun σ => slotAct σ e) (mul_inv_rev π₁ π₂))
      ((instMulActionSlot m n).mul_smul π₂⁻¹ π₁⁻¹ e))

/-- Unlabeled graph ensemble `G̃_n := G_n / S_n` of label-preserving isomorphism classes. -/
abbrev UnlabeledGraph (m : GraphModel) (n q : ℕ) :=
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (LGraph m n q))

open scoped Classical in
/-- Cardinality of `U_n` in the labeled ensemble `G_n`. -/
noncomputable def labeledUnCard (m : GraphModel) (n q : ℕ) : ℕ :=
  (Finset.univ.filter fun G : LGraph m n q => inUn G).card

/-- Edge presence probability `p := q / (q + 1)` under uniform sampling on `LGraph m n q`. -/
noncomputable def p_val (q : ℕ) : ℝ :=
  (q : ℝ) / ((q + 1 : ℕ) : ℝ)

/-- Typical-graph common-neighbor threshold `c_0(n, q) := ⌊ (1/2) p^2 (n - 2) ⌋`. -/
noncomputable def c0_val (n q : ℕ) : ℕ :=
  Nat.floor ((1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 2 : ℕ) : ℝ))

/-- Explicit labeled exponential tail bound `B_lab(n, q)` (Eq. (4) of the paper). -/
noncomputable def B_lab (n q : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 4 * ((n - 2 : ℕ) : ℝ)) +
  (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 1 : ℕ) : ℝ)) +
  2 * (q : ℝ) * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2))

open scoped Classical in
/-- Classical `Fintype` instance on the unlabeled isomorphism quotient `UnlabeledGraph m n q`. -/
noncomputable instance instFintypeUnlabeledGraph (m : GraphModel) (n q : ℕ) :
    Fintype (UnlabeledGraph m n q) :=
  inferInstance

open scoped Classical in
/-- Cardinality of the image of a labeled graph subset `W` in `UnlabeledGraph m n q`. -/
noncomputable def unlabeledCount {m : GraphModel} {n q : ℕ}
    (W : Finset (LGraph m n q)) : ℕ :=
  (W.image (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (LGraph m n q)))).card

open scoped Classical in
/-- Number of unlabeled isomorphism classes in `U_n / S_n`. -/
noncomputable def unlabeledUnCard (m : GraphModel) (n q : ℕ) : ℕ :=
  unlabeledCount (Finset.univ.filter fun G : LGraph m n q => inUn G)

/-- Explicit asymmetry tail bound `R_aut(n, q) := 2 n^2 (q + 1)^{-(n - 2)/2}`. -/
noncomputable def R_aut (n q : ℕ) : ℝ :=
  ((2 : ℕ) : ℝ) * (n : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ (-(((n - 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)))

/-- Minimal 4-vertex undirected loopless paw graph counterexample. -/
def pawUndir : LGraph .undirLoopless 4 2 := fun e =>
  if e.1 = s((0 : Fin 4), 3) ∨ e.1 = s((1 : Fin 4), 2) ∨ e.1 = s((1 : Fin 4), 3) then some 0
  else if e.1 = s((2 : Fin 4), 3) then some 1
  else none

/-- Minimal 4-vertex directed loopless paw graph counterexample. -/
def pawDir : LGraph .dirLoopless 4 2 := fun e =>
  if e.1 = ((0 : Fin 4), 3) ∨ e.1 = ((1 : Fin 4), 3) ∨ e.1 = ((2 : Fin 4), 3) then some 0
  else if e.1 = ((1 : Fin 4), 2) then some 1
  else none

/-- Minimal 3-vertex undirected looped counterexample. -/
def looped3v : LGraph .undirLooped 3 2 := fun e =>
  if e = s((1 : Fin 3), 1) ∨ e = s((2 : Fin 3), 2) ∨ e = s((0 : Fin 3), 2) then some 0
  else if e = s((1 : Fin 3), 2) then some 1
  else none

/-- Exact signed graph from Figure 1 of Crawford-Kahrl, Nerem, Cummins, and Gedeon (2022). -/
def fig1Graph : LGraph .dirLooped 3 2 := fun e =>
  if (e.1.val = 0 ∧ e.2.val = 2) ∨ (e.1.val = 1 ∧ e.2.val = 0) then some ⟨0, Nat.zero_lt_two⟩
  else if (e.1.val = 2 ∧ e.2.val = 0) ∨ (e.1.val = 1 ∧ e.2.val = 1) then some ⟨1, Nat.one_lt_two⟩
  else none

end CrawfordKahrlGedeon

open CrawfordKahrlGedeon

/-- CKNCG Corollary 4.12: vertex duplication never increases distinguishability across all
four graph models and every label alphabet size `q`. -/
theorem crawford_kahrl_gedeon_cor4_12 {m : GraphModel} {n q : ℕ}
    (G : LGraph m n q) (d : Fin n) :
    Dnum (dupVertex G d) ≤ Dnum G := by
  sorry

/-- Theorem 1(a)-(c) (Failure of variable-`p_G` monotonicity and unbounded bipartite collapse):
exact rational decreases on the 4-vertex paw and 3-vertex looped graphs, a balanced 112-vertex
witness (`p_G = 1/2 → 2/3`), and an infinite family of undirected loopless graphs exhibiting
both unbounded additive drop (`→ -∞`) and multiplicative collapse (`→ 0`). -/
theorem crawford_kahrl_gedeon_theorem1_counterexamples :
    (expectedD pawUndir = 215 / 128 ∧ expectedD (dupVertex pawUndir 0) = 209 / 125 ∧
      expectedD pawDir = 215 / 128 ∧ expectedD (dupVertex pawDir 0) = 209 / 125 ∧
      expectedD looped3v = 7 / 4 ∧ expectedD (dupVertex looped3v 0) = 1093 / 625) ∧
    (∃ (G : LGraph .undirLoopless 112 2) (h : Fin 112),
      empDist G 0 = 1 / 2 ∧ empDist (dupVertex G h) 0 = 2 / 3 ∧
      (84115 : ℝ) / 16384 ≤ expectedD G ∧
      expectedD (dupVertex G h) ≤ (2636516 : ℝ) / 531441 ∧
      expectedD (dupVertex G h) < expectedD G) ∧
    (∃ (N : ℕ → ℕ) (G : ∀ r, LGraph .undirLoopless (N r) 2) (h : ∀ r, Fin (N r)),
      (∀ r : ℕ, 1 ≤ r →
        (1 - Real.exp (-1)) * (2 : ℝ) ^ r ≤ expectedD (G r) ∧
        expectedD (dupVertex (G r) (h r)) ≤
          2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + (max r 4 : ℝ)) ∧
      Filter.Tendsto (fun r => expectedD (dupVertex (G r) (h r)) - expectedD (G r))
        Filter.atTop Filter.atBot ∧
      Filter.Tendsto (fun r => expectedD (dupVertex (G r) (h r)) / expectedD (G r))
        Filter.atTop (nhds 0)) := by
  sorry

/-- Theorem 2 (Quantitative resolution of Crawford-Kahrl et al. Conjecture 4.15 across all 8
graph models): for every `m : GraphModel` and every alphabet size `q ≥ 2`, explicit exponential
tail bounds `B_lab n q` and `B_lab n q + R_aut n q` hold for all `n ≥ 74`, and both labeled
and unlabeled proportions `|U_n| / |G_n|` tend to `1` as `n → ∞`. -/
theorem crawford_kahrl_gedeon_theorem2_conjecture_4_15 (m : GraphModel) (q : ℕ) (hq : 2 ≤ q) :
    (∀ n ≥ 74, 1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q) ∧
    (∀ n ≥ 74, 1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
      B_lab n q + R_aut n q) ∧
    Filter.Tendsto (fun n => (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

/-- Corollary 1 (Pointwise distinguishability deviation decrease): for every graph `G ∈ U_n^pt`
and every vertex `d : Fin n`, `Δ(D_d(G)) < Δ(G)`. -/
theorem crawford_kahrl_gedeon_cor1_deviation_decrease {m : GraphModel} {n q : ℕ}
    (G : LGraph m n q) (hpt : inUnPt G) (d : Fin n) :
    distDev (dupVertex G d) < distDev G := by
  sorry

/-- Concrete non-vacuity controls: CKNCG Figure 1 (`D = 2`, 8 duplicated edges, duplicated pair
indistinguishable), exact small-order censuses (`0/3` for `n = 2`, `12/27` for `n = 3`), and
sharpness of the integer threshold `n = 74, q = 2`. -/
theorem crawford_kahrl_gedeon_nonvacuity_controls :
    (Distinguishable fig1Graph 0 1 ∧ Distinguishable fig1Graph 1 2 ∧
      ¬ Distinguishable fig1Graph 0 2 ∧ Dnum fig1Graph = 2 ∧
      (edgeSet (dupVertex fig1Graph 1)).card = 8 ∧
      ¬ Distinguishable (dupVertex fig1Graph 1) 1 3 ∧ Dnum (dupVertex fig1Graph 1) = 2) ∧
    (Fintype.card (LGraph .undirLoopless 2 2) = 3 ∧ labeledUnCard .undirLoopless 2 2 = 0 ∧
      Fintype.card (LGraph .undirLoopless 3 2) = 27 ∧ labeledUnCard .undirLoopless 3 2 = 12) ∧
    (c0_val 74 2 = 16 ∧
      ((75 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 16 < 1 ∧
      1 < ((74 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 15) := by
  sorry
