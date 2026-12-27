module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

section Definitions

variable {V : Type*}

/-- Real antiferromagnetic Potts edge weights `p_e = -w_e ∈ [0, 1]` on a simple graph `G`. -/
structure IsAFWeight (G : SimpleGraph V) (p : V → V → ℝ) : Prop where
  symm : ∀ u v, p u v = p v u
  zero_of_not_adj : ∀ u v, ¬ G.Adj u v → p u v = 0
  nonneg : ∀ u v, 0 ≤ p u v
  le_one : ∀ u v, p u v ≤ 1

lemma IsAFWeight.diag_zero {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (v : V) : p v v = 0 :=
  hp.zero_of_not_adj v v (G.loopless.irrefl v)

/-- Interaction factor `β_{ij} = 1 - p_{ij} = 1 + w_{ij} ∈ [0, 1]`. -/
def beta (p : V → V → ℝ) (u v : V) : ℝ := 1 - p u v

lemma IsAFWeight.beta_symm {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (u v : V) : beta p u v = beta p v u := by
  simp [beta, hp.symm u v]

lemma IsAFWeight.beta_nonneg {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (u v : V) : 0 ≤ beta p u v := by
  dsimp [beta]; linarith [hp.le_one u v]

lemma IsAFWeight.beta_le_one {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (u v : V) : beta p u v ≤ 1 := by
  dsimp [beta]; linarith [hp.nonneg u v]

lemma IsAFWeight.beta_of_not_adj {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {u v : V} (h : ¬ G.Adj u v) : beta p u v = 1 := by
  simp [beta, hp.zero_of_not_adj u v h]

/-- Symmetrized edge weight on unordered pairs `Sym2 V`. -/
noncomputable def edgeWeight (p : V → V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (p u v + p v u) / 2, fun u v => by ring⟩ e

lemma IsAFWeight.edgeWeight_mk {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (u v : V) : edgeWeight p s(u, v) = p u v := by
  simp [edgeWeight, hp.symm u v]

/-- Coordinatewise field combination `(A ∨ B)_i = A_i + B_i - A_i B_i`. -/
def fieldOr (A B : V → ℝ) (i : V) : ℝ := A i + B i - A i * B i

/-- Neighborhood field `N_i = (p_{ij})_j`. -/
def nbhdField (p : V → V → ℝ) (i : V) : V → ℝ := fun j => p i j

lemma one_sub_fieldOr (A B : V → ℝ) (i : V) :
    1 - fieldOr A B i = (1 - A i) * (1 - B i) := by
  dsimp [fieldOr]; ring

lemma fieldOr_comm (A B : V → ℝ) : fieldOr A B = fieldOr B A := by
  funext i; dsimp [fieldOr]; ring

lemma fieldOr_assoc (A B C : V → ℝ) : fieldOr (fieldOr A B) C = fieldOr A (fieldOr B C) := by
  funext i; dsimp [fieldOr]; ring

lemma fieldOr_zero_left (A : V → ℝ) : fieldOr 0 A = A := by
  funext i; simp [fieldOr]

lemma fieldOr_zero_right (A : V → ℝ) : fieldOr A 0 = A := by
  funext i; simp [fieldOr]

lemma fieldOr_mem_Icc {A B : V → ℝ} {i : V}
    (hA0 : 0 ≤ A i) (hA1 : A i ≤ 1) (hB0 : 0 ≤ B i) (hB1 : B i ≤ 1) :
    0 ≤ fieldOr A B i ∧ fieldOr A B i ≤ 1 := by
  dsimp [fieldOr]
  constructor <;> nlinarith

lemma fieldOr_le_add {A B : V → ℝ} {i : V} (hA0 : 0 ≤ A i) (hB0 : 0 ≤ B i) :
    fieldOr A B i ≤ A i + B i := by
  dsimp [fieldOr]; nlinarith

/-- Triangle-freeness of a simple graph `G`. -/
def IsTriangleFree (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w

variable [Fintype V] [DecidableEq V]

/-- Maximum degree at most `Δ`. -/
noncomputable def HasMaxDegLe (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v : V, (G.neighborFinset v).card ≤ Δ

/-- Finset of edges of `G`. -/
noncomputable def allEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeFinset

/-- Induced edges of `G` with both endpoints in `S`. -/
noncomputable def inducedEdges (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  (allEdges G).filter (fun e => ∀ v ∈ e, v ∈ S)

/-- Spanning subgraph `(S, F)` on vertex set `S : Finset V`. -/
def subGraph (S : Finset V) (F : Finset (Sym2 V)) : SimpleGraph S where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∈ F
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance subGraphCC_fintype (S : Finset V) (F : Finset (Sym2 V)) :
    Fintype (subGraph S F).ConnectedComponent :=
  Fintype.ofFinite _

/-- Vertices of `S` belonging to connected component `C` of `(S, F)`. -/
noncomputable def compVerts (S : Finset V) (F : Finset (Sym2 V))
    (C : (subGraph S F).ConnectedComponent) : Finset S :=
  Finset.univ.filter (fun v : S => (subGraph S F).connectedComponentMk v = C)

/-- Multivariate real antiferromagnetic Potts partition function `Z_G(q)` (eq:potts). -/
noncomputable def pottsZ (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ) : ℂ :=
  ∑ A ∈ (allEdges G).powerset,
    q ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
      ∏ e ∈ A, (-(edgeWeight p e : ℝ) : ℂ)

/-- Distinguished-color external-field partition function `Z_H(A)` (eq:field_poly)
    for induced subgraph `H = G[S]` and field `A : V → ℝ`. -/
noncomputable def fieldZ (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ)
    (S : Finset V) (A : V → ℝ) : ℂ :=
  ∑ F ∈ (inducedEdges G S).powerset,
    (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
    ∏ C : (subGraph S F).ConnectedComponent,
      (q - 1 + ∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ))

/-- Polynomial in `q` evaluating to `fieldZ G p q S A`. -/
noncomputable def fieldZPoly (G : SimpleGraph V) (p : V → V → ℝ)
    (S : Finset V) (A : V → ℝ) : Polynomial ℂ :=
  ∑ F ∈ (inducedEdges G S).powerset,
    Polynomial.C (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
    ∏ C : (subGraph S F).ConnectedComponent,
      (Polynomial.X - 1 + Polynomial.C (∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ)))

/-- Maximum edge weight `p_* = max_{e ∈ E} p_e` (0 if `E = ∅`). -/
noncomputable def maxEdgeWeight (G : SimpleGraph V) (p : V → V → ℝ) : ℝ :=
  (allEdges G).fold max 0 (edgeWeight p)

/-- Remaining weighted degree at `v` excluding neighbor `w`. -/
def remDegAt (p : V → V → ℝ) (v w : V) : ℝ :=
  ∑ u ∈ Finset.univ.erase w, p v u

/-- Weighted remaining-degree parameter `D` (Section 1). -/
noncomputable def weightedRemDeg (G : SimpleGraph V) (p : V → V → ℝ) : ℝ :=
  max (maxEdgeWeight G p)
    (((Finset.univ ×ˢ Finset.univ).filter (fun vw : V × V => G.Adj vw.1 vw.2)).fold
      max 0 (fun vw => remDegAt p vw.1 vw.2))

/-- Coloring expansion at positive integer `n : ℕ` (Section 2). -/
noncomputable def coloringZ (G : SimpleGraph V) (p : V → V → ℝ) (n : ℕ)
    (S : Finset V) (A : V → ℝ) : ℂ :=
  ∑ σ : S → Fin n,
    (∏ v : S, if (σ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) *
    (∏ e ∈ inducedEdges G S,
      if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
      then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)

/-- Normalized field ratio `Q_S(A) = Z_S(A) / Z_S(0)`. -/
noncomputable def fieldQ (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ)
    (S : Finset V) (A : V → ℝ) : ℂ :=
  fieldZ G p q S A / fieldZ G p q S 0

/-- Deletion ratio `R(S, v) = Z_S(0) / (q * Z_{S \ {v}}(0))`. -/
noncomputable def delRatio (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ)
    (S : Finset V) (v : V) : ℂ :=
  fieldZ G p q S 0 / (q * fieldZ G p q (S.erase v) 0)

end Definitions

/-! ## Parameter inequalities (`p_*`, `D`, `Δ`) -/

section ParamBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fold_max_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private lemma le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max (0 : ℝ) f := by
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert b t hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma fold_max_le {α : Type*} (s : Finset α) (f : α → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hf : ∀ a ∈ s, f a ≤ M) :
    s.fold max (0 : ℝ) f ≤ M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM0
  | insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

omit [DecidableEq V] in
lemma maxEdgeWeight_nonneg (G : SimpleGraph V) (p : V → V → ℝ) :
    0 ≤ maxEdgeWeight G p :=
  fold_max_nonneg _ _

lemma weightedRemDeg_nonneg (G : SimpleGraph V) (p : V → V → ℝ) :
    0 ≤ weightedRemDeg G p :=
  le_trans (maxEdgeWeight_nonneg G p) (le_max_left _ _)

lemma maxEdgeWeight_le_weightedRemDeg (G : SimpleGraph V) (p : V → V → ℝ) :
    maxEdgeWeight G p ≤ weightedRemDeg G p :=
  le_max_left _ _

omit [DecidableEq V] in
lemma le_maxEdgeWeight {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (u v : V) : p u v ≤ maxEdgeWeight G p := by
  by_cases hadj : G.Adj u v
  · have hmem : s(u, v) ∈ allEdges G := by
      unfold allEdges
      rw [SimpleGraph.mem_edgeFinset]
      exact hadj
    have h1 := le_fold_max (allEdges G) (edgeWeight p) hmem
    rw [hp.edgeWeight_mk u v] at h1
    exact h1
  · rw [hp.zero_of_not_adj u v hadj]
    exact maxEdgeWeight_nonneg G p

omit [DecidableEq V] in
lemma maxEdgeWeight_le_one {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) : maxEdgeWeight G p ≤ 1 := by
  apply fold_max_le _ _ zero_le_one
  intro e _
  induction e using Sym2.ind with
  | _ u v =>
    rw [hp.edgeWeight_mk]
    exact hp.le_one u v

lemma remDegAt_le_weightedRemDeg {G : SimpleGraph V} {p : V → V → ℝ}
    {v w : V} (hadj : G.Adj v w) :
    remDegAt p v w ≤ weightedRemDeg G p := by
  refine le_trans ?_ (le_max_right (maxEdgeWeight G p) _)
  have hmem : (v, w) ∈ (Finset.univ ×ˢ Finset.univ).filter (fun vw : V × V => G.Adj vw.1 vw.2) := by
    simp [hadj]
  exact le_fold_max ((Finset.univ ×ˢ Finset.univ).filter (fun vw : V × V => G.Adj vw.1 vw.2))
    (fun vw => remDegAt p vw.1 vw.2) hmem

lemma sum_erase_le_weightedRemDeg {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (S : Finset V) {v w : V} (hadj : G.Adj v w) :
    ∑ u ∈ S.erase w, p v u ≤ weightedRemDeg G p := by
  calc ∑ u ∈ S.erase w, p v u
      ≤ ∑ u ∈ Finset.univ.erase w, p v u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢; exact hu.1
        · intro u _ _; exact hp.nonneg v u
    _ = remDegAt p v w := rfl
    _ ≤ weightedRemDeg G p := remDegAt_le_weightedRemDeg hadj

lemma sum_le_two_mul_weightedRemDeg {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (S : Finset V) (v : V) :
    ∑ u ∈ S, p v u ≤ 2 * weightedRemDeg G p := by
  by_cases hex : ∃ w ∈ S, G.Adj v w
  · obtain ⟨w, hwS, hadj⟩ := hex
    rw [← Finset.add_sum_erase S (fun u => p v u) hwS]
    have h1 : p v w ≤ weightedRemDeg G p :=
      (le_maxEdgeWeight hp v w).trans (maxEdgeWeight_le_weightedRemDeg G p)
    have h2 : ∑ u ∈ S.erase w, p v u ≤ weightedRemDeg G p :=
      sum_erase_le_weightedRemDeg hp S hadj
    linarith
  · push Not at hex
    have h0 : ∑ u ∈ S, p v u = 0 :=
      Finset.sum_eq_zero fun u hu => hp.zero_of_not_adj v u (hex u hu)
    rw [h0]
    linarith [weightedRemDeg_nonneg G p]

lemma weightedRemDeg_le_sub_one {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : HasMaxDegLe G Δ) :
    weightedRemDeg G p ≤ (Δ : ℝ) - 1 := by
  unfold weightedRemDeg
  apply max_le
  · have h1 := maxEdgeWeight_le_one hp
    have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  · apply fold_max_le
    · have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    · intro vw hvw
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hvw
      dsimp [remDegAt]
      have hsub : ∑ u ∈ Finset.univ.erase vw.2, p vw.1 u =
          ∑ u ∈ (G.neighborFinset vw.1).erase vw.2, p vw.1 u := by
        symm
        apply Finset.sum_subset
        · intro u hu
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
          exact hu.1
        · intro u hu hnot
          simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and] at hnot
          simp only [Finset.mem_erase] at hu
          exact hp.zero_of_not_adj vw.1 u (hnot hu.1)
      rw [hsub]
      have hmem : vw.2 ∈ G.neighborFinset vw.1 := by
        rw [SimpleGraph.mem_neighborFinset]; exact hvw
      have hcard : ((G.neighborFinset vw.1).erase vw.2).card ≤ Δ - 1 := by
        rw [Finset.card_erase_of_mem hmem]
        have := hdeg vw.1
        omega
      calc ∑ u ∈ (G.neighborFinset vw.1).erase vw.2, p vw.1 u
          ≤ ∑ _u ∈ (G.neighborFinset vw.1).erase vw.2, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => hp.le_one vw.1 u
        _ = (((G.neighborFinset vw.1).erase vw.2).card : ℝ) := by simp
        _ ≤ ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (Δ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp

end ParamBounds

/-! ## Polynomial representation, Potts equivalence, and coloring expansion -/

section FieldAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma fieldZPoly_eval (G : SimpleGraph V) (p : V → V → ℝ) (S : Finset V) (A : V → ℝ) (q : ℂ) :
    (fieldZPoly G p S A).eval q = fieldZ G p q S A := by
  unfold fieldZPoly fieldZ
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
  simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]

lemma fieldZ_empty (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ) (A : V → ℝ) :
    fieldZ G p q ∅ A = 1 := by
  have hind : inducedEdges G (∅ : Finset V) = ∅ := by
    ext e
    simp only [inducedEdges, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hall
    induction e using Sym2.ind with
    | _ u v => exact hall u (Sym2.mem_mk_left u v)
  unfold fieldZ
  rw [hind, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, one_mul]
  have : IsEmpty (subGraph (∅ : Finset V) ∅).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.isEmpty
  simp

lemma fieldZ_depends_on_S (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ) (S : Finset V)
    {A B : V → ℝ} (hAB : ∀ v ∈ S, A v = B v) :
    fieldZ G p q S A = fieldZ G p q S B := by
  unfold fieldZ
  refine Finset.sum_congr rfl fun F _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun C _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hAB v.1 v.2]

lemma fieldZ_univ_zero (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ) :
    fieldZ G p q Finset.univ 0 = pottsZ G p q := by
  have hind : inducedEdges G (Finset.univ : Finset V) = allEdges G := by
    ext e; simp [inducedEdges]
  unfold fieldZ pottsZ
  rw [hind]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFsub : F ⊆ allEdges G := Finset.mem_powerset.mp hF
  have hzero : ∀ C : (subGraph (Finset.univ : Finset V) F).ConnectedComponent,
      (q - 1 + ∏ _v ∈ compVerts Finset.univ F C, ((1 - (0 : V → ℝ) _v.1 : ℝ) : ℂ)) = q := by
    intro C; simp
  simp_rw [hzero, Finset.prod_const, Finset.card_univ]
  rw [mul_comm]
  congr 1
  -- Graph isomorphism between `subGraph univ F` and `SimpleGraph.fromEdgeSet F`
  let φ : subGraph (Finset.univ : Finset V) F ≃g SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) :=
    { toEquiv := ⟨Subtype.val, fun v => ⟨v, Finset.mem_univ v⟩, fun _ => rfl, fun _ => rfl⟩
      map_rel_iff' := by
        intro u v
        simp only [Equiv.coe_fn_mk, SimpleGraph.fromEdgeSet_adj, SetLike.mem_coe, subGraph]
        constructor
        · rintro ⟨hmem, hne⟩
          exact ⟨fun h => hne (congrArg Subtype.val h), hmem⟩
        · rintro ⟨hne, hmem⟩
          exact ⟨hmem, fun h => hne (Subtype.ext h)⟩ }
  have heq : Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent =
      Nat.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨SimpleGraph.ConnectedComponent.map φ.toHom,
      SimpleGraph.ConnectedComponent.map φ.symm.toHom,
      fun C => C.ind (fun u => by simp),
      fun C => C.ind (fun u => by simp)⟩
  rw [heq]

omit [DecidableEq V] in
lemma pottsZ_conj (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ) :
    pottsZ G p (starRingEnd ℂ q) = starRingEnd ℂ (pottsZ G p q) := by
  unfold pottsZ
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_mul, map_pow, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_neg, Complex.conj_ofReal]

omit [DecidableEq V] in
lemma pottsZ_zero_weights (G : SimpleGraph V) (q : ℂ) :
    pottsZ G (fun _ _ => 0) q = q ^ Fintype.card V := by
  unfold pottsZ
  rw [Finset.sum_eq_single (∅ : Finset (Sym2 V))]
  · simp only [Finset.prod_empty, mul_one, Finset.coe_empty]
    have hbot : SimpleGraph.fromEdgeSet (∅ : Set (Sym2 V)) = ⊥ := by
      ext u v; simp
    rw [hbot]
    have heq : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr ⟨fun C => C.lift id (by
        intro u v w _
        cases w with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj),
        fun v => (⊥ : SimpleGraph V).connectedComponentMk v,
        fun C => C.ind (fun _ => rfl),
        fun _ => rfl⟩
    rw [heq]
  · intro A _ hAne
    obtain ⟨e, heA⟩ := Finset.ne_empty_iff_nonempty.mp hAne
    have hprod : ∏ f ∈ A, (-(edgeWeight (fun _ _ => (0 : ℝ)) f : ℝ) : ℂ) = 0 := by
      apply Finset.prod_eq_zero heA
      induction e using Sym2.ind with
      | _ u v => simp [edgeWeight]
    rw [hprod, mul_zero]
  · intro h; exact absurd (Finset.empty_mem_powerset _) h

/-- `pottsZPoly` is monic of degree `Fintype.card V` (for any weights `p`). -/
lemma fieldZPoly_univ_zero_monic (G : SimpleGraph V) (p : V → V → ℝ) :
    (fieldZPoly G p Finset.univ 0).Monic ∧
    (fieldZPoly G p Finset.univ 0).natDegree = Fintype.card V := by
  have hterm : ∀ F : Finset (Sym2 V),
      ∏ C : (subGraph (Finset.univ : Finset V) F).ConnectedComponent,
        (Polynomial.X - 1 + Polynomial.C (∏ _v ∈ compVerts Finset.univ F C,
          ((1 - (0 : V → ℝ) _v.1 : ℝ) : ℂ))) =
      Polynomial.X ^ Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent := by
    intro F
    have h1 : ∀ C : (subGraph (Finset.univ : Finset V) F).ConnectedComponent,
        (Polynomial.X - 1 + Polynomial.C (∏ _v ∈ compVerts Finset.univ F C,
          ((1 - (0 : V → ℝ) _v.1 : ℝ) : ℂ))) = Polynomial.X := by
      intro C; simp
    simp_rw [h1, Finset.prod_const, Finset.card_univ]
  have hsplit : fieldZPoly G p Finset.univ 0 =
      Polynomial.X ^ Fintype.card V +
      ∑ F ∈ (inducedEdges G Finset.univ).powerset.erase ∅,
        Polynomial.C (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
          Polynomial.X ^ Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent := by
    unfold fieldZPoly
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp_rw [hterm]
    congr 1
    simp only [Finset.prod_empty, map_one, one_mul]
    congr 1
    refine Fintype.card_congr ⟨fun C => C.lift Subtype.val (by
      intro u v w _
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim (Finset.notMem_empty _ hadj.2)),
      fun v => (subGraph (Finset.univ : Finset V) ∅).connectedComponentMk ⟨v, Finset.mem_univ v⟩,
      fun C => C.ind (fun u => rfl),
      fun _ => rfl⟩
  -- Every nonempty F ⊆ inducedEdges G univ merges at least two distinct vertices, so card < |V|
  have hdeg_lt : ∀ F ∈ (inducedEdges G Finset.univ).powerset.erase ∅,
      (Polynomial.C (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
        Polynomial.X ^ Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent).degree <
      (Polynomial.X ^ Fintype.card V : Polynomial ℂ).degree := by
    intro F hF
    rw [Finset.mem_erase, Finset.mem_powerset] at hF
    obtain ⟨hFne, hFsub⟩ := hF
    obtain ⟨e, heF⟩ := Finset.ne_empty_iff_nonempty.mp hFne
    have heG : e ∈ allEdges G := (Finset.mem_filter.mp (hFsub heF)).1
    have hlt_card : Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent <
        Fintype.card V := by
      induction e using Sym2.ind with
      | _ u v =>
        have hadjG : G.Adj u v := by
          unfold allEdges at heG; rwa [SimpleGraph.mem_edgeFinset] at heG
        have huv : u ≠ v := G.ne_of_adj hadjG
        let f : V → (subGraph (Finset.univ : Finset V) F).ConnectedComponent :=
          fun x => (subGraph Finset.univ F).connectedComponentMk ⟨x, Finset.mem_univ x⟩
        have hsurj : Function.Surjective f := fun C =>
          C.ind (fun x => ⟨x.1, rfl⟩)
        have hnotinj : ¬ Function.Injective f := by
          intro hinj
          have hadjF : (subGraph (Finset.univ : Finset V) F).Adj
              ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ :=
            ⟨fun h => huv (congrArg Subtype.val h), heF⟩
          have hfeq : f u = f v := SimpleGraph.ConnectedComponent.sound hadjF.reachable
          exact huv (hinj hfeq)
        have hle : Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent ≤
            Fintype.card V := Fintype.card_le_of_surjective f hsurj
        by_contra hge
        have heq : Fintype.card V =
            Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent := by omega
        exact hnotinj ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, heq⟩).1
    calc (Polynomial.C (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
            Polynomial.X ^ Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent).degree
        ≤ (Polynomial.C (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ))).degree +
            (Polynomial.X ^ Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ = (Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent : WithBot ℕ) := zero_add _
      _ < (Fintype.card V : WithBot ℕ) := by exact_mod_cast hlt_card
      _ = (Polynomial.X ^ Fintype.card V : Polynomial ℂ).degree := by rw [Polynomial.degree_X_pow]
  set R := ∑ F ∈ (inducedEdges G Finset.univ).powerset.erase ∅,
    Polynomial.C (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
      Polynomial.X ^ Fintype.card (subGraph (Finset.univ : Finset V) F).ConnectedComponent
  have hRdeg : R.degree < (Polynomial.X ^ Fintype.card V : Polynomial ℂ).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff]
    · exact hdeg_lt
    · rw [Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe _
  rw [hsplit]
  refine ⟨(Polynomial.monic_X_pow (Fintype.card V)).add_of_left hRdeg, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hRdeg, Polynomial.natDegree_X_pow]

/-- Equivalence of `fieldZ` with the coloring expansion at every positive integer `n : ℕ` (Section 2). -/
theorem fieldZ_eq_coloringZ (G : SimpleGraph V) (p : V → V → ℝ) (n : ℕ) (hn : 0 < n)
    (S : Finset V) (A : V → ℝ) :
    fieldZ G p (n : ℂ) S A = coloringZ G p n S A := by
  unfold coloringZ
  -- Expand each edge factor `1 - p_e * 1_{mono}` via `Finset.prod_add`
  have hedge_expand : ∀ σ : S → Fin n,
      (∏ e ∈ inducedEdges G S,
        if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
        then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) =
      ∑ F ∈ (inducedEdges G S).powerset,
        (∏ e ∈ F, if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
          then (-(edgeWeight p e : ℝ) : ℂ) else 0) := by
    intro σ
    have hrew : ∀ e ∈ inducedEdges G S,
        (if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
          then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) =
        1 + (if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
          then (-(edgeWeight p e : ℝ) : ℂ) else 0) := by
      intro e _; split_ifs <;> push_cast <;> ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_one_add]
  simp_rw [hedge_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold fieldZ
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFsub : F ⊆ inducedEdges G S := Finset.mem_powerset.mp hF
  -- Filter colorings `σ` that are constant on every edge of `F`
  let isConst (σ : S → Fin n) : Prop :=
    ∀ e ∈ F, ∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩
  have hterm : ∀ σ : S → Fin n,
      (∏ v : S, if (σ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) *
      (∏ e ∈ F, if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
        then (-(edgeWeight p e : ℝ) : ℂ) else 0) =
      if isConst σ then
        (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
        (∏ v : S, if (σ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1)
      else 0 := by
    intro σ
    by_cases hc : isConst σ
    · simp only [hc, ↓reduceIte]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun e he => ?_
      split_ifs with h
      · rfl
      · exact absurd (hc e he) h
    · simp only [hc, ↓reduceIte]
      simp only [isConst, not_forall] at hc
      obtain ⟨e, he, u, hu, v, hv, huS, hvS, hne⟩ := hc
      have h0 : (∏ e' ∈ F, if (∀ u ∈ e', ∀ v ∈ e', ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
          then (-(edgeWeight p e' : ℝ) : ℂ) else 0) = 0 := by
        apply Finset.prod_eq_zero he
        split_ifs with hall
        · exact absurd (hall u hu v hv huS hvS) hne
        · rfl
      rw [h0, mul_zero]
  simp_rw [hterm]
  have hsf : (∑ σ : S → Fin n, if isConst σ then
        (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
        (∏ v : S, if (σ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1)
      else 0) =
      ∑ σ ∈ Finset.univ.filter isConst,
        (∏ e ∈ F, (-(edgeWeight p e : ℝ) : ℂ)) *
        (∏ v : S, if (σ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> rfl
  rw [hsf, ← Finset.mul_sum]
  congr 1
  -- Bijection between `isConst` colorings and `(subGraph S F).ConnectedComponent → Fin n`
  have hisConst_iff : ∀ σ : S → Fin n,
      isConst σ ↔ ∀ u v : S, (subGraph S F).Reachable u v → σ u = σ v := by
    intro σ
    constructor
    · intro hc u v hreach
      obtain ⟨w⟩ := hreach
      induction w with
      | nil => rfl
      | @cons x y z hadj _ ih =>
        have hab : σ x = σ y := hc s(x.1, y.1) hadj.2 x.1 (Sym2.mem_mk_left _ _) y.1
          (Sym2.mem_mk_right _ _) x.2 y.2
        exact hab.trans ih
    · intro hreach e he u hu v hv huS hvS
      by_cases huv : u = v
      · subst huv; rfl
      · have heq : e = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
        have hadj : (subGraph S F).Adj ⟨u, huS⟩ ⟨v, hvS⟩ :=
          ⟨fun h => huv (congrArg Subtype.val h), heq ▸ he⟩
        exact hreach ⟨u, huS⟩ ⟨v, hvS⟩ hadj.reachable
  let liftFn : ((subGraph S F).ConnectedComponent → Fin n) → (S → Fin n) :=
    fun c v => c ((subGraph S F).connectedComponentMk v)
  have hsum_eq :
      ∑ σ ∈ Finset.univ.filter isConst,
        (∏ v : S, if (σ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) =
      ∑ c : (subGraph S F).ConnectedComponent → Fin n,
        (∏ v : S, if (c ((subGraph S F).connectedComponentMk v)).val = 0
          then ((1 - A v.1 : ℝ) : ℂ) else 1) := by
    symm
    refine Finset.sum_nbij liftFn ?_ ?_ ?_ ?_
    · intro c _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hisConst_iff _).mpr fun u v h => ?_⟩
      dsimp [liftFn]; rw [SimpleGraph.ConnectedComponent.sound h]
    · intro c₁ _ c₂ _ h
      funext C
      refine C.ind fun v => ?_
      exact congrFun h v
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ
      have hr := (hisConst_iff σ).mp hσ.2
      refine ⟨fun C => C.lift σ (fun u v w _ => hr u v w.reachable), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      funext v; rfl
    · intro c _; rfl
  rw [hsum_eq]
  -- Partition `S` into connected components and factor the sum via `Fintype.prod_sum`
  have hpart : ∀ c : (subGraph S F).ConnectedComponent → Fin n,
      (∏ v : S, if (c ((subGraph S F).connectedComponentMk v)).val = 0
        then ((1 - A v.1 : ℝ) : ℂ) else 1) =
      ∏ C : (subGraph S F).ConnectedComponent,
        (if (c C).val = 0 then (∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ)) else 1) := by
    intro c
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun v : S => (subGraph S F).connectedComponentMk v)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun C _ => ?_
    have hfilt : Finset.univ.filter (fun v : S => (subGraph S F).connectedComponentMk v = C) =
        compVerts S F C := rfl
    rw [hfilt]
    split_ifs with h0
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hvC : (subGraph S F).connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
      simp only [hvC, h0, ↓reduceIte]
    · apply Finset.prod_eq_one
      intro v hv
      have hvC : (subGraph S F).connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
      simp only [hvC, h0, ↓reduceIte]
  simp_rw [hpart]
  rw [← Fintype.prod_sum (fun C (k : Fin n) =>
    if k.val = 0 then (∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ)) else 1)]
  refine Finset.prod_congr rfl fun C _ => ?_
  let k0 : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  have h0val : (if k0.val = 0 then (∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ)) else 1) =
      ∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ) := by simp [k0]
  have hrest : ∑ k ∈ Finset.univ.erase k0,
      (if k.val = 0 then (∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ)) else 1) = (n : ℂ) - 1 := by
    have h1 : ∀ k ∈ Finset.univ.erase k0,
        (if k.val = 0 then (∏ v ∈ compVerts S F C, ((1 - A v.1 : ℝ) : ℂ)) else (1 : ℂ)) = 1 := by
      intro k hk
      have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
      have hnz : ¬ k.val = 0 := fun hz => hne (Fin.ext hz)
      simp only [hnz, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn]
    simp
  rw [h0val, hrest, add_comm]

/-! ## Lemma 2.1: Exact field identities for all `q ∈ ℂ` -/

private lemma polynomial_eq_of_eq_on_pos_nat {P Q : Polynomial ℂ}
    (h : ∀ n : ℕ, 0 < n → P.eval (n : ℂ) = Q.eval (n : ℂ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  set N := (P - Q).natDegree + 1
  have hinf : (Finset.Icc 1 (N + 1)).card ≤ (P - Q).roots.card := by
    have hsub_fin : (Finset.Icc 1 (N + 1)).image (fun k : ℕ => (k : ℂ)) ⊆
        (P - Q).roots.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
        Polynomial.eval_sub, h k (Finset.mem_Icc.mp hk).1, sub_self]
    calc (Finset.Icc 1 (N + 1)).card
        = ((Finset.Icc 1 (N + 1)).image (fun k : ℕ => (k : ℂ))).card := by
          symm; exact Finset.card_image_of_injective _ Nat.cast_injective
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub_fin
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
  have hle := Polynomial.card_roots' (P - Q)
  rw [Nat.card_Icc] at hinf
  omega

/-- Auxiliary coloring decomposition on `S` isolating vertex `i ∈ S`. -/
private lemma coloringZ_split_vertex {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (n : ℕ) (hn : 0 < n) (S : Finset V) (A : V → ℝ)
    {i : V} (hi : i ∈ S) :
      coloringZ G p n S A =
      ((1 - A i : ℝ) : ℂ) * coloringZ G p n (S.erase i) (fieldOr A (nbhdField p i)) +
      ∑ σ : S → Fin n, if (σ ⟨i, hi⟩).val = 0 then 0 else
        (∏ v : S, if (σ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) *
        (∏ e ∈ inducedEdges G S,
          if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
          then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) := by
  unfold coloringZ
  -- Split `∑ σ` into `σ i = 0` vs `σ i ≠ 0`
  have hsplit : ∀ f : (S → Fin n) → ℂ,
      ∑ σ : S → Fin n, f σ =
        (∑ σ ∈ Finset.univ.filter (fun σ : S → Fin n => (σ ⟨i, hi⟩).val = 0), f σ) +
        (∑ σ : S → Fin n, if (σ ⟨i, hi⟩).val = 0 then 0 else f σ) := by
    intro f
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (S → Fin n))
      (fun σ => (σ ⟨i, hi⟩).val = 0) f
    rw [← h1]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  rw [hsplit]
  congr 1
  -- Bijection between `{σ : S → Fin n | σ i = 0}` and `τ : S.erase i → Fin n`
  let ext (τ : S.erase i → Fin n) : S → Fin n := fun v =>
    if hv : v.1 = i then ⟨0, hn⟩ else τ ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij ext ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [ext]⟩
  · intro τ₁ _ τ₂ _ h
    funext v
    have hvne : v.1 ≠ i := (Finset.mem_erase.mp v.2).1
    have hvS : v.1 ∈ S := (Finset.mem_erase.mp v.2).2
    have := congrFun h ⟨v.1, hvS⟩
    simpa [ext, hvne] using this
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter] at hσ
    refine ⟨fun v => σ ⟨v.1, (Finset.mem_erase.mp v.2).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    funext v
    by_cases hv : v.1 = i
    · have hveq : v = ⟨i, hi⟩ := Subtype.ext hv
      rw [hveq]; simp only [ext, ↓reduceDIte]
      exact Fin.ext hσ.2.symm
    · simp [ext, hv]
  · intro τ _
    -- Factor out vertex `i` and incident edges `s(i, u)` from `ext τ`
    have hV : (∏ v : S, if (ext τ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) =
        ((1 - A i : ℝ) : ℂ) *
        (∏ v : S.erase i, if (τ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : S))]
      have hvi : (if (ext τ ⟨i, hi⟩).val = 0 then ((1 - A i : ℝ) : ℂ) else 1) = ((1 - A i : ℝ) : ℂ) := by
        simp [ext]
      rw [hvi]
      congr 1
      refine Finset.prod_nbij (fun v : S.erase i => (⟨v.1, (Finset.mem_erase.mp v.2).2⟩ : S))
        ?_ ?_ ?_ ?_ |>.symm
      · intro v _; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; intro h; exact (Finset.mem_erase.mp v.2).1 (congrArg Subtype.val h)
      · intro v₁ _ v₂ _ h; exact Subtype.ext (congrArg (fun x : S => x.1) h)
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_erase] at hv
        have hne : v.1 ≠ i := fun h => hv.1 (Subtype.ext h)
        exact ⟨⟨v.1, Finset.mem_erase.mpr ⟨hne, v.2⟩⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro v _
        have hne : v.1 ≠ i := (Finset.mem_erase.mp v.2).1
        simp [ext, hne]
    -- Split `inducedEdges G S` into `inducedEdges G (S.erase i)` and edges incident to `i`
    have hE_sub : inducedEdges G (S.erase i) ⊆ inducedEdges G S := by
      intro e he
      simp only [inducedEdges, Finset.mem_filter] at he ⊢
      exact ⟨he.1, fun v hv => (Finset.mem_erase.mp (he.2 v hv)).2⟩
    have hE_split : (∏ e ∈ inducedEdges G S,
        if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), ext τ ⟨u, hu⟩ = ext τ ⟨v, hv⟩)
        then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) =
        (∏ e ∈ inducedEdges G (S.erase i),
          if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S.erase i) (hv : v ∈ S.erase i), τ ⟨u, hu⟩ = τ ⟨v, hv⟩)
          then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) *
        (∏ v : S.erase i, if (τ v).val = 0 then ((1 - p i v.1 : ℝ) : ℂ) else 1) := by
      rw [← Finset.prod_sdiff hE_sub, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun e he => ?_
        have hall : ∀ v ∈ e, v ∈ S.erase i := (Finset.mem_filter.mp he).2
        have hiff : (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), ext τ ⟨u, hu⟩ = ext τ ⟨v, hv⟩) ↔
            (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S.erase i) (hv : v ∈ S.erase i), τ ⟨u, hu⟩ = τ ⟨v, hv⟩) := by
          constructor
          · intro h u hu v hv hu' hv'
            have hu_ne : u ≠ i := (Finset.mem_erase.mp hu').1
            have hv_ne : v ≠ i := (Finset.mem_erase.mp hv').1
            have := h u hu v hv (Finset.mem_erase.mp hu').2 (Finset.mem_erase.mp hv').2
            simpa [ext, hu_ne, hv_ne] using this
          · intro h u hu v hv huS hvS
            have hu' := hall u hu
            have hv' := hall v hv
            have hu_ne : u ≠ i := (Finset.mem_erase.mp hu').1
            have hv_ne : v ≠ i := (Finset.mem_erase.mp hv').1
            simpa [ext, hu_ne, hv_ne] using h u hu v hv hu' hv'
        simp [hiff]
      · -- Edges in `inducedEdges G S \ inducedEdges G (S.erase i)` are exactly `{s(i, u) | u ∈ S.erase i, G.Adj i u}`
        have hprod_adj : (∏ v : S.erase i, if (τ v).val = 0 then ((1 - p i v.1 : ℝ) : ℂ) else 1) =
            ∏ v ∈ Finset.univ.filter (fun v : S.erase i => G.Adj i v.1),
              if (τ v).val = 0 then ((1 - p i v.1 : ℝ) : ℂ) else 1 := by
          symm
          apply Finset.prod_subset (Finset.filter_subset _ _)
          intro v _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          rw [hp.zero_of_not_adj i v.1 hnot]
          simp
        rw [hprod_adj]
        symm
        refine Finset.prod_nbij (fun v : S.erase i => s(i, v.1)) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [Finset.mem_sdiff]
          constructor
          · simp only [inducedEdges, allEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            refine ⟨hv, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact hi
            · exact (Finset.mem_erase.mp v.2).2
          · simp only [inducedEdges, Finset.mem_filter, not_and]
            intro _ hall
            exact (Finset.mem_erase.mp (hall i (Sym2.mem_mk_left i v.1))).1 rfl
        · intro v₁ _ v₂ _ h
          have heq := (Sym2.eq_iff.mp h)
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Subtype.ext h2
          · exact absurd h1.symm (Finset.mem_erase.mp v₂.2).1
        · intro e he
          rw [Finset.mem_coe, Finset.mem_sdiff] at he
          obtain ⟨heS, henot⟩ := he
          simp only [inducedEdges, Finset.mem_filter] at heS henot
          have hi_mem : i ∈ e := by
            by_contra hni
            exact henot ⟨heS.1, fun w hw => Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hw), heS.2 w hw⟩⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : G.Adj a b := by
              unfold allEdges at heS
              exact SimpleGraph.mem_edgeFinset.mp heS.1
            rcases Sym2.mem_iff.mp hi_mem with rfl | rfl
            · refine ⟨⟨b, Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, heS.2 b (Sym2.mem_mk_right _ _)⟩⟩, ?_, rfl⟩
              simp [hadj]
            · refine ⟨⟨a, Finset.mem_erase.mpr ⟨G.ne_of_adj hadj, heS.2 a (Sym2.mem_mk_left _ _)⟩⟩, ?_, Sym2.eq_swap⟩
              simp [hadj.symm]
        · intro v _
          have hne : v.1 ≠ i := (Finset.mem_erase.mp v.2).1
          rw [hp.edgeWeight_mk i v.1]
          have hiff : (∀ u ∈ s(i, v.1), ∀ w ∈ s(i, v.1), ∀ (hu : u ∈ S) (hw : w ∈ S),
              ext τ ⟨u, hu⟩ = ext τ ⟨w, hw⟩) ↔ (τ v).val = 0 := by
            constructor
            · intro h
              have := h i (Sym2.mem_mk_left _ _) v.1 (Sym2.mem_mk_right _ _) hi (Finset.mem_erase.mp v.2).2
              simp only [ext, ↓reduceDIte, hne] at this
              exact congrArg Fin.val this.symm
            · intro h0 u hu w hw huS hwS
              have hval : ∀ x ∈ s(i, v.1), ∀ (hx : x ∈ S), ext τ ⟨x, hx⟩ = ⟨0, hn⟩ := by
                intro x hx hxS
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · simp [ext]
                · simp only [ext, hne, ↓reduceDIte]
                  exact Fin.ext h0
              rw [hval u hu huS, hval w hw hwS]
          exact if_congr hiff.symm rfl rfl
    rw [hV, hE_split]
    have hmerge : (∏ v : S.erase i, if (τ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) *
        (∏ v : S.erase i, if (τ v).val = 0 then ((1 - p i v.1 : ℝ) : ℂ) else 1) =
        ∏ v : S.erase i, if (τ v).val = 0 then ((1 - fieldOr A (nbhdField p i) v.1 : ℝ) : ℂ) else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      split_ifs
      · rw [one_sub_fieldOr, nbhdField]; push_cast; ring
      · simp
    rw [← mul_assoc]
    calc ((1 - A i : ℝ) : ℂ) *
          (∏ v : S.erase i, if (τ v).val = 0 then ((1 - fieldOr A (nbhdField p i) v.1 : ℝ) : ℂ) else 1) *
          (∏ e ∈ inducedEdges G (S.erase i),
            if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S.erase i) (hv : v ∈ S.erase i), τ ⟨u, hu⟩ = τ ⟨v, hv⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)
        = ((1 - A i : ℝ) : ℂ) *
          ((∏ v : S.erase i, if (τ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) *
           (∏ v : S.erase i, if (τ v).val = 0 then ((1 - p i v.1 : ℝ) : ℂ) else 1)) *
          (∏ e ∈ inducedEdges G (S.erase i),
            if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S.erase i) (hv : v ∈ S.erase i), τ ⟨u, hu⟩ = τ ⟨v, hv⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) := by rw [hmerge]
      _ = ((1 - A i : ℝ) : ℂ) *
          (∏ v : S.erase i, if (τ v).val = 0 then ((1 - A v.1 : ℝ) : ℂ) else 1) *
          ((∏ e ∈ inducedEdges G (S.erase i),
            if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S.erase i) (hv : v ∈ S.erase i), τ ⟨u, hu⟩ = τ ⟨v, hv⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) *
           (∏ v : S.erase i, if (τ v).val = 0 then ((1 - p i v.1 : ℝ) : ℂ) else 1)) := by ring

/-- Lemma 2.1 (part 1): `Z_S(0) = q * Z_{S \ {v}}(N_v)` for all `q ∈ ℂ`. -/
theorem fieldZ_zero_eq_mul_erase {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S : Finset V) {v : V} (hv : v ∈ S) :
    fieldZ G p q S 0 = q * fieldZ G p q (S.erase v) (nbhdField p v) := by
  have hpoly : fieldZPoly G p S 0 = Polynomial.X * fieldZPoly G p (S.erase v) (nbhdField p v) := by
    apply polynomial_eq_of_eq_on_pos_nat
    intro n hn
    rw [Polynomial.eval_mul, Polynomial.eval_X, fieldZPoly_eval, fieldZPoly_eval,
      fieldZ_eq_coloringZ G p n hn, fieldZ_eq_coloringZ G p n hn]
    -- At `A = 0`, all `n` choices of `σ v = c` give the exact same sum as `σ v = 0` by color swap
    have hcolor : ∀ c : Fin n,
        (∑ σ ∈ Finset.univ.filter (fun σ : S → Fin n => σ ⟨v, hv⟩ = c),
          (∏ _u : S, if (σ _u).val = 0 then ((1 - (0 : V → ℝ) _u.1 : ℝ) : ℂ) else 1) *
          (∏ e ∈ inducedEdges G S,
            if (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)) =
        coloringZ G p n (S.erase v) (nbhdField p v) := by
      intro c
      let sw : Equiv.Perm (Fin n) := Equiv.swap c ⟨0, hn⟩
      have hbij : (∑ σ ∈ Finset.univ.filter (fun σ : S → Fin n => σ ⟨v, hv⟩ = c),
          (∏ e ∈ inducedEdges G S,
            if (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)) =
          (∑ σ ∈ Finset.univ.filter (fun σ : S → Fin n => (σ ⟨v, hv⟩).val = 0),
            (∏ e ∈ inducedEdges G S,
              if (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩)
              then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)) := by
        refine Finset.sum_nbij (fun σ u => sw (σ u)) ?_ ?_ ?_ ?_
        · intro σ hσ
          rw [Finset.mem_filter] at hσ ⊢
          exact ⟨Finset.mem_univ _, by simp [sw, hσ.2]⟩
        · intro σ₁ _ σ₂ _ h
          funext u; exact sw.injective (congrFun h u)
        · intro σ hσ
          rw [Finset.mem_coe, Finset.mem_filter] at hσ
          refine ⟨fun u => sw.symm (σ u), ?_, by funext u; simp⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have : σ ⟨v, hv⟩ = ⟨0, hn⟩ := Fin.ext hσ.2
          simp [sw, this]
        · intro σ _
          refine Finset.prod_congr rfl fun e _ => ?_
          have hiff : (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩) ↔
              (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), sw (σ ⟨u, hu⟩) = sw (σ ⟨w, hw⟩)) :=
            ⟨fun h u hu w hw huS hwS => congrArg sw (h u hu w hw huS hwS),
             fun h u hu w hw huS hwS => sw.injective (h u hu w hw huS hwS)⟩
          exact if_congr hiff rfl rfl
      have hv1 : ∀ σ : S → Fin n,
          (∏ _u : S, if (σ _u).val = 0 then ((1 - (0 : V → ℝ) _u.1 : ℝ) : ℂ) else (1 : ℂ)) = 1 := by
        intro σ; simp
      simp_rw [hv1, one_mul]
      rw [hbij]
      -- Now match the `σ v = 0` sum with `coloringZ_split_vertex` at `A = 0`!
      have hsp := coloringZ_split_vertex hp n hn S 0 hv
      have hsp' : coloringZ G p n S 0 -
          (∑ σ : S → Fin n, if (σ ⟨v, hv⟩).val = 0 then 0 else
            (∏ u : S, if (σ u).val = 0 then ((1 - (0 : V → ℝ) u.1 : ℝ) : ℂ) else 1) *
            (∏ e ∈ inducedEdges G S,
              if (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩)
              then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)) =
          coloringZ G p n (S.erase v) (nbhdField p v) := by
        rw [hsp, fieldOr_zero_left]
        simp
      rw [← hsp']
      unfold coloringZ
      simp_rw [hv1, one_mul]
      have hcomp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (S → Fin n))
        (fun σ => (σ ⟨v, hv⟩).val = 0)
        (fun σ => ∏ e ∈ inducedEdges G S,
          if (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩)
          then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)
      have hite : (∑ σ : S → Fin n, if (σ ⟨v, hv⟩).val = 0 then 0 else
          ∏ e ∈ inducedEdges G S,
            if (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1) =
          ∑ σ ∈ Finset.univ.filter (fun σ : S → Fin n => ¬ (σ ⟨v, hv⟩).val = 0),
            ∏ e ∈ inducedEdges G S,
              if (∀ u ∈ e, ∀ w ∈ e, ∀ (hu : u ∈ S) (hw : w ∈ S), σ ⟨u, hu⟩ = σ ⟨w, hw⟩)
              then ((1 - edgeWeight p e : ℝ) : ℂ) else 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      rw [hite]
      linear_combination hcomp
    conv_lhs => unfold coloringZ
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : S → Fin n => σ ⟨v, hv⟩)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp_rw [hcolor, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa [fieldZPoly_eval] using congrArg (fun P => Polynomial.eval q P) hpoly

/-- Lemma 2.1 (part 2): exact first finite difference / multiaffine derivative identity for all `q ∈ ℂ`. -/
theorem fieldZ_update_sub {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S : Finset V) (A : V → ℝ) {i : V} (hi : i ∈ S)
    (t₁ t₂ : ℝ) :
    fieldZ G p q S (Function.update A i t₂) - fieldZ G p q S (Function.update A i t₁) =
      -((t₂ - t₁ : ℝ) : ℂ) * fieldZ G p q (S.erase i) (fieldOr A (nbhdField p i)) := by
  have hpoly : fieldZPoly G p S (Function.update A i t₂) -
      fieldZPoly G p S (Function.update A i t₁) =
      Polynomial.C (-((t₂ - t₁ : ℝ) : ℂ)) *
        fieldZPoly G p (S.erase i) (fieldOr A (nbhdField p i)) := by
    apply polynomial_eq_of_eq_on_pos_nat
    intro n hn
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      fieldZPoly_eval, fieldZPoly_eval, fieldZPoly_eval,
      fieldZ_eq_coloringZ G p n hn, fieldZ_eq_coloringZ G p n hn, fieldZ_eq_coloringZ G p n hn]
    have hs2 := coloringZ_split_vertex hp n hn S (Function.update A i t₂) hi
    have hs1 := coloringZ_split_vertex hp n hn S (Function.update A i t₁) hi
    have hrest_eq :
        (∑ σ : S → Fin n, if (σ ⟨i, hi⟩).val = 0 then 0 else
          (∏ v : S, if (σ v).val = 0 then ((1 - Function.update A i t₂ v.1 : ℝ) : ℂ) else 1) *
          (∏ e ∈ inducedEdges G S,
            if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)) =
        (∑ σ : S → Fin n, if (σ ⟨i, hi⟩).val = 0 then 0 else
          (∏ v : S, if (σ v).val = 0 then ((1 - Function.update A i t₁ v.1 : ℝ) : ℂ) else 1) *
          (∏ e ∈ inducedEdges G S,
            if (∀ u ∈ e, ∀ v ∈ e, ∀ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = σ ⟨v, hv⟩)
            then ((1 - edgeWeight p e : ℝ) : ℂ) else 1)) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs with h0
      · rfl
      · congr 1
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases hvi : v.1 = i
        · have hveq : v = ⟨i, hi⟩ := Subtype.ext hvi
          simp only [hveq, h0, ↓reduceIte]
        · simp [Function.update_of_ne hvi]
    have herase_eq : ∀ t : ℝ,
        coloringZ G p n (S.erase i) (fieldOr (Function.update A i t) (nbhdField p i)) =
        coloringZ G p n (S.erase i) (fieldOr A (nbhdField p i)) := by
      intro t
      rw [← fieldZ_eq_coloringZ G p n hn, ← fieldZ_eq_coloringZ G p n hn]
      apply fieldZ_depends_on_S
      intro v hv
      have hne : v ≠ i := (Finset.mem_erase.mp hv).1
      simp [fieldOr, Function.update_of_ne hne]
    rw [hs2, hs1, hrest_eq, herase_eq t₂, herase_eq t₁]
    simp only [Function.update_self]
    push_cast; ring
  simpa [fieldZPoly_eval, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using
    congrArg (fun P => Polynomial.eval q P) hpoly

/-- Lemma 2.1 (part 3): exact second finite difference retaining `β_{ij} = 1 - p_{ij}`. -/
theorem fieldZ_second_diff {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S : Finset V) (A : V → ℝ)
    {i j : V} (_hi : i ∈ S) (hj : j ∈ S.erase i) (t₁ t₂ : ℝ) :
    fieldZ G p q (S.erase i) (fieldOr (Function.update A j t₂) (nbhdField p i)) -
    fieldZ G p q (S.erase i) (fieldOr (Function.update A j t₁) (nbhdField p i)) =
      -((beta p i j * (t₂ - t₁) : ℝ) : ℂ) *
        fieldZ G p q ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)) := by
  have hupd : ∀ t : ℝ,
      fieldOr (Function.update A j t) (nbhdField p i) =
      Function.update (fieldOr A (nbhdField p i)) j (p i j + beta p i j * t) := by
    intro t; funext u
    by_cases huj : u = j
    · subst huj; simp [fieldOr, nbhdField, beta]; ring
    · simp [fieldOr, Function.update_of_ne huj]
  rw [hupd t₂, hupd t₁, fieldZ_update_sub hp q (S.erase i) (fieldOr A (nbhdField p i)) hj]
  congr 1
  push_cast; ring

/-- Multiaffine affine-combination identity in a single coordinate `i ∈ S`. -/
lemma fieldZ_affine_coord {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S : Finset V) (A : V → ℝ) {i : V} (hi : i ∈ S) :
    fieldZ G p q S A =
      ((1 - A i : ℝ) : ℂ) * fieldZ G p q S (Function.update A i 0) +
      ((A i : ℝ) : ℂ) * fieldZ G p q S (Function.update A i 1) := by
  have h1 := fieldZ_update_sub hp q S A hi 0 (A i)
  have h2 := fieldZ_update_sub hp q S A hi 0 1
  rw [Function.update_eq_self] at h1
  have h2' : fieldZ G p q (S.erase i) (fieldOr A (nbhdField p i)) =
      fieldZ G p q S (Function.update A i 0) - fieldZ G p q S (Function.update A i 1) := by
    push_cast at h2; linear_combination h2
  rw [h2'] at h1
  push_cast at h1 ⊢
  linear_combination h1

/-- Multiaffine Bernoulli expectation formula over any subset `T ⊆ S`. -/
theorem fieldZ_bernoulli_subset {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S T : Finset V) (hTS : T ⊆ S) (A : V → ℝ) :
    fieldZ G p q S A =
      ∑ B ∈ T.powerset,
        ((∏ v ∈ T, if v ∈ B then A v else 1 - A v : ℝ) : ℂ) *
        fieldZ G p q S (fun v => if v ∈ T then (if v ∈ B then 1 else 0) else A v) := by
  induction T using Finset.induction_on generalizing A with
  | empty =>
    simp
  | insert i U hiU ih =>
    have hiS : i ∈ S := hTS (Finset.mem_insert_self i U)
    have hUS : U ⊆ S := Finset.Subset.trans (Finset.subset_insert i U) hTS
    rw [fieldZ_affine_coord hp q S A hiS]
    rw [ih hUS (Function.update A i 0), ih hUS (Function.update A i 1)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro B₁ hB₁ B₂ hB₂ heq
        have h1 : i ∉ B₁ := fun h => hiU (Finset.mem_powerset.mp hB₁ h)
        have h2 : i ∉ B₂ := fun h => hiU (Finset.mem_powerset.mp hB₂ h)
        exact Finset.erase_insert h1 ▸ Finset.erase_insert h2 ▸ congrArg (Finset.erase · i) heq)]
      congr 1
      · refine Finset.sum_congr rfl fun B hB => ?_
        have hiB : i ∉ B := fun h => hiU (Finset.mem_powerset.mp hB h)
        rw [Finset.prod_insert hiU, ← mul_assoc]; simp only [hiB, ↓reduceIte]
        congr 1
        · push_cast; congr 1
          refine Finset.prod_congr rfl fun v hv => ?_
          have hvi : v ≠ i := fun h => hiU (h ▸ hv)
          simp [Function.update_of_ne hvi]
        · apply fieldZ_depends_on_S
          intro v _
          by_cases hvi : v = i
          · subst hvi; simp [hiU, hiB]
          · simp [hvi]
      · refine Finset.sum_congr rfl fun B hB => ?_
        have hiB : i ∉ B := fun h => hiU (Finset.mem_powerset.mp hB h)
        rw [Finset.prod_insert hiU, ← mul_assoc]; simp only [Finset.mem_insert_self i B, ↓reduceIte]
        congr 1
        · push_cast; congr 1
          refine Finset.prod_congr rfl fun v hv => ?_
          have hvi : v ≠ i := fun h => hiU (h ▸ hv)
          simp [hvi]
        · apply fieldZ_depends_on_S
          intro v _
          by_cases hvi : v = i
          · subst hvi; simp [hiU]
          · simp [hvi]
    · rw [Finset.disjoint_left]
      intro B hB hB'
      rw [Finset.mem_image] at hB'
      obtain ⟨C, _, rfl⟩ := hB'
      exact hiU (Finset.mem_powerset.mp hB (Finset.mem_insert_self i C))

private lemma hasDerivAt_fieldZ_line_subset {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (T : Finset V) :
    ∀ (S : Finset V), T ⊆ S → ∀ (A u : V → ℝ) (s : ℝ),
      HasDerivAt (fun t : ℝ => fieldZ G p q S (fun v => if v ∈ T then A v + t * u v else A v))
        (- ∑ i ∈ T, ((u i : ℝ) : ℂ) *
          fieldZ G p q (S.erase i)
            (fieldOr (fun v => if v ∈ T then A v + s * u v else A v) (nbhdField p i))) s := by
  induction T using Finset.induction_on with
  | empty =>
    intro S _ A u s
    simpa using hasDerivAt_const s (fieldZ G p q S A)
  | insert i U hiU ih =>
    intro S hTS A u s
    have hiS : i ∈ S := hTS (Finset.mem_insert_self i U)
    have hUS : U ⊆ S := Finset.Subset.trans (Finset.subset_insert i U) hTS
    have hU_erase : U ⊆ S.erase i := fun v hv =>
      Finset.mem_erase.mpr ⟨fun h => hiU (h ▸ hv), hUS hv⟩
    let B (t : ℝ) : V → ℝ := fun v => if v ∈ U then A v + t * u v else A v
    let Bfull (t : ℝ) : V → ℝ := fun v => if v ∈ insert i U then A v + t * u v else A v
    have hsplit : ∀ t : ℝ,
        fieldZ G p q S (Bfull t) =
        fieldZ G p q S (Function.update (B t) i 0) -
        ((A i + t * u i : ℝ) : ℂ) * fieldZ G p q (S.erase i) (fieldOr (B t) (nbhdField p i)) := by
      intro t
      have h1 := fieldZ_update_sub hp q S (B t) hiS 0 (A i + t * u i)
      have heq1 : Function.update (B t) i (A i + t * u i) = Bfull t := by
        funext v
        by_cases hvi : v = i
        · subst hvi; simp [Bfull]
        · simp [B, Bfull, hvi]
      rw [heq1] at h1
      push_cast at h1 ⊢
      linear_combination h1
    change HasDerivAt (fun t : ℝ => fieldZ G p q S (Bfull t)) _ s
    simp_rw [hsplit]
    -- Derivative of term 1 via `ih` on `(S, update A i 0, u)`
    have hd1 : HasDerivAt (fun t : ℝ => fieldZ G p q S (Function.update (B t) i 0))
        (- ∑ j ∈ U, ((u j : ℝ) : ℂ) *
          fieldZ G p q (S.erase j) (fieldOr (Function.update (B s) i 0) (nbhdField p j))) s := by
      have hfn : ∀ t : ℝ, Function.update (B t) i 0 =
          (fun v => if v ∈ U then Function.update A i 0 v + t * u v else Function.update A i 0 v) := by
        intro t; funext v
        by_cases hvi : v = i
        · subst hvi; simp [hiU]
        · simp [B, Function.update_of_ne hvi]
      simp_rw [hfn]
      exact ih S hUS (Function.update A i 0) u s
    -- Derivative of `fieldZ (S.erase i) (fieldOr (B t) N_i)` via `ih`
    have hd2_fac : HasDerivAt (fun t : ℝ => fieldZ G p q (S.erase i) (fieldOr (B t) (nbhdField p i)))
        (- ∑ j ∈ U, ((beta p i j * u j : ℝ) : ℂ) *
          fieldZ G p q ((S.erase i).erase j)
            (fieldOr (fieldOr (B s) (nbhdField p i)) (nbhdField p j))) s := by
      have hfn : ∀ t : ℝ, fieldOr (B t) (nbhdField p i) =
          (fun v => if v ∈ U then fieldOr A (nbhdField p i) v + t * (beta p i v * u v)
                    else fieldOr A (nbhdField p i) v) := by
        intro t; funext v
        by_cases hv : v ∈ U
        · simp only [B, fieldOr, nbhdField, beta, hv, ↓reduceIte]; ring
        · simp only [B, fieldOr, nbhdField, hv, ↓reduceIte]
      simp_rw [hfn]
      exact ih (S.erase i) hU_erase (fieldOr A (nbhdField p i)) (fun v => beta p i v * u v) s
    -- Derivative of the real-affine scalar `t ↦ ((A i + t * u i : ℝ) : ℂ)`
    have hd_lin : HasDerivAt (fun t : ℝ => ((A i + t * u i : ℝ) : ℂ)) ((u i : ℝ) : ℂ) s := by
      have hR : HasDerivAt (fun t : ℝ => A i + t * u i) (u i) s := by
        simpa using (hasDerivAt_const s (A i)).fun_add ((hasDerivAt_id s).mul_const (u i))
      exact hR.ofReal_comp
    have hcomb := hd1.sub (hd_lin.mul hd2_fac)
    convert hcomb using 1
    -- Match the sum over `insert i U` using `fieldZ_second_diff`
    rw [Finset.sum_insert hiU]
    have hterm_i : fieldZ G p q (S.erase i) (fieldOr (Bfull s) (nbhdField p i)) =
        fieldZ G p q (S.erase i) (fieldOr (B s) (nbhdField p i)) := by
      apply fieldZ_depends_on_S
      intro v hv
      have hne : v ≠ i := (Finset.mem_erase.mp hv).1
      simp [B, Bfull, fieldOr, hne]
    rw [hterm_i]
    have hsum_U : ∑ j ∈ U, ((u j : ℝ) : ℂ) *
        fieldZ G p q (S.erase j) (fieldOr (Bfull s) (nbhdField p j)) =
      (∑ j ∈ U, ((u j : ℝ) : ℂ) *
        fieldZ G p q (S.erase j) (fieldOr (Function.update (B s) i 0) (nbhdField p j))) -
      ((A i + s * u i : ℝ) : ℂ) *
        (∑ j ∈ U, ((beta p i j * u j : ℝ) : ℂ) *
          fieldZ G p q ((S.erase i).erase j)
            (fieldOr (fieldOr (B s) (nbhdField p i)) (nbhdField p j))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjS : j ∈ S := hUS hj
      have hij : i ≠ j := fun h => hiU (h ▸ hj)
      have hi_ej : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hiS⟩
      have h2 := fieldZ_second_diff hp q S (B s) hjS hi_ej 0 (A i + s * u i)
      have hupd_eq : Function.update (B s) i (A i + s * u i) = Bfull s := by
        funext v
        by_cases hvi : v = i
        · subst hvi; simp [Bfull]
        · simp [B, Bfull, hvi]
      rw [hupd_eq, sub_zero, hp.beta_symm j i, Finset.erase_right_comm] at h2
      have hor_comm : fieldOr (fieldOr (B s) (nbhdField p j)) (nbhdField p i) =
          fieldOr (fieldOr (B s) (nbhdField p i)) (nbhdField p j) := by
        rw [fieldOr_assoc, fieldOr_comm (nbhdField p j), ← fieldOr_assoc]
      rw [hor_comm] at h2
      have h2' : fieldZ G p q (S.erase j) (fieldOr (Bfull s) (nbhdField p j)) =
          fieldZ G p q (S.erase j) (fieldOr (Function.update (B s) i 0) (nbhdField p j)) -
          ((beta p i j * (A i + s * u i) : ℝ) : ℂ) *
            fieldZ G p q ((S.erase i).erase j)
              (fieldOr (fieldOr (B s) (nbhdField p i)) (nbhdField p j)) := by
        linear_combination h2
      rw [h2']
      push_cast; ring
    rw [hsum_U]
    ring

/-- First derivative of `t ↦ Z_S(A + t • u)` along any real line (Lemma 2.1). -/
theorem hasDerivAt_fieldZ_line {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S : Finset V) (A u : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => fieldZ G p q S (fun v => A v + t * u v))
      (- ∑ i ∈ S, ((u i : ℝ) : ℂ) *
        fieldZ G p q (S.erase i) (fieldOr (fun v => A v + s * u v) (nbhdField p i))) s := by
  have hS := hasDerivAt_fieldZ_line_subset hp q S S (Finset.Subset.refl S) A u s
  have hfn : (fun t : ℝ => fieldZ G p q S (fun v => if v ∈ S then A v + t * u v else A v)) =
      (fun t : ℝ => fieldZ G p q S (fun v => A v + t * u v)) := by
    funext t; apply fieldZ_depends_on_S; intro v hv; simp [hv]
  rw [hfn] at hS
  convert hS using 2
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  apply fieldZ_depends_on_S
  intro v hv
  simp [fieldOr, (Finset.mem_erase.mp hv).2]

/-- Second derivative of `t ↦ Z_S(A + t • u)` along any real line (Lemma 2.1). -/
theorem hasDerivAt_fieldZ_line_second {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S : Finset V) (A u : V → ℝ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => - ∑ i ∈ S, ((u i : ℝ) : ℂ) *
        fieldZ G p q (S.erase i) (fieldOr (fun v => A v + t * u v) (nbhdField p i)))
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        ((u i * u j * beta p i j : ℝ) : ℂ) *
          fieldZ G p q ((S.erase i).erase j)
            (fieldOr (fieldOr (fun v => A v + s * u v) (nbhdField p i)) (nbhdField p j))) s := by
  have hterm : ∀ i ∈ S,
      HasDerivAt
        (fun t : ℝ => ((u i : ℝ) : ℂ) *
          fieldZ G p q (S.erase i) (fieldOr (fun v => A v + t * u v) (nbhdField p i)))
        (- ∑ j ∈ S.erase i, ((u i * u j * beta p i j : ℝ) : ℂ) *
          fieldZ G p q ((S.erase i).erase j)
            (fieldOr (fieldOr (fun v => A v + s * u v) (nbhdField p i)) (nbhdField p j))) s := by
    intro i _
    have hfn : (fun t : ℝ => fieldZ G p q (S.erase i)
        (fieldOr (fun v => A v + t * u v) (nbhdField p i))) =
        (fun t : ℝ => fieldZ G p q (S.erase i)
          (fun v => fieldOr A (nbhdField p i) v + t * (beta p i v * u v))) := by
      funext t; congr 1; funext v; dsimp [fieldOr, nbhdField, beta]; ring
    have hd := hasDerivAt_fieldZ_line hp q (S.erase i)
      (fieldOr A (nbhdField p i)) (fun v => beta p i v * u v) s
    rw [← hfn] at hd
    have hmul := hd.const_mul ((u i : ℝ) : ℂ)
    convert hmul using 1
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : (fun v => fieldOr A (nbhdField p i) v + s * (beta p i v * u v)) =
        fieldOr (fun v => A v + s * u v) (nbhdField p i) := by
      funext v; dsimp [fieldOr, nbhdField, beta]; ring
    rw [harg]
    push_cast; ring
  have hsum := HasDerivAt.fun_sum hterm
  have hneg := hsum.neg
  convert hneg using 1
  rw [Finset.sum_neg_distrib, neg_neg]

/-! ## Normalized ratio and field identities (`Q_S`, `R(S, v)`) -/

lemma fieldQ_zero {G : SimpleGraph V} {p : V → V → ℝ} {q : ℂ} {S : Finset V}
    (hZ : fieldZ G p q S 0 ≠ 0) :
    fieldQ G p q S 0 = 1 :=
  div_self hZ

lemma fieldZ_eq_mul_delRatio {G : SimpleGraph V} {p : V → V → ℝ} {q : ℂ} {S : Finset V} {v : V}
    (hq : q ≠ 0) (hZv : fieldZ G p q (S.erase v) 0 ≠ 0) :
    fieldZ G p q S 0 = q * delRatio G p q S v * fieldZ G p q (S.erase v) 0 := by
  unfold delRatio
  have hden : q * fieldZ G p q (S.erase v) 0 ≠ 0 := mul_ne_zero hq hZv
  field_simp [hden]

lemma delRatio_eq_fieldQ_nbhd {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {S : Finset V} {v : V} (hv : v ∈ S) :
    delRatio G p q S v = fieldQ G p q (S.erase v) (nbhdField p v) := by
  unfold delRatio fieldQ
  rw [fieldZ_zero_eq_mul_erase hp q S hv]
  exact mul_div_mul_left _ _ hq

lemma fieldQ_update_sub {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {S : Finset V} (A : V → ℝ)
    {i : V} (hi : i ∈ S)
    (hZ : fieldZ G p q S 0 ≠ 0) (hZi : fieldZ G p q (S.erase i) 0 ≠ 0)
    (t₁ t₂ : ℝ) :
    fieldQ G p q S (Function.update A i t₂) - fieldQ G p q S (Function.update A i t₁) =
      -((t₂ - t₁ : ℝ) : ℂ) *
        (fieldQ G p q (S.erase i) (fieldOr A (nbhdField p i)) / (q * delRatio G p q S i)) := by
  unfold fieldQ delRatio
  rw [← sub_div, fieldZ_update_sub hp q S A hi t₁ t₂]
  have hden : q * fieldZ G p q (S.erase i) 0 ≠ 0 := mul_ne_zero hq hZi
  field_simp [hZ, hZi, hq, hden]

lemma fieldQ_second_diff {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {S : Finset V} (A : V → ℝ)
    {i j : V} (hi : i ∈ S) (hj : j ∈ S.erase i)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : fieldZ G p q ((S.erase i).erase j) 0 ≠ 0)
    (t₁ t₂ : ℝ) :
    fieldQ G p q (S.erase i) (fieldOr (Function.update A j t₂) (nbhdField p i)) / (q * delRatio G p q S i) -
    fieldQ G p q (S.erase i) (fieldOr (Function.update A j t₁) (nbhdField p i)) / (q * delRatio G p q S i) =
      -((beta p i j * (t₂ - t₁) : ℝ) : ℂ) *
        (fieldQ G p q ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)) /
          (q ^ 2 * delRatio G p q S i * delRatio G p q (S.erase i) j)) := by
  unfold fieldQ delRatio
  rw [← sub_div, ← sub_div, fieldZ_second_diff hp q S A hi hj t₁ t₂]
  field_simp [hZ, hZi, hZij, hq]

lemma fieldQ_bernoulli_subset {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S T : Finset V) (hTS : T ⊆ S) (A : V → ℝ) :
    fieldQ G p q S A =
      ∑ B ∈ T.powerset,
        ((∏ v ∈ T, if v ∈ B then A v else 1 - A v : ℝ) : ℂ) *
        fieldQ G p q S (fun v => if v ∈ T then (if v ∈ B then 1 else 0) else A v) := by
  unfold fieldQ
  rw [fieldZ_bernoulli_subset hp q S T hTS A, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← div_eq_mul_inv, mul_div_assoc]

omit [Fintype V] in
lemma bernoulli_weights_nonneg {T B : Finset V} {A : V → ℝ}
    (hA : ∀ v ∈ T, 0 ≤ A v ∧ A v ≤ 1) :
    0 ≤ ∏ v ∈ T, if v ∈ B then A v else 1 - A v := by
  apply Finset.prod_nonneg
  intro v hv
  split_ifs
  · exact (hA v hv).1
  · linarith [(hA v hv).2]

omit [Fintype V] in
lemma bernoulli_weights_sum (T : Finset V) (A : V → ℝ) :
    ∑ B ∈ T.powerset, (∏ v ∈ T, if v ∈ B then A v else 1 - A v) = 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i U hiU ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro B₁ hB₁ B₂ hB₂ heq
        have h1 : i ∉ B₁ := fun h => hiU (Finset.mem_powerset.mp hB₁ h)
        have h2 : i ∉ B₂ := fun h => hiU (Finset.mem_powerset.mp hB₂ h)
        exact Finset.erase_insert h1 ▸ Finset.erase_insert h2 ▸ congrArg (Finset.erase · i) heq)]
      have hs1 : ∑ B ∈ U.powerset, (∏ v ∈ insert i U, if v ∈ B then A v else 1 - A v) =
          (1 - A i) * ∑ B ∈ U.powerset, (∏ v ∈ U, if v ∈ B then A v else 1 - A v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hiB : i ∉ B := fun h => hiU (Finset.mem_powerset.mp hB h)
        rw [Finset.prod_insert hiU]; simp only [hiB, ↓reduceIte]
      have hs2 : ∑ B ∈ U.powerset, (∏ v ∈ insert i U, if v ∈ insert i B then A v else 1 - A v) =
          A i * ∑ B ∈ U.powerset, (∏ v ∈ U, if v ∈ B then A v else 1 - A v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.prod_insert hiU]; simp only [Finset.mem_insert_self i B, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne : v ≠ i := fun h => hiU (h ▸ hv)
        simp [hne]
      rw [hs1, hs2, ih]; ring
    · rw [Finset.disjoint_left]
      intro B hB hB'
      rw [Finset.mem_image] at hB'
      obtain ⟨C, _, rfl⟩ := hB'
      exact hiU (Finset.mem_powerset.mp hB (Finset.mem_insert_self i C))

end FieldAlgebra

end ChromaticZeros
