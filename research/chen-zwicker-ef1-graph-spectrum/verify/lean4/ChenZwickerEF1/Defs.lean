import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Connected Graph Fair Division (`EF1` and `EF1_outer`)

This module formalizes the connected graph fair-division model of Bouveret et al. (IJCAI 2017),
Bilo et al. (GEB 2022), and Chen and Zwicker (AAMAS 2024), including:

* Connected subsets (`IsConnected`, with `∅` vacuously connected) and outer vertices (`IsOuter`).
* Connected allocations (`ConnectedAllocation`, explicitly allowing empty bundles).
* Monotone valuations on connected subsets (`MonotoneVal`), additive weight valuations
  (`MonotoneVal.ofWeights`), and the valuation profile classes `AMClass`, `CMClass`, `CAClass`.
* Plain connected `EF1` (`IsEF1`), connected `EF1_outer` (`IsEF1Outer`), spectrum predicates
  (`YesEF1Outer`, `YesPlainEF1`, `NoPlainEF1`), and spectrum unimodality (`IsUnimodal`).
* Graph isomorphism transport and certification lemmas for `IsEF1Outer`.
-/

namespace ChenZwickerEF1

section CoreModel

variable {V : Type*}

/-- A vertex subset `S` is connected in `G` if the induced subgraph `G[S]` is preconnected.
By convention, `∅` is vacuously connected (matching Chen and Zwicker, Observation 2). -/
def IsConnected (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Preconnected

/-- A vertex `x` is an outer vertex of `S` in `G` if `x ∈ S` and `S \ {x}` is connected. -/
def IsOuter [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ IsConnected G (S.erase x)

/-- A connected allocation of `G` to `n` agents. Empty bundles are explicitly allowed. -/
structure ConnectedAllocation [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) where
  bundle : Fin n → Finset V
  connected : ∀ i, IsConnected G (bundle i)
  disjoint : Pairwise fun i j => Disjoint (bundle i) (bundle j)
  cover : Finset.univ.biUnion bundle = Finset.univ

/-- A nonnegative monotone valuation on connected subsets of `G` with `val ∅ = 0`.
Nonnegativity and monotonicity are assumed ONLY on connected subsets, faithfully matching
`v : Conn(V) → ℝ≥0`. -/
structure MonotoneVal (G : SimpleGraph V) where
  val : Finset V → ℝ
  val_empty : val ∅ = 0
  val_nonneg : ∀ S, IsConnected G S → 0 ≤ val S
  val_mono : ∀ ⦃X Y⦄, IsConnected G X → IsConnected G Y → X ⊆ Y → val X ≤ val Y

/-- An additive valuation induced by nonnegative vertex weights `w : V → ℝ≥0`.
Because `val S = ∑ x ∈ S, w x` is defined on every subset `S : Finset V`, plain `EF1`
evaluates `val (A_j.erase x)` unambiguously even if `A_j.erase x` is disconnected. -/
def MonotoneVal.ofWeights (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    MonotoneVal G where
  val S := ∑ x ∈ S, w x
  val_empty := by simp
  val_nonneg S _ := Finset.sum_nonneg fun x _ => hw x
  val_mono _ _ _ _ hXY := Finset.sum_le_sum_of_subset_of_nonneg hXY fun x _ _ => hw x

/-- Arbitrary monotone (`AM`) valuation profiles for `n` agents. -/
def AMClass (G : SimpleGraph V) (n : ℕ) : Set (Fin n → MonotoneVal G) := Set.univ

/-- Common monotone (`CM`) valuation profiles for `n` agents. -/
def CMClass (G : SimpleGraph V) (n : ℕ) : Set (Fin n → MonotoneVal G) :=
  { prof | ∃ v : MonotoneVal G, prof = fun _ => v }

/-- Common additive (`CA`) valuation profiles for `n` agents. -/
def CAClass (G : SimpleGraph V) (n : ℕ) : Set (Fin n → MonotoneVal G) :=
  { prof | ∃ (w : V → ℝ) (hw : ∀ x, 0 ≤ w x), prof = fun _ => MonotoneVal.ofWeights G w hw }

lemma ca_subset_cm (G : SimpleGraph V) (n : ℕ) : CAClass G n ⊆ CMClass G n := by
  rintro prof ⟨w, hw, rfl⟩
  exact ⟨MonotoneVal.ofWeights G w hw, rfl⟩

lemma cm_subset_am (G : SimpleGraph V) (n : ℕ) : CMClass G n ⊆ AMClass G n :=
  fun _ _ => trivial

/-- Plain connected `EF1`: for every pair of agents `i, j`, either `i` does not envy `j`, or
removing some vertex `x ∈ A_j` eliminates `i`'s envy. -/
def IsEF1 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (prof : Fin n → MonotoneVal G) (A : ConnectedAllocation G n) : Prop :=
  ∀ i j : Fin n,
    (prof i).val (A.bundle j) ≤ (prof i).val (A.bundle i) ∨
    ∃ x ∈ A.bundle j, (prof i).val ((A.bundle j).erase x) ≤ (prof i).val (A.bundle i)

/-- Connected `EF1_outer`: the removed vertex `x` must be an outer vertex of `A_j`. -/
def IsEF1Outer [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (prof : Fin n → MonotoneVal G) (A : ConnectedAllocation G n) : Prop :=
  ∀ i j : Fin n,
    (prof i).val (A.bundle j) ≤ (prof i).val (A.bundle i) ∨
    ∃ x, IsOuter G (A.bundle j) x ∧
      (prof i).val ((A.bundle j).erase x) ≤ (prof i).val (A.bundle i)

lemma IsEF1Outer.toEF1 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {prof : Fin n → MonotoneVal G} {A : ConnectedAllocation G n}
    (h : IsEF1Outer prof A) : IsEF1 prof A := by
  intro i j
  rcases h i j with hle | ⟨x, hx, hle⟩
  · exact Or.inl hle
  · exact Or.inr ⟨x, hx.1, hle⟩

/-- Position `n` is `yes` under `EF1_outer` for valuation class `C`. -/
def YesEF1Outer [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : ∀ n, Set (Fin n → MonotoneVal G)) (n : ℕ) : Prop :=
  ∀ prof ∈ C n, ∃ A : ConnectedAllocation G n, IsEF1Outer prof A

/-- Position `n` is `yes` under plain `EF1` for valuation class `C`. -/
def YesPlainEF1 [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : ∀ n, Set (Fin n → MonotoneVal G)) (n : ℕ) : Prop :=
  ∀ prof ∈ C n, ∃ A : ConnectedAllocation G n, IsEF1 prof A

/-- Position `n` is `no` even under plain `EF1` (and hence also under `EF1_outer`) for `C`. -/
def NoPlainEF1 [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : ∀ n, Set (Fin n → MonotoneVal G)) (n : ℕ) : Prop :=
  ∃ prof ∈ C n, ∀ A : ConnectedAllocation G n, ¬ IsEF1 prof A

lemma YesEF1Outer.toPlainEF1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : ∀ n, Set (Fin n → MonotoneVal G)} {n : ℕ}
    (h : YesEF1Outer G C n) : YesPlainEF1 G C n := by
  intro prof hprof
  rcases h prof hprof with ⟨A, hA⟩
  exact ⟨A, hA.toEF1⟩

lemma YesEF1Outer.mono_class [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C₁ C₂ : ∀ n, Set (Fin n → MonotoneVal G)} {n : ℕ}
    (hsub : C₁ n ⊆ C₂ n) (h : YesEF1Outer G C₂ n) : YesEF1Outer G C₁ n :=
  fun prof hprof => h prof (hsub hprof)

lemma NoPlainEF1.mono_class [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C₁ C₂ : ∀ n, Set (Fin n → MonotoneVal G)} {n : ℕ}
    (hsub : C₁ n ⊆ C₂ n) (h : NoPlainEF1 G C₁ n) : NoPlainEF1 G C₂ n := by
  rcases h with ⟨prof, hprof, hno⟩
  exact ⟨prof, hsub hprof, hno⟩

lemma NoPlainEF1.not_yesPlainEF1 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : ∀ n, Set (Fin n → MonotoneVal G)} {n : ℕ}
    (h : NoPlainEF1 G C n) : ¬ YesPlainEF1 G C n := by
  intro hyes
  rcases h with ⟨prof, hprof, hno⟩
  rcases hyes prof hprof with ⟨A, hA⟩
  exact hno A hA

lemma NoPlainEF1.not_yesEF1Outer [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : ∀ n, Set (Fin n → MonotoneVal G)} {n : ℕ}
    (h : NoPlainEF1 G C n) : ¬ YesEF1Outer G C n :=
  fun hyes => h.not_yesPlainEF1 hyes.toPlainEF1

/-- Spectrum unimodality (Chen and Zwicker, AAMAS 2024, Conjecture 1):
an initial `yes` string (`1 ≤ n < a`), followed by a single (possibly empty) `no` string
(`a ≤ n < b`), followed by an unending `yes` tail (`b ≤ n`). -/
def IsUnimodal (P : ℕ → Prop) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧
    (∀ n, 1 ≤ n → n < a → P n) ∧
    (∀ n, a ≤ n → n < b → ¬ P n) ∧
    (∀ n, b ≤ n → P n)

lemma not_isUnimodal_of_oscillation {P : ℕ → Prop}
    (h2 : ¬ P 2) (h3 : P 3) (h4 : ¬ P 4) : ¬ IsUnimodal P := by
  rintro ⟨a, b, ha1, hab, hpre, hmid, htail⟩
  have ha2 : a ≤ 2 := by
    by_contra hlt
    exact h2 (hpre 2 (by omega) (by omega))
  have hb3 : b ≤ 3 := by
    by_contra hlt
    exact hmid 3 (by omega) (by omega) h3
  exact h4 (htail 4 (by omega))

end CoreModel

section ConnectivityLemmas

variable {V : Type*}

lemma isConnected_of_card_le_one (G : SimpleGraph V) {S : Finset V} (hS : S.card ≤ 1) :
    IsConnected G S := by
  intro ⟨x, hx⟩ ⟨y, hy⟩
  have hxy : x = y := Finset.card_le_one.mp hS x hx y hy
  subst hxy
  exact SimpleGraph.Reachable.refl _

lemma isConnected_empty (G : SimpleGraph V) : IsConnected G ∅ :=
  isConnected_of_card_le_one G (by simp)

lemma isConnected_singleton (G : SimpleGraph V) (x : V) : IsConnected G {x} :=
  isConnected_of_card_le_one G (by simp)

lemma isConnected_pair_of_adj [DecidableEq V] {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y) :
    IsConnected G {x, y} := by
  intro ⟨p, hp⟩ ⟨q, hq⟩
  have hp' : p = x ∨ p = y := by simpa using hp
  have hq' : q = x ∨ q = y := by simpa using hq
  rcases hp' with hpx | hpy <;> rcases hq' with hqx | hqy
  · subst hpx hqx; exact SimpleGraph.Reachable.refl _
  · subst hpx hqy
    have hstep : (G.induce (({p, q} : Finset V) : Set V)).Adj ⟨p, hp⟩ ⟨q, hq⟩ := hadj
    exact hstep.reachable
  · subst hpy hqx
    have hstep : (G.induce (({q, p} : Finset V) : Set V)).Adj ⟨p, hp⟩ ⟨q, hq⟩ := hadj.symm
    exact hstep.reachable
  · subst hpy hqy; exact SimpleGraph.Reachable.refl _

lemma isConnected_univ_of_connected [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    IsConnected G Finset.univ := by
  intro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨w⟩ := hG.preconnected x y
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have ha : a ∈ ((Finset.univ : Finset V) : Set V) := by simp
    have hb : b ∈ ((Finset.univ : Finset V) : Set V) := by simp
    have hstep : (G.induce ((Finset.univ : Finset V) : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hstep.reachable.trans (ih hb hy)

lemma isOuter_singleton [DecidableEq V] (G : SimpleGraph V) (x : V) : IsOuter G {x} x := by
  refine ⟨by simp, ?_⟩
  simpa using isConnected_empty G

/-- In any connected subset containing two distinct vertices `x` and `y`, `x` has a neighbor
inside `S`. -/
lemma IsConnected.exists_adj_of_ne {G : SimpleGraph V} {S : Finset V}
    (hS : IsConnected G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ z ∈ S, G.Adj x z := by
  obtain ⟨w⟩ := hS ⟨x, hx⟩ ⟨y, hy⟩
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ b _ hab _ => exact ⟨b.1, b.2, hab⟩

lemma ConnectedAllocation.exists_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (A : ConnectedAllocation G n) (x : V) : ∃ i : Fin n, x ∈ A.bundle i := by
  have hx : x ∈ Finset.univ.biUnion A.bundle := by
    rw [A.cover]
    exact Finset.mem_univ x
  simpa using hx

lemma ConnectedAllocation.unique_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (A : ConnectedAllocation G n) {i j : Fin n} {x : V}
    (hi : x ∈ A.bundle i) (hj : x ∈ A.bundle j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (A.disjoint hne) hi hj

lemma ConnectedAllocation.sum_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (A : ConnectedAllocation G n) :
    ∑ i : Fin n, (A.bundle i).card = Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) A.bundle :=
    fun i _ j _ hne => A.disjoint hne
  calc
    ∑ i : Fin n, (A.bundle i).card
        = (Finset.univ.biUnion A.bundle).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset V).card := by rw [A.cover]
    _ = Fintype.card V := Finset.card_univ

end ConnectivityLemmas

section FairnessCertification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Universal certification lemma for `IsEF1Outer`: if every bundle `A_j` either is weakly
dominated by every agent's own bundle, or has an outer vertex `x` whose removal drops `A_j`
weakly below every agent's own bundle, then `A` is `EF1_outer`. -/
lemma isEF1Outer_of_outer_bound {G : SimpleGraph V} {n : ℕ}
    (prof : Fin n → MonotoneVal G) (A : ConnectedAllocation G n)
    (h : ∀ j : Fin n,
      (∀ i : Fin n, (prof i).val (A.bundle j) ≤ (prof i).val (A.bundle i)) ∨
      ∃ x, IsOuter G (A.bundle j) x ∧
        ∀ i : Fin n, (prof i).val ((A.bundle j).erase x) ≤ (prof i).val (A.bundle i)) :
    IsEF1Outer prof A := by
  intro i j
  rcases h j with hnoenvy | ⟨x, hx, hle⟩
  · exact Or.inl (hnoenvy i)
  · exact Or.inr ⟨x, hx, hle i⟩

/-- Serial-dictatorship attachment certification lemma: if each agent's bundle `A_i` contains a
connected baseline `S_i`, and every bundle `A_j` is either empty or has an outer vertex `x`
such that `v_i(A_j \ {x}) ≤ v_i(S_i)` for every `i`, then `A` is `EF1_outer`. -/
lemma isEF1Outer_of_baseline {G : SimpleGraph V} {n : ℕ}
    (prof : Fin n → MonotoneVal G) (A : ConnectedAllocation G n)
    (S : Fin n → Finset V)
    (hSc : ∀ i, IsConnected G (S i))
    (hSsub : ∀ i, S i ⊆ A.bundle i)
    (hbound : ∀ j : Fin n,
      A.bundle j = ∅ ∨
      ∃ x, IsOuter G (A.bundle j) x ∧
        ∀ i : Fin n, (prof i).val ((A.bundle j).erase x) ≤ (prof i).val (S i)) :
    IsEF1Outer prof A := by
  apply isEF1Outer_of_outer_bound
  intro j
  rcases hbound j with hempty | ⟨x, hx, hle⟩
  · left
    intro i
    rw [hempty, (prof i).val_empty]
    exact (prof i).val_nonneg _ (A.connected i)
  · right
    refine ⟨x, hx, fun i => ?_⟩
    exact (hle i).trans ((prof i).val_mono (hSc i) (A.connected i) (hSsub i))

/-- Common-monotone outer-reduced criterion (paper Lemma 2.2): if every bundle `A_j` has an outer
vertex `x_j` whose deletion has value at most `v(A_i)` for all `i`, then `A` is `EF1_outer` for
the common valuation `v`. -/
lemma isEF1Outer_cm_of_outer_witness {G : SimpleGraph V} {n : ℕ}
    (v : MonotoneVal G) (A : ConnectedAllocation G n)
    (h : ∀ j : Fin n, ∃ x, IsOuter G (A.bundle j) x ∧
      ∀ i : Fin n, v.val ((A.bundle j).erase x) ≤ v.val (A.bundle i)) :
    IsEF1Outer (fun _ => v) A :=
  isEF1Outer_of_outer_bound (fun _ => v) A fun j => Or.inr (h j)

omit [Fintype V] in
/-- Singleton bundles are automatically `EF1_outer`-certified against any connected baseline. -/
lemma singleton_outer_bound {G : SimpleGraph V} {n : ℕ}
    (prof : Fin n → MonotoneVal G) {S : Fin n → Finset V}
    (hSc : ∀ i, IsConnected G (S i)) (x : V) :
    ∃ y, IsOuter G {x} y ∧
      ∀ i : Fin n, (prof i).val (({x} : Finset V).erase y) ≤ (prof i).val (S i) := by
  refine ⟨x, isOuter_singleton G x, fun i => ?_⟩
  simp only [Finset.erase_singleton, (prof i).val_empty]
  exact (prof i).val_nonneg _ (hSc i)

end FairnessCertification

section IsoTransport

variable {V W : Type*}

lemma isConnected_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Finset V} :
    IsConnected H (S.map e.toEquiv.toEmbedding) ↔ IsConnected G S := by
  constructor
  · intro hH ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : e x ∈ S.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hx
    have hy' : e y ∈ S.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hy
    obtain ⟨w⟩ := hH ⟨e x, hx'⟩ ⟨e y, hy'⟩
    have hlift : ∀ (a b : (S.map e.toEquiv.toEmbedding : Set W)),
        (H.induce (S.map e.toEquiv.toEmbedding : Set W)).Walk a b →
        (G.induce (S : Set V)).Reachable
          ⟨e.symm a.1, by
            rcases Finset.mem_map.mp a.2 with ⟨z, hz, hze⟩
            simpa [← hze] using hz⟩
          ⟨e.symm b.1, by
            rcases Finset.mem_map.mp b.2 with ⟨z, hz, hze⟩
            simpa [← hze] using hz⟩ := by
      intro a b w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hpq _ ih =>
        have hp : e.symm p.1 ∈ (S : Set V) := by
          rcases Finset.mem_map.mp p.2 with ⟨z, hz, hze⟩
          simpa [← hze] using hz
        have hq : e.symm q.1 ∈ (S : Set V) := by
          rcases Finset.mem_map.mp q.2 with ⟨z, hz, hze⟩
          simpa [← hze] using hz
        have hadj : (G.induce (S : Set V)).Adj ⟨e.symm p.1, hp⟩ ⟨e.symm q.1, hq⟩ :=
          (e.symm.map_rel_iff).mpr hpq
        exact hadj.reachable.trans ih
    have hreach := hlift ⟨e x, hx'⟩ ⟨e y, hy'⟩ w
    have hpx : (⟨e.symm (e x), by
        rcases Finset.mem_map.mp hx' with ⟨z, hz, hze⟩
        simpa [← hze] using hz⟩ : (S : Set V)) = ⟨x, hx⟩ := by
      apply Subtype.ext
      exact e.symm_apply_apply x
    have hpy : (⟨e.symm (e y), by
        rcases Finset.mem_map.mp hy' with ⟨z, hz, hze⟩
        simpa [← hze] using hz⟩ : (S : Set V)) = ⟨y, hy⟩ := by
      apply Subtype.ext
      exact e.symm_apply_apply y
    rwa [hpx, hpy] at hreach
  · intro hG ⟨x, hx⟩ ⟨y, hy⟩
    rcases Finset.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
    obtain ⟨w⟩ := hG ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
    have hpush : ∀ (a b : (S : Set V)),
        (G.induce (S : Set V)).Walk a b →
        (H.induce (S.map e.toEquiv.toEmbedding : Set W)).Reachable
          ⟨e a.1, Finset.mem_map_of_mem _ a.2⟩
          ⟨e b.1, Finset.mem_map_of_mem _ b.2⟩ := by
      intro a b w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hpq _ ih =>
        have hadj : (H.induce (S.map e.toEquiv.toEmbedding : Set W)).Adj
            ⟨e p.1, Finset.mem_map_of_mem _ p.2⟩
            ⟨e q.1, Finset.mem_map_of_mem _ q.2⟩ :=
          (e.map_rel_iff).mpr hpq
        exact hadj.reachable.trans ih
    exact hpush ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ w

lemma isOuter_map_iso [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Finset V} {x : V} :
    IsOuter H (S.map e.toEquiv.toEmbedding) (e x) ↔ IsOuter G S x := by
  unfold IsOuter
  have herase :
      (S.map e.toEquiv.toEmbedding).erase (e x) = (S.erase x).map e.toEquiv.toEmbedding := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨hne, z, hz, rfl⟩
      exact ⟨z, ⟨fun h => hne (congrArg e h), hz⟩, rfl⟩
    · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
      exact ⟨fun h => hne (e.injective h), z, hz, rfl⟩
  rw [herase, isConnected_map_iso]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨⟨z, hz, hze⟩, hconn⟩
    exact ⟨e.injective hze ▸ hz, hconn⟩
  · rintro ⟨hx, hconn⟩
    exact ⟨⟨x, hx, rfl⟩, hconn⟩

/-- Pull back a `MonotoneVal H` along a graph isomorphism `e : G ≃g H`. -/
def MonotoneVal.comapIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : MonotoneVal H) : MonotoneVal G where
  val S := v.val (S.map e.toEquiv.toEmbedding)
  val_empty := by simp [v.val_empty]
  val_nonneg S hS := v.val_nonneg _ ((isConnected_map_iso e).mpr hS)
  val_mono _ _ hX hY hXY :=
    v.val_mono ((isConnected_map_iso e).mpr hX) ((isConnected_map_iso e).mpr hY)
      (Finset.map_subset_map.mpr hXY)

/-- Push forward a `ConnectedAllocation G n` along a graph isomorphism `e : G ≃g H`. -/
def ConnectedAllocation.mapIso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (e : G ≃g H) (A : ConnectedAllocation G n) : ConnectedAllocation H n where
  bundle i := (A.bundle i).map e.toEquiv.toEmbedding
  connected i := (isConnected_map_iso e).mpr (A.connected i)
  disjoint i j hne := Finset.disjoint_map _ |>.mpr (A.disjoint hne)
  cover := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, iff_true]
    obtain ⟨i, hi⟩ := A.exists_mem (e.symm y)
    exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩

lemma isEF1Outer_mapIso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (e : G ≃g H) {prof : Fin n → MonotoneVal H} {A : ConnectedAllocation G n}
    (h : IsEF1Outer (fun i => (prof i).comapIso e) A) :
    IsEF1Outer prof (A.mapIso e) := by
  intro i j
  rcases h i j with hle | ⟨x, hx, hle⟩
  · exact Or.inl hle
  · right
    refine ⟨e x, (isOuter_map_iso e).mpr hx, ?_⟩
    have herase :
        ((A.mapIso e).bundle j).erase (e x) =
          ((A.bundle j).erase x).map e.toEquiv.toEmbedding := by
      ext y
      simp only [ConnectedAllocation.mapIso, Finset.mem_erase, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hne, z, hz, rfl⟩
        exact ⟨z, ⟨fun h => hne (congrArg e h), hz⟩, rfl⟩
      · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
        exact ⟨fun h => hne (e.injective h), z, hz, rfl⟩
    rw [herase]
    exact hle

end IsoTransport

end ChenZwickerEF1
