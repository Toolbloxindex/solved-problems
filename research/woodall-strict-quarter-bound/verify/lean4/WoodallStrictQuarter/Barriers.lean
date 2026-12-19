module

public import WoodallStrictQuarter.Charging
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace WoodallStrictQuarter

open Digraph

/-!
# Vertex-Parity Realization, Circular-Flow Barrier, and `D_234` (Section 8: Theorem 4)

This module proves all three parts of Theorem 4 in `paper.tex`:
- **Theorem 4(a) (`thm_vertex_parity_realization`)**: exact vertex-parity realization via
  elementary directed path reversal (requiring neither Hoffman's circulation theorem nor
  cycle rounding).
- **Theorem 4(b) (`thm_circular_flow_barrier`)**: self-contained proof of the circular-flow
  characterization (Hoffman circulation equivalence + Robbins strong orientation) showing
  `minParityDiscrepancy D = 1 - 2 / circularFlowNumber D` for every 2-edge-connected multigraph.
- **Theorem 4(c) (`thm_tau7_barrier_D234`)**: explicit construction of the 234-vertex,
  459-arc digraph `D234` with `τ(D234) = ν(D234) = 7`, 3-edge-connected, zero nontrivial
  3-edge cuts, no 2 arc-disjoint spanning trees, and universal single-root spanning-tree
  reserve ratio `282 / 144 = 47 / 24 < 2` for every one of its 234 roots.
-/

/-! ### Part (a): Vertex-Parity Realization via Path Reversal -/

section ParityRealization

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Parity lattice `L_T = { b : V → ℤ | ∑ b = 0 ∧ ∀ v, b v ≡ d(v) (mod 2) }`. -/
def InParityLattice (D : Digraph V E) (b : V → ℤ) : Prop :=
  ∑ v : V, b v = 0 ∧ ∀ v : V, (b v - (D.cutDeg {v} : ℤ)) % 2 = 0

/-- Reorientation of `D` keeping arcs in `R` forward and reversing arcs outside `R`. -/
def reorient (D : Digraph V E) (R : Finset E) : Digraph V E where
  tail e := if e ∈ R then D.tail e else D.head e
  head e := if e ∈ R then D.head e else D.tail e

omit [Fintype V] in
lemma reorient_cut (D : Digraph V E) (R : Finset E) (Z : Finset V) :
    (reorient D R).cut Z = D.cut Z := by
  ext e
  simp only [Digraph.mem_cut, reorient]
  by_cases he : e ∈ R <;> simp [he]
  tauto

omit [Fintype V] in
lemma reorient_cutDeg (D : Digraph V E) (R : Finset E) (Z : Finset V) :
    (reorient D R).cutDeg Z = D.cutDeg Z := by
  unfold Digraph.cutDeg
  rw [reorient_cut]

omit [Fintype V] in
/-- Divergence of `1` in `reorient D R` equals `D.divergence (2 * 1_R - 1)`. -/
lemma reorient_divergence_one (D : Digraph V E) (R : Finset E) (v : V) :
    (reorient D R).divergence (fun _ => (1 : ℤ)) v =
      D.divergence (fun e => if e ∈ R then (1 : ℤ) else -1) v := by
  unfold Digraph.divergence
  have h1 : ∀ (G : Digraph V E) (g : E → ℤ),
      (∑ e ∈ Finset.univ.filter (fun e => G.tail e = v), g e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.head e = v), g e) =
      ∑ e : E, ((if G.tail e = v then g e else 0) - (if G.head e = v then g e else 0)) := by
    intro G g
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [h1, h1]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [reorient]
  by_cases he : e ∈ R
  · simp [he]
  · simp only [he, ↓reduceIte]; split_ifs <;> ring

omit [Fintype V] in
lemma reorient_divergence_one_eq_out_sub_in (D : Digraph V E) (R : Finset E) (v : V) :
    (reorient D R).divergence (fun _ => (1 : ℤ)) v =
      ((reorient D R).outDeg {v} : ℤ) - ((reorient D R).inDeg {v} : ℤ) := by
  have h := (reorient D R).sum_divergence_eq_cut (fun _ => (1 : ℤ)) {v}
  simpa [Digraph.outDeg, Digraph.inDeg] using h

lemma reorient_inParityLattice (D : Digraph V E) (R : Finset E) :
    InParityLattice D (fun v => (reorient D R).divergence (fun _ => (1 : ℤ)) v) := by
  refine ⟨(reorient D R).sum_divergence_univ _, fun v => ?_⟩
  dsimp only
  rw [reorient_divergence_one_eq_out_sub_in, ← reorient_cutDeg D R {v},
      (reorient D R).cutDeg_eq_outDeg_add_inDeg {v}]
  push_cast
  have h : ((reorient D R).outDeg {v} : ℤ) - ((reorient D R).inDeg {v} : ℤ) -
      (((reorient D R).outDeg {v} : ℤ) + ((reorient D R).inDeg {v} : ℤ)) =
      2 * (- ((reorient D R).inDeg {v} : ℤ)) := by ring
  rw [h]
  exact Int.mul_emod_right 2 _

omit [Fintype V] [DecidableEq V] in
/-- Extract an edge-simple (duplicate-free) directed walk from `DirReach`. -/
lemma exists_nodup_dirPath_of_dirReach {D : Digraph V E} {u w : V}
    (hr : D.DirReach Finset.univ u w) :
    ∃ (vs : List V) (es : List E),
      es.Nodup ∧ vs.head? = some u ∧ vs.getLast? = some w ∧
      vs.length = es.length + 1 ∧
      ∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        D.tail es[i] = vs[i] ∧ D.head es[i] = vs[i + 1] := by
  -- First obtain an arbitrary directed walk from `hr`.
  have hex_walk : ∃ (vs : List V) (es : List E),
      vs.head? = some u ∧ vs.getLast? = some w ∧ vs.length = es.length + 1 ∧
      ∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        D.tail es[i] = vs[i] ∧ D.head es[i] = vs[i + 1] := by
    induction hr with
    | refl =>
      refine ⟨[u], [], rfl, rfl, rfl, fun i hi => by simp at hi⟩
    | @tail a b _ hab ih =>
      rcases ih with ⟨vs, es, hhead, hlast, hlen, hadj⟩
      rcases hab with ⟨e, _, hte, hhe⟩
      have hne : vs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      refine ⟨vs ++ [b], es ++ [e], ?_, by simp, by simp [hlen], ?_⟩
      · cases vs with
        | nil => exact (hne rfl).elim
        | cons x xs => simpa using hhead
      · intro i hi h1 h2
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < es.length
        · have h1' : i < vs.length := by omega
          have h2' : i + 1 < vs.length := by omega
          simp only [List.getElem_append_left hlt, List.getElem_append_left h1',
            List.getElem_append_left h2']
          exact hadj i hlt h1' h2'
        · have hi_eq : i = es.length := by omega
          subst hi_eq
          have hlast_eq : vs[es.length]'(by omega) = a := by
            have hget : vs.getLast hne = a := by
              rw [List.getLast?_eq_some_getLast hne] at hlast
              exact Option.some.inj hlast
            rw [List.getLast_eq_getElem hne] at hget
            have hidx : es.length = vs.length - 1 := by omega
            simpa [hidx] using hget
          have hlen_vs : vs.length = es.length + 1 := hlen
          simp only [List.getElem_append_right (le_refl es.length), Nat.sub_self,
            List.getElem_singleton, List.getElem_append_left (by omega : es.length < vs.length),
            List.getElem_append_right (by omega : vs.length ≤ es.length + 1),
            show es.length + 1 - vs.length = 0 by omega]
          exact ⟨hte.trans hlast_eq.symm, hhe⟩
  -- Strong induction on walk length `n = es.length`: shortcut any repeated edge!
  have hmin : ∀ n : ℕ, ∀ (vs : List V) (es : List E),
      es.length ≤ n → vs.head? = some u → vs.getLast? = some w → vs.length = es.length + 1 →
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        D.tail es[i] = vs[i] ∧ D.head es[i] = vs[i + 1]) →
      ∃ (vs' : List V) (es' : List E),
        es'.Nodup ∧ vs'.head? = some u ∧ vs'.getLast? = some w ∧ vs'.length = es'.length + 1 ∧
        ∀ (i : ℕ) (hi : i < es'.length) (h1 : i < vs'.length) (h2 : i + 1 < vs'.length),
          D.tail es'[i] = vs'[i] ∧ D.head es'[i] = vs'[i + 1] := by
    intro n
    induction n with
    | zero =>
      intro vs es hle hhead hlast hlen hadj
      have hes0 : es = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨vs, es, by simp [hes0], hhead, hlast, hlen, hadj⟩
    | succ m ih =>
      intro vs es hle hhead hlast hlen hadj
      by_cases hnd : es.Nodup
      · exact ⟨vs, es, hnd, hhead, hlast, hlen, hadj⟩
      · -- Find indices `p < q < es.length` with `es[p] = es[q]`, so `vs[p] = tail es[p] = tail es[q] = vs[q]`.
        have hex_dup : ∃ (p q : ℕ) (hpq : p < q) (hq : q < es.length),
            es[p]'(lt_trans hpq hq) = es[q]'hq := by
          rw [List.nodup_iff_injective_getElem] at hnd
          unfold Function.Injective at hnd
          push Not at hnd
          rcases hnd with ⟨⟨p, hp⟩, ⟨q, hq⟩, hEq, hne⟩
          have hpq : p ≠ q := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hpq with hlt | hgt
          · exact ⟨p, q, hlt, hq, hEq⟩
          · exact ⟨q, p, hgt, hp, hEq.symm⟩
        rcases hex_dup with ⟨p, q, hpq, hq, he_eq⟩
        -- Shortcut: `es' := es.take p ++ es.drop q` and `vs' := vs.take p ++ vs.drop q`!
        let es' := es.take p ++ es.drop q
        let vs' := vs.take p ++ vs.drop q
        have hvpq : vs[p]'(by omega) = vs[q]'(by omega) :=
          (hadj p (by omega) (by omega) (by omega)).1.symm.trans
            (he_eq ▸ (hadj q hq (by omega) (by omega)).1)
        have hlen_es' : es'.length = p + (es.length - q) := by
          simp [es', Nat.min_eq_left (by omega : p ≤ es.length)]
        have hlen_vs' : vs'.length = p + (vs.length - q) := by
          simp [vs', Nat.min_eq_left (by omega : p ≤ vs.length)]
        have hlen' : vs'.length = es'.length + 1 := by omega
        have hle' : es'.length ≤ m := by omega
        have hhead' : vs'.head? = some u := by
          have hne_vs : vs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
          have hne_vs' : vs' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
          rw [List.head?_eq_some_iff] at hhead ⊢
          rcases hhead with ⟨tl, hvs_eq⟩
          have hv0 : vs[0]'(by omega) = u := by simp [hvs_eq]
          have hv'0 : vs'[0]'(by omega) = u := by
            by_cases hp0 : p = 0
            · subst hp0
              simp only [vs', List.take_zero, List.nil_append, List.getElem_drop, add_zero]
              rw [← hvpq]; exact hv0
            · simp only [vs', List.getElem_append_left (by simp; omega : 0 < (vs.take p).length),
                List.getElem_take]
              exact hv0
          cases hvs' : vs' with
          | nil => exact (hne_vs' hvs').elim
          | cons x xs =>
            refine ⟨xs, ?_⟩
            have : x = vs'[0]'(by omega) := by simp [hvs']
            rw [this, hv'0]
        have hlast' : vs'.getLast? = some w := by
          have hne_vs : vs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
          have hne_vs' : vs' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
          have hget : vs.getLast hne_vs = w := by
            rw [List.getLast?_eq_some_getLast hne_vs] at hlast; exact Option.some.inj hlast
          rw [List.getLast?_eq_some_getLast hne_vs', List.getLast_eq_getElem hne_vs']
          congr 1
          have htp : (vs.take p).length = p := by simp [Nat.min_eq_left (by omega : p ≤ vs.length)]
          have hge : (vs.take p).length ≤ vs'.length - 1 := by omega
          simp only [vs', List.getElem_append_right hge, htp, List.getElem_drop]
          rw [List.getLast_eq_getElem hne_vs] at hget
          have hidx : q + (min p vs.length + (vs.length - q) - 1 - p) = vs.length - 1 := by omega
          simpa [hidx] using hget
        have hadj' : ∀ (i : ℕ) (hi : i < es'.length) (h1 : i < vs'.length) (h2 : i + 1 < vs'.length),
            D.tail es'[i] = vs'[i] ∧ D.head es'[i] = vs'[i + 1] := by
          intro i hi h1 h2
          have htp_e : (es.take p).length = p := by simp [Nat.min_eq_left (by omega : p ≤ es.length)]
          have htp_v : (vs.take p).length = p := by simp [Nat.min_eq_left (by omega : p ≤ vs.length)]
          by_cases hip : i < p
          · have he_i : es'[i] = es[i]'(by omega) := by
              simp [es', List.getElem_append_left (by omega : i < (es.take p).length)]
            have hv_i : vs'[i] = vs[i]'(by omega) := by
              simp [vs', List.getElem_append_left (by omega : i < (vs.take p).length)]
            have hv_i1 : vs'[i + 1] = vs[i + 1]'(by omega) := by
              by_cases hip1 : i + 1 < p
              · simp [vs', List.getElem_append_left (by omega : i + 1 < (vs.take p).length)]
              · have hi1 : i + 1 = p := by omega
                have hge : (vs.take p).length ≤ i + 1 := by omega
                simp only [vs', List.getElem_append_right hge, htp_v, show i + 1 - p = 0 by omega,
                  List.getElem_drop, add_zero]
                rw [← hvpq]; congr 1; exact hi1.symm
            rw [he_i, hv_i, hv_i1]
            exact hadj i (by omega) (by omega) (by omega)
          · have hge_e : (es.take p).length ≤ i := by omega
            have hge_v : (vs.take p).length ≤ i := by omega
            have hge_v1 : (vs.take p).length ≤ i + 1 := by omega
            have he_i : es'[i] = es[q + (i - p)]'(by omega) := by
              simp [es', List.getElem_append_right hge_e, htp_e]
            have hv_i : vs'[i] = vs[q + (i - p)]'(by omega) := by
              simp [vs', List.getElem_append_right hge_v, htp_v]
            have hv_i1 : vs'[i + 1] = vs[q + (i - p) + 1]'(by omega) := by
              simp only [vs', List.getElem_append_right hge_v1, htp_v, List.getElem_drop]
              congr 1; omega
            rw [he_i, hv_i, hv_i1]
            exact hadj (q + (i - p)) (by omega) (by omega) (by omega)
        exact ih vs' es' hle' hhead' hlast' hlen' hadj'
  rcases hex_walk with ⟨vs, es, hhead, hlast, hlen, hadj⟩
  exact hmin es.length vs es (le_refl _) hhead hlast hlen hadj

/-- Core path-reversal realization lemma: every `b ∈ L_T` with `|b(Z)| ≤ d(Z)` for all `Z`
is realized as `D.divergence (2 * 1_R - 1)` for some `R : Finset E`. -/
theorem exists_reorient_divergence_eq {D : Digraph V E} {b : V → ℤ}
    (hlat : InParityLattice D b)
    (hcap : ∀ Z : Finset V, |∑ v ∈ Z, b v| ≤ (D.cutDeg Z : ℤ)) :
    ∃ R : Finset E, ∀ v : V, D.divergence (fun e => if e ∈ R then (1 : ℤ) else -1) v = b v := by
  classical
  -- Induct on `L¹`-distance `Φ(R) = ∑ v, |b'_R v - b v|`.
  have hind : ∀ n : ℕ, ∀ R : Finset E,
      (∑ v : V, Int.natAbs ((reorient D R).divergence (fun _ => (1 : ℤ)) v - b v)) ≤ n →
      ∃ R' : Finset E, ∀ v : V, (reorient D R').divergence (fun _ => (1 : ℤ)) v = b v := by
    intro n
    induction n with
    | zero =>
      intro R hle
      have h0 : ∑ v : V, Int.natAbs ((reorient D R).divergence (fun _ => (1 : ℤ)) v - b v) = 0 := by omega
      refine ⟨R, fun v => ?_⟩
      have hv0 := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v)
      have hsub0 : (reorient D R).divergence (fun _ => (1 : ℤ)) v - b v = 0 := Int.natAbs_eq_zero.mp hv0
      omega
    | succ m ih =>
      intro R hle
      let D₀ := reorient D R
      let b' : V → ℤ := fun v => D₀.divergence (fun _ => (1 : ℤ)) v
      by_cases heq : ∀ v, b' v = b v
      · exact ⟨R, heq⟩
      · push Not at heq
        -- Since `∑ (b' - b) = 0` and `b' ≠ b`, some vertex `v` has `b' v > b v`.
        have hsum0 : ∑ v : V, (b' v - b v) = 0 := by
          rw [Finset.sum_sub_distrib, D₀.sum_divergence_univ, hlat.1, sub_self]
        have hex_gt : ∃ v : V, b v < b' v := by
          by_contra hnot
          push Not at hnot
          rcases heq with ⟨v₀, hv₀⟩
          have hlt0 : b' v₀ - b v₀ < 0 := lt_of_le_of_ne (by linarith [hnot v₀]) (sub_ne_zero.mpr hv₀)
          have hsum_neg : ∑ v : V, (b' v - b v) < 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
            have hrest : ∑ v ∈ Finset.univ.erase v₀, (b' v - b v) ≤ 0 :=
              Finset.sum_nonpos fun v _ => by linarith [hnot v]
            linarith
          linarith
        rcases hex_gt with ⟨v, hv_gt⟩
        -- Let `Z` be the set of vertices reachable by directed paths from `v` in `D₀`.
        let Z : Finset V := Finset.univ.filter fun u => D₀.DirReach Finset.univ v u
        have hvZ : v ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        have hZ_out0 : D₀.outDeg Z = 0 := by
          rw [Digraph.outDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Digraph.mem_outArcs] at he
          have hr : D₀.DirReach Finset.univ v (D₀.tail e) := (Finset.mem_filter.mp he.1).2
          have hr' : D₀.DirReach Finset.univ v (D₀.head e) :=
            Relation.ReflTransGen.tail hr ⟨e, Finset.mem_univ e, rfl, rfl⟩
          exact he.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)
        have hb'_Z : ∑ u ∈ Z, b' u = - (D.cutDeg Z : ℤ) := by
          have h1 := D₀.sum_divergence_eq_cut (fun _ => (1 : ℤ)) Z
          have hout_e : D₀.outArcs Z = ∅ := Finset.card_eq_zero.mp hZ_out0
          rw [hout_e, Finset.sum_empty, zero_sub, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
          have hin_eq : D₀.inDeg Z = D.cutDeg Z := by
            rw [← D₀.cutDeg_eq_inDeg_of_outDeg_zero hZ_out0, reorient_cutDeg]
          change ∑ u ∈ Z, b' u = - ((D₀.inArcs Z).card : ℤ) at h1
          rw [h1]
          exact congrArg Neg.neg (congrArg Int.ofNat hin_eq)
        -- Some `w ∈ Z` must satisfy `b' w < b w`!
        have hex_lt : ∃ w ∈ Z, b' w < b w := by
          by_contra hnot
          push Not at hnot
          have hsum_gt : ∑ u ∈ Z, b u < ∑ u ∈ Z, b' u := by
            rw [← Finset.add_sum_erase _ b hvZ, ← Finset.add_sum_erase _ b' hvZ]
            have hrest : ∑ u ∈ Z.erase v, b u ≤ ∑ u ∈ Z.erase v, b' u :=
              Finset.sum_le_sum fun u hu => hnot u (Finset.mem_of_mem_erase hu)
            linarith
          have hcapZ := hcap Z
          rw [abs_le] at hcapZ
          linarith
        rcases hex_lt with ⟨w, hwZ, hw_lt⟩
        have hvw_ne : v ≠ w := by intro h; subst h; linarith
        have hreach : D₀.DirReach Finset.univ v w := (Finset.mem_filter.mp hwZ).2
        rcases exists_nodup_dirPath_of_dirReach hreach with
          ⟨vs, es, hes_nodup, hhead, hlast, hlen, hadj⟩
        -- Flip all arcs in `P = es.toFinset`: `R' = symmDiff R P`.
        let P : Finset E := es.toFinset
        let R' : Finset E := symmDiff R P
        have hdiv_step : ∀ u : V,
            (reorient D R').divergence (fun _ => (1 : ℤ)) u =
              b' u - (if u = v then 2 else 0) + (if u = w then 2 else 0) := by
          intro u
          -- Express `div(reorient D R') - div(reorient D R)` as `-2 * ∑_{e ∈ P} (1_{tail_0 e = u} - 1_{head_0 e = u})`.
          have hdiff : (reorient D R').divergence (fun _ => (1 : ℤ)) u - b' u =
              - 2 * ∑ e ∈ P, ((if D₀.tail e = u then (1 : ℤ) else 0) -
                (if D₀.head e = u then 1 else 0)) := by
            have hexp : ∀ (G : Digraph V E),
                G.divergence (fun _ => (1 : ℤ)) u =
                ∑ e : E, ((if G.tail e = u then (1 : ℤ) else 0) - (if G.head e = u then 1 else 0)) := by
              intro G
              unfold Digraph.divergence
              rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
            dsimp only [b']
            rw [hexp (reorient D R'), hexp D₀, ← Finset.sum_sub_distrib, Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.subset_univ P) (fun e _ heP => by
              have hsame : (e ∈ R') ↔ (e ∈ R) := by
                simp only [R', Finset.mem_symmDiff]; tauto
              dsimp only [reorient, D₀]
              by_cases heR : e ∈ R
              · have heR' : e ∈ R' := hsame.mpr heR
                simp [heR, heR']
              · have heR' : e ∉ R' := fun h => heR (hsame.mp h)
                simp [heR, heR'])]
            refine Finset.sum_congr rfl fun e heP => ?_
            have hflip : (e ∈ R') ↔ (e ∉ R) := by
              simp only [R', Finset.mem_symmDiff, heP]; tauto
            dsimp only [reorient, D₀]
            by_cases heR : e ∈ R
            · have heR' : e ∉ R' := fun h => (hflip.mp h) heR
              simp only [heR, heR', ↓reduceIte]
              split_ifs <;> ring
            · have heR' : e ∈ R' := hflip.mpr heR
              simp only [heR, heR', ↓reduceIte]
              split_ifs <;> ring
          -- Evaluate the telescoping sum along the duplicate-free directed walk `es`!
          have htel : ∑ e ∈ P, ((if D₀.tail e = u then (1 : ℤ) else 0) -
              (if D₀.head e = u then 1 else 0)) =
              (if u = v then 1 else 0) - (if u = w then 1 else 0) := by
            have hlist : ∑ e ∈ P, ((if D₀.tail e = u then (1 : ℤ) else 0) -
                (if D₀.head e = u then 1 else 0)) =
                ∑ i : Fin es.length, ((if vs[i.1]'(by omega) = u then (1 : ℤ) else 0) -
                  (if vs[i.1 + 1]'(by omega) = u then 1 else 0)) := by
              symm
              refine Finset.sum_bij (fun (i : Fin es.length) _ => es[i.1]) ?_ ?_ ?_ ?_
              · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem i.2)
              · intro i _ j _ hEq; exact (List.nodup_iff_injective_getElem.mp hes_nodup) hEq
              · intro e heP
                rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp heP) with ⟨i, hi, rfl⟩
                exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
              · intro i _
                have h := hadj i.1 i.2 (by omega) (by omega)
                rw [h.1, h.2]
            rw [hlist]
            have htelescope : ∀ (k : ℕ) (hk : k < vs.length),
                ∑ i : Fin k, ((if vs[i.1]'(by omega) = u then (1 : ℤ) else 0) -
                  (if vs[i.1 + 1]'(by omega) = u then 1 else 0)) =
                (if vs[0]'(by omega) = u then (1 : ℤ) else 0) - (if vs[k]'hk = u then 1 else 0) := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ p ihp =>
                intro hp
                rw [Fin.sum_univ_castSucc]
                dsimp only [Fin.val_castSucc, Fin.val_last]
                rw [ihp (by omega)]; ring
            rw [htelescope es.length (by omega)]
            have hv0 : vs[0]'(by omega) = v := by
              rcases List.head?_eq_some_iff.mp hhead with ⟨tl, hvs⟩; simp [hvs]
            have hvn : vs[es.length]'(by omega) = w := by
              have hne : vs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
              have hget : vs.getLast hne = w := by
                rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
              rw [List.getLast_eq_getElem hne] at hget
              have hidx : es.length = vs.length - 1 := by omega
              simpa [hidx] using hget
            rw [hv0, hvn]
            have hv_eq : (v = u) ↔ (u = v) := eq_comm
            have hw_eq : (w = u) ↔ (u = w) := eq_comm
            rw [if_congr hv_eq rfl rfl, if_congr hw_eq rfl rfl]
          rw [htel] at hdiff
          split_ifs at hdiff ⊢ <;> omega
        -- Show `Φ(R') + 4 = Φ(R)`, hence `Φ(R') ≤ m`!
        have hpar_v : (b' v - b v) % 2 = 0 := by
          have h1 : (b' v - (D.cutDeg {v} : ℤ)) % 2 = 0 := (reorient_inParityLattice D R).2 v
          have h2 := hlat.2 v
          omega
        have hpar_w : (b' w - b w) % 2 = 0 := by
          have h1 : (b' w - (D.cutDeg {w} : ℤ)) % 2 = 0 := (reorient_inParityLattice D R).2 w
          have h2 := hlat.2 w
          omega
        have hv_diff2 : 2 ≤ b' v - b v := by omega
        have hw_diff2 : 2 ≤ b w - b' w := by omega
        have hΦ_drop : (∑ u : V, Int.natAbs ((reorient D R').divergence (fun _ => (1 : ℤ)) u - b u)) + 4 =
            ∑ u : V, Int.natAbs (b' u - b u) := by
          have hpair : ({v, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair (f := fun u => Int.natAbs (b' u - b u))]
          have hrest : ∑ u ∈ Finset.univ \ {v, w},
                Int.natAbs ((reorient D R').divergence (fun _ => (1 : ℤ)) u - b u) =
              ∑ u ∈ Finset.univ \ {v, w}, Int.natAbs (b' u - b u) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self _ _)
            have huw : u ≠ w := fun h =>
              (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rw [hdiv_step u]; simp [huv, huw]
          rw [hrest, Finset.sum_pair hvw_ne, Finset.sum_pair hvw_ne, hdiv_step v, hdiv_step w]
          simp only [↓reduceIte, hvw_ne, hvw_ne.symm, add_zero, sub_zero]
          have hv_abs : Int.natAbs (b' v - 2 - b v) + 2 = Int.natAbs (b' v - b v) := by omega
          have hw_abs : Int.natAbs (b' w + 2 - b w) + 2 = Int.natAbs (b' w - b w) := by omega
          omega
        have hle_b' : ∑ u : V, Int.natAbs (b' u - b u) ≤ m + 1 := hle
        exact ih R' (by omega)
  rcases hind (∑ v : V, Int.natAbs ((reorient D Finset.univ).divergence (fun _ => (1 : ℤ)) v - b v))
      Finset.univ (le_refl _) with ⟨R, hR⟩
  exact ⟨R, fun v => (reorient_divergence_one D R v).symm.trans (hR v)⟩

/-- **Theorem 4(a) (Exact Vertex-Parity Realization):**
A red-blue bipartition `(R, E \ R)` satisfies `|(outArcs I) ∩ R| ≥ jR I` and
`|(inArcs Iᶜ) ∩ (E \ R)| ≥ jB Iᶜ` on every ideal shore `I` if and only if there exists
`b ∈ L_T` satisfying `|b(Z)| ≤ d(Z)` for all `Z ⊆ V` and
`2 jR I - d(I) ≤ b(I) ≤ d(I) - 2 jB Iᶜ` for every ideal shore `I`. -/
theorem thm_vertex_parity_realization (D : Digraph V E) (jR jB : Finset V → ℕ) :
    (∃ R : Finset E, ∀ I : Finset V, D.IsIdealShore I →
      jR I ≤ (D.outArcs I ∩ R).card ∧ jB Iᶜ ≤ (D.inArcs Iᶜ ∩ (Finset.univ \ R)).card) ↔
    (∃ b : V → ℤ, InParityLattice D b ∧
      (∀ Z : Finset V, |∑ v ∈ Z, b v| ≤ (D.cutDeg Z : ℤ)) ∧
      ∀ I : Finset V, D.IsIdealShore I →
        2 * (jR I : ℤ) - (D.cutDeg I : ℤ) ≤ ∑ v ∈ I, b v ∧
        ∑ v ∈ I, b v ≤ (D.cutDeg I : ℤ) - 2 * (jB Iᶜ : ℤ)) := by
  -- Shared identity on ideals: for `b = div (2*1_R - 1)`, `b(I) = 2 |outArcs I ∩ R| - cutDeg I`.
  have hideal_id : ∀ (R : Finset E) (I : Finset V), D.IsIdealShore I →
      ∑ v ∈ I, D.divergence (fun e => if e ∈ R then (1 : ℤ) else -1) v =
        2 * ((D.outArcs I ∩ R).card : ℤ) - (D.cutDeg I : ℤ) ∧
      (D.outArcs I ∩ R).card + (D.inArcs Iᶜ ∩ (Finset.univ \ R)).card = D.cutDeg I := by
    intro R I hI
    have hin0 : D.inArcs I = ∅ := Finset.card_eq_zero.mp hI.2
    have hcut_eq : D.cutDeg I = (D.outArcs I).card := D.cutDeg_eq_outDeg_of_inDeg_zero hI.2
    have hin_compl : D.inArcs Iᶜ = D.outArcs I := by
      ext e; rw [Digraph.mem_inArcs, Digraph.mem_outArcs, Finset.mem_compl, Finset.mem_compl]; tauto
    have hsplit : (D.outArcs I ∩ R).card + (D.outArcs I ∩ (Finset.univ \ R)).card = (D.outArcs I).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; by_cases h : e ∈ R <;> simp [h]
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hsum : ∑ v ∈ I, D.divergence (fun e => if e ∈ R then (1 : ℤ) else -1) v =
        2 * ((D.outArcs I ∩ R).card : ℤ) - ((D.outArcs I).card : ℤ) := by
      rw [D.sum_divergence_eq_cut, hin0, Finset.sum_empty, sub_zero]
      have hterm : ∀ e : E, (if e ∈ R then (1 : ℤ) else -1) = (if e ∈ R then 2 else 0) - 1 := by
        intro e; split_ifs <;> norm_num
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ e ∈ D.outArcs I, (if e ∈ R then (2 : ℤ) else 0) =
          2 * ((D.outArcs I ∩ R).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h2]
    exact ⟨by rw [hcut_eq]; exact hsum, by rw [hin_compl, hcut_eq]; exact hsplit⟩
  constructor
  · rintro ⟨R, hR⟩
    let b : V → ℤ := fun v => D.divergence (fun e => if e ∈ R then (1 : ℤ) else -1) v
    have hb_eq : b = fun v => (reorient D R).divergence (fun _ => (1 : ℤ)) v :=
      funext fun v => (reorient_divergence_one D R v).symm
    refine ⟨b, hb_eq ▸ reorient_inParityLattice D R, ?_, ?_⟩
    · intro Z
      have h1 : ∑ v ∈ Z, b v =
          ((reorient D R).outDeg Z : ℤ) - ((reorient D R).inDeg Z : ℤ) := by
        rw [hb_eq, (reorient D R).sum_divergence_eq_cut]
        simp [Digraph.outDeg, Digraph.inDeg]
      have h2 : (D.cutDeg Z : ℤ) =
          ((reorient D R).outDeg Z : ℤ) + ((reorient D R).inDeg Z : ℤ) := by
        rw [← reorient_cutDeg D R Z, (reorient D R).cutDeg_eq_outDeg_add_inDeg Z]
        push_cast; rfl
      rw [h1, h2, abs_le]
      constructor <;> linarith [Int.natCast_nonneg ((reorient D R).outDeg Z),
        Int.natCast_nonneg ((reorient D R).inDeg Z)]
    · intro I hI
      rcases hideal_id R I hI with ⟨hsum, hcard⟩
      rcases hR I hI with ⟨h1, h2⟩
      dsimp only [b]
      rw [hsum]
      omega
  · rintro ⟨b, hlat, hcap, hideal⟩
    rcases exists_reorient_divergence_eq hlat hcap with ⟨R, hR⟩
    refine ⟨R, fun I hI => ?_⟩
    rcases hideal_id R I hI with ⟨hsum, hcard⟩
    have hsum' : ∑ v ∈ I, b v = 2 * ((D.outArcs I ∩ R).card : ℤ) - (D.cutDeg I : ℤ) := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun v _ => (hR v).symm
    rcases hideal I hI with ⟨h1, h2⟩
    rw [hsum'] at h1 h2
    omega

end ParityRealization

/-! ### Part (b): Hoffman Circulation Equivalence and Circular-Flow Barrier -/

section CircularFlowBarrier

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A circular `r`-flow on `D` (`2 ≤ r`): an orientation `R` and a real circulation `f`
in `reorient D R` with `1 ≤ f e ≤ r - 1` on every arc. -/
def AdmitsCircularFlow (D : Digraph V E) (r : ℝ) : Prop :=
  2 ≤ r ∧ ∃ (R : Finset E) (f : E → ℝ),
    (∀ v : V, (reorient D R).divergence f v = 0) ∧
    (∀ e : E, 1 ≤ f e ∧ f e ≤ r - 1)

/-- Circular flow number `φ_c(D) = inf { r ≥ 2 : D admits a circular r-flow }`. -/
noncomputable def circularFlowNumber (D : Digraph V E) : ℝ :=
  sInf {r : ℝ | AdmitsCircularFlow D r}

/-- Minimum parity discrepancy
`α(D) = inf { α ≥ 0 : ∃ b ∈ L_T, ∀ Z shore, |b(Z)| ≤ α d(Z) }`. -/
noncomputable def minParityDiscrepancy (D : Digraph V E) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ ∃ b : V → ℤ, InParityLattice D b ∧
    ∀ Z : Finset V, IsShore Z → |(∑ v ∈ Z, (b v : ℝ))| ≤ α * (D.cutDeg Z : ℝ)}

/-- Elementary level-set telescoping identity for a strictly increasing list `ts`. -/
lemma max_sub_eq_sum_steps {ts : List ℝ} (hinc : ts.Pairwise (· < ·))
    {a b : ℝ} (ha : a ∈ ts) (hb : b ∈ ts) :
    max (a - b) 0 = ∑ i : Fin (ts.length - 1),
      if b ≤ ts[i.1]'(by omega) ∧ ts[i.1 + 1]'(by omega) ≤ a then
        ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega)
      else 0 := by
  rcases List.mem_iff_getElem.mp ha with ⟨ia, hia, rfl⟩
  rcases List.mem_iff_getElem.mp hb with ⟨ib, hib, rfl⟩
  have hmono : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length),
      ts[i]'hi ≤ ts[j]'hj ↔ i ≤ j := by
    intro i j hi hj
    constructor
    · intro hle
      by_contra hgt
      have hlt : ts[j]'hj < ts[i]'hi := List.pairwise_iff_getElem.mp hinc j i hj hi (by omega)
      linarith
    · intro hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (List.pairwise_iff_getElem.mp hinc i j hi hj hlt)
  have hterm : ∀ i : Fin (ts.length - 1),
      (if ts[ib]'hib ≤ ts[i.1]'(by omega) ∧ ts[i.1 + 1]'(by omega) ≤ ts[ia]'hia then
        ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) =
      if ib ≤ i.1 ∧ i.1 < ia then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0 := by
    intro i
    refine if_congr ?_ rfl rfl
    rw [hmono hib (by omega), hmono (by omega) hia]
    omega
  simp_rw [hterm]
  by_cases hba : ib < ia
  · have hge : ts[ib]'hib ≤ ts[ia]'hia := (hmono hib hia).mpr (le_of_lt hba)
    rw [max_eq_left (by linarith)]
    -- Prove by induction on `k ≤ ts.length - 1`!
    have htel : ∀ (k : ℕ) (hk : k ≤ ts.length - 1),
        ∑ i : Fin k, (if ib ≤ i.1 ∧ i.1 < ia then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) =
        if ib < k then ts[min k ia]'(by omega) - ts[ib]'hib else 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ihm (by omega)]
        by_cases hm1 : m < ib
        · have h1 : ¬ ib < m := by omega
          have h2 : ¬ ib < m + 1 := by omega
          have h3 : ¬ (ib ≤ m ∧ m < ia) := by omega
          simp [h1, h2, h3]
        · by_cases hm2 : m = ib
          · subst hm2
            have h1 : ¬ m < m := by omega
            have h2 : m < m + 1 := by omega
            have h3 : m ≤ m ∧ m < ia := ⟨le_refl _, hba⟩
            have hmin : min (m + 1) ia = m + 1 := Nat.min_eq_left (by omega)
            simp only [h1, h2, h3, and_self, ↓reduceIte, zero_add, hmin]
          · by_cases hm3 : m < ia
            · have h1 : ib < m := by omega
              have h2 : ib < m + 1 := by omega
              have h3 : ib ≤ m ∧ m < ia := ⟨by omega, hm3⟩
              have hmin1 : min m ia = m := Nat.min_eq_left (by omega)
              have hmin2 : min (m + 1) ia = m + 1 := Nat.min_eq_left (by omega)
              simp only [h1, h2, h3, and_self, ↓reduceIte, hmin1, hmin2]
              ring
            · have h1 : ib < m := by omega
              have h2 : ib < m + 1 := by omega
              have h3 : ¬ (ib ≤ m ∧ m < ia) := by omega
              have hmin1 : min m ia = ia := Nat.min_eq_right (by omega)
              have hmin2 : min (m + 1) ia = ia := Nat.min_eq_right (by omega)
              simp only [h1, h2, h3, ↓reduceIte, add_zero, hmin1, hmin2]
    rw [htel (ts.length - 1) (le_refl _)]
    have h1 : ib < ts.length - 1 := by omega
    have hmin : min (ts.length - 1) ia = ia := Nat.min_eq_right (by omega)
    simp [h1, hmin]
  · have hle : ts[ia]'hia ≤ ts[ib]'hib := (hmono hia hib).mpr (by omega)
    rw [max_eq_right (by linarith)]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hf : ¬ (ib ≤ i.1 ∧ i.1 < ia) := by omega
    simp [hf]

/-- Hoffman's circulation theorem on `[1, p - 1]` (`2 ≤ p`):
a digraph `D₀` admits a real circulation `f ∈ [1, p - 1]^E` iff every shore `Z` satisfies
`outDeg Z ≤ (p - 1) * inDeg Z`. -/
theorem lem_hoffman_circular_flow (D₀ : Digraph V E) {p : ℝ} (hp : 2 ≤ p) :
    (∃ f : E → ℝ, (∀ v : V, D₀.divergence f v = 0) ∧ (∀ e : E, 1 ≤ f e ∧ f e ≤ p - 1)) ↔
    (∀ Z : Finset V, IsShore Z → (D₀.outDeg Z : ℝ) ≤ (p - 1) * (D₀.inDeg Z : ℝ)) := by
  classical
  constructor
  · rintro ⟨f, hdiv, hf⟩ Z _
    have hsum : ∑ v ∈ Z, D₀.divergence f v = 0 := Finset.sum_eq_zero fun v _ => hdiv v
    rw [D₀.sum_divergence_eq_cut] at hsum
    have h1 : (D₀.outDeg Z : ℝ) ≤ ∑ e ∈ D₀.outArcs Z, f e := by
      have : (D₀.outDeg Z : ℝ) = ∑ _e ∈ D₀.outArcs Z, (1 : ℝ) := by simp [Digraph.outDeg]
      rw [this]
      exact Finset.sum_le_sum fun e _ => (hf e).1
    have h2 : ∑ e ∈ D₀.inArcs Z, f e ≤ (p - 1) * (D₀.inDeg Z : ℝ) := by
      have : (p - 1) * (D₀.inDeg Z : ℝ) = ∑ _e ∈ D₀.inArcs Z, (p - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      rw [this]
      exact Finset.sum_le_sum fun e _ => (hf e).2
    linarith
  · intro hcut
    -- Compact convex box `Box = [1, p - 1]^E`, linear image `K = div '' Box`.
    let Box : Set (E → ℝ) := Set.pi Set.univ fun _ : E => Set.Icc (1 : ℝ) (p - 1)
    have hBox_conv : Convex ℝ Box := convex_pi fun _ _ => convex_Icc 1 (p - 1)
    have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    let Φ : (E → ℝ) →ₗ[ℝ] (V → ℝ) :=
      { toFun := fun f v => D₀.divergence f v
        map_add' := fun f g => by
          funext v; unfold Digraph.divergence
          simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun c f => by
          funext v; unfold Digraph.divergence
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, ← mul_sub] }
    have hΦ_cont : Continuous Φ := by
      refine continuous_pi fun v => ?_
      change Continuous (fun f : E → ℝ =>
        ∑ e ∈ Finset.univ.filter (fun e => D₀.tail e = v), f e -
        ∑ e ∈ Finset.univ.filter (fun e => D₀.head e = v), f e)
      exact (continuous_finset_sum_real _ _ fun e _ => continuous_apply e).sub
        (continuous_finset_sum_real _ _ fun e _ => continuous_apply e)
    let K : Set (V → ℝ) := Φ '' Box
    by_contra hnone
    have h0_notK : (0 : V → ℝ) ∉ K := by
      rintro ⟨f, hf, hf0⟩
      exact hnone ⟨f, fun v => congrFun hf0 v, fun e => hf e (Set.mem_univ e)⟩
    have hdisj : Disjoint K ({0} : Set (V → ℝ)) := Set.disjoint_singleton_right.mpr h0_notK
    obtain ⟨g, u, w, hgu, huw, hgw⟩ := geometric_hahn_banach_compact_closed
      (hBox_conv.linear_image Φ) (hBox_comp.image hΦ_cont) (convex_singleton 0) isClosed_singleton hdisj
    let π : V → ℝ := fun v => g (Pi.single v 1)
    have hg_eq : ∀ y : V → ℝ, g y = ∑ v : V, π v * y v := by
      intro y
      have hy : y = ∑ v : V, y v • Pi.single v (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul, mul_comm]
    -- Summation by parts: `g (Φ f) = ∑ e, (π (tail e) - π (head e)) * f e`.
    have hgΦ : ∀ f : E → ℝ, g (Φ f) = ∑ e : E, (π (D₀.tail e) - π (D₀.head e)) * f e := by
      intro f
      rw [hg_eq]
      have h1 : ∀ v : V, π v * Φ f v =
          ∑ e : E, ((if D₀.tail e = v then π v else 0) - (if D₀.head e = v then π v else 0)) * f e := by
        intro v
        change π v * ((∑ e ∈ Finset.univ.filter (fun e => D₀.tail e = v), f e) -
          (∑ e ∈ Finset.univ.filter (fun e => D₀.head e = v), f e)) = _
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        have ha : ∑ e ∈ Finset.univ.filter (fun e => D₀.tail e = v), π v * f e =
            ∑ e : E, (if D₀.tail e = v then π v else 0) * f e := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        have hb : ∑ e ∈ Finset.univ.filter (fun e => D₀.head e = v), π v * f e =
            ∑ e : E, (if D₀.head e = v then π v else 0) * f e := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        rw [ha, hb, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      congr 1
      have ht : ∑ v : V, (if D₀.tail e = v then π v else 0) = π (D₀.tail e) := by
        simp [Finset.sum_ite_eq]
      have hh : ∑ v : V, (if D₀.head e = v then π v else 0) = π (D₀.head e) := by
        simp [Finset.sum_ite_eq]
      rw [ht, hh]
    -- Choose `fstar ∈ Box` maximizing `g (Φ f)`!
    let fstar : E → ℝ := fun e => if π (D₀.head e) < π (D₀.tail e) then p - 1 else 1
    have hfstar_mem : fstar ∈ Box := fun e _ => by
      dsimp only [fstar]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hg0 : g 0 = 0 := map_zero g
    have hg_neg : g (Φ fstar) < 0 := by
      have h1 := hgu _ ⟨fstar, hfstar_mem, rfl⟩
      have h2 := hgw 0 (Set.mem_singleton 0)
      linarith
    -- Rewrite `g (Φ fstar)` using the sorted values `ts` of `π`!
    let vals : Finset ℝ := Finset.univ.image π
    let ts : List ℝ := vals.sort (· ≤ ·)
    have hts_mem : ∀ v : V, π v ∈ ts := fun v =>
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem π (Finset.mem_univ v))
    have hts_inc : ts.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort vals (· ≤ ·)
      have hnd := Finset.sort_nodup vals (· ≤ ·)
      exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
    have hterm_eq : ∀ e : E, (π (D₀.tail e) - π (D₀.head e)) * fstar e =
        (p - 1) * max (π (D₀.tail e) - π (D₀.head e)) 0 -
        max (π (D₀.head e) - π (D₀.tail e)) 0 := by
      intro e
      dsimp only [fstar]
      by_cases hlt : π (D₀.head e) < π (D₀.tail e)
      · simp only [hlt, ↓reduceIte, max_eq_left (by linarith : (0 : ℝ) ≤ π (D₀.tail e) - π (D₀.head e)),
          max_eq_right (by linarith : π (D₀.head e) - π (D₀.tail e) ≤ 0)]
        ring
      · simp only [hlt, ↓reduceIte, max_eq_right (by linarith : π (D₀.tail e) - π (D₀.head e) ≤ 0),
          max_eq_left (by linarith : (0 : ℝ) ≤ π (D₀.head e) - π (D₀.tail e))]
        ring
    have hstep_nonneg : ∀ i : Fin (ts.length - 1),
        0 ≤ (ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega)) *
          ((p - 1) * (D₀.outDeg (Finset.univ.filter fun v => ts[i.1 + 1]'(by omega) ≤ π v) : ℝ) -
            (D₀.inDeg (Finset.univ.filter fun v => ts[i.1 + 1]'(by omega) ≤ π v) : ℝ)) := by
      intro i
      let Z : Finset V := Finset.univ.filter fun v => ts[i.1 + 1]'(by omega) ≤ π v
      have hdt : 0 < ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) := by
        have := List.pairwise_iff_getElem.mp hts_inc i.1 (i.1 + 1) (by omega) (by omega) (by omega)
        linarith
      have hZ_shore : IsShore Z := by
        refine isShore_iff.mpr ⟨?_, ?_⟩
        · have hmem : ts[i.1 + 1]'(by omega) ∈ vals :=
            (Finset.mem_sort (· ≤ ·)).mp (show ts[i.1 + 1]'(by omega) ∈ ts from List.getElem_mem _)
          rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
        · have hmem : ts[i.1]'(by omega) ∈ vals :=
            (Finset.mem_sort (· ≤ ·)).mp (show ts[i.1]'(by omega) ∈ ts from List.getElem_mem _)
          rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
          refine ⟨v, Finset.mem_compl.mpr fun hm => ?_⟩
          have hge := (Finset.mem_filter.mp hm).2
          linarith
      have hcutZc := hcut Zᶜ (isShore_compl.mpr hZ_shore)
      rw [Digraph.outDeg_compl, Digraph.inDeg_compl] at hcutZc
      exact mul_nonneg (le_of_lt hdt) (by linarith)
    -- Show `g (Φ fstar) = ∑ i, step_i ≥ 0`, contradicting `hg_neg`!
    have hg_eq_sum : g (Φ fstar) = ∑ i : Fin (ts.length - 1),
        (ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega)) *
          ((p - 1) * (D₀.outDeg (Finset.univ.filter fun v => ts[i.1 + 1]'(by omega) ≤ π v) : ℝ) -
            (D₀.inDeg (Finset.univ.filter fun v => ts[i.1 + 1]'(by omega) ≤ π v) : ℝ)) := by
      rw [hgΦ]
      simp_rw [hterm_eq, max_sub_eq_sum_steps hts_inc (hts_mem _) (hts_mem _),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      let Z : Finset V := Finset.univ.filter fun v => ts[i.1 + 1]'(by omega) ≤ π v
      have hle_iff_notZ : ∀ v : V, π v ≤ ts[i.1]'(by omega) ↔ v ∉ Z := by
        intro v
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        constructor
        · intro hle
          have hlt := List.pairwise_iff_getElem.mp hts_inc i.1 (i.1 + 1) (by omega) (by omega) (by omega)
          linarith
        · intro hlt
          rcases List.mem_iff_getElem.mp (hts_mem v) with ⟨j, hj, hEq⟩
          rw [← hEq] at hlt ⊢
          by_contra hgt
          have hji : i.1 < j := by
            by_contra hle
            have : ts[j]'hj ≤ ts[i.1]'(by omega) := by
              rcases eq_or_lt_of_le (by omega : j ≤ i.1) with rfl | h'
              · exact le_refl _
              · exact le_of_lt (List.pairwise_iff_getElem.mp hts_inc j i.1 hj (by omega) h')
            linarith
          have hj_ge : ts[i.1 + 1]'(by omega) ≤ ts[j]'hj := by
            rcases eq_or_lt_of_le (by omega : i.1 + 1 ≤ j) with h' | h'
            · simp [h']
            · exact le_of_lt (List.pairwise_iff_getElem.mp hts_inc (i.1 + 1) j (by omega) hj h')
          linarith
      have hcond_out : ∀ e : E,
          (π (D₀.head e) ≤ ts[i.1]'(by omega) ∧ ts[i.1 + 1]'(by omega) ≤ π (D₀.tail e)) ↔
          e ∈ D₀.outArcs Z := by
        intro e
        rw [hle_iff_notZ (D₀.head e), Digraph.mem_outArcs]
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hcond_in : ∀ e : E,
          (π (D₀.tail e) ≤ ts[i.1]'(by omega) ∧ ts[i.1 + 1]'(by omega) ≤ π (D₀.head e)) ↔
          e ∈ D₀.inArcs Z := by
        intro e
        rw [hle_iff_notZ (D₀.tail e), Digraph.mem_inArcs]
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpt : ∀ e : E,
          (p - 1) * (if π (D₀.head e) ≤ ts[i.1]'(by omega) ∧ ts[i.1 + 1]'(by omega) ≤ π (D₀.tail e)
            then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) -
          (if π (D₀.tail e) ≤ ts[i.1]'(by omega) ∧ ts[i.1 + 1]'(by omega) ≤ π (D₀.head e)
            then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) =
          (ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega)) *
            ((if e ∈ D₀.outArcs Z then (p - 1) else 0) - (if e ∈ D₀.inArcs Z then 1 else 0)) := by
        intro e
        rw [if_congr (hcond_out e) rfl rfl, if_congr (hcond_in e) rfl rfl]
        split_ifs <;> ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      have h1 : ∑ e : E, (if e ∈ D₀.outArcs Z then (p - 1) else 0) = (p - 1) * (D₀.outDeg Z : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      have h2 : ∑ e : E, (if e ∈ D₀.inArcs Z then (1 : ℝ) else 0) = (D₀.inDeg Z : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [h1, h2]
    have hg_nn : 0 ≤ g (Φ fstar) := by
      rw [hg_eq_sum]
      exact Finset.sum_nonneg fun i _ => hstep_nonneg i
    linarith

/-- **Theorem 4(b) (Circular-Flow Barrier):**
For every 2-edge-connected finite digraph `D`,
`minParityDiscrepancy D = 1 - 2 / circularFlowNumber D`. -/
theorem thm_circular_flow_barrier (D : Digraph V E)
    (h2ec : D.IsEdgeConnected 2) :
    minParityDiscrepancy D = 1 - 2 / circularFlowNumber D := by
  classical
  -- Step 1: Exact correspondence for `α ∈ [0, 1)` ↔ `p = 2 / (1 - α) ≥ 2`!
  have hcorr : ∀ α : ℝ, 0 ≤ α → α < 1 →
      ((∃ b : V → ℤ, InParityLattice D b ∧
        ∀ Z : Finset V, IsShore Z → |(∑ v ∈ Z, (b v : ℝ))| ≤ α * (D.cutDeg Z : ℝ)) ↔
      AdmitsCircularFlow D (2 / (1 - α))) := by
    intro α hα0 hα1
    have h1mα : 0 < 1 - α := by linarith
    have hp2 : 2 ≤ 2 / (1 - α) := by
      rw [le_div_iff₀ h1mα]; linarith
    have hp_sub : 2 / (1 - α) - 1 = (1 + α) / (1 - α) := by
      have hne : 1 - α ≠ 0 := ne_of_gt h1mα
      field_simp [hne]; ring
    constructor
    · rintro ⟨b, hlat, hdisc⟩
      have hcap : ∀ Z : Finset V, |∑ v ∈ Z, b v| ≤ (D.cutDeg Z : ℤ) := by
        intro Z
        by_cases hZ : IsShore Z
        · have h1 := hdisc Z hZ
          have hcast : |(∑ v ∈ Z, (b v : ℝ))| = ((|∑ v ∈ Z, b v| : ℤ) : ℝ) := by
            rw [← Int.cast_sum, Int.cast_abs]
          rw [hcast] at h1
          have h2 : α * (D.cutDeg Z : ℝ) ≤ (D.cutDeg Z : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (D.cutDeg Z)]
          have h3 : ((|∑ v ∈ Z, b v| : ℤ) : ℝ) ≤ ((D.cutDeg Z : ℤ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast h3
        · have h0 : ∑ v ∈ Z, b v = 0 := by
            by_cases hemp : Z = ∅
            · simp [hemp]
            · have huniv : Z = Finset.univ := by
                by_contra hne; exact hZ ⟨Finset.ne_empty_iff_nonempty.mp hemp, hne⟩
              rw [huniv, hlat.1]
          rw [h0, abs_zero]; exact Int.natCast_nonneg _
      rcases exists_reorient_divergence_eq hlat hcap with ⟨R, hR⟩
      refine ⟨hp2, R, ?_⟩
      rw [lem_hoffman_circular_flow (reorient D R) hp2]
      intro Z hZ
      have hsum : ∑ v ∈ Z, (b v : ℝ) =
          ((reorient D R).outDeg Z : ℝ) - ((reorient D R).inDeg Z : ℝ) := by
        have hZint : ∑ v ∈ Z, b v = ((reorient D R).outDeg Z : ℤ) - ((reorient D R).inDeg Z : ℤ) := by
          have h1 : ∑ v ∈ Z, b v = ∑ v ∈ Z, (reorient D R).divergence (fun _ => (1 : ℤ)) v :=
            Finset.sum_congr rfl fun v _ => (hR v).symm.trans (reorient_divergence_one D R v).symm
          rw [h1, (reorient D R).sum_divergence_eq_cut]
          simp [Digraph.outDeg, Digraph.inDeg]
        have hZr : ((∑ v ∈ Z, b v : ℤ) : ℝ) =
            (((reorient D R).outDeg Z : ℤ) - ((reorient D R).inDeg Z : ℤ) : ℝ) := by
          exact_mod_cast hZint
        simpa [Int.cast_sum] using hZr
      have hdeg : (D.cutDeg Z : ℝ) =
          ((reorient D R).outDeg Z : ℝ) + ((reorient D R).inDeg Z : ℝ) := by
        rw [← reorient_cutDeg D R Z, (reorient D R).cutDeg_eq_outDeg_add_inDeg Z]
        push_cast; rfl
      have hd := hdisc Z hZ
      rw [hsum, hdeg, abs_le] at hd
      rw [hp_sub, div_mul_eq_mul_div, le_div_iff₀ h1mα]
      nlinarith
    · rintro ⟨_, R, f, hdiv, hf⟩
      have hcut := (lem_hoffman_circular_flow (reorient D R) hp2).mp ⟨f, hdiv, hf⟩
      let b : V → ℤ := fun v => (reorient D R).divergence (fun _ => (1 : ℤ)) v
      refine ⟨b, reorient_inParityLattice D R, fun Z hZ => ?_⟩
      have hsum : ∑ v ∈ Z, (b v : ℝ) =
          ((reorient D R).outDeg Z : ℝ) - ((reorient D R).inDeg Z : ℝ) := by
        have hZint : ∑ v ∈ Z, b v = ((reorient D R).outDeg Z : ℤ) - ((reorient D R).inDeg Z : ℤ) := by
          rw [(reorient D R).sum_divergence_eq_cut]; simp [Digraph.outDeg, Digraph.inDeg]
        have hZr : ((∑ v ∈ Z, b v : ℤ) : ℝ) =
            (((reorient D R).outDeg Z : ℤ) - ((reorient D R).inDeg Z : ℤ) : ℝ) := by
          exact_mod_cast hZint
        simpa [Int.cast_sum] using hZr
      have hdeg : (D.cutDeg Z : ℝ) =
          ((reorient D R).outDeg Z : ℝ) + ((reorient D R).inDeg Z : ℝ) := by
        rw [← reorient_cutDeg D R Z, (reorient D R).cutDeg_eq_outDeg_add_inDeg Z]
        push_cast; rfl
      have hc1 := hcut Z hZ
      have hc2 := hcut Zᶜ (isShore_compl.mpr hZ)
      rw [Digraph.outDeg_compl, Digraph.inDeg_compl] at hc2
      rw [hp_sub, div_mul_eq_mul_div, le_div_iff₀ h1mα] at hc1 hc2
      rw [hsum, hdeg, abs_le]
      constructor <;> nlinarith
  -- Step 2: By Robbins' theorem (`exists_strong_orientation_of_two_ec`), `D` admits a circular
  -- `p₀`-flow for `p₀ = Fintype.card E + 2`, so both sets are nonempty and bounded below!
  have hflow_ne : {r : ℝ | AdmitsCircularFlow D r}.Nonempty := by
    let D₀ := D.delLoops
    have h2ec₀ : D₀.IsEdgeConnected 2 := fun Z hZ => by
      rw [Digraph.delLoops_cutDeg]; exact h2ec Z hZ
    rcases exists_strong_orientation_of_two_ec h2ec₀ with ⟨rev, hstrong⟩
    let R : Finset E := Finset.univ.filter fun e =>
      if h : D.tail e ≠ D.head e then rev ⟨e, h⟩ = false else true
    let p₀ : ℝ := (Fintype.card E : ℝ) + 2
    have hp₀ : 2 ≤ p₀ := by dsimp only [p₀]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
    refine ⟨p₀, hp₀, R, ?_⟩
    rw [lem_hoffman_circular_flow (reorient D R) hp₀]
    intro Z hZ
    have hin_pos : 1 ≤ (reorient D R).inDeg Z := by
      have h1 : 0 < ((D₀.reorient rev).outArcs Zᶜ).card := hstrong Zᶜ (isShore_compl.mpr hZ)
      rcases Finset.card_pos.mp h1 with ⟨a, ha⟩
      rw [Digraph.mem_outArcs] at ha
      have ha_in : a.1 ∈ (reorient D R).inArcs Z := by
        rw [Digraph.mem_inArcs]
        dsimp only [reorient, D₀, Digraph.reorient, Digraph.delLoops] at ha ⊢
        by_cases hrev : rev a = true
        · have haR : a.1 ∉ R := by simp [R, a.2, hrev]
          simp only [hrev, ↓reduceIte, Finset.mem_compl] at ha
          simp only [haR, ↓reduceIte]
          exact ⟨ha.1, not_not.mp ha.2⟩
        · have hrf : rev a = false := Bool.eq_false_iff.mpr hrev
          have haR : a.1 ∈ R := by simp [R, a.2, hrf]
          simp only [hrf, Bool.false_eq_true, ↓reduceIte, Finset.mem_compl] at ha
          simp only [haR, ↓reduceIte]
          exact ⟨ha.1, not_not.mp ha.2⟩
      exact Finset.card_pos.mpr ⟨a.1, ha_in⟩
    have hout_le : (reorient D R).outDeg Z ≤ Fintype.card E := Finset.card_le_univ _
    have hin_r : (1 : ℝ) ≤ ((reorient D R).inDeg Z : ℝ) := by exact_mod_cast hin_pos
    have hout_r : ((reorient D R).outDeg Z : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast hout_le
    dsimp only [p₀]
    nlinarith
  have hflow_bdd : BddBelow {r : ℝ | AdmitsCircularFlow D r} := ⟨2, fun _ hr => hr.1⟩
  have hφ_ge2 : 2 ≤ circularFlowNumber D := le_csInf hflow_ne fun _ hr => hr.1
  have hφ_pos : 0 < circularFlowNumber D := by linarith
  let Sα : Set ℝ := {α : ℝ | 0 ≤ α ∧ ∃ b : V → ℤ, InParityLattice D b ∧
    ∀ Z : Finset V, IsShore Z → |(∑ v ∈ Z, (b v : ℝ))| ≤ α * (D.cutDeg Z : ℝ)}
  have hSα_bdd : BddBelow Sα := ⟨0, fun _ h => h.1⟩
  have hSα_ne : Sα.Nonempty := by
    rcases hflow_ne with ⟨p, hp⟩
    have hp2 : 2 ≤ p := hp.1
    have hp_pos : 0 < p := by linarith
    let α := 1 - 2 / p
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      have : 2 / p ≤ 1 := (div_le_one hp_pos).mpr hp2
      linarith
    have hα1 : α < 1 := by
      dsimp only [α]
      have : 0 < 2 / p := by positivity
      linarith
    have hp_eq : 2 / (1 - α) = p := by
      dsimp only [α]; have hne : p ≠ 0 := ne_of_gt hp_pos; field_simp [hne]; ring
    exact ⟨α, hα0, (hcorr α hα0 hα1).mpr (hp_eq.symm ▸ hp)⟩
  -- Step 3: Mutual inequalities between `minParityDiscrepancy D` and `1 - 2 / circularFlowNumber D`!
  refine le_antisymm ?_ ?_
  · -- `sInf Sα ≤ 1 - 2 / φ_c`: for every `p ∈ Flows`, `1 - 2 / p ∈ Sα`, so `sInf Sα ≤ 1 - 2 / p`!
    by_contra hgt
    push Not at hgt
    have hlt1 : 1 - 2 / circularFlowNumber D < 1 := by
      have : 0 < 2 / circularFlowNumber D := by positivity
      linarith
    -- Pick `p ∈ Flows` with `1 - 2 / p < sInf Sα`!
    have hε : 0 < (minParityDiscrepancy D - (1 - 2 / circularFlowNumber D)) := by linarith
    -- Equivalently `p < 2 / (1 - sInf Sα)` when `sInf Sα < 1`; handle both cases cleanly!
    by_cases hα1 : minParityDiscrepancy D < 1
    · have hden : 0 < 1 - minParityDiscrepancy D := by linarith
      have hφ_lt : circularFlowNumber D < 2 / (1 - minParityDiscrepancy D) := by
        rw [lt_div_iff₀ hden]
        have h1 : 2 / circularFlowNumber D > 1 - minParityDiscrepancy D := by linarith
        have h2 := (lt_div_iff₀ hφ_pos).mp h1
        linarith
      rcases exists_lt_of_csInf_lt hflow_ne hφ_lt with ⟨p, hp_mem, hp_lt⟩
      have hp_pos : 0 < p := by linarith [hp_mem.1]
      let α := 1 - 2 / p
      have hα0 : 0 ≤ α := by
        dsimp only [α]; have : 2 / p ≤ 1 := (div_le_one hp_pos).mpr hp_mem.1; linarith
      have hα_lt1 : α < 1 := by
        dsimp only [α]
        have : 0 < 2 / p := by positivity
        linarith
      have hp_eq : 2 / (1 - α) = p := by
        dsimp only [α]; have hne : p ≠ 0 := ne_of_gt hp_pos; field_simp [hne]; ring
      have hα_mem : α ∈ Sα := ⟨hα0, (hcorr α hα0 hα_lt1).mpr (hp_eq.symm ▸ hp_mem)⟩
      have hle : minParityDiscrepancy D ≤ α := csInf_le hSα_bdd hα_mem
      have hlt_α : α < minParityDiscrepancy D := by
        dsimp only [α]
        have : p * (1 - minParityDiscrepancy D) < 2 := (lt_div_iff₀ hden).mp hp_lt
        have : 1 - minParityDiscrepancy D < 2 / p := (lt_div_iff₀ hp_pos).mpr (by linarith)
        linarith
      linarith
    · -- Actually `sInf Sα < 1` ALWAYS because `hSα_ne` gave `α = 1 - 2 / p < 1`!
      rcases hflow_ne with ⟨p, hp⟩
      have hp_pos : 0 < p := by linarith [hp.1]
      let α := 1 - 2 / p
      have hα0 : 0 ≤ α := by
        dsimp only [α]; have : 2 / p ≤ 1 := (div_le_one hp_pos).mpr hp.1; linarith
      have hα_lt1 : α < 1 := by
        dsimp only [α]
        have : 0 < 2 / p := by positivity
        linarith
      have hp_eq : 2 / (1 - α) = p := by
        dsimp only [α]; have hne : p ≠ 0 := ne_of_gt hp_pos; field_simp [hne]; ring
      have hle : minParityDiscrepancy D ≤ α :=
        csInf_le hSα_bdd ⟨hα0, (hcorr α hα0 hα_lt1).mpr (hp_eq.symm ▸ hp)⟩
      linarith
  · -- `1 - 2 / φ_c ≤ sInf Sα`: for every `α ∈ Sα`, either `α ≥ 1` (trivial!) or `α < 1` ⇒ `2/(1-α) ∈ Flows`!
    refine le_csInf hSα_ne fun α hα => ?_
    by_cases h1 : α < 1
    · have hflow : AdmitsCircularFlow D (2 / (1 - α)) := (hcorr α hα.1 h1).mp hα.2
      have hle : circularFlowNumber D ≤ 2 / (1 - α) := csInf_le hflow_bdd hflow
      have h1mα : 0 < 1 - α := by linarith
      have hmul : circularFlowNumber D * (1 - α) ≤ 2 := (le_div_iff₀ h1mα).mp hle
      have hdiv : 1 - α ≤ 2 / circularFlowNumber D := (le_div_iff₀ hφ_pos).mpr (by linarith)
      linarith
    · have : 0 < 2 / circularFlowNumber D := by positivity
      linarith

end CircularFlowBarrier

/-! ### Part (c): Explicit 234-Vertex, 459-Arc Barrier Digraph `D_234` -/

section BarrierD234

/-- Vertices inside one of the 9 identical blocks of `D_234`: source `s_i`, sink `t_i`,
and 8 intermediate layers of 3 positions (`2 + 8 * 3 = 26` vertices per block). -/
inductive BlockVert : Type
  | src : BlockVert
  | snk : BlockVert
  | mid (layer : Fin 8) (pos : ZMod 3) : BlockVert
  deriving DecidableEq

/-- The 5 arc slots in each odd stage of a block (`1` at position `0`, `2` each at `1, 2`). -/
inductive OddSlot : Type
  | pos0 : OddSlot
  | pos1 (copy : Bool) : OddSlot
  | pos2 (copy : Bool) : OddSlot
  deriving DecidableEq

/-- Arcs owned by one block of `D_234`: 2 links to the next block, 5 odd stages of 5 arcs,
and 4 even stages of 6 arcs (`2 + 25 + 24 = 51` arcs per block). -/
inductive BlockArc : Type
  | link (copy : Bool) : BlockArc
  | odd (stageIdx : Fin 5) (slot : OddSlot) : BlockArc
  | even (stageIdx : Fin 4) (pos : ZMod 3) (shifted : Bool) : BlockArc
  deriving DecidableEq

instance : Fintype BlockVert :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ (Fin 8 × ZMod 3))
    { toFun := fun x => match x with
        | Sum.inl () => BlockVert.src
        | Sum.inr (Sum.inl ()) => BlockVert.snk
        | Sum.inr (Sum.inr (r, p)) => BlockVert.mid r p
      invFun := fun v => match v with
        | BlockVert.src => Sum.inl ()
        | BlockVert.snk => Sum.inr (Sum.inl ())
        | BlockVert.mid r p => Sum.inr (Sum.inr (r, p))
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | ⟨r, p⟩ <;> rfl
      right_inv := fun v => by cases v <;> rfl }

instance : Fintype OddSlot :=
  Fintype.ofEquiv (Unit ⊕ Bool ⊕ Bool)
    { toFun := fun x => match x with
        | Sum.inl () => OddSlot.pos0
        | Sum.inr (Sum.inl b) => OddSlot.pos1 b
        | Sum.inr (Sum.inr b) => OddSlot.pos2 b
      invFun := fun s => match s with
        | OddSlot.pos0 => Sum.inl ()
        | OddSlot.pos1 b => Sum.inr (Sum.inl b)
        | OddSlot.pos2 b => Sum.inr (Sum.inr b)
      left_inv := fun x => by rcases x with ⟨⟩ | b | b <;> rfl
      right_inv := fun s => by cases s <;> rfl }

instance : Fintype BlockArc :=
  Fintype.ofEquiv (Bool ⊕ (Fin 5 × OddSlot) ⊕ (Fin 4 × ZMod 3 × Bool))
    { toFun := fun x => match x with
        | Sum.inl b => BlockArc.link b
        | Sum.inr (Sum.inl (s, sl)) => BlockArc.odd s sl
        | Sum.inr (Sum.inr (s, p, sh)) => BlockArc.even s p sh
      invFun := fun a => match a with
        | BlockArc.link b => Sum.inl b
        | BlockArc.odd s sl => Sum.inr (Sum.inl (s, sl))
        | BlockArc.even s p sh => Sum.inr (Sum.inr (s, p, sh))
      left_inv := fun x => by rcases x with b | ⟨s, sl⟩ | ⟨s, p, sh⟩ <;> rfl
      right_inv := fun a => by cases a <;> rfl }

/-- Vertex set of `D_234`: 9 blocks × 26 vertices = 234 vertices. -/
abbrev V234 := ZMod 9 × BlockVert

/-- Arc set of `D_234`: 9 blocks × 51 arcs = 459 arcs. -/
abbrev E234 := ZMod 9 × BlockArc

lemma card_blockVert : Fintype.card BlockVert = 26 := by
  have h := Fintype.card_congr
    ({ toFun := fun x : Unit ⊕ Unit ⊕ (Fin 8 × ZMod 3) => match x with
        | Sum.inl () => BlockVert.src
        | Sum.inr (Sum.inl ()) => BlockVert.snk
        | Sum.inr (Sum.inr (r, p)) => BlockVert.mid r p
       invFun := fun v => match v with
        | BlockVert.src => Sum.inl ()
        | BlockVert.snk => Sum.inr (Sum.inl ())
        | BlockVert.mid r p => Sum.inr (Sum.inr (r, p))
       left_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | ⟨r, p⟩ <;> rfl
       right_inv := fun v => by cases v <;> rfl } : Unit ⊕ Unit ⊕ (Fin 8 × ZMod 3) ≃ BlockVert)
  rw [← h]
  simp [ZMod.card]

lemma card_oddSlot : Fintype.card OddSlot = 5 := by
  have h := Fintype.card_congr
    ({ toFun := fun x : Unit ⊕ Bool ⊕ Bool => match x with
        | Sum.inl () => OddSlot.pos0
        | Sum.inr (Sum.inl b) => OddSlot.pos1 b
        | Sum.inr (Sum.inr b) => OddSlot.pos2 b
       invFun := fun s => match s with
        | OddSlot.pos0 => Sum.inl ()
        | OddSlot.pos1 b => Sum.inr (Sum.inl b)
        | OddSlot.pos2 b => Sum.inr (Sum.inr b)
       left_inv := fun x => by rcases x with ⟨⟩ | b | b <;> rfl
       right_inv := fun s => by cases s <;> rfl } : Unit ⊕ Bool ⊕ Bool ≃ OddSlot)
  rw [← h]
  simp

lemma card_blockArc : Fintype.card BlockArc = 51 := by
  have h := Fintype.card_congr
    ({ toFun := fun x : Bool ⊕ (Fin 5 × OddSlot) ⊕ (Fin 4 × ZMod 3 × Bool) => match x with
        | Sum.inl b => BlockArc.link b
        | Sum.inr (Sum.inl (s, sl)) => BlockArc.odd s sl
        | Sum.inr (Sum.inr (s, p, sh)) => BlockArc.even s p sh
       invFun := fun a => match a with
        | BlockArc.link b => Sum.inl b
        | BlockArc.odd s sl => Sum.inr (Sum.inl (s, sl))
        | BlockArc.even s p sh => Sum.inr (Sum.inr (s, p, sh))
       left_inv := fun x => by rcases x with b | ⟨s, sl⟩ | ⟨s, p, sh⟩ <;> rfl
       right_inv := fun a => by cases a <;> rfl } :
      Bool ⊕ (Fin 5 × OddSlot) ⊕ (Fin 4 × ZMod 3 × Bool) ≃ BlockArc)
  rw [← h]
  simp [card_oddSlot, ZMod.card]

lemma card_V234 : Fintype.card V234 = 234 := by
  rw [Fintype.card_prod, ZMod.card, card_blockVert]

lemma card_E234 : Fintype.card E234 = 459 := by
  rw [Fintype.card_prod, ZMod.card, card_blockArc]

/-- Layer index in `{0, ..., 9}` of a block vertex (`src ↦ 0`, `mid r p ↦ r + 1`, `snk ↦ 9`). -/
def layerOf : BlockVert → Fin 10
  | BlockVert.src => ⟨0, by omega⟩
  | BlockVert.mid r _ => ⟨r.1 + 1, by omega⟩
  | BlockVert.snk => ⟨9, by omega⟩

/-- Vertex at layer `r ∈ {0, ..., 9}` and position `p : ZMod 3` in a block
(layers `0` and `9` collapse to `src` and `snk`). -/
def blockVertAt (r : Fin 10) (p : ZMod 3) : BlockVert :=
  if h0 : r.1 = 0 then BlockVert.src
  else if h9 : r.1 = 9 then BlockVert.snk
  else BlockVert.mid ⟨r.1 - 1, by omega⟩ p

lemma layerOf_blockVertAt (r : Fin 10) (p : ZMod 3) :
    layerOf (blockVertAt r p) = r := by
  unfold blockVertAt
  split_ifs with h0 h9
  · exact Fin.ext h0.symm
  · exact Fin.ext h9.symm
  · exact Fin.ext (by dsimp only [layerOf]; omega)

/-- Position in `ZMod 3` of an odd-stage slot. -/
def oddSlotPos : OddSlot → ZMod 3
  | OddSlot.pos0 => 0
  | OddSlot.pos1 _ => 1
  | OddSlot.pos2 _ => 2

/-- The explicit 234-vertex, 459-arc digraph `D_234` of Theorem 4(c). -/
def D234 : Digraph V234 E234 where
  tail e := match e.2 with
    | BlockArc.link _ => (e.1, BlockVert.src)
    | BlockArc.odd s sl => (e.1, blockVertAt ⟨2 * s.1, by omega⟩ (oddSlotPos sl))
    | BlockArc.even s p _ => (e.1, blockVertAt ⟨2 * s.1 + 1, by omega⟩ p)
  head e := match e.2 with
    | BlockArc.link _ => (e.1 + 1, BlockVert.snk)
    | BlockArc.odd s sl => (e.1, blockVertAt ⟨2 * s.1 + 1, by omega⟩ (oddSlotPos sl))
    | BlockArc.even s p sh => (e.1, blockVertAt ⟨2 * s.1 + 2, by omega⟩ (if sh then p + 1 else p))

lemma D234_loopless : D234.IsLoopless := by
  rintro ⟨i, a⟩ h
  cases a with
  | link b =>
    have h1 := congrArg Prod.fst h
    dsimp only [D234] at h1
    have h0 : (1 : ZMod 9) = 0 := by linear_combination -h1
    exact absurd h0 (by decide)
  | odd s sl =>
    have h1 := congrArg (fun x : V234 => (layerOf x.2).1) h
    dsimp only [D234] at h1
    rw [layerOf_blockVertAt, layerOf_blockVertAt] at h1
    dsimp only at h1
    omega
  | even s p sh =>
    have h1 := congrArg (fun x : V234 => (layerOf x.2).1) h
    dsimp only [D234] at h1
    rw [layerOf_blockVertAt, layerOf_blockVertAt] at h1
    dsimp only at h1
    omega

/-- `D234` cannot pack two arc-disjoint spanning trees because `459 < 2 * 234 - 2 = 466`. -/
lemma D234_no_two_spanningTrees :
    ¬ ∃ T₁ T₂ : Finset E234, D234.IsSpanningTree T₁ ∧ D234.IsSpanningTree T₂ ∧ Disjoint T₁ T₂ := by
  rintro ⟨T₁, T₂, hT₁, hT₂, hdisj⟩
  have h1 : T₁.card + 1 = 234 := by rw [← card_V234]; exact hT₁.2
  have h2 : T₂.card + 1 = 234 := by rw [← card_V234]; exact hT₂.2
  have hu : (T₁ ∪ T₂).card ≤ 459 := by rw [← card_E234]; exact Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj] at hu
  omega

/-- Index `0..4` of each odd slot, used to construct the 5 disjoint `s_i → t_i` paths. -/
def oddSlotIdx : OddSlot → ZMod 5
  | OddSlot.pos0 => 0
  | OddSlot.pos1 false => 1
  | OddSlot.pos1 true => 2
  | OddSlot.pos2 false => 3
  | OddSlot.pos2 true => 4

/-- Inverse of `oddSlotIdx`. -/
def oddSlotOfIdx (k : ZMod 5) : OddSlot :=
  match k.val with
  | 0 => OddSlot.pos0
  | 1 => OddSlot.pos1 false
  | 2 => OddSlot.pos1 true
  | 3 => OddSlot.pos2 false
  | _ => OddSlot.pos2 true

lemma oddSlotIdx_ofIdx (k : ZMod 5) : oddSlotIdx (oddSlotOfIdx k) = k := by
  fin_cases k <;> rfl

/-- Position in `ZMod 3` of slot index `k : ZMod 5`. -/
def slotPos (k : ZMod 5) : ZMod 3 := oddSlotPos (oddSlotOfIdx k)

/-- The 5 active arcs in even stage `s : Fin 4`, indexed by `k : ZMod 5`, routing `slotPos k → slotPos (k + 1)`. -/
def evenPathArc (s : Fin 4) (k : ZMod 5) : BlockArc :=
  match k.val with
  | 0 => BlockArc.even s 0 true
  | 1 => BlockArc.even s 1 false
  | 2 => BlockArc.even s 1 true
  | 3 => BlockArc.even s 2 false
  | _ => BlockArc.even s 2 true

lemma evenPathArc_tail (i : ZMod 9) (s : Fin 4) (k : ZMod 5) :
    D234.tail (i, evenPathArc s k) = (i, blockVertAt ⟨2 * s.1 + 1, by omega⟩ (slotPos k)) := by
  fin_cases k <;> rfl

lemma evenPathArc_head (i : ZMod 9) (s : Fin 4) (k : ZMod 5) :
    D234.head (i, evenPathArc s k) = (i, blockVertAt ⟨2 * s.1 + 2, by omega⟩ (slotPos (k + 1))) := by
  fin_cases k <;> rfl

/-- Explicit 7-coloring of `D234`: 5 arc-disjoint `s_i → t_i` paths per block (colors `0..4`)
and 2 link colors (`5, 6`). -/
def col234 : E234 → Fin 7
  | (_, BlockArc.link false) => ⟨5, by omega⟩
  | (_, BlockArc.link true) => ⟨6, by omega⟩
  | (_, BlockArc.odd s sl) =>
      let c : ZMod 5 := oddSlotIdx sl - (s.1 : ZMod 5)
      ⟨c.val, by have := c.val_lt; omega⟩
  | (_, BlockArc.even s p sh) =>
      match p.val, sh with
      | 0, false => ⟨0, by omega⟩ -- omitted arc
      | 0, true => let c : ZMod 5 := (0 : ZMod 5) - (s.1 : ZMod 5); ⟨c.val, by have := c.val_lt; omega⟩
      | 1, false => let c : ZMod 5 := (1 : ZMod 5) - (s.1 : ZMod 5); ⟨c.val, by have := c.val_lt; omega⟩
      | 1, true => let c : ZMod 5 := (2 : ZMod 5) - (s.1 : ZMod 5); ⟨c.val, by have := c.val_lt; omega⟩
      | 2, false => let c : ZMod 5 := (3 : ZMod 5) - (s.1 : ZMod 5); ⟨c.val, by have := c.val_lt; omega⟩
      | _, _ => let c : ZMod 5 := (4 : ZMod 5) - (s.1 : ZMod 5); ⟨c.val, by have := c.val_lt; omega⟩

lemma col234_odd_path (i : ZMod 9) (s : Fin 5) (c : Fin 5) :
    col234 (i, BlockArc.odd s (oddSlotOfIdx ((c.1 : ZMod 5) + (s.1 : ZMod 5)))) = ⟨c.1, by omega⟩ := by
  refine Fin.ext ?_
  dsimp only [col234]
  rw [oddSlotIdx_ofIdx, add_sub_cancel_right]
  exact ZMod.val_natCast_of_lt c.2

lemma col234_even_path (i : ZMod 9) (s : Fin 4) (c : Fin 5) :
    col234 (i, evenPathArc s ((c.1 : ZMod 5) + (s.1 : ZMod 5))) = ⟨c.1, by omega⟩ := by
  let k : ZMod 5 := (c.1 : ZMod 5) + (s.1 : ZMod 5)
  have hsub : k - (s.1 : ZMod 5) = (c.1 : ZMod 5) := add_sub_cancel_right _ _
  have hval : (k - (s.1 : ZMod 5)).val = c.1 := by rw [hsub]; exact ZMod.val_natCast_of_lt c.2
  have hcheck : ∀ m : ZMod 5, col234 (i, evenPathArc s m) = ⟨(m - (s.1 : ZMod 5)).val, by have := (m - (s.1 : ZMod 5)).val_lt; omega⟩ := by
    intro m; fin_cases m <;> rfl
  rw [hcheck k]
  exact Fin.ext hval

/-- Every color-`c` path (`c : Fin 5`) in block `i` crosses every cut separating `(i, src)` from `(i, snk)`. -/
lemma D234_path_crosses_of_src_snk {Z : Finset V234} (i : ZMod 9) (c : Fin 5)
    (hsrc : (i, BlockVert.src) ∈ Z) (hsnk : (i, BlockVert.snk) ∉ Z) :
    ∃ e ∈ D234.outArcs Z, e.1 = i ∧ col234 e = ⟨c.1, by omega⟩ := by
  -- Vertex sequence of path `c` at layers `0..9`: `v(2s) = (i, blockVertAt (2s) (slotPos (c+s)))`
  -- and `v(2s+1) = (i, blockVertAt (2s+1) (slotPos (c+s)))`.
  let pv (r : Fin 10) : V234 := (i, blockVertAt r (slotPos ((c.1 : ZMod 5) + ((r.1 / 2 : ℕ) : ZMod 5))))
  have hpv0 : pv ⟨0, by omega⟩ = (i, BlockVert.src) := rfl
  have hpv9 : pv ⟨9, by omega⟩ = (i, BlockVert.snk) := rfl
  -- Step lemma: from `pv r` to `pv (r+1)` there is a color-`c` arc in block `i`.
  have hstep : ∀ (r : ℕ) (hr : r < 9),
      ∃ e : E234, D234.tail e = pv ⟨r, by omega⟩ ∧ D234.head e = pv ⟨r + 1, by omega⟩ ∧
        e.1 = i ∧ col234 e = ⟨c.1, by omega⟩ := by
    intro r hr
    by_cases heven : r % 2 = 0
    · let s : Fin 5 := ⟨r / 2, by omega⟩
      let sl := oddSlotOfIdx ((c.1 : ZMod 5) + (s.1 : ZMod 5))
      refine ⟨(i, BlockArc.odd s sl), ?_, ?_, rfl, col234_odd_path i s c⟩
      · dsimp only [D234, pv, s, sl, slotPos]; congr 2; exact Fin.ext (by dsimp only; omega)
      · dsimp only [D234, pv, s, sl, slotPos]; congr 2
        · exact Fin.ext (by dsimp only; omega)
        · have hdiv : (r + 1) / 2 = r / 2 := by omega
          rw [hdiv]
    · let s : Fin 4 := ⟨r / 2, by omega⟩
      let k : ZMod 5 := (c.1 : ZMod 5) + (s.1 : ZMod 5)
      refine ⟨(i, evenPathArc s k), ?_, ?_, rfl, col234_even_path i s c⟩
      · rw [evenPathArc_tail]; dsimp only [pv, s, k]; congr 2; exact Fin.ext (by dsimp only; omega)
      · rw [evenPathArc_head]; dsimp only [pv, s, k]; congr 2
        · exact Fin.ext (by dsimp only; omega)
        · congr 1
          have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
          rw [hdiv]; push_cast; ring
  -- Find the first step `r < 9` leaving `Z`!
  have hex : ∀ m : ℕ, (hm : m ≤ 9) → pv ⟨m, by omega⟩ ∉ Z →
      ∃ r : ℕ, ∃ (hr : r < 9), pv ⟨r, by omega⟩ ∈ Z ∧ pv ⟨r + 1, by omega⟩ ∉ Z := by
    intro m
    induction m with
    | zero => intro _ h0; exact (h0 (hpv0.symm ▸ hsrc)).elim
    | succ q ihq =>
      intro hq hqnot
      by_cases hqm : pv ⟨q, by omega⟩ ∈ Z
      · exact ⟨q, by omega, hqm, hqnot⟩
      · exact ihq (by omega) hqm
  rcases hex 9 (le_refl 9) (hpv9.symm ▸ hsnk) with ⟨r, hr, hr_in, hr1_out⟩
  rcases hstep r hr with ⟨e, hte, hhe, hei, hecol⟩
  exact ⟨e, Digraph.mem_outArcs.mpr ⟨hte.symm ▸ hr_in, hhe.symm ▸ hr1_out⟩, hei, hecol⟩

/-- Every vertex in block `i` is directed-reachable from `(i, src)` and reaches `(i, snk)`
inside block `i`. -/
lemma D234_block_reach_src_snk (i : ZMod 9) (v : BlockVert) :
    D234.DirReach (Finset.univ.filter fun e : E234 => e.1 = i ∧ ∀ b, e.2 ≠ BlockArc.link b)
      (i, BlockVert.src) (i, v) ∧
    D234.DirReach (Finset.univ.filter fun e : E234 => e.1 = i ∧ ∀ b, e.2 ≠ BlockArc.link b)
      (i, v) (i, BlockVert.snk) := by
  let H : Finset E234 := Finset.univ.filter fun e : E234 => e.1 = i ∧ ∀ b, e.2 ≠ BlockArc.link b
  -- Straight vertical arcs `blockVertAt r p → blockVertAt (r+1) p` exist for EVERY `r < 9` and `p : ZMod 3`!
  have hstep : ∀ (r : ℕ) (hr : r < 9) (p : ZMod 3),
      D234.DirReach H (i, blockVertAt ⟨r, by omega⟩ p) (i, blockVertAt ⟨r + 1, by omega⟩ p) := by
    intro r hr p
    by_cases heven : r % 2 = 0
    · let s : Fin 5 := ⟨r / 2, by omega⟩
      let sl : OddSlot := match p.val with | 0 => OddSlot.pos0 | 1 => OddSlot.pos1 false | _ => OddSlot.pos2 false
      have hsl_pos : oddSlotPos sl = p := by fin_cases p <;> rfl
      have heH : (i, BlockArc.odd s sl) ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ h => by cases h⟩
      refine Relation.ReflTransGen.single ⟨(i, BlockArc.odd s sl), heH, ?_, ?_⟩
      · dsimp only [D234, s]; rw [hsl_pos]; congr 2; exact Fin.ext (by dsimp only; omega)
      · dsimp only [D234, s]; rw [hsl_pos]; congr 2; exact Fin.ext (by dsimp only; omega)
    · let s : Fin 4 := ⟨r / 2, by omega⟩
      have heH : (i, BlockArc.even s p false) ∈ H :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ h => by cases h⟩
      refine Relation.ReflTransGen.single ⟨(i, BlockArc.even s p false), heH, ?_, ?_⟩
      · dsimp only [D234, s]; congr 2; exact Fin.ext (by dsimp only; omega)
      · dsimp only [D234, s]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; exact Fin.ext (by dsimp only; omega)
  have hchain : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ 9) (p : ZMod 3),
      D234.DirReach H (i, blockVertAt ⟨a, by omega⟩ p) (i, blockVertAt ⟨b, by omega⟩ p) := by
    intro a b ha hb p
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Relation.ReflTransGen.refl
    | succ m ihm =>
      by_cases ham : a ≤ m
      · exact Relation.ReflTransGen.trans (ihm ham (by omega)) (hstep m (by omega) p)
      · have hEq : a = m + 1 := by omega
        subst hEq; exact Relation.ReflTransGen.refl
  cases v with
  | src => exact ⟨Relation.ReflTransGen.refl, hchain 0 9 (by omega) (le_refl 9) 0⟩
  | snk => exact ⟨hchain 0 9 (by omega) (le_refl 9) 0, Relation.ReflTransGen.refl⟩
  | mid r p =>
    have hmid : blockVertAt ⟨r.1 + 1, by omega⟩ p = BlockVert.mid r p := by
      unfold blockVertAt
      have h1 : r.1 + 1 ≠ 0 := by omega
      have h2 : r.1 + 1 ≠ 9 := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1
    rw [← hmid]
    exact ⟨hchain 0 (r.1 + 1) (by omega) (by omega) p, hchain (r.1 + 1) 9 (by omega) (le_refl 9) p⟩

lemma D234_col234_valid : D234.IsDijoinColoring 7 col234 := by
  intro U hU c
  rw [D234.cut_eq_outArcs_of_inDeg_zero hU.1.2]
  -- Backward closure of ideals along directed paths:
  have hideal_back : ∀ {H : Finset E234} {a b : V234},
      D234.DirReach H a b → b ∈ U → a ∈ U := by
    intro H a b hr hb
    induction hr with
    | refl => exact hb
    | @tail x y _ hxy ih =>
      apply ih
      rcases hxy with ⟨e, _, hte, hhe⟩
      by_contra hnx
      have hein : e ∈ D234.inArcs U := Digraph.mem_inArcs.mpr ⟨hte.symm ▸ hnx, hhe.symm ▸ hb⟩
      have hpos : 0 < D234.inDeg U := Finset.card_pos.mpr ⟨e, hein⟩
      have := hU.1.2; omega
  have hlink_back : ∀ j : ZMod 9, (j + 1, BlockVert.snk) ∈ U → (j, BlockVert.src) ∈ U := by
    intro j hj
    exact hideal_back (H := Finset.univ)
      (Relation.ReflTransGen.single ⟨(j, BlockArc.link false), Finset.mem_univ _, rfl, rfl⟩) hj
  -- Step 1: Some block `i` must satisfy `(i, src) ∈ U ∧ (i, snk) ∉ U`.
  have hex_block : ∃ i : ZMod 9, (i, BlockVert.src) ∈ U ∧ (i, BlockVert.snk) ∉ U := by
    by_contra hall
    push Not at hall
    -- Then `(j, src) ∈ U → (j, snk) ∈ U` for all `j`, and `(j, snk) ∈ U → (j, src) ∈ U` by reachability,
    -- and `(j + 1, src) ∈ U → (j + 1, snk) ∈ U → (j, src) ∈ U`, forcing constancy!
    have hstep_z : ∀ j : ZMod 9, (j + 1, BlockVert.src) ∈ U → (j, BlockVert.src) ∈ U :=
      fun j hj => hlink_back j (hall (j + 1) hj)
    have hconst : ∀ j₁ j₂ : ZMod 9, (j₁, BlockVert.src) ∈ U → (j₂, BlockVert.src) ∈ U := by
      intro j₁ j₂ hj₁
      have hiter : ∀ n : ℕ, (j₁ - (n : ZMod 9), BlockVert.src) ∈ U := by
        intro n
        induction n with
        | zero => simpa using hj₁
        | succ m ihm =>
          have hEq : (j₁ - ((m + 1 : ℕ) : ZMod 9)) + 1 = j₁ - (m : ZMod 9) := by push_cast; ring
          exact hstep_z _ (hEq ▸ ihm)
      have h9 : (j₁ - ((j₁ - j₂).val : ZMod 9)) = j₂ := by rw [ZMod.natCast_zmod_val]; ring
      exact h9 ▸ hiter (j₁ - j₂).val
    -- Any `x ∈ U` implies `(x.1, src) ∈ U` (hence ALL `(j, src) ∈ U`, hence ALL `(j, snk) ∈ U`, hence `U = univ`)!
    rcases hU.1.1.1 with ⟨⟨i₀, v₀⟩, hx₀⟩
    have hsrc0 : (i₀, BlockVert.src) ∈ U := hideal_back (D234_block_reach_src_snk i₀ v₀).1 hx₀
    have huniv : U = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      rintro ⟨j, v⟩
      have hsnkj : (j, BlockVert.snk) ∈ U := hall j (hconst i₀ j hsrc0)
      exact hideal_back (D234_block_reach_src_snk j v).2 hsnkj
    exact hU.1.1.2 huniv
  rcases hex_block with ⟨i₀, hi₀_src, hi₀_snk⟩
  -- Step 2: Some link must cross `U` (`∃ j, (j, src) ∈ U ∧ (j + 1, snk) ∉ U`).
  have hex_link : ∃ j : ZMod 9, (j, BlockVert.src) ∈ U ∧ (j + 1, BlockVert.snk) ∉ U := by
    by_contra hall
    push Not at hall
    have hstep_fwd : ∀ j : ZMod 9, (j, BlockVert.src) ∈ U → (j + 1, BlockVert.src) ∈ U := fun j hj =>
      hideal_back (D234_block_reach_src_snk (j + 1) BlockVert.src).2 (hall j hj)
    have hiter : ∀ n : ℕ, (i₀ + (n : ZMod 9), BlockVert.src) ∈ U := by
      intro n
      induction n with
      | zero => simpa using hi₀_src
      | succ m ihm =>
        have hEq : i₀ + ((m + 1 : ℕ) : ZMod 9) = (i₀ + (m : ZMod 9)) + 1 := by push_cast; ring
        rw [hEq]; exact hstep_fwd _ ihm
    have hprev : (i₀ - 1, BlockVert.src) ∈ U := by
      have hEq : i₀ + ((8 : ℕ) : ZMod 9) = i₀ - 1 := by
        have : ((8 : ℕ) : ZMod 9) = -1 := by decide
        rw [this]; ring
      exact hEq ▸ hiter 8
    have hsnk0 : (i₀, BlockVert.snk) ∈ U := by
      have hEq : (i₀ - 1) + 1 = i₀ := by ring
      exact hEq ▸ hall (i₀ - 1) hprev
    exact hi₀_snk hsnk0
  rcases hex_link with ⟨j₀, hj₀_src, hj₀_snk⟩
  by_cases hc5 : c.1 < 5
  · rcases D234_path_crosses_of_src_snk i₀ ⟨c.1, hc5⟩ hi₀_src hi₀_snk with ⟨e, heout, _, hecol⟩
    exact ⟨e, heout, hecol⟩
  · by_cases hc5eq : c.1 = 5
    · refine ⟨(j₀, BlockArc.link false), Digraph.mem_outArcs.mpr ⟨hj₀_src, hj₀_snk⟩, ?_⟩
      exact Fin.ext hc5eq.symm
    · have hc6 : c.1 = 6 := by omega
      refine ⟨(j₀, BlockArc.link true), Digraph.mem_outArcs.mpr ⟨hj₀_src, hj₀_snk⟩, ?_⟩
      exact Fin.ext hc6.symm

/-- Exact values `τ(D234) = 7` and `ν(D234) = 7`, together with `D234.HasDicut`. -/
lemma D234_tau_nu_eq_seven : D234.HasDicut ∧ D234.tau = 7 ∧ D234.nu = 7 := by
  let S₀ : Finset V234 := {((0 : ZMod 9), BlockVert.src)}
  have hS₀_shore : IsShore S₀ := by
    refine isShore_iff.mpr ⟨Finset.singleton_nonempty _, ⟨((0 : ZMod 9), BlockVert.snk), ?_⟩⟩
    simp [S₀]
  have hS₀_in0 : D234.inDeg S₀ = 0 := by
    rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨i, a⟩ ha
    rw [Digraph.mem_inArcs] at ha
    have hh := Finset.mem_singleton.mp ha.2
    cases a with
    | link _ => simp [D234] at hh
    | odd s sl =>
      have hl := congrArg (fun x : V234 => (layerOf x.2).1) hh
      dsimp only [D234] at hl; rw [layerOf_blockVertAt] at hl; dsimp only [layerOf] at hl; omega
    | even s p sh =>
      have hl := congrArg (fun x : V234 => (layerOf x.2).1) hh
      dsimp only [D234] at hl; rw [layerOf_blockVertAt] at hl; dsimp only [layerOf] at hl; omega
  have hS₀_out7 : D234.outDeg S₀ = 7 := by
    have hEq : D234.outArcs S₀ =
        ({((0 : ZMod 9), BlockArc.link false), ((0 : ZMod 9), BlockArc.link true)} : Finset E234) ∪
        Finset.univ.image (fun sl : OddSlot => ((0 : ZMod 9), BlockArc.odd ⟨0, by omega⟩ sl)) := by
      ext ⟨i, a⟩
      simp only [Digraph.mem_outArcs, S₀, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ht, _⟩
        cases a with
        | link b =>
          have hi : i = 0 := congrArg Prod.fst ht
          subst hi; cases b <;> simp
        | odd s sl =>
          have hi : i = 0 := congrArg Prod.fst ht
          have hl := congrArg (fun x : V234 => (layerOf x.2).1) ht
          dsimp only [D234] at hl; rw [layerOf_blockVertAt] at hl; dsimp only [layerOf] at hl
          have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          subst hi; rw [hs0]; exact Or.inr ⟨sl, rfl⟩
        | even s p sh =>
          have hl := congrArg (fun x : V234 => (layerOf x.2).1) ht
          dsimp only [D234] at hl; rw [layerOf_blockVertAt] at hl; dsimp only [layerOf] at hl; omega
      · rintro ((h | h) | ⟨sl, h⟩)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩; simp [D234]
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩; simp [D234]
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩; intro h'
          have hl := congrArg (fun x : V234 => (layerOf x.2).1) h'
          dsimp only [D234] at hl; rw [layerOf_blockVertAt] at hl; dsimp only [layerOf] at hl; omega
    unfold Digraph.outDeg
    rw [hEq, Finset.card_union_of_disjoint, Finset.card_pair, Finset.card_image_of_injective,
        Finset.card_univ, card_oddSlot]
    · intro a b h; cases h; rfl
    · decide
    · rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h2 with ⟨sl, _, rfl⟩
      simp at h1
  have hS₀_dicut : D234.IsDicutShore S₀ := ⟨⟨hS₀_shore, hS₀_in0⟩, by omega⟩
  have hD : D234.HasDicut := ⟨S₀, hS₀_dicut⟩
  have htau_le : D234.tau ≤ 7 := by
    have := D234.tau_le_cutDeg hS₀_dicut
    rw [D234.cutDeg_eq_outDeg_of_inDeg_zero hS₀_in0, hS₀_out7] at this
    exact this
  have hnu_ge : 7 ≤ D234.nu :=
    (D234.le_nu_iff hD).mpr ((D234.packsDijoins_iff_exists_coloring (by omega)).mpr ⟨col234, D234_col234_valid⟩)
  have hnu_le_tau : D234.nu ≤ D234.tau := D234.nu_le_tau hD
  exact ⟨hD, by omega, by omega⟩

/-- Stage index `0..8` of an internal arc of `D234` (`odd s _ ↦ 2s`, `even s _ _ ↦ 2s + 1`). -/
def internalStage : BlockArc → Option (Fin 9)
  | BlockArc.link _ => none
  | BlockArc.odd s _ => some ⟨2 * s.1, by omega⟩
  | BlockArc.even s _ _ => some ⟨2 * s.1 + 1, by omega⟩

/-- Every singleton vertex of `D234` has degree at least 3 (and positions `1, 2` have degree 4). -/
lemma D234_singleton_cutDeg_ge (x : V234) :
    3 ≤ D234.cutDeg {x} := by
  rcases x with ⟨i, v⟩
  cases v with
  | src =>
    -- At least 5 outgoing odd arcs at stage 0 (in fact 7).
    have hsub : Finset.univ.image (fun sl : OddSlot => (i, BlockArc.odd ⟨0, by omega⟩ sl)) ⊆
        D234.cut {(i, BlockVert.src)} := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨sl, _, rfl⟩
      exact Digraph.mem_cut.mpr (Or.inl ⟨Finset.mem_singleton_self _, fun h => by
        have hl := congrArg (fun y : V234 => (layerOf y.2).1) (Finset.mem_singleton.mp h)
        dsimp only [D234] at hl; rw [layerOf_blockVertAt] at hl; dsimp only [layerOf] at hl; omega⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
        Finset.card_univ, card_oddSlot] at hc
    exact le_trans (by omega) hc
  | snk =>
    -- At least 5 incoming odd arcs at stage 4 (in fact 7).
    have hsub : Finset.univ.image (fun sl : OddSlot => (i, BlockArc.odd ⟨4, by omega⟩ sl)) ⊆
        D234.cut {(i, BlockVert.snk)} := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨sl, _, rfl⟩
      exact Digraph.mem_cut.mpr (Or.inr ⟨fun h => by
        have hl := congrArg (fun y : V234 => (layerOf y.2).1) (Finset.mem_singleton.mp h)
        dsimp only [D234] at hl; rw [layerOf_blockVertAt] at hl; dsimp only [layerOf] at hl; omega,
        Finset.mem_singleton_self _⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
        Finset.card_univ, card_oddSlot] at hc
    exact le_trans (by omega) hc
  | mid r p =>
    -- One odd stage (≥ 1 arc) and one even stage (2 arcs) touch `(i, mid r p)`!
    have hmid_eq : ∀ q : ZMod 3, blockVertAt ⟨r.1 + 1, by omega⟩ q = BlockVert.mid r q := by
      intro q; unfold blockVertAt
      have h1 : r.1 + 1 ≠ 0 := by omega
      have h2 : r.1 + 1 ≠ 9 := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 1
    let sl : OddSlot := match p.val with | 0 => OddSlot.pos0 | 1 => OddSlot.pos1 false | _ => OddSlot.pos2 false
    have hsl : oddSlotPos sl = p := by fin_cases p <;> rfl
    by_cases hr_even : r.1 % 2 = 0
    · -- Layer `r + 1` is odd: incoming odd stage `r / 2` (arc `e₁`) + outgoing even stage `r / 2` (arcs `e₂, e₃`).
      let s : Fin 5 := ⟨r.1 / 2, by omega⟩
      let s' : Fin 4 := ⟨r.1 / 2, by omega⟩
      let e₁ : E234 := (i, BlockArc.odd s sl)
      let e₂ : E234 := (i, BlockArc.even s' p false)
      let e₃ : E234 := (i, BlockArc.even s' p true)
      have hsub : ({e₁, e₂, e₃} : Finset E234) ⊆ D234.cut {(i, BlockVert.mid r p)} := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · refine Digraph.mem_cut.mpr (Or.inr ⟨fun h => D234_loopless e₁ ?_, ?_⟩)
          · have h2 : D234.head e₁ = (i, BlockVert.mid r p) := by
              dsimp only [e₁, D234, s]; rw [hsl]
              have hEq : (⟨2 * (r.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hEq, hmid_eq]
            exact (Finset.mem_singleton.mp h).trans h2.symm
          · dsimp only [e₁, D234, s]; rw [hsl]
            have hEq : (⟨2 * (r.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hEq, hmid_eq]; exact Finset.mem_singleton_self _
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · have ht2 : D234.tail e₂ = (i, BlockVert.mid r p) := by
              dsimp only [e₂, D234, s']
              have hEq : (⟨2 * (r.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hEq, hmid_eq]
            exact Digraph.mem_cut.mpr (Or.inl ⟨Finset.mem_singleton.mpr ht2,
              fun h => D234_loopless e₂ (ht2.trans (Finset.mem_singleton.mp h).symm)⟩)
          · rcases Finset.mem_singleton.mp he'' with rfl
            have ht3 : D234.tail e₃ = (i, BlockVert.mid r p) := by
              dsimp only [e₃, D234, s']
              have hEq : (⟨2 * (r.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hEq, hmid_eq]
            exact Digraph.mem_cut.mpr (Or.inl ⟨Finset.mem_singleton.mpr ht3,
              fun h => D234_loopless e₃ (ht3.trans (Finset.mem_singleton.mp h).symm)⟩)
      have hcard3 : ({e₁, e₂, e₃} : Finset E234).card = 3 := by
        have h12 : e₁ ≠ e₂ := by intro h; dsimp only [e₁, e₂] at h; cases h
        have h13 : e₁ ≠ e₃ := by intro h; dsimp only [e₁, e₃] at h; cases h
        have h23 : e₂ ≠ e₃ := by intro h; dsimp only [e₂, e₃] at h; cases h
        simp [h12, h13, h23]
      exact hcard3 ▸ Finset.card_le_card hsub
    · -- Layer `r + 1` is even: incoming even stage `(r - 1)/2` (`e₁, e₂`) + outgoing odd stage `(r + 1)/2` (`e₃`).
      let s' : Fin 4 := ⟨(r.1 - 1) / 2, by omega⟩
      let s : Fin 5 := ⟨(r.1 + 1) / 2, by omega⟩
      let e₁ : E234 := (i, BlockArc.even s' p false)
      let e₂ : E234 := (i, BlockArc.even s' (p - 1) true)
      let e₃ : E234 := (i, BlockArc.odd s sl)
      have hsub : ({e₁, e₂, e₃} : Finset E234) ⊆ D234.cut {(i, BlockVert.mid r p)} := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · have hh1 : D234.head e₁ = (i, BlockVert.mid r p) := by
            dsimp only [e₁, D234, s']; simp only [Bool.false_eq_true, ↓reduceIte]
            have hEq : (⟨2 * ((r.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hEq, hmid_eq]
          exact Digraph.mem_cut.mpr (Or.inr ⟨fun h => D234_loopless e₁ ((Finset.mem_singleton.mp h).trans hh1.symm),
            Finset.mem_singleton.mpr hh1⟩)
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · have hh2 : D234.head e₂ = (i, BlockVert.mid r p) := by
              dsimp only [e₂, D234, s']; simp only [↓reduceIte, sub_add_cancel]
              have hEq : (⟨2 * ((r.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hEq, hmid_eq]
            exact Digraph.mem_cut.mpr (Or.inr ⟨fun h => D234_loopless e₂ ((Finset.mem_singleton.mp h).trans hh2.symm),
              Finset.mem_singleton.mpr hh2⟩)
          · rcases Finset.mem_singleton.mp he'' with rfl
            have ht3 : D234.tail e₃ = (i, BlockVert.mid r p) := by
              dsimp only [e₃, D234, s]; rw [hsl]
              have hEq : (⟨2 * ((r.1 + 1) / 2), by omega⟩ : Fin 10) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hEq, hmid_eq]
            exact Digraph.mem_cut.mpr (Or.inl ⟨Finset.mem_singleton.mpr ht3,
              fun h => D234_loopless e₃ (ht3.trans (Finset.mem_singleton.mp h).symm)⟩)
      have hcard3 : ({e₁, e₂, e₃} : Finset E234).card = 3 := by
        have h12 : e₁ ≠ e₂ := by
          intro h
          have hsh := congrArg (fun e : E234 => match e.2 with | BlockArc.even _ _ sh => sh | _ => false) h
          simp [e₁, e₂] at hsh
        have h13 : e₁ ≠ e₃ := by intro h; dsimp only [e₁, e₃] at h; cases h
        have h23 : e₂ ≠ e₃ := by intro h; dsimp only [e₂, e₃] at h; cases h
        simp [h12, h13, h23]
      exact hcard3 ▸ Finset.card_le_card hsub

/-- Zero nontrivial 3-edge cuts in `D234` (following `paper.tex` lines 749-756 verbatim!). -/
lemma D234_no_nontriv_three_cut (Z : Finset V234) (hZ : IsNontrivialShore Z) :
    4 ≤ D234.cutDeg Z := by
  -- Helper: any non-constant Boolean function on `ZMod 18` flips at ≥ 2 indices.
  have hcycle_flips : ∀ f : ZMod 18 → Bool, (∃ a b, f a ≠ f b) →
      2 ≤ (Finset.univ.filter fun t : ZMod 18 => f t ≠ f (t + 1)).card := by
    intro f ⟨a, b, hab⟩
    by_contra hlt
    have hle1 : (Finset.univ.filter fun t : ZMod 18 => f t ≠ f (t + 1)).card ≤ 1 := by omega
    -- Parity of number of flips around `ZMod 18` is even (if `0` then constant; if `1` then impossible!).
    by_cases h0 : (Finset.univ.filter fun t : ZMod 18 => f t ≠ f (t + 1)).card = 0
    · have hsame : ∀ t : ZMod 18, f t = f (t + 1) := by
        intro t; by_contra hne
        have : t ∈ Finset.univ.filter (fun t : ZMod 18 => f t ≠ f (t + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty t this
      have hiter : ∀ n : ℕ, f (a + (n : ZMod 18)) = f a := by
        intro n; induction n with
        | zero => simp
        | succ m ihm =>
          have hEq : a + ((m + 1 : ℕ) : ZMod 18) = (a + (m : ZMod 18)) + 1 := by push_cast; ring
          rw [hEq, ← hsame, ihm]
      have hEq : a + ((b - a).val : ZMod 18) = b := by rw [ZMod.natCast_zmod_val]; ring
      exact hab ((hEq ▸ hiter (b - a).val).symm)
    · have h1 : (Finset.univ.filter fun t : ZMod 18 => f t ≠ f (t + 1)).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨t₀, ht₀⟩
      have hmem_t0 : t₀ ∈ Finset.univ.filter (fun t : ZMod 18 => f t ≠ f (t + 1)) := by
        rw [ht₀]; exact Finset.mem_singleton_self t₀
      have hneq : f t₀ ≠ f (t₀ + 1) := (Finset.mem_filter.mp hmem_t0).2
      have hsame : ∀ t : ZMod 18, t ≠ t₀ → f t = f (t + 1) := by
        intro t ht; by_contra hne
        have : t ∈ Finset.univ.filter (fun t : ZMod 18 => f t ≠ f (t + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [ht₀, Finset.mem_singleton] at this; exact ht this
      have hiter : ∀ n : ℕ, n ≤ 17 → f ((t₀ + 1) + (n : ZMod 18)) = f (t₀ + 1) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have hne_t0 : (t₀ + 1) + (m : ZMod 18) ≠ t₀ := by
            intro hEq
            have h0' : ((m + 1 : ℕ) : ZMod 18) = 0 := by
              have : ((m + 1 : ℕ) : ZMod 18) = ((t₀ + 1) + (m : ZMod 18)) - t₀ := by push_cast; ring
              rw [this, hEq, sub_self]
            have hval := congrArg ZMod.val h0'
            rw [ZMod.val_natCast_of_lt (by omega : m + 1 < 18)] at hval
            simp at hval
          have hEq : (t₀ + 1) + ((m + 1 : ℕ) : ZMod 18) = ((t₀ + 1) + (m : ZMod 18)) + 1 := by push_cast; ring
          rw [hEq, ← hsame _ hne_t0, ihm (by omega)]
      have h17 : (t₀ + 1) + ((17 : ℕ) : ZMod 18) = t₀ := by
        have : (1 : ZMod 18) + ((17 : ℕ) : ZMod 18) = 0 := by decide
        calc (t₀ + 1) + ((17 : ℕ) : ZMod 18) = t₀ + (1 + ((17 : ℕ) : ZMod 18)) := by ring
          _ = t₀ + 0 := by rw [this]
          _ = t₀ := by ring
      have h17eq := hiter 17 (le_refl 17)
      rw [h17] at h17eq
      exact hneq h17eq
  -- Terminal cycle `term(t)` on `ZMod 18`: `2i ↦ (i, snk)`, `2i+1 ↦ (i, src)`.
  let term : ZMod 18 → V234 := fun t =>
    if t.val % 2 = 0 then ((t.val / 2 : ℕ), BlockVert.snk) else ((t.val / 2 : ℕ), BlockVert.src)
  by_cases hsep : ∃ a b : ZMod 18, decide (term a ∈ Z) ≠ decide (term b ∈ Z)
  · -- Case 1: `Z` separates two terminals on the 18-cycle!
    have hflips := hcycle_flips (fun t => decide (term t ∈ Z)) hsep
    -- Partition `E234` into 18 pairwise-disjoint segment arc sets `segArcs t`.
    let segArcs (t : ZMod 18) : Finset E234 :=
      if t.val % 2 = 0 then
        Finset.univ.filter fun e : E234 => e.1 = ((t.val / 2 : ℕ) : ZMod 9) ∧ ∀ b, e.2 ≠ BlockArc.link b
      else
        {(((t.val / 2 : ℕ) : ZMod 9), BlockArc.link false), (((t.val / 2 : ℕ) : ZMod 9), BlockArc.link true)}
    have hseg_disj : ∀ t₁ t₂ : ZMod 18, t₁ ≠ t₂ → Disjoint (segArcs t₁) (segArcs t₂) := by
      intro t₁ t₂ hne
      rw [Finset.disjoint_left]; intro e h1 h2
      dsimp only [segArcs] at h1 h2
      split_ifs at h1 h2 with hp1 hp2 hp2
      · have he1 := (Finset.mem_filter.mp h1).2.1
        have he2 := (Finset.mem_filter.mp h2).2.1
        have hq : ((t₁.val / 2 : ℕ) : ZMod 9) = ((t₂.val / 2 : ℕ) : ZMod 9) := he1.symm.trans he2
        have hv1 : t₁.val / 2 < 9 := by have := t₁.val_lt; omega
        have hv2 : t₂.val / 2 < 9 := by have := t₂.val_lt; omega
        have hdiv_eq : t₁.val / 2 = t₂.val / 2 := by
          have := congrArg ZMod.val hq
          rwa [ZMod.val_natCast_of_lt hv1, ZMod.val_natCast_of_lt hv2] at this
        exact hne (ZMod.val_injective 18 (by omega))
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (Finset.mem_filter.mp h1).2.2 false rfl
        · rw [Finset.mem_singleton.mp h2'] at h1; exact (Finset.mem_filter.mp h1).2.2 true rfl
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact (Finset.mem_filter.mp h2).2.2 false rfl
        · rw [Finset.mem_singleton.mp h1'] at h2; exact (Finset.mem_filter.mp h2).2.2 true rfl
      · have he1 : e.1 = ((t₁.val / 2 : ℕ) : ZMod 9) := by
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rfl
          · rw [Finset.mem_singleton.mp h1']
        have he2 : e.1 = ((t₂.val / 2 : ℕ) : ZMod 9) := by
          rcases Finset.mem_insert.mp h2 with rfl | h2'
          · rfl
          · rw [Finset.mem_singleton.mp h2']
        have hq : ((t₁.val / 2 : ℕ) : ZMod 9) = ((t₂.val / 2 : ℕ) : ZMod 9) := he1.symm.trans he2
        have hv1 : t₁.val / 2 < 9 := by have := t₁.val_lt; omega
        have hv2 : t₂.val / 2 < 9 := by have := t₂.val_lt; omega
        have hdiv_eq : t₁.val / 2 = t₂.val / 2 := by
          have := congrArg ZMod.val hq
          rwa [ZMod.val_natCast_of_lt hv1, ZMod.val_natCast_of_lt hv2] at this
        exact hne (ZMod.val_injective 18 (by omega))
    -- Every flip index `t` contributes at least 2 cut arcs inside `segArcs t`!
    have hflip_ge2 : ∀ t : ZMod 18, decide (term t ∈ Z) ≠ decide (term (t + 1) ∈ Z) →
        2 ≤ (D234.cut Z ∩ segArcs t).card := by
      intro t hflip
      have hsucc : (t + 1).val = (t.val + 1) % 18 := by
        have : Fact (1 < 18) := ⟨by decide⟩
        rw [ZMod.val_add, ZMod.val_one]
      by_cases heven : t.val % 2 = 0
      · have hodd : (t + 1).val % 2 = 1 := by have := t.val_lt; omega
        have hdiv : (t + 1).val / 2 = t.val / 2 := by have := t.val_lt; omega
        let i : ZMod 9 := ((t.val / 2 : ℕ) : ZMod 9)
        have ht1 : term t = (i, BlockVert.snk) := by dsimp only [term, i]; simp [heven]
        have ht2 : term (t + 1) = (i, BlockVert.src) := by
          dsimp only [term, i]; simp [hodd, hdiv]
        -- Either `(i, src) ∈ Z ∧ (i, snk) ∉ Z` or vice versa; in either case 2 disjoint colors cross!
        have hsep_i : ((i, BlockVert.src) ∈ Z ∧ (i, BlockVert.snk) ∉ Z) ∨
            ((i, BlockVert.src) ∈ Zᶜ ∧ (i, BlockVert.snk) ∉ Zᶜ) := by
          rw [ht1, ht2] at hflip
          by_cases h1 : (i, BlockVert.src) ∈ Z <;> by_cases h2 : (i, BlockVert.snk) ∈ Z <;> simp_all
        have hpick : ∀ c : Fin 5, ∃ e ∈ D234.cut Z ∩ segArcs t, col234 e = ⟨c.1, by omega⟩ := by
          intro c
          rcases hsep_i with ⟨hs, ht'⟩ | ⟨hs, ht'⟩
          · rcases D234_path_crosses_of_src_snk i c hs ht' with ⟨e, heout, hei, hecol⟩
            refine ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ heout, ?_⟩, hecol⟩
            dsimp only [segArcs]; simp only [heven, ↓reduceIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei, fun b hb => ?_⟩
            have hcol5 : (col234 e).1 < 5 := by rw [hecol]; exact c.2
            rcases e with ⟨_, a⟩; dsimp only at hb; subst hb; cases b <;> simp [col234] at hcol5
          · rcases D234_path_crosses_of_src_snk i c hs ht' with ⟨e, heout, hei, hecol⟩
            refine ⟨e, Finset.mem_inter.mpr ⟨by
              rw [← Digraph.cut_compl]; exact Finset.mem_union_left _ heout, ?_⟩, hecol⟩
            dsimp only [segArcs]; simp only [heven, ↓reduceIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei, fun b hb => ?_⟩
            have hcol5 : (col234 e).1 < 5 := by rw [hecol]; exact c.2
            rcases e with ⟨_, a⟩; dsimp only at hb; subst hb; cases b <;> simp [col234] at hcol5
        rcases hpick ⟨0, by omega⟩ with ⟨e₀, he₀, hc0⟩
        rcases hpick ⟨1, by omega⟩ with ⟨e₁, he₁, hc1⟩
        have hne01 : e₀ ≠ e₁ := fun h => by
          subst h; rw [hc0] at hc1; simp at hc1
        have hsub : ({e₀, e₁} : Finset E234) ⊆ D234.cut Z ∩ segArcs t := by
          intro e he; rcases Finset.mem_insert.mp he with rfl | h'; exact he₀; rw [Finset.mem_singleton.mp h']; exact he₁
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hne01] at hc
      · have hodd : t.val % 2 = 1 := by omega
        have heven1 : (t + 1).val % 2 = 0 := by have := t.val_lt; omega
        let i : ZMod 9 := ((t.val / 2 : ℕ) : ZMod 9)
        have hdiv1 : (((t + 1).val / 2 : ℕ) : ZMod 9) = i + 1 := by
          dsimp only [i]
          by_cases h17 : t.val = 17
          · have h1 : (t + 1).val = 0 := by rw [hsucc, h17]
            rw [h1, h17]; decide
          · have hlt : t.val < 17 := by have := t.val_lt; omega
            have h1 : (t + 1).val / 2 = t.val / 2 + 1 := by omega
            rw [h1]; push_cast; rfl
        have ht1 : term t = (i, BlockVert.src) := by dsimp only [term, i]; simp [heven]
        have ht2 : term (t + 1) = (i + 1, BlockVert.snk) := by
          dsimp only [term]; simp only [heven1, ↓reduceIte, hdiv1]
        have hboth_cut : (i, BlockArc.link false) ∈ D234.cut Z ∧ (i, BlockArc.link true) ∈ D234.cut Z := by
          rw [ht1, ht2] at hflip
          by_cases h1 : (i, BlockVert.src) ∈ Z <;> by_cases h2 : (i + 1, BlockVert.snk) ∈ Z
          · simp [h1, h2] at hflip
          · exact ⟨Digraph.mem_cut.mpr (Or.inl ⟨h1, h2⟩), Digraph.mem_cut.mpr (Or.inl ⟨h1, h2⟩)⟩
          · exact ⟨Digraph.mem_cut.mpr (Or.inr ⟨h1, h2⟩), Digraph.mem_cut.mpr (Or.inr ⟨h1, h2⟩)⟩
          · simp [h1, h2] at hflip
        have hsub : segArcs t ⊆ D234.cut Z ∩ segArcs t := by
          intro e he
          refine Finset.mem_inter.mpr ⟨?_, he⟩
          dsimp only [segArcs] at he; simp only [heven, ↓reduceIte] at he
          rcases Finset.mem_insert.mp he with rfl | h'
          · exact hboth_cut.1
          · rw [Finset.mem_singleton.mp h']; exact hboth_cut.2
        have hcard2 : (segArcs t).card = 2 := by
          dsimp only [segArcs]; simp only [heven, ↓reduceIte]
          exact Finset.card_pair (by intro h; cases h)
        exact hcard2 ▸ Finset.card_le_card hsub
    -- Pick 2 distinct flip indices and sum their disjoint contributions!
    let F := Finset.univ.filter fun t : ZMod 18 => decide (term t ∈ Z) ≠ decide (term (t + 1) ∈ Z)
    have hF2 : 2 ≤ F.card := hflips
    rcases Finset.one_lt_card.mp (by omega : 1 < F.card) with ⟨t₁, ht₁, t₂, ht₂, hne12⟩
    have hdisj : Disjoint (D234.cut Z ∩ segArcs t₁) (D234.cut Z ∩ segArcs t₂) :=
      (hseg_disj t₁ t₂ hne12).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsub : (D234.cut Z ∩ segArcs t₁) ∪ (D234.cut Z ∩ segArcs t₂) ⊆ D234.cut Z :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have h1 := hflip_ge2 t₁ (Finset.mem_filter.mp ht₁).2
    have h2 := hflip_ge2 t₂ (Finset.mem_filter.mp ht₂).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    change 4 ≤ (D234.cut Z).card
    omega
  · -- Case 2: No two terminals are separated by `Z`!
    push Not at hsep
    -- WLOG `Z` avoids ALL 18 terminals (replace `Z` with `Zᶜ` if `term 0 ∈ Z`).
    suffices hno_term : ∀ W : Finset V234, IsNontrivialShore W →
        (∀ i : ZMod 9, (i, BlockVert.src) ∉ W ∧ (i, BlockVert.snk) ∉ W) → 4 ≤ D234.cutDeg W by
      by_cases h0 : term 0 ∈ Z
      · have hcompl_avoid : ∀ i : ZMod 9, (i, BlockVert.src) ∉ Zᶜ ∧ (i, BlockVert.snk) ∉ Zᶜ := by
          intro i
          have hsrc_t : ∃ t : ZMod 18, term t = (i, BlockVert.src) := by
            refine ⟨((2 * i.val + 1 : ℕ) : ZMod 18), ?_⟩
            have hlt : 2 * i.val + 1 < 18 := by have := i.val_lt; omega
            dsimp only [term]
            rw [ZMod.val_natCast_of_lt hlt]
            have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
            simp [hdiv]
          have hsnk_t : ∃ t : ZMod 18, term t = (i, BlockVert.snk) := by
            refine ⟨((2 * i.val : ℕ) : ZMod 18), ?_⟩
            have hlt : 2 * i.val < 18 := by have := i.val_lt; omega
            dsimp only [term]
            rw [ZMod.val_natCast_of_lt hlt]
            have heven : (2 * i.val) % 2 = 0 := by omega
            have hdiv : (2 * i.val) / 2 = i.val := by omega
            simp [heven, hdiv]
          rcases hsrc_t with ⟨ts, hts⟩
          rcases hsnk_t with ⟨tk, htk⟩
          have hs_in : (i, BlockVert.src) ∈ Z := by
            have := hsep 0 ts; rw [hts] at this; simpa [h0] using this
          have hk_in : (i, BlockVert.snk) ∈ Z := by
            have := hsep 0 tk; rw [htk] at this; simpa [h0] using this
          exact ⟨by simp [hs_in], by simp [hk_in]⟩
        rw [← Digraph.cutDeg_compl]
        exact hno_term Zᶜ ⟨hZ.2, by simpa using hZ.1⟩ hcompl_avoid
      · refine hno_term Z hZ fun i => ?_
        have hsrc_t : ∃ t : ZMod 18, term t = (i, BlockVert.src) := by
          refine ⟨((2 * i.val + 1 : ℕ) : ZMod 18), ?_⟩
          have hlt : 2 * i.val + 1 < 18 := by have := i.val_lt; omega
          dsimp only [term]; rw [ZMod.val_natCast_of_lt hlt]
          have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
          simp [hdiv]
        have hsnk_t : ∃ t : ZMod 18, term t = (i, BlockVert.snk) := by
          refine ⟨((2 * i.val : ℕ) : ZMod 18), ?_⟩
          have hlt : 2 * i.val < 18 := by have := i.val_lt; omega
          dsimp only [term]; rw [ZMod.val_natCast_of_lt hlt]
          have heven : (2 * i.val) % 2 = 0 := by omega
          have hdiv : (2 * i.val) / 2 = i.val := by omega
          simp [heven, hdiv]
        rcases hsrc_t with ⟨ts, hts⟩
        rcases hsnk_t with ⟨tk, htk⟩
        have hs_out : (i, BlockVert.src) ∉ Z := by
          have := hsep 0 ts; rw [hts] at this; simpa [h0] using this
        have hk_out : (i, BlockVert.snk) ∉ Z := by
          have := hsep 0 tk; rw [htk] at this; simpa [h0] using this
        exact ⟨hs_out, hk_out⟩
    -- Prove `4 ≤ D234.cutDeg W` when `2 ≤ W.card` and `W` avoids all 18 terminals!
    intro W hW hnoT
    let blkCut (i : ZMod 9) : Finset E234 :=
      (D234.cut W).filter fun e => e.1 = i ∧ ∀ b, e.2 ≠ BlockArc.link b
    let Wblk (i : ZMod 9) : Finset BlockVert :=
      Finset.univ.filter fun v => (i, v) ∈ W
    -- Core block lemma: for any block `i`, if `Wblk i` is nonempty then `(blkCut i).card ≥ 3`,
    -- and if `2 ≤ (Wblk i).card` then `(blkCut i).card ≥ 4`!
    have hblk_bound : ∀ i : ZMod 9, (Wblk i).Nonempty →
        3 ≤ (blkCut i).card ∧ (2 ≤ (Wblk i).card → 4 ≤ (blkCut i).card) := by
      intro i hne
      have hmid_only : ∀ v ∈ Wblk i, ∃ r p, v = BlockVert.mid r p := by
        intro v hv
        have hvW := (Finset.mem_filter.mp hv).2
        cases v with
        | src => exact ((hnoT i).1 hvW).elim
        | snk => exact ((hnoT i).2 hvW).elim
        | mid r p => exact ⟨r, p, rfl⟩
      -- Every vertex in `Wblk i` has its incident arcs inside block `i` (no links!).
      have hcut_in_blk : ∀ v ∈ Wblk i, D234.cut {(i, v)} ⊆
          Finset.univ.filter fun e : E234 => e.1 = i ∧ ∀ b, e.2 ≠ BlockArc.link b := by
        intro v hv e he
        rcases hmid_only v hv with ⟨r, p, rfl⟩
        rcases e with ⟨j, a⟩
        rw [Digraph.mem_cut] at he
        cases a with
        | link b =>
          simp only [D234, Finset.mem_singleton, Prod.mk.injEq] at he
          rcases he with ⟨⟨_, h1⟩, _⟩ | ⟨_, _, h2⟩
          · cases h1
          · cases h2
        | odd s sl =>
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun _ h => by cases h⟩
          rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact congrArg Prod.fst (Finset.mem_singleton.mp h1)
          · exact congrArg Prod.fst (Finset.mem_singleton.mp h2)
        | even s q sh =>
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun _ h => by cases h⟩
          rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact congrArg Prod.fst (Finset.mem_singleton.mp h1)
          · exact congrArg Prod.fst (Finset.mem_singleton.mp h2)
      -- Occupied layers in `Fin 8`.
      let occ : Finset (Fin 8) := Finset.univ.filter fun r : Fin 8 => ∃ p : ZMod 3, BlockVert.mid r p ∈ Wblk i
      have hocc_ne : occ.Nonempty := by
        rcases hne with ⟨v, hv⟩
        rcases hmid_only v hv with ⟨r, p, rfl⟩
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hv⟩⟩
      let a : Fin 8 := occ.min' hocc_ne
      let b : Fin 8 := occ.max' hocc_ne
      have ha_mem : a ∈ occ := Finset.min'_mem occ hocc_ne
      have hb_mem : b ∈ occ := Finset.max'_mem occ hocc_ne
      have hab : a ≤ b := Finset.min'_le occ b hb_mem
      have hlt_a : ∀ (r : Fin 8) (p : ZMod 3), r < a → (i, BlockVert.mid r p) ∉ W := by
        intro r p hra hm
        have hrm : r ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
        exact not_le_of_gt hra (Finset.min'_le occ r hrm)
      have hgt_b : ∀ (r : Fin 8) (p : ZMod 3), b < r → (i, BlockVert.mid r p) ∉ W := by
        intro r p hrb hm
        have hrm : r ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
        exact not_le_of_gt hrb (Finset.le_max' occ r hrm)
      have hmid_eq : ∀ (r : Fin 8) (q : ZMod 3), blockVertAt ⟨r.1 + 1, by omega⟩ q = BlockVert.mid r q := by
        intro r q; unfold blockVertAt
        have h1 : r.1 + 1 ≠ 0 := by omega
        have h2 : r.1 + 1 ≠ 9 := by omega
        simp only [h1, h2, ↓reduceDIte]; congr 1
      by_cases hab_eq : a = b
      · -- Subcase `a = b`: all vertices of `Wblk i` lie in the SAME layer `a`, so NO internal edges!
        -- Therefore `blkCut i` contains the disjoint union of `D234.cut {(i, v)}` for `v ∈ Wblk i`!
        have hlayer_a : ∀ v ∈ Wblk i, ∃ p : ZMod 3, v = BlockVert.mid a p := by
          intro v hv
          rcases hmid_only v hv with ⟨r, p, rfl⟩
          have hr_occ : r ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hv⟩
          have h1 : a ≤ r := Finset.min'_le occ r hr_occ
          have h2 : r ≤ b := Finset.le_max' occ r hr_occ
          have hEq : r = a := le_antisymm (hab_eq ▸ h2) h1
          exact ⟨p, hEq ▸ rfl⟩
        have hno_edge : ∀ v ∈ Wblk i, D234.cut {(i, v)} ⊆ blkCut i := by
          intro v hv e he
          refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp (hcut_in_blk v hv he)).2⟩
          have hvW : (i, v) ∈ W := (Finset.mem_filter.mp hv).2
          have hsame_i : e.1 = i := (Finset.mem_filter.mp (hcut_in_blk v hv he)).2.1
          have hnot_link : ∀ bl, e.2 ≠ BlockArc.link bl := (Finset.mem_filter.mp (hcut_in_blk v hv he)).2.2
          have hother_out : ∀ x : V234, x.1 = i → (layerOf x.2).1 ≠ a.1 + 1 → x ∉ W := by
            intro x hxi hlay hxW
            have hxW' : x.2 ∈ Wblk i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi ▸ hxW⟩
            rcases hlayer_a x.2 hxW' with ⟨p, hp⟩
            rw [hp] at hlay; exact hlay rfl
          have hlayer_diff : (layerOf (D234.head e).2).1 = (layerOf (D234.tail e).2).1 + 1 := by
            rcases e with ⟨j, arc⟩
            cases arc with
            | link bl => exact (hnot_link bl rfl).elim
            | odd s sl => dsimp only [D234]; rw [layerOf_blockVertAt, layerOf_blockVertAt]
            | even s p sh => dsimp only [D234]; rw [layerOf_blockVertAt, layerOf_blockVertAt]
          have hsame_ends : (D234.tail e).1 = i ∧ (D234.head e).1 = i := by
            rcases e with ⟨j, arc⟩
            cases arc with
            | link bl => exact (hnot_link bl rfl).elim
            | odd s sl => exact ⟨hsame_i, hsame_i⟩
            | even s p sh => exact ⟨hsame_i, hsame_i⟩
          rcases hlayer_a v hv with ⟨pv, rfl⟩
          rw [Digraph.mem_cut] at he ⊢
          rcases he with ⟨ht, _⟩ | ⟨_, hh⟩
          · have hte : D234.tail e = (i, BlockVert.mid a pv) := Finset.mem_singleton.mp ht
            refine Or.inl ⟨hte.symm ▸ hvW, hother_out (D234.head e) hsame_ends.2 ?_⟩
            rw [hlayer_diff, hte]; dsimp only [layerOf]; omega
          · have hhe : D234.head e = (i, BlockVert.mid a pv) := Finset.mem_singleton.mp hh
            refine Or.inr ⟨hother_out (D234.tail e) hsame_ends.1 ?_, hhe.symm ▸ hvW⟩
            have : (layerOf (D234.head e).2).1 = a.1 + 1 := by rw [hhe]; rfl
            omega
        have hdisj_v : Set.PairwiseDisjoint (Wblk i : Set BlockVert) (fun v => D234.cut {(i, v)}) := by
          intro v₁ hv₁ v₂ hv₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro e he1 he2
          rcases hlayer_a v₁ hv₁ with ⟨p₁, rfl⟩
          rcases hlayer_a v₂ hv₂ with ⟨p₂, rfl⟩
          have hnot_link := (Finset.mem_filter.mp (hcut_in_blk _ hv₁ he1)).2.2
          have hlayer_diff : (layerOf (D234.head e).2).1 = (layerOf (D234.tail e).2).1 + 1 := by
            rcases e with ⟨j, arc⟩
            cases arc with
            | link bl => exact (hnot_link bl rfl).elim
            | odd s sl => dsimp only [D234]; rw [layerOf_blockVertAt, layerOf_blockVertAt]
            | even s p sh => dsimp only [D234]; rw [layerOf_blockVertAt, layerOf_blockVertAt]
          rw [Digraph.mem_cut] at he1 he2
          rcases he1 with ⟨ht1, _⟩ | ⟨_, hh1⟩ <;> rcases he2 with ⟨ht2, _⟩ | ⟨_, hh2⟩
          · have hEq := (Finset.mem_singleton.mp ht1).symm.trans (Finset.mem_singleton.mp ht2)
            exact hne (congrArg Prod.snd hEq)
          · have h1 := Finset.mem_singleton.mp ht1
            have h2 := Finset.mem_singleton.mp hh2
            rw [h1, h2] at hlayer_diff; dsimp only [layerOf] at hlayer_diff; omega
          · have h1 := Finset.mem_singleton.mp hh1
            have h2 := Finset.mem_singleton.mp ht2
            rw [h1, h2] at hlayer_diff; dsimp only [layerOf] at hlayer_diff; omega
          · have hEq := (Finset.mem_singleton.mp hh1).symm.trans (Finset.mem_singleton.mp hh2)
            exact hne (congrArg Prod.snd hEq)
        have hsum_le : 3 * (Wblk i).card ≤ (blkCut i).card := by
          calc 3 * (Wblk i).card
              = ∑ _v ∈ Wblk i, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ Wblk i, D234.cutDeg {(i, v)} :=
                Finset.sum_le_sum fun v _ => D234_singleton_cutDeg_ge (i, v)
            _ = ((Wblk i).biUnion fun v => D234.cut {(i, v)}).card :=
                (Finset.card_biUnion hdisj_v).symm
            _ ≤ (blkCut i).card := Finset.card_le_card (Finset.biUnion_subset.mpr hno_edge)
        have hcard_pos : 1 ≤ (Wblk i).card := Finset.card_pos.mpr hne
        exact ⟨by omega, fun h2 => by omega⟩
      · -- Subcase `a < b`: analyze stages `a` (entering layer `a`), `a + 1`, `b`, and `b + 1` (leaving layer `b`)!
        have hab_lt : a.1 < b.1 := lt_of_le_of_ne hab (fun h => hab_eq (Fin.ext h))
        -- Stage filter `stCut r` (`r : Fin 9`): cut arcs in block `i` of internal stage `r` (going layer `r → r+1`).
        let stCut (r : Fin 9) : Finset E234 :=
          (blkCut i).filter fun e => internalStage e.2 = some r
        have hst_disj : ∀ r₁ r₂ : Fin 9, r₁ ≠ r₂ → Disjoint (stCut r₁) (stCut r₂) := by
          intro r₁ r₂ hne
          rw [Finset.disjoint_left]; intro e h1 h2
          exact hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        -- Every arc of stage `r` going from layer `r` to layer `r+1` with one end in `W` and one outside lies in `stCut r`.
        -- Helper: vertices in layer `a.1` (before `a`) and layer `b.1 + 2` (after `b`) are ALL outside `W`!
        have hbefore_a : ∀ q : ZMod 3, (i, blockVertAt ⟨a.1, by omega⟩ q) ∉ W := by
          intro q
          unfold blockVertAt
          by_cases ha0 : a.1 = 0
          · simp only [ha0, ↓reduceDIte]; exact (hnoT i).1
          · have ha9 : a.1 ≠ 9 := by omega
            simp only [ha0, ha9, ↓reduceDIte]
            exact hlt_a ⟨a.1 - 1, by omega⟩ q (by show a.1 - 1 < a.1; omega)
        have hafter_b : ∀ q : ZMod 3, (i, blockVertAt ⟨b.1 + 2, by omega⟩ q) ∉ W := by
          intro q
          unfold blockVertAt
          by_cases hb9 : b.1 + 2 = 9
          · simp only [hb9, ↓reduceDIte]; exact (hnoT i).2
          · have hb0 : b.1 + 2 ≠ 0 := by omega
            simp only [hb0, hb9, ↓reduceDIte]
            exact hgt_b ⟨b.1 + 1, by omega⟩ q (by show b.1 < b.1 + 1; omega)
        -- Stage `stA := ⟨a.1, _⟩` (entering layer `a` = layer `a.1 + 1`):
        let stA : Fin 9 := ⟨a.1, by omega⟩
        let stB : Fin 9 := ⟨b.1 + 1, by omega⟩
        have hstAB_ne : stA ≠ stB := fun h => by have := congrArg Fin.val h; dsimp [stA, stB] at this; omega
        -- Lower bound on `stA`: always ≥ 1; and ≥ 2 unless `a.1 % 2 = 0` and `W ∩ layer a = {(i, mid a 0)}`!
        have hstA_info : 1 ≤ (stCut stA).card ∧
            ((stCut stA).card = 1 → a.1 % 2 = 0 ∧
              (i, BlockVert.mid a 0) ∈ W ∧ (i, BlockVert.mid a 1) ∉ W ∧ (i, BlockVert.mid a 2) ∉ W) := by
          rcases (Finset.mem_filter.mp ha_mem).2 with ⟨p₀, hp₀⟩
          have hp₀W : (i, BlockVert.mid a p₀) ∈ W := (Finset.mem_filter.mp hp₀).2
          by_cases ha_ev : a.1 % 2 = 0
          · -- Stage `stA` is odd stage `s = a / 2`!
            let s : Fin 5 := ⟨a.1 / 2, by omega⟩
            have hodd_in : ∀ sl : OddSlot, (i, BlockVert.mid a (oddSlotPos sl)) ∈ W →
                (i, BlockArc.odd s sl) ∈ stCut stA := by
              intro sl hsl
              have hte : D234.tail (i, BlockArc.odd s sl) = (i, blockVertAt ⟨a.1, by omega⟩ (oddSlotPos sl)) := by
                dsimp only [D234, s]; congr 2; exact Fin.ext (by dsimp only; omega)
              have hhe : D234.head (i, BlockArc.odd s sl) = (i, BlockVert.mid a (oddSlotPos sl)) := by
                dsimp only [D234, s]
                have hEq : (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hEq, hmid_eq]
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · exact Digraph.mem_cut.mpr (Or.inr ⟨hte.symm ▸ hbefore_a _, hhe.symm ▸ hsl⟩)
              · dsimp only [internalStage, s, stA]; congr 1; exact Fin.ext (by dsimp only; omega)
            have hge1 : 1 ≤ (stCut stA).card := by
              let sl : OddSlot := match p₀.val with | 0 => OddSlot.pos0 | 1 => OddSlot.pos1 false | _ => OddSlot.pos2 false
              have hsl : oddSlotPos sl = p₀ := by fin_cases p₀ <;> rfl
              exact Finset.card_pos.mpr ⟨(i, BlockArc.odd s sl), hodd_in sl (hsl.symm ▸ hp₀W)⟩
            refine ⟨hge1, fun h1 => ?_⟩
            have hn1 : (i, BlockVert.mid a 1) ∉ W := by
              intro h1W
              have hsub : ({(i, BlockArc.odd s (OddSlot.pos1 false)),
                  (i, BlockArc.odd s (OddSlot.pos1 true))} : Finset E234) ⊆ stCut stA := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h'
                · exact hodd_in (OddSlot.pos1 false) h1W
                · rw [Finset.mem_singleton.mp h']; exact hodd_in (OddSlot.pos1 true) h1W
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; cases h)] at hc; omega
            have hn2 : (i, BlockVert.mid a 2) ∉ W := by
              intro h2W
              have hsub : ({(i, BlockArc.odd s (OddSlot.pos2 false)),
                  (i, BlockArc.odd s (OddSlot.pos2 true))} : Finset E234) ⊆ stCut stA := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h'
                · exact hodd_in (OddSlot.pos2 false) h2W
                · rw [Finset.mem_singleton.mp h']; exact hodd_in (OddSlot.pos2 true) h2W
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; cases h)] at hc; omega
            have h0W : (i, BlockVert.mid a 0) ∈ W := by
              fin_cases p₀
              · exact hp₀W
              · exact (hn1 hp₀W).elim
              · exact (hn2 hp₀W).elim
            exact ⟨ha_ev, h0W, hn1, hn2⟩
          · -- Stage `stA` is even stage `s = (a - 1) / 2` → EVERY vertex in layer `a` has 2 entering arcs!
            let s : Fin 4 := ⟨(a.1 - 1) / 2, by omega⟩
            let e₁ : E234 := (i, BlockArc.even s p₀ false)
            let e₂ : E234 := (i, BlockArc.even s (p₀ - 1) true)
            have he₁_in : e₁ ∈ stCut stA := by
              have hte : D234.tail e₁ = (i, blockVertAt ⟨a.1, by omega⟩ p₀) := by
                dsimp only [e₁, D234, s]; congr 2; exact Fin.ext (by dsimp only; omega)
              have hhe : D234.head e₁ = (i, BlockVert.mid a p₀) := by
                dsimp only [e₁, D234, s]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hEq : (⟨2 * ((a.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hEq, hmid_eq]
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · exact Digraph.mem_cut.mpr (Or.inr ⟨hte.symm ▸ hbefore_a _, hhe.symm ▸ hp₀W⟩)
              · dsimp only [e₁, internalStage, s, stA]; congr 1; exact Fin.ext (by dsimp only; omega)
            have he₂_in : e₂ ∈ stCut stA := by
              have hte : D234.tail e₂ = (i, blockVertAt ⟨a.1, by omega⟩ (p₀ - 1)) := by
                dsimp only [e₂, D234, s]; congr 2; exact Fin.ext (by dsimp only; omega)
              have hhe : D234.head e₂ = (i, BlockVert.mid a p₀) := by
                dsimp only [e₂, D234, s]; simp only [↓reduceIte, sub_add_cancel]
                have hEq : (⟨2 * ((a.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hEq, hmid_eq]
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · exact Digraph.mem_cut.mpr (Or.inr ⟨hte.symm ▸ hbefore_a _, hhe.symm ▸ hp₀W⟩)
              · dsimp only [e₂, internalStage, s, stA]; congr 1; exact Fin.ext (by dsimp only; omega)
            have hge2 : 2 ≤ (stCut stA).card := by
              have hsub : ({e₁, e₂} : Finset E234) ⊆ stCut stA := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h'; exact he₁_in; rw [Finset.mem_singleton.mp h']; exact he₂_in
              have hne12 : e₁ ≠ e₂ := by
                intro h
                have hsh := congrArg (fun e : E234 => match e.2 with | BlockArc.even _ _ sh => sh | _ => false) h
                simp [e₁, e₂] at hsh
              have hc := Finset.card_le_card hsub
              rwa [Finset.card_pair hne12] at hc
            exact ⟨by omega, fun h1 => by omega⟩
        -- Symmetrically, lower bound on `stB := ⟨b.1 + 1, _⟩` (leaving layer `b` = layer `b.1 + 1`):
        have hstB_info : 1 ≤ (stCut stB).card ∧
            ((stCut stB).card = 1 → b.1 % 2 = 1 ∧
              (i, BlockVert.mid b 0) ∈ W ∧ (i, BlockVert.mid b 1) ∉ W ∧ (i, BlockVert.mid b 2) ∉ W) := by
          rcases (Finset.mem_filter.mp hb_mem).2 with ⟨p₀, hp₀⟩
          have hp₀W : (i, BlockVert.mid b p₀) ∈ W := (Finset.mem_filter.mp hp₀).2
          by_cases hb_odd : b.1 % 2 = 1
          · -- Stage `stB` is odd stage `s = (b + 1) / 2`!
            let s : Fin 5 := ⟨(b.1 + 1) / 2, by omega⟩
            have hodd_in : ∀ sl : OddSlot, (i, BlockVert.mid b (oddSlotPos sl)) ∈ W →
                (i, BlockArc.odd s sl) ∈ stCut stB := by
              intro sl hsl
              have hte : D234.tail (i, BlockArc.odd s sl) = (i, BlockVert.mid b (oddSlotPos sl)) := by
                dsimp only [D234, s];
                have hEq : (⟨2 * ((b.1 + 1) / 2), by omega⟩ : Fin 10) = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hEq, hmid_eq]
              have hhe : D234.head (i, BlockArc.odd s sl) = (i, blockVertAt ⟨b.1 + 2, by omega⟩ (oddSlotPos sl)) := by
                dsimp only [D234, s]; congr 2; exact Fin.ext (by dsimp only; omega)
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · exact Digraph.mem_cut.mpr (Or.inl ⟨hte.symm ▸ hsl, hhe.symm ▸ hafter_b _⟩)
              · dsimp only [internalStage, s, stB]; congr 1; exact Fin.ext (by dsimp only; omega)
            have hge1 : 1 ≤ (stCut stB).card := by
              let sl : OddSlot := match p₀.val with | 0 => OddSlot.pos0 | 1 => OddSlot.pos1 false | _ => OddSlot.pos2 false
              have hsl : oddSlotPos sl = p₀ := by fin_cases p₀ <;> rfl
              exact Finset.card_pos.mpr ⟨(i, BlockArc.odd s sl), hodd_in sl (hsl.symm ▸ hp₀W)⟩
            refine ⟨hge1, fun h1 => ?_⟩
            have hn1 : (i, BlockVert.mid b 1) ∉ W := by
              intro h1W
              have hsub : ({(i, BlockArc.odd s (OddSlot.pos1 false)),
                  (i, BlockArc.odd s (OddSlot.pos1 true))} : Finset E234) ⊆ stCut stB := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h'
                · exact hodd_in (OddSlot.pos1 false) h1W
                · rw [Finset.mem_singleton.mp h']; exact hodd_in (OddSlot.pos1 true) h1W
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; cases h)] at hc; omega
            have hn2 : (i, BlockVert.mid b 2) ∉ W := by
              intro h2W
              have hsub : ({(i, BlockArc.odd s (OddSlot.pos2 false)),
                  (i, BlockArc.odd s (OddSlot.pos2 true))} : Finset E234) ⊆ stCut stB := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h'
                · exact hodd_in (OddSlot.pos2 false) h2W
                · rw [Finset.mem_singleton.mp h']; exact hodd_in (OddSlot.pos2 true) h2W
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; cases h)] at hc; omega
            have h0W : (i, BlockVert.mid b 0) ∈ W := by
              fin_cases p₀
              · exact hp₀W
              · exact (hn1 hp₀W).elim
              · exact (hn2 hp₀W).elim
            exact ⟨hb_odd, h0W, hn1, hn2⟩
          · -- Stage `stB` is even stage `s = b / 2` → EVERY vertex in layer `b` has 2 leaving arcs!
            let s : Fin 4 := ⟨b.1 / 2, by omega⟩
            let e₁ : E234 := (i, BlockArc.even s p₀ false)
            let e₂ : E234 := (i, BlockArc.even s p₀ true)
            have he₁_in : e₁ ∈ stCut stB := by
              have hte : D234.tail e₁ = (i, BlockVert.mid b p₀) := by
                dsimp only [e₁, D234, s]
                have hEq : (⟨2 * (b.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hEq, hmid_eq]
              have hhe : D234.head e₁ = (i, blockVertAt ⟨b.1 + 2, by omega⟩ p₀) := by
                dsimp only [e₁, D234, s]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; exact Fin.ext (by dsimp only; omega)
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · exact Digraph.mem_cut.mpr (Or.inl ⟨hte.symm ▸ hp₀W, hhe.symm ▸ hafter_b _⟩)
              · dsimp only [e₁, internalStage, s, stB]; congr 1; exact Fin.ext (by dsimp only; omega)
            have he₂_in : e₂ ∈ stCut stB := by
              have hte : D234.tail e₂ = (i, BlockVert.mid b p₀) := by
                dsimp only [e₂, D234, s]
                have hEq : (⟨2 * (b.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hEq, hmid_eq]
              have hhe : D234.head e₂ = (i, blockVertAt ⟨b.1 + 2, by omega⟩ (p₀ + 1)) := by
                dsimp only [e₂, D234, s]; simp only [↓reduceIte]; congr 2; exact Fin.ext (by dsimp only; omega)
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · exact Digraph.mem_cut.mpr (Or.inl ⟨hte.symm ▸ hp₀W, hhe.symm ▸ hafter_b _⟩)
              · dsimp only [e₂, internalStage, s, stB]; congr 1; exact Fin.ext (by dsimp only; omega)
            have hge2 : 2 ≤ (stCut stB).card := by
              have hsub : ({e₁, e₂} : Finset E234) ⊆ stCut stB := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h'; exact he₁_in; rw [Finset.mem_singleton.mp h']; exact he₂_in
              have hc := Finset.card_le_card hsub
              rwa [Finset.card_pair (by intro h; dsimp only [e₁, e₂] at h; cases h)] at hc
            exact ⟨by omega, fun h1 => by omega⟩
        -- Now conclude `4 ≤ (blkCut i).card`!
        suffices h4 : 4 ≤ (blkCut i).card from ⟨by omega, fun _ => h4⟩
        by_cases hA2 : 2 ≤ (stCut stA).card
        · by_cases hB2 : 2 ≤ (stCut stB).card
          · have hsub : stCut stA ∪ stCut stB ⊆ blkCut i :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint (hst_disj stA stB hstAB_ne)] at hc
            omega
          · -- `c_b = 1`: stage `stM := ⟨b.1, _⟩` is even, strictly between `stA` and `stB`, and contributes ≥ 2!
            have hB1 : (stCut stB).card = 1 := by omega
            rcases hstB_info.2 hB1 with ⟨hb_odd, hb0, hb1, hb2⟩
            let stM : Fin 9 := ⟨b.1, by omega⟩
            have hMA : stM ≠ stA := fun h => by have := congrArg Fin.val h; dsimp [stM, stA] at this; omega
            have hMB : stM ≠ stB := fun h => by have := congrArg Fin.val h; dsimp [stM, stB] at this; omega
            let s : Fin 4 := ⟨(b.1 - 1) / 2, by omega⟩
            let bprev : Fin 8 := ⟨b.1 - 1, by omega⟩
            -- Vertex `w₀ = (i, mid bprev 0)` sends `even s 0 false` to `(i, mid b 0) ∈ W` and `even s 0 true` to `(i, mid b 1) ∉ W`!
            -- Vertex `w₁ = (i, mid bprev 2)` sends `even s 2 true` to `(i, mid b 0) ∈ W` and `even s 2 false` to `(i, mid b 2) ∉ W`!
            let e₀ : E234 := if (i, BlockVert.mid bprev 0) ∈ W then (i, BlockArc.even s 0 true)
              else (i, BlockArc.even s 0 false)
            let e₁ : E234 := if (i, BlockVert.mid bprev 2) ∈ W then (i, BlockArc.even s 2 false)
              else (i, BlockArc.even s 2 true)
            have he0_in : e₀ ∈ stCut stM := by
              dsimp only [e₀]; split_ifs with hw0
              · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
                · refine Digraph.mem_cut.mpr (Or.inl ⟨?_, ?_⟩)
                  · dsimp only [D234, s]
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 1, by omega⟩ : Fin 10) = ⟨bprev.1 + 1, by omega⟩ := Fin.ext (by dsimp only [bprev]; omega)
                    rw [hEq, hmid_eq]; exact hw0
                  · dsimp only [D234, s]; simp only [↓reduceIte, zero_add]
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hEq, hmid_eq]; exact hb1
                · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
              · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
                · refine Digraph.mem_cut.mpr (Or.inr ⟨?_, ?_⟩)
                  · dsimp only [D234, s]
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 1, by omega⟩ : Fin 10) = ⟨bprev.1 + 1, by omega⟩ := Fin.ext (by dsimp only [bprev]; omega)
                    rw [hEq, hmid_eq]; exact hw0
                  · dsimp only [D234, s]; simp only [Bool.false_eq_true, ↓reduceIte]
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hEq, hmid_eq]; exact hb0
                · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
            have he1_in : e₁ ∈ stCut stM := by
              dsimp only [e₁]; split_ifs with hw1
              · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
                · refine Digraph.mem_cut.mpr (Or.inl ⟨?_, ?_⟩)
                  · dsimp only [D234, s]
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 1, by omega⟩ : Fin 10) = ⟨bprev.1 + 1, by omega⟩ := Fin.ext (by dsimp only [bprev]; omega)
                    rw [hEq, hmid_eq]; exact hw1
                  · dsimp only [D234, s]; simp only [Bool.false_eq_true, ↓reduceIte]
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hEq, hmid_eq]; exact hb2
                · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
              · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
                · refine Digraph.mem_cut.mpr (Or.inr ⟨?_, ?_⟩)
                  · dsimp only [D234, s]
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 1, by omega⟩ : Fin 10) = ⟨bprev.1 + 1, by omega⟩ := Fin.ext (by dsimp only [bprev]; omega)
                    rw [hEq, hmid_eq]; exact hw1
                  · dsimp only [D234, s]; simp only [↓reduceIte]
                    have h21 : (2 : ZMod 3) + 1 = 0 := by decide
                    have hEq : (⟨2 * ((b.1 - 1) / 2) + 2, by omega⟩ : Fin 10) = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [h21, hEq, hmid_eq]; exact hb0
                · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
            have hne01 : e₀ ≠ e₁ := by
              dsimp only [e₀, e₁]; split_ifs <;> (intro h; cases h)
            have hM2 : 2 ≤ (stCut stM).card := by
              have hsub : ({e₀, e₁} : Finset E234) ⊆ stCut stM := by
                intro e he; rcases Finset.mem_insert.mp he with rfl | h'; exact he0_in; rw [Finset.mem_singleton.mp h']; exact he1_in
              have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne01] at hc
            have hsub : stCut stA ∪ stCut stM ∪ stCut stB ⊆ blkCut i :=
              Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            have hd1 : Disjoint (stCut stA) (stCut stM) := hst_disj stA stM hMA.symm
            have hd2 : Disjoint (stCut stA ∪ stCut stM) (stCut stB) :=
              Finset.disjoint_union_left.mpr ⟨hst_disj stA stB hstAB_ne, hst_disj stM stB hMB⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
            omega
        · -- `c_a = 1`: stage `stM := ⟨a.1 + 1, _⟩` is even, strictly between `stA` and `stB`, and contributes ≥ 2!
          have hA1 : (stCut stA).card = 1 := by omega
          rcases hstA_info.2 hA1 with ⟨ha_ev, ha0, ha1, ha2⟩
          let stM : Fin 9 := ⟨a.1 + 1, by omega⟩
          have hMA : stM ≠ stA := fun h => by have := congrArg Fin.val h; dsimp [stM, stA] at this; omega
          have hMB : stM ≠ stB := fun h => by have := congrArg Fin.val h; dsimp [stM, stB] at this; omega
          let s : Fin 4 := ⟨a.1 / 2, by omega⟩
          let anext : Fin 8 := ⟨a.1 + 1, by omega⟩
          -- `u₀ = (i, mid anext 0)` receives `even s 0 false` from `(i, mid a 0) ∈ W` and `even s 2 true` from `(i, mid a 2) ∉ W`!
          -- `u₁ = (i, mid anext 1)` receives `even s 0 true` from `(i, mid a 0) ∈ W` and `even s 1 false` from `(i, mid a 1) ∉ W`!
          let e₀ : E234 := if (i, BlockVert.mid anext 0) ∈ W then (i, BlockArc.even s 2 true)
            else (i, BlockArc.even s 0 false)
          let e₁ : E234 := if (i, BlockVert.mid anext 1) ∈ W then (i, BlockArc.even s 1 false)
            else (i, BlockArc.even s 0 true)
          have he0_in : e₀ ∈ stCut stM := by
            dsimp only [e₀]; split_ifs with hu0
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · refine Digraph.mem_cut.mpr (Or.inr ⟨?_, ?_⟩)
                · dsimp only [D234, s]
                  have hEq : (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hEq, hmid_eq]; exact ha2
                · dsimp only [D234, s]; simp only [↓reduceIte]
                  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
                  have hEq : (⟨2 * (a.1 / 2) + 2, by omega⟩ : Fin 10) = ⟨anext.1 + 1, by omega⟩ := Fin.ext (by dsimp only [anext]; omega)
                  rw [h21, hEq, hmid_eq]; exact hu0
              · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · refine Digraph.mem_cut.mpr (Or.inl ⟨?_, ?_⟩)
                · dsimp only [D234, s]
                  have hEq : (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hEq, hmid_eq]; exact ha0
                · dsimp only [D234, s]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hEq : (⟨2 * (a.1 / 2) + 2, by omega⟩ : Fin 10) = ⟨anext.1 + 1, by omega⟩ := Fin.ext (by dsimp only [anext]; omega)
                  rw [hEq, hmid_eq]; exact hu0
              · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
          have he1_in : e₁ ∈ stCut stM := by
            dsimp only [e₁]; split_ifs with hu1
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · refine Digraph.mem_cut.mpr (Or.inr ⟨?_, ?_⟩)
                · dsimp only [D234, s]
                  have hEq : (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hEq, hmid_eq]; exact ha1
                · dsimp only [D234, s]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hEq : (⟨2 * (a.1 / 2) + 2, by omega⟩ : Fin 10) = ⟨anext.1 + 1, by omega⟩ := Fin.ext (by dsimp only [anext]; omega)
                  rw [hEq, hmid_eq]; exact hu1
              · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ h => by cases h⟩, ?_⟩
              · refine Digraph.mem_cut.mpr (Or.inl ⟨?_, ?_⟩)
                · dsimp only [D234, s]
                  have hEq : (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin 10) = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hEq, hmid_eq]; exact ha0
                · dsimp only [D234, s]; simp only [↓reduceIte, zero_add]
                  have hEq : (⟨2 * (a.1 / 2) + 2, by omega⟩ : Fin 10) = ⟨anext.1 + 1, by omega⟩ := Fin.ext (by dsimp only [anext]; omega)
                  rw [hEq, hmid_eq]; exact hu1
              · dsimp only [internalStage, s, stM]; congr 1; exact Fin.ext (by dsimp only; omega)
          have hne01 : e₀ ≠ e₁ := by
            dsimp only [e₀, e₁]; split_ifs <;> (intro h; cases h)
          have hM2 : 2 ≤ (stCut stM).card := by
            have hsub : ({e₀, e₁} : Finset E234) ⊆ stCut stM := by
              intro e he; rcases Finset.mem_insert.mp he with rfl | h'; exact he0_in; rw [Finset.mem_singleton.mp h']; exact he1_in
            have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne01] at hc
          have hsub : stCut stA ∪ stCut stM ∪ stCut stB ⊆ blkCut i :=
            Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              (Finset.filter_subset _ _)
          have hd1 : Disjoint (stCut stA) (stCut stM) := hst_disj stA stM hMA.symm
          have hd2 : Disjoint (stCut stA ∪ stCut stM) (stCut stB) :=
            Finset.disjoint_union_left.mpr ⟨hst_disj stA stB hstAB_ne, hst_disj stM stB hMB⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
          omega
    -- Combine occupied blocks (each `blkCut i` is pairwise disjoint and `⊆ D234.cut W`)!
    let occBlks : Finset (ZMod 9) := Finset.univ.filter fun i => (Wblk i).Nonempty
    have hWcard : W.card = ∑ i ∈ occBlks, (Wblk i).card := by
      have h1 : W.card = ∑ i : ZMod 9, (Wblk i).card := by
        have hpart : W = Finset.univ.biUnion fun i : ZMod 9 => (Wblk i).image fun v => (i, v) := by
          ext ⟨j, v⟩; simp [Wblk]
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ =>
            Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
        · intro i _ j _ hij
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hij (congrArg Prod.fst hEq).symm
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
      have hemp : ¬ (Wblk i).Nonempty := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hsum_blkCut : ∑ i ∈ occBlks, (blkCut i).card ≤ D234.cutDeg W := by
      have hdisj : Set.PairwiseDisjoint (occBlks : Set (ZMod 9)) blkCut := by
        intro i _ j _ hij
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
    by_cases hocc2 : 2 ≤ occBlks.card
    · have h3 : 3 * occBlks.card ≤ ∑ i ∈ occBlks, (blkCut i).card := by
        calc 3 * occBlks.card = ∑ _i ∈ occBlks, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ occBlks, (blkCut i).card :=
              Finset.sum_le_sum fun i hi => (hblk_bound i (Finset.mem_filter.mp hi).2).1
      omega
    · have hocc_pos : 0 < occBlks.card := by
        by_contra h0
        have hemp : occBlks = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hemp, Finset.sum_empty] at hWcard
        have := hW.1; omega
      have hocc1 : occBlks.card = 1 := by omega
      rcases Finset.card_eq_one.mp hocc1 with ⟨i₀, hi₀⟩
      rw [hi₀, Finset.sum_singleton] at hWcard hsum_blkCut
      have hi₀_mem : i₀ ∈ occBlks := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hi₀_ne : (Wblk i₀).Nonempty := (Finset.mem_filter.mp hi₀_mem).2
      have h4 := (hblk_bound i₀ hi₀_ne).2 (by have := hW.1; omega)
      omega

lemma D234_isEdgeConnected_three : D234.IsEdgeConnected 3 := by
  intro Z hZ
  by_cases h1 : Z.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
    exact D234_singleton_cutDeg_ge x
  · by_cases h2 : Zᶜ.card = 1
    · rcases Finset.card_eq_one.mp h2 with ⟨x, hx⟩
      rw [← Digraph.cutDeg_compl, hx]
      exact D234_singleton_cutDeg_ge x
    · have hnt : IsNontrivialShore Z :=
        ⟨by have := hZ.1.card_pos; omega, by have := (isShore_iff.mp hZ).2.card_pos; omega⟩
      exact le_trans (by omega) (D234_no_nontriv_three_cut Z hnt)

/-- Red ideal row `layers 0..r` of block `i` in `D234`. -/
def redRow234 (i : ZMod 9) (r : Fin 9) : Finset V234 :=
  Finset.univ.filter fun x => x.1 = i ∧ (layerOf x.2).1 ≤ r.1

/-- Blue filter row `layers r+1..9` of block `i` in `D234`. -/
def blueRow234 (i : ZMod 9) (r : Fin 9) : Finset V234 :=
  Finset.univ.filter fun x => x.1 = i ∧ r.1 < (layerOf x.2).1

/-- Universal single-root dual barrier of `D_234`: for EVERY one of the 234 roots `o`,
the explicit unit-mass laminar system on the 8 blocks avoiding `o` has total mass `144`,
total weight `554`, spanning-tree reserve `282`, and exact ratio `282 / 144 = 47 / 24 < 2`. -/
lemma D234_universal_dual_barrier (o : V234) :
    ∃ mR mB : Finset V234 → ℝ,
      (∀ U, 0 ≤ mR U) ∧ (∀ U, 0 < mR U → D234.IsIdealShore U ∧ o ∉ U) ∧
      (∀ U, 0 ≤ mB U) ∧ (∀ U, 0 < mB U → D234.IsFilterShore U ∧ o ∉ U) ∧
      (∑ U : Finset V234, mR U + ∑ U : Finset V234, mB U = 144) ∧
      totalWeight D234 mR mB = 554 ∧
      treeReserve D234 mR mB = 282 ∧
      treeReserve D234 mR mB / (∑ U : Finset V234, mR U + ∑ U : Finset V234, mB U) = 47 / 24 := by
  classical
  let i₀ : ZMod 9 := o.1
  let kR : Finset V234 → ℕ := fun U =>
    if ∃ i : ZMod 9, i ≠ i₀ ∧ ∃ r : Fin 9, U = redRow234 i r then 1 else 0
  let kB : Finset V234 → ℕ := fun U =>
    if ∃ i : ZMod 9, i ≠ i₀ ∧ ∃ r : Fin 9, U = blueRow234 i r then 1 else 0
  let mR : Finset V234 → ℝ := fun U => (kR U : ℝ)
  let mB : Finset V234 → ℝ := fun U => (kB U : ℝ)
  -- Injectivity of `redRow234` and `blueRow234` on `(ZMod 9 × Fin 9)`.
  have hred_inj : Function.Injective (fun p : ZMod 9 × Fin 9 => redRow234 p.1 p.2) := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ hEq
    dsimp only at hEq
    have hsrc1 : (i₁, BlockVert.src) ∈ redRow234 i₁ r₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Nat.zero_le _⟩
    have hsrc2 : (i₁, BlockVert.src) ∈ redRow234 i₂ r₂ := hEq ▸ hsrc1
    have hi : i₁ = i₂ := (Finset.mem_filter.mp hsrc2).2.1
    subst hi
    have hle12 : r₁.1 ≤ r₂.1 := by
      have hm1 : (i₁, blockVertAt ⟨r₁.1, by omega⟩ 0) ∈ redRow234 i₁ r₁ := by
        simp [redRow234, layerOf_blockVertAt]
      have hm2 : (i₁, blockVertAt ⟨r₁.1, by omega⟩ 0) ∈ redRow234 i₁ r₂ := hEq ▸ hm1
      have h := (Finset.mem_filter.mp hm2).2.2
      rwa [layerOf_blockVertAt] at h
    have hle21 : r₂.1 ≤ r₁.1 := by
      have hm2 : (i₁, blockVertAt ⟨r₂.1, by omega⟩ 0) ∈ redRow234 i₁ r₂ := by
        simp [redRow234, layerOf_blockVertAt]
      have hm1 : (i₁, blockVertAt ⟨r₂.1, by omega⟩ 0) ∈ redRow234 i₁ r₁ := hEq.symm ▸ hm2
      have h := (Finset.mem_filter.mp hm1).2.2
      rwa [layerOf_blockVertAt] at h
    exact Prod.ext rfl (Fin.ext (le_antisymm hle12 hle21))
  have hblue_inj : Function.Injective (fun p : ZMod 9 × Fin 9 => blueRow234 p.1 p.2) := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ hEq
    dsimp only at hEq
    have hsnk1 : (i₁, BlockVert.snk) ∈ blueRow234 i₁ r₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, r₁.2⟩
    have hsnk2 : (i₁, BlockVert.snk) ∈ blueRow234 i₂ r₂ := hEq ▸ hsnk1
    have hi : i₁ = i₂ := (Finset.mem_filter.mp hsnk2).2.1
    subst hi
    have hle21 : r₂.1 ≤ r₁.1 := by
      have hm1 : (i₁, blockVertAt ⟨r₁.1 + 1, by omega⟩ 0) ∈ blueRow234 i₁ r₁ := by
        simp [blueRow234, layerOf_blockVertAt]
      have hm2 : (i₁, blockVertAt ⟨r₁.1 + 1, by omega⟩ 0) ∈ blueRow234 i₁ r₂ := hEq ▸ hm1
      have h := (Finset.mem_filter.mp hm2).2.2
      rw [layerOf_blockVertAt] at h; dsimp only at h; omega
    have hle12 : r₁.1 ≤ r₂.1 := by
      have hm2 : (i₁, blockVertAt ⟨r₂.1 + 1, by omega⟩ 0) ∈ blueRow234 i₁ r₂ := by
        simp [blueRow234, layerOf_blockVertAt]
      have hm1 : (i₁, blockVertAt ⟨r₂.1 + 1, by omega⟩ 0) ∈ blueRow234 i₁ r₁ := hEq.symm ▸ hm2
      have h := (Finset.mem_filter.mp hm1).2.2
      rw [layerOf_blockVertAt] at h; dsimp only at h; omega
    exact Prod.ext rfl (Fin.ext (le_antisymm hle12 hle21))
  -- Verify every `redRow234 i r` (`i ≠ i₀`) is an ideal shore avoiding `o`, and `blueRow234 i r` is a filter shore avoiding `o`.
  have hred_ideal : ∀ (i : ZMod 9) (r : Fin 9), D234.IsIdealShore (redRow234 i r) := by
    intro i r
    refine ⟨isShore_iff.mpr ⟨⟨(i, BlockVert.src),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Nat.zero_le _⟩⟩,
      ⟨(i, BlockVert.snk), Finset.mem_compl.mpr fun h => by
        have := (Finset.mem_filter.mp h).2.2; dsimp only [layerOf] at this; omega⟩⟩, ?_⟩
    rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨j, a⟩ ha
    rw [Digraph.mem_inArcs] at ha
    have hh := (Finset.mem_filter.mp ha.2).2
    cases a with
    | link _ => dsimp only [D234, layerOf] at hh; omega
    | odd s sl =>
      dsimp only [D234] at hh
      rw [layerOf_blockVertAt] at hh
      exact ha.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1, by
        dsimp only [D234]; rw [layerOf_blockVertAt]; dsimp only at hh ⊢; omega⟩)
    | even s p sh =>
      dsimp only [D234] at hh
      rw [layerOf_blockVertAt] at hh
      exact ha.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1, by
        dsimp only [D234]; rw [layerOf_blockVertAt]; dsimp only at hh ⊢; omega⟩)
  have hblue_filter : ∀ (i : ZMod 9) (r : Fin 9), D234.IsFilterShore (blueRow234 i r) := by
    intro i r
    refine ⟨isShore_iff.mpr ⟨⟨(i, BlockVert.snk),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, r.2⟩⟩,
      ⟨(i, BlockVert.src), Finset.mem_compl.mpr fun h => by
        have := (Finset.mem_filter.mp h).2.2; dsimp only [layerOf] at this; omega⟩⟩, ?_⟩
    rw [Digraph.outDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨j, a⟩ ha
    rw [Digraph.mem_outArcs] at ha
    have ht := (Finset.mem_filter.mp ha.1).2
    cases a with
    | link _ => dsimp only [D234, layerOf] at ht; omega
    | odd s sl =>
      dsimp only [D234] at ht
      rw [layerOf_blockVertAt] at ht
      exact ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, by
        dsimp only [D234]; rw [layerOf_blockVertAt]; dsimp only at ht ⊢; omega⟩)
    | even s p sh =>
      dsimp only [D234] at ht
      rw [layerOf_blockVertAt] at ht
      exact ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, by
        dsimp only [D234]; rw [layerOf_blockVertAt]; dsimp only at ht ⊢; omega⟩)
  -- Exact total mass: `72 + 72 = 144`.
  let idxSet : Finset (ZMod 9 × Fin 9) := (Finset.univ.erase i₀) ×ˢ Finset.univ
  have hidx_card : idxSet.card = 72 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, Finset.card_univ, Fintype.card_fin]
  have hsum_kR : ∑ U : Finset V234, kR U = 72 := by
    have hflt : Finset.univ.filter (fun U : Finset V234 =>
        ∃ i : ZMod 9, i ≠ i₀ ∧ ∃ r : Fin 9, U = redRow234 i r) =
        idxSet.image (fun p => redRow234 p.1 p.2) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, idxSet,
        Finset.mem_product, Finset.mem_erase, and_true, Prod.exists]
      constructor
      · rintro ⟨i, hi, r, rfl⟩; exact ⟨i, r, hi, rfl⟩
      · rintro ⟨i, r, hi, rfl⟩; exact ⟨i, hi, r, rfl⟩
    dsimp only [kR]
    rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_image_of_injective _ hred_inj, hidx_card]
  have hsum_kB : ∑ U : Finset V234, kB U = 72 := by
    have hflt : Finset.univ.filter (fun U : Finset V234 =>
        ∃ i : ZMod 9, i ≠ i₀ ∧ ∃ r : Fin 9, U = blueRow234 i r) =
        idxSet.image (fun p => blueRow234 p.1 p.2) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, idxSet,
        Finset.mem_product, Finset.mem_erase, and_true, Prod.exists]
      constructor
      · rintro ⟨i, hi, r, rfl⟩; exact ⟨i, r, hi, rfl⟩
      · rintro ⟨i, r, hi, rfl⟩; exact ⟨i, hi, r, rfl⟩
    dsimp only [kB]
    rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_image_of_injective _ hblue_inj, hidx_card]
  -- Exact arc weights `w = natWeight D234 kR kB`:
  -- link ↦ 9, internal in block `i₀` ↦ 0, internal in block `i ≠ i₀` ↦ 1!
  let w := natWeight D234 kR kB
  have hred_load : ∀ e : E234, natRedLoad D234 kR e =
      match e.2 with
      | BlockArc.link _ => if e.1 ≠ i₀ then 9 else 0
      | _ => if e.1 ≠ i₀ then 1 else 0 := by
    intro e
    unfold natRedLoad
    have hsum_idx : ∑ U : Finset V234, (if e ∈ D234.outArcs U then kR U else 0) =
        (idxSet.filter fun p => e ∈ D234.outArcs (redRow234 p.1 p.2)).card := by
      have h2 : ∑ U ∈ idxSet.image (fun p => redRow234 p.1 p.2),
            (if e ∈ D234.outArcs U then kR U else 0) =
          ∑ U ∈ idxSet.image (fun p => redRow234 p.1 p.2),
            if e ∈ D234.outArcs U then 1 else 0 := by
        refine Finset.sum_congr rfl fun U hU => ?_
        rcases Finset.mem_image.mp hU with ⟨⟨i, r⟩, hp, rfl⟩
        have hi : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
        have hk1 : kR (redRow234 i r) = 1 := by
          dsimp only [kR]; split_ifs with hex; rfl; exact (hex ⟨i, hi, r, rfl⟩).elim
        simp [hk1]
      have hsub : ∑ U : Finset V234, (if e ∈ D234.outArcs U then kR U else 0) =
          ∑ U ∈ idxSet.image (fun p => redRow234 p.1 p.2), if e ∈ D234.outArcs U then kR U else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun U _ hU => ?_
        have hk0 : kR U = 0 := by
          dsimp only [kR]; split_ifs with hex
          · exfalso; rcases hex with ⟨i, hi, r, rfl⟩
            exact hU (Finset.mem_image.mpr ⟨(i, r),
              Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, Finset.mem_univ _⟩, rfl⟩)
          · rfl
        simp [hk0]
      rw [hsub, h2, Finset.sum_image (fun p₁ _ p₂ _ h => hred_inj h),
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_idx]
    rcases e with ⟨i, a⟩
    cases a with
    | link b =>
      have hmem_red : ∀ (x : V234) (j : ZMod 9) (r : Fin 9),
          x ∈ redRow234 j r ↔ x.1 = j ∧ (layerOf x.2).1 ≤ r.1 := fun x j r => by
        rw [redRow234, Finset.mem_filter]; simp
      have hflt : idxSet.filter (fun p => (i, BlockArc.link b) ∈ D234.outArcs (redRow234 p.1 p.2)) =
          if i ≠ i₀ then Finset.univ.image (fun r : Fin 9 => (i, r)) else ∅ := by
        ext ⟨j, r⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Digraph.mem_outArcs,
            hmem_red, hmem_red]
        simp only [Finset.mem_univ, and_true, D234]
        split_ifs with hi
        · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨rfl, _⟩, _⟩; exact ⟨r, rfl, rfl⟩
          · rintro ⟨r', rfl, rfl⟩
            refine ⟨hi, ⟨rfl, Nat.zero_le _⟩, fun h => ?_⟩
            have h9 : (layerOf BlockVert.snk).1 ≤ r'.1 := h.2
            dsimp only [layerOf] at h9; omega
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hj, ⟨rfl, _⟩, _⟩; exact hi hj
      rw [hflt]
      dsimp only
      split_ifs with hi
      · rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
            Finset.card_univ, Fintype.card_fin]
      · simp
    | odd s sl =>
      let r₀ : Fin 9 := ⟨2 * s.1, by omega⟩
      have hflt : idxSet.filter (fun p => (i, BlockArc.odd s sl) ∈ D234.outArcs (redRow234 p.1 p.2)) =
          if i ≠ i₀ then {(i, r₀)} else ∅ := by
        ext ⟨j, r⟩
        simp only [Finset.mem_filter, idxSet, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
          and_true, Digraph.mem_outArcs, redRow234, true_and, D234, layerOf_blockVertAt]
        split_ifs with hi
        · simp only [Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨rfl, hle⟩, hnot⟩
            refine ⟨rfl, Fin.ext ?_⟩
            dsimp only [r₀]; by_contra hne; exact hnot ⟨rfl, by omega⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨hi, ⟨rfl, le_refl _⟩, fun h => by dsimp only [r₀] at h; omega⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hj, ⟨rfl, _⟩, _⟩; exact hi hj
      rw [hflt]; split_ifs <;> simp
    | even s p sh =>
      let r₀ : Fin 9 := ⟨2 * s.1 + 1, by omega⟩
      have hflt : idxSet.filter (fun q => (i, BlockArc.even s p sh) ∈ D234.outArcs (redRow234 q.1 q.2)) =
          if i ≠ i₀ then {(i, r₀)} else ∅ := by
        ext ⟨j, r⟩
        simp only [Finset.mem_filter, idxSet, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
          and_true, Digraph.mem_outArcs, redRow234, true_and, D234, layerOf_blockVertAt]
        split_ifs with hi
        · simp only [Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨rfl, hle⟩, hnot⟩
            refine ⟨rfl, Fin.ext ?_⟩
            dsimp only [r₀]; by_contra hne; exact hnot ⟨rfl, by omega⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨hi, ⟨rfl, le_refl _⟩, fun h => by dsimp only [r₀] at h; omega⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hj, ⟨rfl, _⟩, _⟩; exact hi hj
      rw [hflt]; split_ifs <;> simp
  have hblue_load : ∀ e : E234, natBlueLoad D234 kB e =
      match e.2 with
      | BlockArc.link _ => if e.1 + 1 ≠ i₀ then 9 else 0
      | _ => if e.1 ≠ i₀ then 1 else 0 := by
    intro e
    unfold natBlueLoad
    have hsum_idx : ∑ U : Finset V234, (if e ∈ D234.inArcs U then kB U else 0) =
        (idxSet.filter fun p => e ∈ D234.inArcs (blueRow234 p.1 p.2)).card := by
      have hsub : ∑ U : Finset V234, (if e ∈ D234.inArcs U then kB U else 0) =
          ∑ U ∈ idxSet.image (fun p => blueRow234 p.1 p.2), if e ∈ D234.inArcs U then kB U else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun U _ hU => ?_
        have hk0 : kB U = 0 := by
          dsimp only [kB]; split_ifs with hex
          · exfalso; rcases hex with ⟨i, hi, r, rfl⟩
            exact hU (Finset.mem_image.mpr ⟨(i, r),
              Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, Finset.mem_univ _⟩, rfl⟩)
          · rfl
        simp [hk0]
      have h2 : ∑ U ∈ idxSet.image (fun p => blueRow234 p.1 p.2),
            (if e ∈ D234.inArcs U then kB U else 0) =
          ∑ U ∈ idxSet.image (fun p => blueRow234 p.1 p.2),
            if e ∈ D234.inArcs U then 1 else 0 := by
        refine Finset.sum_congr rfl fun U hU => ?_
        rcases Finset.mem_image.mp hU with ⟨⟨i, r⟩, hp, rfl⟩
        have hi : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
        have hk1 : kB (blueRow234 i r) = 1 := by
          dsimp only [kB]; split_ifs with hex; rfl; exact (hex ⟨i, hi, r, rfl⟩).elim
        simp [hk1]
      rw [hsub, h2, Finset.sum_image (fun p₁ _ p₂ _ h => hblue_inj h),
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_idx]
    rcases e with ⟨i, a⟩
    cases a with
    | link b =>
      have hmem_blue : ∀ (x : V234) (j : ZMod 9) (r : Fin 9),
          x ∈ blueRow234 j r ↔ x.1 = j ∧ r.1 < (layerOf x.2).1 := fun x j r => by
        rw [blueRow234, Finset.mem_filter]; simp
      have hflt : idxSet.filter (fun p => (i, BlockArc.link b) ∈ D234.inArcs (blueRow234 p.1 p.2)) =
          if i + 1 ≠ i₀ then Finset.univ.image (fun r : Fin 9 => (i + 1, r)) else ∅ := by
        ext ⟨j, r⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Digraph.mem_inArcs,
            hmem_blue, hmem_blue]
        simp only [Finset.mem_univ, and_true, D234]
        split_ifs with hi
        · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨_, _, rfl, _⟩; exact ⟨r, rfl, rfl⟩
          · rintro ⟨r', rfl, rfl⟩
            refine ⟨hi, fun h => ?_, rfl, r'.2⟩
            have h0 : r'.1 < (layerOf BlockVert.src).1 := h.2
            dsimp only [layerOf] at h0; omega
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hj, _, rfl, _⟩; exact hi hj
      rw [hflt]
      dsimp only
      split_ifs with hi
      · rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
            Finset.card_univ, Fintype.card_fin]
      · simp
    | odd s sl =>
      let r₀ : Fin 9 := ⟨2 * s.1, by omega⟩
      have hflt : idxSet.filter (fun p => (i, BlockArc.odd s sl) ∈ D234.inArcs (blueRow234 p.1 p.2)) =
          if i ≠ i₀ then {(i, r₀)} else ∅ := by
        ext ⟨j, r⟩
        simp only [Finset.mem_filter, idxSet, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
          and_true, Digraph.mem_inArcs, blueRow234, true_and, D234, layerOf_blockVertAt]
        split_ifs with hi
        · simp only [Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, hnot, rfl, hlt⟩
            refine ⟨rfl, Fin.ext ?_⟩
            dsimp only [r₀]; by_contra hne; exact hnot ⟨rfl, by omega⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨hi, fun h => by dsimp only [r₀] at h; omega, rfl, by dsimp only [r₀]; omega⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hj, _, rfl, _⟩; exact hi hj
      rw [hflt]; split_ifs <;> simp
    | even s p sh =>
      let r₀ : Fin 9 := ⟨2 * s.1 + 1, by omega⟩
      have hflt : idxSet.filter (fun q => (i, BlockArc.even s p sh) ∈ D234.inArcs (blueRow234 q.1 q.2)) =
          if i ≠ i₀ then {(i, r₀)} else ∅ := by
        ext ⟨j, r⟩
        simp only [Finset.mem_filter, idxSet, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
          and_true, Digraph.mem_inArcs, blueRow234, true_and, D234, layerOf_blockVertAt]
        split_ifs with hi
        · simp only [Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, hnot, rfl, hlt⟩
            refine ⟨rfl, Fin.ext ?_⟩
            dsimp only [r₀]; by_contra hne; exact hnot ⟨rfl, by omega⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨hi, fun h => by dsimp only [r₀] at h; omega, rfl, by dsimp only [r₀]; omega⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hj, _, rfl, _⟩; exact hi hj
      rw [hflt]; split_ifs <;> simp
  have hw_eq : ∀ e : E234, w e =
      match e.2 with
      | BlockArc.link _ => 9
      | _ => if e.1 ≠ i₀ then 1 else 0 := by
    intro e
    dsimp only [w, natWeight]
    rw [hred_load e, hblue_load e]
    rcases e with ⟨i, a⟩
    cases a with
    | link _ =>
      by_cases h1 : i ≠ i₀
      · by_cases h2 : i + 1 ≠ i₀ <;> simp [h1, h2]
      · push Not at h1
        have h2 : i + 1 ≠ i₀ := by
          subst h1; intro h; have : (1 : ZMod 9) = 0 := by linear_combination h
          exact absurd this (by decide)
        have h1' : ¬ (i ≠ i₀) := not_not.mpr h1
        dsimp only
        simp only [h1', ↓reduceIte]
        split_ifs
        rfl
    | odd _ _ => simp
    | even _ _ _ => simp
  have hM_eq : natMaxWeight D234 kR kB = 9 := by
    unfold natMaxWeight
    have hEne : (Finset.univ : Finset E234).Nonempty := ⟨(0, BlockArc.link false), Finset.mem_univ _⟩
    simp only [hEne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro e _; change w e ≤ 9; rw [hw_eq e]
      cases e.2 with
      | link _ => simp
      | odd _ _ => dsimp only; split_ifs <;> omega
      | even _ _ _ => dsimp only; split_ifs <;> omega
    · have hle := Finset.le_sup' (natWeight D234 kR kB) (Finset.mem_univ ((0 : ZMod 9), BlockArc.link false))
      have h9 : natWeight D234 kR kB ((0 : ZMod 9), BlockArc.link false) = 9 := hw_eq _
      rw [h9] at hle; exact hle
  -- Compute `∑ e, w e = 554`!
  have hW_nat : ∑ e : E234, w e = 554 := by
    rw [Fintype.sum_prod_type]
    have hblk_sum : ∀ i : ZMod 9, ∑ a : BlockArc, w (i, a) = if i ≠ i₀ then 67 else 18 := by
      intro i
      have hpt : ∀ a : BlockArc, w (i, a) =
          if a = BlockArc.link false ∨ a = BlockArc.link true then 9
          else if i ≠ i₀ then 1 else 0 := by
        intro a; rw [hw_eq (i, a)]; cases a with
        | link b => cases b <;> simp
        | odd _ _ => simp
        | even _ _ _ => simp
      simp_rw [hpt]
      have hlinks : ({BlockArc.link false, BlockArc.link true} : Finset BlockArc) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_sdiff hlinks]
      have h1 : ∑ a ∈ ({BlockArc.link false, BlockArc.link true} : Finset BlockArc),
            (if a = BlockArc.link false ∨ a = BlockArc.link true then 9 else if i ≠ i₀ then 1 else 0) = 18 := by
        rw [Finset.sum_pair (by intro h; cases h)]; simp
      have h2 : ∑ a ∈ Finset.univ \ ({BlockArc.link false, BlockArc.link true} : Finset BlockArc),
            (if a = BlockArc.link false ∨ a = BlockArc.link true then 9 else if i ≠ i₀ then 1 else 0) =
          if i ≠ i₀ then 49 else 0 := by
        have hconst : ∀ a ∈ Finset.univ \ ({BlockArc.link false, BlockArc.link true} : Finset BlockArc),
            (if a = BlockArc.link false ∨ a = BlockArc.link true then 9 else if i ≠ i₀ then 1 else 0) =
            if i ≠ i₀ then 1 else 0 := by
          intro a ha
          have hnot := (Finset.mem_sdiff.mp ha).2
          have hne : ¬ (a = BlockArc.link false ∨ a = BlockArc.link true) := by
            rintro (rfl | rfl) <;> exact hnot (by simp)
          simp [hne]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_blockArc,
            Finset.card_pair (by intro h; cases h)]
        split_ifs <;> omega
      rw [h1, h2]; split_ifs <;> omega
    simp_rw [hblk_sum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (if i ≠ i₀ then 67 else 18) = 8 * 67 := by
      have hc : ∀ i ∈ Finset.univ.erase i₀, (if i ≠ i₀ then 67 else 18) = 67 := fun i hi => by
        simp [Finset.ne_of_mem_erase hi]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hrest]; simp
  -- Exact Kruskal component counts at `l = 1` (`n_1 = 209`) and `2 ≤ l ≤ 9` (`n_l = 9`)!
  have hblk_conn : ∀ i : ZMod 9, ∀ v₁ v₂ : BlockVert,
      D234.WeakReach (Finset.univ.filter fun e : E234 => e.1 = i ∧ ∀ b, e.2 ≠ BlockArc.link b)
        (i, v₁) (i, v₂) := by
    intro i v₁ v₂
    have hdir_weak : ∀ {H : Finset E234} {a b : V234}, D234.DirReach H a b → D234.WeakReach H a b := by
      intro H a b hr
      induction hr with
      | refl => exact weakReach_refl _ _ _
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨e, heH, hte, hhe⟩
        exact weakReach_trans ih (Relation.ReflTransGen.single ⟨e, heH, Or.inl ⟨hte, hhe⟩⟩)
    exact weakReach_trans (weakReach_symm (hdir_weak (D234_block_reach_src_snk i v₁).1))
      (hdir_weak (D234_block_reach_src_snk i v₂).1)
  have hnc_l1 : D234.numComps (lightEdges w 1) = 209 := by
    have hlight1 : lightEdges w 1 =
        Finset.univ.filter fun e : E234 => e.1 = i₀ ∧ ∀ b, e.2 ≠ BlockArc.link b := by
      ext ⟨i, a⟩
      simp only [lightEdges, Finset.mem_filter, Finset.mem_univ, true_and, hw_eq]
      cases a with
      | link b => simp
      | odd _ _ => by_cases h : i = i₀ <;> simp [h]
      | even _ _ _ => by_cases h : i = i₀ <;> simp [h]
    have hcomp_eq : ∀ x : V234, D234.compOf (lightEdges w 1) x =
        if x.1 = i₀ then Finset.univ.filter fun y : V234 => y.1 = i₀ else {x} := by
      intro x
      ext y
      rw [mem_compOf_iff]
      by_cases hx : x.1 = i₀
      · simp only [hx, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hr
          induction hr with
          | refl => exact hx
          | @tail a b _ hab ih =>
            rcases hab with ⟨e, heL, hdir⟩
            rw [hlight1, Finset.mem_filter] at heL
            rcases e with ⟨j, arc⟩
            rcases heL.2 with ⟨rfl, hnl⟩
            cases arc with
            | link bl => exact (hnl bl rfl).elim
            | odd _ _ => rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> rfl
            | even _ _ _ => rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> rfl
        · intro hy
          rw [hlight1]
          rcases x with ⟨xi, xv⟩; rcases y with ⟨yi, yv⟩
          dsimp only at hx hy; subst hx; subst hy
          exact hblk_conn i₀ xv yv
      · simp only [hx, ↓reduceIte, Finset.mem_singleton]
        constructor
        · intro hr
          induction hr with
          | refl => rfl
          | @tail a b _ hab ih =>
            rw [ih] at hab
            rcases hab with ⟨e, heL, hdir⟩
            rw [hlight1, Finset.mem_filter] at heL
            rcases e with ⟨j, arc⟩
            rcases heL.2 with ⟨rfl, hnl⟩
            exfalso; apply hx
            cases arc with
            | link bl => exact (hnl bl rfl).elim
            | odd _ _ =>
              rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (congrArg Prod.fst h1).symm
              · exact (congrArg Prod.fst h2).symm
            | even _ _ _ =>
              rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (congrArg Prod.fst h1).symm
              · exact (congrArg Prod.fst h2).symm
        · rintro rfl; exact weakReach_refl _ _ _
    let blk0 : Finset V234 := Finset.univ.filter fun y : V234 => y.1 = i₀
    let restV : Finset V234 := Finset.univ.filter fun y : V234 => y.1 ≠ i₀
    have hcomps1 : D234.comps (lightEdges w 1) = insert blk0 (restV.image fun x => ({x} : Finset V234)) := by
      ext C
      simp only [Digraph.comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        restV, Finset.mem_filter]
      constructor
      · rintro ⟨x, rfl⟩
        rw [hcomp_eq x]
        split_ifs with hx
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨(i₀, BlockVert.src), by rw [hcomp_eq]; simp [blk0]⟩
        · exact ⟨x, by rw [hcomp_eq]; simp [hx]⟩
    have hnot_in : blk0 ∉ restV.image (fun x => ({x} : Finset V234)) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, hEq⟩
      have h1 : (i₀, BlockVert.src) ∈ ({x} : Finset V234) := hEq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      exact (Finset.mem_filter.mp hx).2 (congrArg Prod.fst (Finset.mem_singleton.mp h1)).symm
    have hrest_card : restV.card = 208 := by
      have hEq : restV = (Finset.univ.erase i₀) ×ˢ (Finset.univ : Finset BlockVert) := by
        ext ⟨j, v⟩; simp [restV]
      rw [hEq, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, Finset.card_univ, card_blockVert]
    unfold Digraph.numComps
    rw [hcomps1, Finset.card_insert_of_notMem hnot_in,
        Finset.card_image_of_injective _ Finset.singleton_injective, hrest_card]
  have hnc_ge2 : ∀ l : ℕ, 2 ≤ l → l ≤ 9 → D234.numComps (lightEdges w l) = 9 := by
    intro l hl2 hl9
    have hlight : lightEdges w l = Finset.univ.filter fun e : E234 => ∀ b, e.2 ≠ BlockArc.link b := by
      ext ⟨i, a⟩
      simp only [lightEdges, Finset.mem_filter, Finset.mem_univ, true_and, hw_eq]
      cases a with
      | link b => simp; omega
      | odd _ _ => split_ifs <;> (simp; omega)
      | even _ _ _ => split_ifs <;> (simp; omega)
    have hcomp_eq : ∀ x : V234, D234.compOf (lightEdges w l) x =
        Finset.univ.filter fun y : V234 => y.1 = x.1 := by
      intro x
      ext y
      rw [mem_compOf_iff, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro hr
        induction hr with
        | refl => rfl
        | @tail a b _ hab ih =>
          rcases hab with ⟨e, heL, hdir⟩
          rw [hlight, Finset.mem_filter] at heL
          rcases e with ⟨j, arc⟩
          cases arc with
          | link bl => exact (heL.2 bl rfl).elim
          | odd _ _ =>
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (congrArg Prod.fst h2).symm.trans ((congrArg Prod.fst h1).trans ih)
            · exact (congrArg Prod.fst h1).symm.trans ((congrArg Prod.fst h2).trans ih)
          | even _ _ _ =>
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (congrArg Prod.fst h2).symm.trans ((congrArg Prod.fst h1).trans ih)
            · exact (congrArg Prod.fst h1).symm.trans ((congrArg Prod.fst h2).trans ih)
      · intro hy
        rcases x with ⟨xi, xv⟩; rcases y with ⟨yi, yv⟩
        dsimp only at hy; subst hy
        refine weakReach_mono ?_ (hblk_conn yi xv yv)
        intro e he; rw [hlight]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
    have hcomps : D234.comps (lightEdges w l) =
        Finset.univ.image fun i : ZMod 9 => Finset.univ.filter fun y : V234 => y.1 = i := by
      ext C
      simp only [Digraph.comps, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x.1, (hcomp_eq x).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨(i, BlockVert.src), hcomp_eq (i, BlockVert.src)⟩
    unfold Digraph.numComps
    rw [hcomps, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : (i₁, BlockVert.src) ∈ Finset.univ.filter (fun y : V234 => y.1 = i₂) :=
      hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact (Finset.mem_filter.mp h1).2
  -- Compute exact `treeReserve D234 mR mB = 282` via `treeReserve_nat_eq_kruskal`!
  have : Nonempty V234 := ⟨(0, BlockVert.src)⟩
  have hconn : D234.IsWeaklyConnectedGraph :=
    isWeaklyConnected_of_edgeConnected (by omega) D234_isEdgeConnected_three
  have hKruskal := treeReserve_nat_eq_kruskal hconn kR kB
  have hsum_mst : ∑ l ∈ Finset.Icc 1 9, (D234.numComps (lightEdges w l) - 1) = 272 := by
    have hsplit : Finset.Icc 1 9 = insert 1 (Finset.Icc 2 9) := by ext x; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), hnc_l1]
    have hrest : ∑ l ∈ Finset.Icc 2 9, (D234.numComps (lightEdges w l) - 1) = 64 := by
      have hc : ∀ l ∈ Finset.Icc 2 9, D234.numComps (lightEdges w l) - 1 = 8 := by
        intro l hl; rw [hnc_ge2 l (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    rw [hrest]
  have hres_nat : ∑ l ∈ Finset.Icc 1 9, ((heavyEdges w l).card - (D234.numComps (lightEdges w l) - 1)) = 282 := by
    have hadd : ∑ l ∈ Finset.Icc 1 9, ((heavyEdges w l).card - (D234.numComps (lightEdges w l) - 1)) +
        ∑ l ∈ Finset.Icc 1 9, (D234.numComps (lightEdges w l) - 1) =
        ∑ l ∈ Finset.Icc 1 9, (heavyEdges w l).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => Nat.sub_add_cancel (hKruskal.1 l (hM_eq.symm ▸ hl))
    have hW9 : ∑ l ∈ Finset.Icc 1 9, (heavyEdges w l).card = 554 := by
      have h1 := sum_eq_sum_heavy Finset.univ w 9 (fun e _ => hM_eq ▸ natWeight_le_natMaxWeight D234 kR kB e)
      rw [hW_nat] at h1
      exact h1.symm
    rw [hsum_mst, hW9] at hadd
    omega
  have hmass_r : ∑ U : Finset V234, mR U + ∑ U : Finset V234, mB U = 144 := by
    dsimp only [mR, mB]
    rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_kR, hsum_kB]; norm_num
  have hW_r : totalWeight D234 mR mB = 554 := by
    unfold totalWeight
    have h1 : ∑ e : E234, edgeWeight D234 mR mB e = ((∑ e : E234, w e : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun e _ => (natWeight_cast D234 kR kB e).symm
    rw [h1, hW_nat]; norm_num
  have hB_r : treeReserve D234 mR mB = 282 := by
    dsimp only [mR, mB]
    rw [hKruskal.2]
    dsimp only [w] at hres_nat
    rw [hM_eq, hres_nat]
    norm_num
  refine ⟨mR, mB, fun U => Nat.cast_nonneg _, ?_, fun U => Nat.cast_nonneg _, ?_,
    hmass_r, hW_r, hB_r, ?_⟩
  · intro U hpos
    dsimp only [mR] at hpos
    have hk_pos : 0 < kR U := by exact_mod_cast hpos
    dsimp only [kR] at hk_pos
    split_ifs at hk_pos with hex
    · rcases hex with ⟨i, hi, r, rfl⟩
      exact ⟨hred_ideal i r, fun ho => hi (Finset.mem_filter.mp ho).2.1.symm⟩
    · omega
  · intro U hpos
    dsimp only [mB] at hpos
    have hk_pos : 0 < kB U := by exact_mod_cast hpos
    dsimp only [kB] at hk_pos
    split_ifs at hk_pos with hex
    · rcases hex with ⟨i, hi, r, rfl⟩
      exact ⟨hblue_filter i r, fun ho => hi (Finset.mem_filter.mp ho).2.1.symm⟩
    · omega
  · rw [hB_r, hmass_r]; norm_num

/-- **Theorem 4(c) (Exact `τ = 7` Barrier `D_234`):**
The explicit 234-vertex, 459-arc digraph `D234` is 3-edge-connected, has `τ = ν = 7`, has
zero nontrivial 3-edge cuts, cannot pack two arc-disjoint spanning trees (`459 < 466`), and
satisfies the universal single-root spanning-tree reserve barrier `B / L_0 = 282 / 144 = 47 / 24 < 2`
for every one of its 234 roots. -/
theorem thm_tau7_barrier_D234 :
    Fintype.card V234 = 234 ∧
    Fintype.card E234 = 459 ∧
    D234.IsEdgeConnected 3 ∧
    (∀ Z : Finset V234, IsNontrivialShore Z → 4 ≤ D234.cutDeg Z) ∧
    (¬ ∃ T₁ T₂ : Finset E234, D234.IsSpanningTree T₁ ∧ D234.IsSpanningTree T₂ ∧ Disjoint T₁ T₂) ∧
    D234.HasDicut ∧
    D234.tau = 7 ∧
    D234.nu = 7 ∧
    ∀ o : V234, ∃ mR mB : Finset V234 → ℝ,
      (∀ U, 0 ≤ mR U) ∧ (∀ U, 0 < mR U → D234.IsIdealShore U ∧ o ∉ U) ∧
      (∀ U, 0 ≤ mB U) ∧ (∀ U, 0 < mB U → D234.IsFilterShore U ∧ o ∉ U) ∧
      (∑ U : Finset V234, mR U + ∑ U : Finset V234, mB U = 144) ∧
      totalWeight D234 mR mB = 554 ∧
      treeReserve D234 mR mB = 282 ∧
      treeReserve D234 mR mB / (∑ U : Finset V234, mR U + ∑ U : Finset V234, mB U) = 47 / 24 :=
  ⟨card_V234, card_E234, D234_isEdgeConnected_three, D234_no_nontriv_three_cut,
    D234_no_two_spanningTrees, D234_tau_nu_eq_seven.1, D234_tau_nu_eq_seven.2.1,
    D234_tau_nu_eq_seven.2.2, D234_universal_dual_barrier⟩

end BarrierD234

end WoodallStrictQuarter
