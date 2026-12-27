module

public import DairykoEntropy.PathGluedGTS

@[expose] public section

/-!
# Complete Resolution of Dairyko et al. (2017) Conjecture 1.3 on Trees

Proves from first principles that for every `n >= 3` and every tree `T` on `Fin n`:

1. `lapCoeff_tree_extremal`:
   `lapCoeff (starGraph n) k <= lapCoeff T k <= lapCoeff (pathGraph n) k` for all `k < n`,
   with strict inequality at `k = 2` whenever `T` is not isomorphic to `starGraph n`
   (resp. `pathGraph n`).
   - Star direction: single-edge (`r = 1`) GTS induction strictly increasing `numLeaves`.
   - Path direction: minimum-length bare-path reverse-GTS induction strictly decreasing `numLeaves`.
2. **Conjecture 1.3 for `alpha in (0, 2]`** (`conjecture1_3_trees_le_two`, including von Neumann
   entropy `conjecture1_3_trees_vn` at `alpha = 1` and collision entropy at `alpha = 2`):
   `graphRenyiEntropy alpha (starGraph n) <= graphRenyiEntropy alpha T <= graphRenyiEntropy alpha (pathGraph n)`,
   with equality iff `Nonempty (T ≃g starGraph n)` (resp. `Nonempty (T ≃g pathGraph n)`).
3. **Conjecture 1.3 at `alpha = inf`** (`conjecture1_3_trees_inf`):
   `graphMinEntropy hn0 (starGraph n) <= graphMinEntropy hn0 T <= graphMinEntropy hn0 (pathGraph n)`,
   with equality iff `Nonempty (T ≃g starGraph n)` (resp. `Nonempty (T ≃g pathGraph n)`),
   proved via `graphMinEntropy_ge_star` (star side) and `mu_1(P_n) < 4 <= Delta(T) + 1 <= mu_1(T)`
   (path side).
-/

namespace DairykoEntropy

open scoped BigOperators Matrix
open Matrix SimpleGraph Finset

/-! ## Section 1: Isomorphism Helpers and Tree Characterizations -/

/-- Helper: an injective graph homomorphism between finite graphs on `Fin n` with the same
number of edges is a graph isomorphism. -/
noncomputable def isoOfInjHomSameEdges {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : G₁ →g G₂) (hf : Function.Injective f)
    (hcard : G₁.edgeFinset.card = G₂.edgeFinset.card) : G₁ ≃g G₂ := by
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩
  let eqV : Fin n ≃ Fin n := Equiv.ofBijective f hbij
  have himg_eq : G₁.edgeFinset.image (Sym2.map f) = G₂.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
      induction a using Sym2.ind with
      | _ u v =>
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact f.map_rel (SimpleGraph.mem_edgeFinset.mp ha)
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective hf), hcard]
  refine { toEquiv := eqV, map_rel_iff' := fun {a b} => ?_ }
  constructor
  · intro hab
    have hmem : s(f a, f b) ∈ G₁.edgeFinset.image (Sym2.map f) := by
      rw [himg_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hab
    rcases Finset.mem_image.mp hmem with ⟨e, he, heq⟩
    have he_eq : e = s(a, b) := Sym2.map.injective hf (by simpa using heq)
    rw [he_eq] at he
    exact SimpleGraph.mem_edgeFinset.mp he
  · exact fun hab => f.map_rel hab

/-- Isomorphic graphs on `Fin n` have identical `lapCoeff`. -/
lemma lapCoeff_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (k : ℕ) : lapCoeff G₁ k = lapCoeff G₂ k := by
  unfold lapCoeff
  have hchar : (G₁.lapMatrix ℝ).charpoly = (G₂.lapMatrix ℝ).charpoly := by
    rw [charpoly_lapMatrix_eq_prod G₁, charpoly_lapMatrix_eq_prod G₂]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lapEig_eq_of_iso e i]
  rw [hchar]

lemma graphMinEntropy_eq_of_iso {n : ℕ} (hn : 0 < n) {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    graphMinEntropy hn G₁ = graphMinEntropy hn G₂ := by
  rw [graphMinEntropy_eq hn G₁, graphMinEntropy_eq hn G₂]
  unfold rhoEig
  rw [lapEig_eq_of_iso e ⟨0, hn⟩, card_edgeFinset_eq_of_iso e]

/-- Number of leaves (degree-1 vertices) of a graph on `Fin n`. -/
def numLeaves {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : Fin n => G.degree v = 1).card

/-- Every vertex of a connected graph on `n >= 2` vertices has degree `>= 1`. -/
lemma one_le_degree_of_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (v : Fin n) : 1 ≤ G.degree v := by
  have hex : ∃ w : Fin n, w ≠ v := by
    by_cases hv : v = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by subst hv; intro h; have := congrArg Fin.val h; simp at this⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hv⟩
  rcases hex with ⟨w, hw⟩
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hvu _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hvu⟩

/-- A tree `T` on `Fin n` (`n >= 2`) is isomorphic to `starGraph n` iff it has a vertex of
degree `n - 1`. -/
lemma isTree_star_iff_exists_deg_pred {n : ℕ} (hn : 2 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    Nonempty (T ≃g starGraph n) ↔ ∃ c : Fin n, T.degree c = n - 1 := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, by omega⟩, ?_⟩
    have hdeg := e.symm.degree_eq ⟨0, by omega⟩
    rw [hdeg, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (starGraph n).neighborFinset ⟨0, by omega⟩ = Finset.univ.erase ⟨0, by omega⟩ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true, starGraph]
      constructor
      · rintro (⟨_, hne⟩ | ⟨_, h2⟩)
        · exact fun h => hne (congrArg Fin.val h)
        · exact absurd rfl h2
      · intro hne; exact Or.inl ⟨trivial, fun h => hne (Fin.ext h)⟩
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  · rintro ⟨c, hc⟩
    have hnb_c : T.neighborFinset c = Finset.univ.erase c := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rw [Finset.mem_erase]
        exact ⟨(T.ne_of_adj ((SimpleGraph.mem_neighborFinset T c w).mp hw)).symm, Finset.mem_univ w⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin,
          SimpleGraph.card_neighborFinset_eq_degree, hc]
    have hc_adj : ∀ w : Fin n, w ≠ c → T.Adj c w := fun w hw =>
      (SimpleGraph.mem_neighborFinset T c w).mp (hnb_c ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
    let σ : Equiv.Perm (Fin n) := Equiv.swap c ⟨0, by omega⟩
    let hhom : starGraph n →g T :=
      { toFun := σ.symm
        map_rel' := by
          intro a b hab
          rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha
            have hne : b ≠ ⟨0, by omega⟩ := fun h => hb (congrArg Fin.val h)
            have hsc : σ.symm a = c := by rw [ha0]; simp [σ]
            have hsb : σ.symm b ≠ c := fun h => hne (σ.symm.injective (by rw [h, ← hsc, ha0]))
            rw [hsc]; exact hc_adj (σ.symm b) hsb
          · have hb0 : b = ⟨0, by omega⟩ := Fin.ext hb
            have hne : a ≠ ⟨0, by omega⟩ := fun h => ha (congrArg Fin.val h)
            have hsc : σ.symm b = c := by rw [hb0]; simp [σ]
            have hsa : σ.symm a ≠ c := fun h => hne (σ.symm.injective (by rw [h, ← hsc, hb0]))
            rw [hsc]; exact (hc_adj (σ.symm a) hsa).symm }
    have hm : (starGraph n).edgeFinset.card = T.edgeFinset.card := by
      have h1 := (starGraph_isTree (by omega : 0 < n)).card_edgeFinset
      have h2 := hT.card_edgeFinset
      omega
    exact ⟨(isoOfInjHomSameEdges hhom (show Function.Injective hhom from σ.symm.injective) hm).symm⟩

/-- If a tree `T` on `Fin n` (`n >= 3`) is NOT isomorphic to `starGraph n`, then `T` has an
edge `{x, y}` whose endpoints BOTH have degree `>= 2`. -/
lemma exists_internal_edge_of_not_star {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot : ¬Nonempty (T ≃g starGraph n)) :
    ∃ x y : Fin n, T.Adj x y ∧ 2 ≤ T.degree x ∧ 2 ≤ T.degree y := by
  have hdeg_lt : ∀ v : Fin n, T.degree v < n - 1 := by
    intro v
    have hle : T.degree v ≤ n - 1 := by
      have := T.degree_lt_card_verts v
      rw [Fintype.card_fin] at this; omega
    have hne : T.degree v ≠ n - 1 := fun h =>
      hnot ((isTree_star_iff_exists_deg_pred (by omega) T hT).mpr ⟨v, h⟩)
    omega
  have hex_x : ∃ x : Fin n, 2 ≤ T.degree x := by
    by_contra h; push Not at h
    have hsum : ∑ v : Fin n, T.degree v ≤ n := by
      calc ∑ v : Fin n, T.degree v ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun v _ => by have := h v; omega
        _ = n := by simp
    have hhs := T.sum_degrees_eq_twice_card_edges
    have hm := hT.card_edgeFinset
    rw [Fintype.card_fin] at hm; omega
  rcases hex_x with ⟨x, hx⟩
  have hex_z : ∃ z : Fin n, z ≠ x ∧ ¬T.Adj x z := by
    by_contra h; push Not at h
    have hsub : Finset.univ.erase x ⊆ T.neighborFinset x := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset]
      exact h z (Finset.mem_erase.mp hz).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact absurd hcard (not_le.mpr (hdeg_lt x))
  rcases hex_z with ⟨z, hzx, hnot_xz⟩
  obtain ⟨w⟩ := hT.connected x z
  let p := w.toPath
  cases hp : p.1 with
  | nil => exact absurd rfl hzx.symm
  | @cons _ y _ hxy q =>
    have hyz : y ≠ z := fun h => hnot_xz (h ▸ hxy)
    cases hq : q with
    | nil => exact absurd rfl hyz
    | @cons _ u _ hyu _ =>
      have hux : u ≠ x := by
        have hp_path : p.1.IsPath := p.2
        rw [hp, hq, SimpleGraph.Walk.cons_isPath_iff] at hp_path
        intro h; subst h; exact hp_path.2 (by simp)
      refine ⟨x, y, hxy, hx, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({x, u} : Finset (Fin n)) ⊆ T.neighborFinset y := by
        intro t ht; rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hxy.symm
        · rw [Finset.mem_singleton.mp ht']; exact hyu
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_pair hux.symm] at hcard

/-- A tree `T` on `Fin n` (`n >= 2`) is isomorphic to `pathGraph n` iff every vertex has
degree `<= 2`. -/
lemma isTree_path_iff_deg_le_two {n : ℕ} (hn : 2 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    Nonempty (T ≃g pathGraph n) ↔ ∀ v : Fin n, T.degree v ≤ 2 := by
  constructor
  · rintro ⟨e⟩ v
    rw [← e.degree_eq v, ← SimpleGraph.card_neighborFinset_eq_degree]
    set u := e v
    have hsub : (pathGraph n).neighborFinset u ⊆
        (Finset.univ.filter fun w : Fin n => w.1 + 1 = u.1 ∨ u.1 + 1 = w.1) := by
      intro w hw; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ w, ?_⟩
      rcases (SimpleGraph.mem_neighborFinset (pathGraph n) u w).mp hw with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hcard : (Finset.univ.filter fun w : Fin n => w.1 + 1 = u.1 ∨ u.1 + 1 = w.1).card ≤ 2 := by
      have hle : (Finset.univ.filter fun w : Fin n => w.1 + 1 = u.1 ∨ u.1 + 1 = w.1).card ≤
          (Finset.univ.filter fun w : Fin n => w.1 + 1 = u.1).card +
          (Finset.univ.filter fun w : Fin n => u.1 + 1 = w.1).card := by
        rw [Finset.filter_or]; exact Finset.card_union_le _ _
      have h1 : (Finset.univ.filter fun w : Fin n => w.1 + 1 = u.1).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
      have h2 : (Finset.univ.filter fun w : Fin n => u.1 + 1 = w.1).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
      omega
    exact le_trans (Finset.card_le_card hsub) hcard
  · intro hdeg
    classical
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, hiso | ⟨u₀, hu₀, huniq₀⟩⟩ := forest_exists_deg_le_one T hT.isAcyclic
    · exfalso
      have := one_le_degree_of_connected hn T hT.connected v₀
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
      rcases Finset.card_pos.mp this with ⟨w, hw⟩
      exact hiso w ((SimpleGraph.mem_neighborFinset T v₀ w).mp hw)
    · have hlen_bdd : ∀ (v : Fin n) (p : T.Walk v₀ v), p.IsPath → p.length ≤ n := fun v p hp => by
        have h1 : p.support.length = p.length + 1 := p.length_support
        have h2 : p.support.length ≤ n := by
          have := hp.support_nodup.length_le_card; rwa [Fintype.card_fin] at this
        omega
      let S : Finset ℕ := (Finset.range (n + 1)).filter
        (fun k => ∃ v : Fin n, ∃ p : T.Walk v₀ v, p.IsPath ∧ p.length = k)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.succ_pos _), v₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩⟩
      set kmax := S.max' hS_ne
      rcases (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2 with ⟨v₁, p, hp, hplen⟩
      change p.length = kmax at hplen
      have hkmax_pos : 1 ≤ kmax := by
        have h1 : 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), u₀, SimpleGraph.Walk.cons hu₀ SimpleGraph.Walk.nil,
           SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [T.ne_of_adj hu₀]), rfl⟩
        exact Finset.le_max' S 1 h1
      have hall : ∀ z : Fin n, z ∈ p.support := by
        intro z
        by_contra hz_not
        obtain ⟨w⟩ := hT.connected v₀ z
        have hex_cross : ∃ a b : Fin n, a ∈ p.support ∧ b ∉ p.support ∧ T.Adj a b := by
          have hwalk_cross : ∀ {u z' : Fin n} (q : T.Walk u z'),
              u ∈ p.support → z' ∉ p.support → ∃ a b : Fin n, a ∈ p.support ∧ b ∉ p.support ∧ T.Adj a b := by
            intro u z' q
            induction q with
            | nil => intro h1 h2; exact absurd h1 h2
            | @cons a b c hab q' ih =>
              intro ha hc
              by_cases hb : b ∈ p.support
              · exact ih hb hc
              · exact ⟨a, b, ha, hb, hab⟩
          exact hwalk_cross w (SimpleGraph.Walk.start_mem_support p) hz_not
        rcases hex_cross with ⟨a, b, ha_mem, hb_not, hab⟩
        by_cases hav1 : a = v₁
        · subst hav1
          let p' : T.Walk v₀ b := p.concat hab
          have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.concat hp hb_not hab
          have hlen' : p'.length = kmax + 1 := by simp [p', hplen]
          have hmem' : kmax + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := hlen_bdd b p' hp'; omega), b, p', hp', hlen'⟩
          have := Finset.le_max' S (kmax + 1) hmem'
          omega
        · by_cases hav0 : a = v₀
          · subst hav0
            cases hp_c : p with
            | nil => exact hav1 rfl
            | @cons _ w₁ _ hvw₁ q₁ =>
              have h1 : w₁ = u₀ := huniq₀ w₁ hvw₁
              have h2 : b = u₀ := huniq₀ b hab
              rw [hp_c] at hb_not
              rw [h2, ← h1] at hb_not
              exact hb_not (by simp)
          · obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha_mem
            have hi0 : 0 < i := by
              by_contra h0; have : i = 0 := by omega
              subst this; rw [SimpleGraph.Walk.getVert_zero] at hi_eq; exact hav0 hi_eq.symm
            have hilt : i < p.length := by
              by_contra hlt; have : i = p.length := by omega
              subst this; rw [SimpleGraph.Walk.getVert_length] at hi_eq; exact hav1 hi_eq.symm
            have hadj_prev : T.Adj a (p.getVert (i - 1)) := by
              have h := p.adj_getVert_succ (by omega : i - 1 < p.length)
              have h1 : i - 1 + 1 = i := by omega
              rw [h1, hi_eq] at h; exact h.symm
            have hadj_next : T.Adj a (p.getVert (i + 1)) := by
              have h := p.adj_getVert_succ hilt
              rwa [hi_eq] at h
            have hne_pn : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun hEq => by
              have h1 := hp.getVert_injOn (by omega : i - 1 ≤ p.length) (by omega : i + 1 ≤ p.length) hEq
              omega
            have hb_ne_prev : b ≠ p.getVert (i - 1) := fun h =>
              hb_not (h ▸ SimpleGraph.Walk.getVert_mem_support p (i - 1))
            have hb_ne_next : b ≠ p.getVert (i + 1) := fun h =>
              hb_not (h ▸ SimpleGraph.Walk.getVert_mem_support p (i + 1))
            have hsub : ({p.getVert (i - 1), p.getVert (i + 1), b} : Finset (Fin n)) ⊆ T.neighborFinset a := by
              intro t ht; rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact hadj_prev
              · exact hadj_next
              · exact hab
            have hcard3 : ({p.getVert (i - 1), p.getVert (i + 1), b} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair]
              · exact hb_ne_next.symm
              · simp [hne_pn, hb_ne_prev.symm]
            have hle := Finset.card_le_card hsub
            rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree] at hle
            have := hdeg a; omega
      have hlen_eq : p.length = n - 1 := by
        have h1 : p.support.length = p.length + 1 := p.length_support
        have h2 : p.support.toFinset = Finset.univ := by ext z; simp [hall z]
        have h3 : p.support.length = n := by
          rw [← List.toFinset_card_of_nodup hp.support_nodup, h2, Finset.card_fin]
        omega
      let hhom : pathGraph n →g T :=
        { toFun := fun i => p.getVert i.1
          map_rel' := by
            intro a b hab
            rcases hab with h | h
            · have ha : a.1 < p.length := by have := b.isLt; omega
              have := p.adj_getVert_succ ha
              rwa [h] at this
            · have hb : b.1 < p.length := by have := a.isLt; omega
              have := (p.adj_getVert_succ hb).symm
              rwa [h] at this }
      have hinj : Function.Injective hhom := by
        intro a b hab
        have := hp.getVert_injOn (by have := a.isLt; omega : a.1 ≤ p.length)
          (by have := b.isLt; omega : b.1 ≤ p.length) hab
        exact Fin.ext this
      have hm : (pathGraph n).edgeFinset.card = T.edgeFinset.card := by
        have h1 := (pathGraph_isTree (by omega : 0 < n)).card_edgeFinset
        have h2 := hT.card_edgeFinset
        omega
      exact ⟨(isoOfInjHomSameEdges hhom hinj hm).symm⟩

/-! ## Section 2: Star-Direction and Path-Direction 1-Step GTS Lemmas -/

/-- **Star-direction 1-step GTS**: Any tree `T` on `Fin n` (`n >= 3`) not isomorphic to
`starGraph n` admits a tree `T'` with `numLeaves T' = numLeaves T + 1`, `lapCoeff T' k <= lapCoeff T k`
for all `k < n`, and strictly `lapCoeff T' 2 < lapCoeff T 2`. -/
lemma exists_gts_step_to_star {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot : ¬Nonempty (T ≃g starGraph n)) :
    ∃ (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj),
      T'.IsTree ∧
      numLeaves T' = numLeaves T + 1 ∧
      (∀ k < n, lapCoeff T' k ≤ lapCoeff T k) ∧
      lapCoeff T' 2 < lapCoeff T 2 := by
  obtain ⟨x, y, hxy, hdx, hdy⟩ := exists_internal_edge_of_not_star hn T hT hnot
  have hxy_ne : x ≠ y := T.ne_of_adj hxy
  let B : BarePath T 1 :=
    { hr := le_refl 1
      p := ![x, y]
      hp_inj := fun a b h => by fin_cases a <;> fin_cases b <;> simp_all
      hp_adj := fun i => by fin_cases i; simpa using hxy
      hp_int := fun j hj0 hj1 => by omega }
  have hBx : B.x = x := rfl
  have hBy : B.y = y := rfl
  have hByp : B.yp = x := rfl
  let T' := B.gtsGraph
  have hT' : T'.IsTree := B.gtsGraph_isTree hT
  have hexA : ∃ wA, T.Adj B.x wA ∧ wA ≠ B.p ⟨1, by omega⟩ := by
    have hcard : 1 < (T.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨wA, hwA_mem, hwA_ne⟩ := Finset.exists_mem_ne hcard y
    exact ⟨wA, (SimpleGraph.mem_neighborFinset T x wA).mp hwA_mem, hwA_ne⟩
  have hexB : ∃ wB, T.Adj B.y wB ∧ wB ≠ B.yp := by
    have hcard : 1 < (T.neighborFinset y).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨wB, hwB_mem, hwB_ne⟩ := Finset.exists_mem_ne hcard x
    exact ⟨wB, (SimpleGraph.mem_neighborFinset T y wB).mp hwB_mem, hwB_ne⟩
  obtain ⟨hle, hlt2⟩ := B.lapCoeff_gts_le_and_two_lt hT
  have hdy' : T'.degree y = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T'.neighborFinset y = {x} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, B.gtsGraph_adj_iff hT, hBx, hBy, hByp]
      constructor
      · rintro (⟨hyz, hnot'⟩ | ⟨h1, _⟩ | ⟨rfl, h2, _⟩)
        · by_contra hzx; exact hnot' (Or.inl ⟨rfl, hzx⟩)
        · exact absurd h1 hxy_ne.symm
        · rfl
      · rintro rfl
        exact Or.inl ⟨hxy.symm, by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h rfl; exact hxy_ne h⟩
    rw [hnb, Finset.card_singleton]
  have hdx' : 2 ≤ T'.degree x := by
    rcases hexA with ⟨wA, hxwA, hwA_ne⟩
    rcases hexB with ⟨wB, hywB, hwB_ne⟩
    rw [hBx] at hxwA; rw [hBy] at hywB; rw [hByp] at hwB_ne
    have hprops := B.nbr_y_outside_props hT hywB hwB_ne
    have hwA_ne_wB : wA ≠ wB := fun h => hprops.2.2.1 (h ▸ hxwA)
    have hsub : ({wA, wB} : Finset (Fin n)) ⊆ T'.neighborFinset x := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset, B.gtsGraph_adj_iff hT, hBx, hBy, hByp]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · refine Or.inl ⟨hxwA, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hxy_ne h1
        · exact hwA_ne h1
      · rw [Finset.mem_singleton.mp hz']
        exact Or.inr (Or.inl ⟨rfl, hwB_ne, hywB⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hwA_ne_wB] at this
  have hdz' : ∀ z : Fin n, z ≠ x → z ≠ y → T'.degree z = T.degree z := by
    intro z hzx hzy
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hzy_adj : T.Adj y z
    · have hprops := B.nbr_y_outside_props hT hzy_adj hzx
      have hnb : T'.neighborFinset z = insert x ((T.neighborFinset z).erase y) := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset, B.gtsGraph_adj_iff hT, hBx, hBy, hByp]
        constructor
        · rintro (⟨hzw, hnot'⟩ | ⟨h1, _⟩ | ⟨rfl, _, _⟩)
          · right; refine ⟨fun h => hnot' (Or.inr ⟨h, hzx⟩), hzw⟩
          · exact absurd h1 hzx
          · left; rfl
        · rintro (rfl | ⟨hwy, hzw⟩)
          · exact Or.inr (Or.inr ⟨rfl, hzx, hzy_adj⟩)
          · exact Or.inl ⟨hzw, by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hzy h1; exact hwy h1⟩
      have hx_not : x ∉ (T.neighborFinset z).erase y := by
        intro hm; exact hprops.2.2.1 ((SimpleGraph.mem_neighborFinset T z x).mp (Finset.mem_erase.mp hm).2).symm
      have hy_mem : y ∈ T.neighborFinset z := (SimpleGraph.mem_neighborFinset T z y).mpr hzy_adj.symm
      rw [hnb, Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hy_mem]
      have hpos : 1 ≤ (T.neighborFinset z).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
      omega
    · have hnb : T'.neighborFinset z = T.neighborFinset z := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
          B.gtsGraph_adj_iff hT, hBx, hBy, hByp]
        constructor
        · rintro (⟨hzw, _⟩ | ⟨h1, _⟩ | ⟨_, _, hyz⟩)
          · exact hzw
          · exact absurd h1 hzx
          · exact absurd hyz hzy_adj
        · intro hzw
          refine Or.inl ⟨hzw, ?_⟩
          rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
          · exact hzy h1
          · exact hzy_adj hzw.symm
      rw [hnb]
  have hleaves : numLeaves T' = numLeaves T + 1 := by
    unfold numLeaves
    have hset : (Finset.univ.filter fun v : Fin n => T'.degree v = 1) =
        insert y (Finset.univ.filter fun v : Fin n => T.degree v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hvy : v = y
      · subst hvy; simp [hdy']
      · by_cases hvx : v = x
        · subst hvx; constructor <;> intro h <;> omega
        · rw [hdz' v hvx hvy]; simp [hvy]
    have hy_not : y ∉ (Finset.univ.filter fun v : Fin n => T.degree v = 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hset, Finset.card_insert_of_notMem hy_not]
  exact ⟨T', inferInstance, hT', hleaves, hle, hlt2 hexA hexB⟩

/-- Helper: any non-path tree on `Fin n` (`n >= 3`) contains a bare path `p : T.Walk x y`
of positive length `r >= 1` from a branching vertex `x` (`deg x >= 3`) to a leaf `y` (`deg y = 1`),
every internal vertex of which has degree `2`. -/
lemma exists_bare_path_branch_to_leaf {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot : ¬Nonempty (T ≃g pathGraph n)) :
    ∃ (x y : Fin n) (p : T.Walk x y),
      3 ≤ T.degree x ∧ T.degree y = 1 ∧ p.IsPath ∧ 1 ≤ p.length ∧
      (∀ j : ℕ, 0 < j → j < p.length → T.degree (p.getVert j) = 2) := by
  classical
  have hex3 : ∃ v : Fin n, 3 ≤ T.degree v := by
    by_contra h; push Not at h
    exact hnot ((isTree_path_iff_deg_le_two (by omega) T hT).mpr fun v => by have := h v; omega)
  have hex1 : ∃ v : Fin n, T.degree v = 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v, hiso | ⟨u, hu, huniq⟩⟩ := forest_exists_deg_le_one T hT.isAcyclic
    · exfalso
      have := one_le_degree_of_connected (by omega) T hT.connected v
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
      rcases Finset.card_pos.mp this with ⟨w, hw⟩
      exact hiso w ((SimpleGraph.mem_neighborFinset T v w).mp hw)
    · refine ⟨v, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : T.neighborFinset v = {u} := by
        ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨huniq w, fun h => h ▸ hu⟩
      rw [hnb, Finset.card_singleton]
  let S : Finset ℕ := (Finset.range (n + 1)).filter
    (fun k => ∃ x y : Fin n, 3 ≤ T.degree x ∧ T.degree y = 1 ∧ ∃ p : T.Walk x y, p.IsPath ∧ p.length = k)
  have hS_ne : S.Nonempty := by
    rcases hex3 with ⟨v₀, hv₀⟩; rcases hex1 with ⟨y₀, hy₀⟩
    obtain ⟨w⟩ := hT.connected v₀ y₀
    let p := w.toPath
    have hlen : p.1.length ≤ n := by
      have h1 : p.1.support.length = p.1.length + 1 := p.1.length_support
      have h2 : p.1.support.length ≤ n := by
        have := p.2.support_nodup.length_le_card; rwa [Fintype.card_fin] at this
      omega
    exact ⟨p.1.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), v₀, y₀, hv₀, hy₀, p.1, p.2, rfl⟩⟩
  set r := S.min' hS_ne
  rcases (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2 with ⟨x, y, hdx3, hdy1, p, hp, hplen⟩
  change p.length = r at hplen
  have hr_le : r ≤ n := by
    have := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).1
    rw [Finset.mem_range] at this; omega
  have hxy_ne : x ≠ y := fun h => by subst h; omega
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    have hlen0 : p.length = 0 := hplen.trans hr0
    cases p with
    | nil => exact hxy_ne rfl
    | cons _ _ => simp at hlen0
  refine ⟨x, y, p, hdx3, hdy1, hp, by omega, fun j hj0 hjr => ?_⟩
  have hle : T.degree (p.getVert j) ≤ 2 := by
    by_contra hge; push Not at hge
    let q := p.dropUntil (p.getVert j) (SimpleGraph.Walk.getVert_mem_support p j)
    let t := p.takeUntil (p.getVert j) (SimpleGraph.Walk.getVert_mem_support p j)
    have hq_path : q.IsPath := hp.dropUntil _
    have hspec : t.append q = p := SimpleGraph.Walk.take_spec p (SimpleGraph.Walk.getVert_mem_support p j)
    have hsum_len : t.length + q.length = r := by
      have h := congrArg SimpleGraph.Walk.length hspec
      rw [SimpleGraph.Walk.length_append, hplen] at h; exact h
    have htake_len : t.length = j := by
      have h1 := SimpleGraph.Walk.getVert_append t q t.length
      rw [ite_eq_right (lt_irrefl _), Nat.sub_self, SimpleGraph.Walk.getVert_zero] at h1
      have h2 := congrArg (fun w => w.getVert t.length) hspec
      have hget : p.getVert t.length = p.getVert j := h2.symm.trans h1
      exact hp.getVert_injOn (show t.length ≤ p.length by rw [hplen]; omega)
        (show j ≤ p.length by omega) hget
    have hq_len : q.length = r - j := by omega
    have hmem : r - j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), p.getVert j, y, hge, hdy1, q, hq_path, hq_len⟩
    have hmin := Finset.min'_le S (r - j) hmem
    omega
  have hge2 : 2 ≤ T.degree (p.getVert j) := by
    have hadj1 : T.Adj (p.getVert j) (p.getVert (j - 1)) := by
      have h := p.adj_getVert_succ (by omega : j - 1 < p.length)
      rw [show j - 1 + 1 = j by omega] at h; exact h.symm
    have hadj2 : T.Adj (p.getVert j) (p.getVert (j + 1)) := p.adj_getVert_succ (by omega)
    have hne12 : p.getVert (j - 1) ≠ p.getVert (j + 1) := fun hEq => by
      have := hp.getVert_injOn (by omega : j - 1 ≤ p.length) (by omega : j + 1 ≤ p.length) hEq
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({p.getVert (j - 1), p.getVert (j + 1)} : Finset (Fin n)) ⊆ T.neighborFinset (p.getVert j) := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hadj1
      · rw [Finset.mem_singleton.mp hz']; exact hadj2
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne12] at this
  omega

/-- **Path-direction 1-step reverse GTS**: Any tree `T` on `Fin n` (`n >= 3`) not isomorphic to
`pathGraph n` admits a tree `T_up` with `numLeaves T_up = numLeaves T - 1`, `lapCoeff T k <= lapCoeff T_up k`
for all `k < n`, and strictly `lapCoeff T 2 < lapCoeff T_up 2`. -/
lemma exists_reverse_gts_step_to_path {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot : ¬Nonempty (T ≃g pathGraph n)) :
    ∃ (T_up : SimpleGraph (Fin n)) (_ : DecidableRel T_up.Adj),
      T_up.IsTree ∧
      numLeaves T_up + 1 = numLeaves T ∧
      (∀ k < n, lapCoeff T k ≤ lapCoeff T_up k) ∧
      lapCoeff T 2 < lapCoeff T_up 2 := by
  classical
  obtain ⟨x, y, p, hdx3, hdy1, hp, hr1, hint_deg2⟩ := exists_bare_path_branch_to_leaf hn T hT hnot
  set r := p.length
  have hplen : p.length = r := rfl
  have hxy_ne : x ≠ y := fun h => by subst h; omega
  set x1 := p.getVert 1
  have hxx1 : T.Adj x x1 := by
    have := p.adj_getVert_succ (by omega : 0 < p.length)
    simpa [x1] using this
  have hcard_er1 : 2 ≤ ((T.neighborFinset x).erase x1).card := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T x x1).mpr hxx1),
      SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨w, hw_er1⟩ := Finset.card_pos.mp (by omega : 0 < ((T.neighborFinset x).erase x1).card)
  have hwx1 : w ≠ x1 := (Finset.mem_erase.mp hw_er1).1
  have hxw : T.Adj x w := (SimpleGraph.mem_neighborFinset T x w).mp (Finset.mem_erase.mp hw_er1).2
  have hcard_er2 : 1 ≤ (((T.neighborFinset x).erase x1).erase w).card := by
    rw [Finset.card_erase_of_mem hw_er1]; omega
  obtain ⟨w₀, hw₀_er2⟩ := Finset.card_pos.mp (by omega : 0 < (((T.neighborFinset x).erase x1).erase w).card)
  have hw₀_ne_w : w₀ ≠ w := (Finset.mem_erase.mp hw₀_er2).1
  have hw₀_ne_x1 : w₀ ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₀_er2).2).1
  have hxw₀ : T.Adj x w₀ := (SimpleGraph.mem_neighborFinset T x w₀).mp
    (Finset.mem_erase.mp (Finset.mem_erase.mp hw₀_er2).2).2
  have hw_not_p : ∀ j : ℕ, j ≤ r → w ≠ p.getVert j := by
    intro j hj hEq
    by_cases hj0 : j = 0
    · subst hj0; rw [SimpleGraph.Walk.getVert_zero] at hEq; exact T.ne_of_adj hxw hEq.symm
    · by_cases hj1 : j = 1
      · subst hj1; exact hwx1 hEq
      · have hxw_j : T.Adj x (p.getVert j) := hEq ▸ hxw
        let t := p.takeUntil (p.getVert j) (SimpleGraph.Walk.getVert_mem_support p j)
        have ht_path : t.IsPath := hp.takeUntil _
        have hnot_e : s(p.getVert j, x) ∉ t.edges := by
          intro hm
          have hmp := SimpleGraph.Walk.edges_takeUntil_subset_edges p _ hm
          cases hp_c : p with
          | nil => rw [hp_c] at hplen; simp at hplen; omega
          | @cons _ b _ hxb q' =>
            have hb : b = x1 := by dsimp [x1]; rw [hp_c]; simp
            rw [hp_c, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmp
            rcases hmp with h1 | h2
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨h1a, _⟩ | ⟨h2a, _⟩
              · rw [← hp_c] at h1a; exact T.ne_of_adj hxw_j h1a.symm
              · rw [← hp_c, hb] at h2a; exact hwx1 (hEq.trans h2a)
            · have hx_q' : x ∈ q'.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by rwa [Sym2.eq_swap] at h2)
              have hp_p := hp; rw [hp_c, SimpleGraph.Walk.cons_isPath_iff] at hp_p
              exact hp_p.2 hx_q'
        have hcyc : (SimpleGraph.Walk.cons hxw_j.symm t).IsCycle := by
          rw [SimpleGraph.Walk.cons_isCycle_iff]; exact ⟨ht_path, hnot_e⟩
        exact hT.isAcyclic _ hcyc
  have hy_get : p.getVert r = y := by rw [← hplen, SimpleGraph.Walk.getVert_length]
  have hwy : w ≠ y := by rw [← hy_get]; exact hw_not_p r (le_refl r)
  have hnot_yw : ¬T.Adj y w := by
    intro hyw
    set yp := p.getVert (r - 1)
    have hyyp : T.Adj y yp := by
      have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
      rw [show r - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h; exact h.symm
    have hnb : (T.neighborFinset y).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdy1]
    have hweq := Finset.card_le_one.mp (le_of_eq hnb)
      w ((SimpleGraph.mem_neighborFinset T y w).mpr hyw)
      yp ((SimpleGraph.mem_neighborFinset T y yp).mpr hyyp)
    exact hw_not_p (r - 1) (by omega) hweq
  let T_up : SimpleGraph (Fin n) :=
    { Adj := fun a b =>
        (a = y ∧ b = w) ∨ (a = w ∧ b = y) ∨
        (T.Adj a b ∧ ¬((a = x ∧ b = w) ∨ (a = w ∧ b = x)))
      symm := ⟨fun _ _ h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨h1.symm, fun h => h2 (h.elim (fun ⟨u, v⟩ => Or.inr ⟨v, u⟩)
            (fun ⟨u, v⟩ => Or.inl ⟨v, u⟩))⟩)⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨haa, _⟩
        · exact hwy h2.symm
        · exact hwy h2
        · exact T.loopless.irrefl a haa⟩ }
  let _ : DecidableRel T_up.Adj := fun a b => by dsimp [T_up]; infer_instance
  have hp_adj_up : ∀ i : Fin r, T_up.Adj (p.getVert i.1) (p.getVert (i.1 + 1)) := by
    intro i
    refine Or.inr (Or.inr ⟨p.adj_getVert_succ (by have := i.isLt; omega), ?_⟩)
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hw_not_p (i.1 + 1) (by have := i.isLt; omega) h2.symm
    · exact hw_not_p i.1 (by have := i.isLt; omega) h1.symm
  have hreach_xy_up : T_up.Reachable x y := by
    have hwalk : ∀ k : ℕ, k ≤ r → T_up.Reachable x (p.getVert k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih => exact (ih (by omega)).trans (hp_adj_up ⟨k, by omega⟩).reachable
    rw [← hy_get]; exact hwalk r (le_refl r)
  have hconn_up : T_up.Connected := by
    have : Nonempty (Fin n) := ⟨x⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨q⟩ := hT.connected u v
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases h1 : a = x ∧ b = w
      · rcases h1 with ⟨ha, hb⟩; rw [ha, hb]
        have hyw_up : T_up.Adj y w := Or.inl ⟨rfl, rfl⟩
        exact hreach_xy_up.trans hyw_up.reachable
      · by_cases h2 : a = w ∧ b = x
        · rcases h2 with ⟨ha, hb⟩; rw [ha, hb]
          have hwy_up : T_up.Adj w y := Or.inr (Or.inl ⟨rfl, rfl⟩)
          exact hwy_up.reachable.trans hreach_xy_up.symm
        · have hab_up : T_up.Adj a b := Or.inr (Or.inr ⟨hab, fun h => h.elim h1 h2⟩)
          exact hab_up.reachable
  have hedge_up : T_up.edgeFinset = insert s(y, w) (T.edgeFinset.erase s(x, w)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        Finset.mem_erase, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.eq_iff,
        ne_eq, Sym2.eq_iff]
      change ((a = y ∧ b = w) ∨ (a = w ∧ b = y) ∨
        (T.Adj a b ∧ ¬((a = x ∧ b = w) ∨ (a = w ∧ b = x)))) ↔ _
      constructor
      · rintro (h | h | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h2, h1⟩
      · rintro ((h | h) | ⟨h2, h1⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hcard_up : T_up.edgeFinset.card = T.edgeFinset.card := by
    have hnot_mem : s(y, w) ∉ T.edgeFinset.erase s(x, w) := by
      intro hm; exact hnot_yw (SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp hm).2)
    have hmem_xw : s(x, w) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxw
    rw [hedge_up, Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_of_mem hmem_xw]
    have hpos : 1 ≤ T.edgeFinset.card := Finset.card_pos.mpr ⟨s(x, w), hmem_xw⟩
    omega
  have hT_up : T_up.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn_up, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    change T_up.edgeFinset.card + 1 = Fintype.card (Fin n)
    rw [hcard_up]; exact hT.card_edgeFinset
  let B : BarePath T_up r :=
    { hr := hr1
      p := fun j => p.getVert j.1
      hp_inj := fun a b h => Fin.ext (hp.getVert_injOn
        (Set.mem_Iic.mpr (by have := a.isLt; omega))
        (Set.mem_Iic.mpr (by have := b.isLt; omega)) h)
      hp_adj := hp_adj_up
      hp_int := fun j hj0 hjr z hz => by
        have hj_ne_x : p.getVert j.1 ≠ x := fun h => by
          have : p.getVert j.1 = p.getVert 0 := by simpa using h
          have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) this; omega
        have hj_ne_y : p.getVert j.1 ≠ y := fun h => by
          have : p.getVert j.1 = p.getVert r := h.trans hy_get.symm
          have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) this; omega
        have hj_ne_w : p.getVert j.1 ≠ w := (hw_not_p j.1 (by omega)).symm
        have hzT : T.Adj (p.getVert j.1) z := by
          rcases hz with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hj_ne_y
          · exact absurd h1 hj_ne_w
          · exact h1
        have hdeg2 := hint_deg2 j.1 hj0 hjr
        have hadj1 : T.Adj (p.getVert j.1) (p.getVert (j.1 - 1)) := by
          have h := p.adj_getVert_succ (by omega : j.1 - 1 < p.length)
          rw [show j.1 - 1 + 1 = j.1 by omega] at h; exact h.symm
        have hadj2 : T.Adj (p.getVert j.1) (p.getVert (j.1 + 1)) := p.adj_getVert_succ (by omega)
        have hne12 : p.getVert (j.1 - 1) ≠ p.getVert (j.1 + 1) := fun hEq => by
          have := hp.getVert_injOn (by omega : j.1 - 1 ≤ p.length) (by omega : j.1 + 1 ≤ p.length) hEq; omega
        have hnb_eq : T.neighborFinset (p.getVert j.1) = {p.getVert (j.1 - 1), p.getVert (j.1 + 1)} := by
          apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro t ht; rw [SimpleGraph.mem_neighborFinset]
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact hadj1
            · rw [Finset.mem_singleton.mp ht']; exact hadj2
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne12]
        have hz_mem : z ∈ ({p.getVert (j.1 - 1), p.getVert (j.1 + 1)} : Finset (Fin n)) := by
          rw [← hnb_eq, SimpleGraph.mem_neighborFinset]; exact hzT
        simpa using hz_mem }
  have hBx : B.x = x := by simp [BarePath.x, B]
  have hBy : B.y = y := hy_get
  have hByp : B.yp = p.getVert (r - 1) := rfl
  have hy_uniq_T : ∀ z : Fin n, T.Adj y z → z = B.yp := by
    intro z hyz
    have hyyp : T.Adj y B.yp := by
      have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
      rw [show r - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h; exact h.symm
    have hnb : (T.neighborFinset y).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdy1]
    exact Finset.card_le_one.mp (le_of_eq hnb)
      z ((SimpleGraph.mem_neighborFinset T y z).mpr hyz)
      B.yp ((SimpleGraph.mem_neighborFinset T y B.yp).mpr hyyp)
  have hy_up_iff : ∀ z : Fin n, z ≠ B.yp → (T_up.Adj B.y z ↔ z = w) := by
    intro z hzp
    rw [hBy]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨hyz, _⟩)
      · rfl
      · exact absurd h1 hwy.symm
      · exact absurd (hy_uniq_T z hyz) hzp
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  have hgts_eq : B.gtsGraph = T := by
    ext a b
    rw [B.gtsGraph_adj_iff hT_up]
    constructor
    · rintro (⟨hab_up, hnot_y⟩ | ⟨hax, hbp, hyb⟩ | ⟨hbx, hap, hya⟩)
      · rcases hab_up with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨habT, _⟩
        · exact absurd (Or.inl ⟨ha.trans hBy.symm, hb.symm ▸ hw_not_p (r - 1) (by omega)⟩) hnot_y
        · exact absurd (Or.inr ⟨hb.trans hBy.symm, ha.symm ▸ hw_not_p (r - 1) (by omega)⟩) hnot_y
        · exact habT
      · rw [hax, hBx, (hy_up_iff b hbp).mp hyb]; exact hxw
      · rw [hbx, hBx, (hy_up_iff a hap).mp hya]; exact hxw.symm
    · intro habT
      by_cases h1 : a = x ∧ b = w
      · rcases h1 with ⟨ha, hb⟩; rw [ha, hb]
        exact Or.inr (Or.inl ⟨hBx.symm, hw_not_p (r - 1) (by omega),
          (hy_up_iff w (hw_not_p (r - 1) (by omega))).mpr rfl⟩)
      · by_cases h2 : a = w ∧ b = x
        · rcases h2 with ⟨ha, hb⟩; rw [ha, hb]
          exact Or.inr (Or.inr ⟨hBx.symm, hw_not_p (r - 1) (by omega),
            (hy_up_iff w (hw_not_p (r - 1) (by omega))).mpr rfl⟩)
        · refine Or.inl ⟨Or.inr (Or.inr ⟨habT, fun h => h.elim h1 h2⟩), ?_⟩
          rintro (⟨hay, hbp⟩ | ⟨hby, hap⟩)
          · rw [hay, hBy] at habT; exact hbp (hy_uniq_T b habT)
          · rw [hby, hBy] at habT; exact hap (hy_uniq_T a habT.symm)
  have hdy_up : T_up.degree y = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T_up.neighborFinset y = {B.yp, w} := by
      ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      by_cases hzp : z = B.yp
      · subst hzp
        have hyyp : T.Adj y B.yp := by
          have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
          rw [show r - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h; exact h.symm
        exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr (Or.inr ⟨hyyp, by
          rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hxy_ne h1.symm; exact hwy h1.symm⟩)⟩
      · rw [← hBy, hy_up_iff z hzp]; simp [hzp]
    rw [hnb, hByp, Finset.card_pair (hw_not_p (r - 1) (by omega)).symm]
  have hdx_up : 2 ≤ T_up.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({x1, w₀} : Finset (Fin n)) ⊆ T_up.neighborFinset x := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Or.inr (Or.inr ⟨hxx1, by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hwx1 h2.symm; exact T.ne_of_adj hxw h1⟩)
      · rw [Finset.mem_singleton.mp hz']
        exact Or.inr (Or.inr ⟨hxw₀, by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hw₀_ne_w h2; exact T.ne_of_adj hxw h1⟩)
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hw₀_ne_x1.symm] at this
  have hdz_up : ∀ z : Fin n, z ≠ x → z ≠ y → T_up.degree z = T.degree z := by
    intro z hzx hzy
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hzw : z = w
    · have hnb : T_up.neighborFinset z = insert y ((T.neighborFinset z).erase x) := by
        ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset]
        dsimp [T_up]; rw [hzw]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨hwu, hnot'⟩)
          · exact absurd h1 hwy
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => hnot' (Or.inr ⟨rfl, h⟩), hwu⟩
        · rintro (rfl | ⟨hux, hwu⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨hwu, by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact T.ne_of_adj hxw h1.symm; exact hux h2⟩)
      have hy_not : y ∉ (T.neighborFinset z).erase x := fun hm =>
        hnot_yw (hzw ▸ ((SimpleGraph.mem_neighborFinset T z y).mp (Finset.mem_erase.mp hm).2).symm)
      have hx_mem : x ∈ T.neighborFinset z := (SimpleGraph.mem_neighborFinset T z x).mpr (hzw ▸ hxw.symm)
      rw [hnb, Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx_mem]
      have hpos : 1 ≤ (T.neighborFinset z).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
      omega
    · have hnb : T_up.neighborFinset z = T.neighborFinset z := by
        ext u; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        dsimp [T_up]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hzu, _⟩)
          · exact absurd h1 hzy
          · exact absurd h1 hzw
          · exact hzu
        · intro hzu
          exact Or.inr (Or.inr ⟨hzu, by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hzx h1; exact hzw h1⟩)
      rw [hnb]
  have hleaves : numLeaves T_up + 1 = numLeaves T := by
    unfold numLeaves
    have hset : (Finset.univ.filter fun v : Fin n => T.degree v = 1) =
        insert y (Finset.univ.filter fun v : Fin n => T_up.degree v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hvy : v = y
      · subst hvy; simp [hdy1]
      · by_cases hvx : v = x
        · subst hvx; constructor <;> intro h <;> omega
        · rw [hdz_up v hvx hvy]; simp [hvy]
    have hy_not : y ∉ (Finset.univ.filter fun v : Fin n => T_up.degree v = 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hset, Finset.card_insert_of_notMem hy_not]
  obtain ⟨hle, hlt2⟩ := B.lapCoeff_gts_le_and_two_lt hT_up
  have hexA_up : ∃ uA, T_up.Adj B.x uA ∧ uA ≠ B.p ⟨1, by omega⟩ := by
    refine ⟨w₀, ?_, hw₀_ne_x1⟩
    rw [hBx]
    exact Or.inr (Or.inr ⟨hxw₀, by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hw₀_ne_w h2; exact T.ne_of_adj hxw h1⟩)
  have hexB_up : ∃ uB, T_up.Adj B.y uB ∧ uB ≠ B.yp :=
    ⟨w, (hy_up_iff w (hw_not_p (r - 1) (by omega))).mpr rfl, hw_not_p (r - 1) (by omega)⟩
  have hle' : ∀ k < n, lapCoeff T k ≤ lapCoeff T_up k := by
    intro k hk; have h := hle k hk
    have heq : lapCoeff B.gtsGraph k = lapCoeff T k := by
      have : B.gtsGraph ≃g T := { toEquiv := Equiv.refl _, map_rel_iff' := by rw [hgts_eq]; intro _ _; rfl }
      exact lapCoeff_eq_of_iso this k
    linarith
  have hlt2' : lapCoeff T 2 < lapCoeff T_up 2 := by
    have h := hlt2 hexA_up hexB_up
    have heq : lapCoeff B.gtsGraph 2 = lapCoeff T 2 := by
      have : B.gtsGraph ≃g T := { toEquiv := Equiv.refl _, map_rel_iff' := by rw [hgts_eq]; intro _ _; rfl }
      exact lapCoeff_eq_of_iso this 2
    linarith
  exact ⟨T_up, inferInstance, hT_up, hleaves, hle', hlt2'⟩

/-! ## Section 3: Induction to Star & Path and Complete Conjecture 1.3 on `(0, 2]` -/

/-- **Extremal Laplacian Coefficients for Trees**:
For every `n >= 3` and every tree `T` on `Fin n`:
1. `lapCoeff (starGraph n) k <= lapCoeff T k` for all `k < n`, with strict inequality at `k = 2`
   whenever `¬Nonempty (T ≃g starGraph n)`.
2. `lapCoeff T k <= lapCoeff (pathGraph n) k` for all `k < n`, with strict inequality at `k = 2`
   whenever `¬Nonempty (T ≃g pathGraph n)`. -/
theorem lapCoeff_tree_extremal {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    ((∀ k < n, lapCoeff (starGraph n) k ≤ lapCoeff T k) ∧
     (¬Nonempty (T ≃g starGraph n) → lapCoeff (starGraph n) 2 < lapCoeff T 2)) ∧
    ((∀ k < n, lapCoeff T k ≤ lapCoeff (pathGraph n) k) ∧
     (¬Nonempty (T ≃g pathGraph n) → lapCoeff T 2 < lapCoeff (pathGraph n) 2)) := by
  constructor
  · have hstar : ∀ (d : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → n - numLeaves T = d →
        (∀ k < n, lapCoeff (starGraph n) k ≤ lapCoeff T k) ∧
        (¬Nonempty (T ≃g starGraph n) → lapCoeff (starGraph n) 2 < lapCoeff T 2) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro T _ hT hd
        by_cases hiso : Nonempty (T ≃g starGraph n)
        · rcases hiso with ⟨e⟩
          exact ⟨fun k _ => le_of_eq (lapCoeff_eq_of_iso e.symm k), fun h => absurd ⟨e⟩ h⟩
        · obtain ⟨T', _, hT', hlv', hle', hlt2'⟩ := exists_gts_step_to_star hn T hT hiso
          have hlv_le : numLeaves T' ≤ n := by
            unfold numLeaves
            calc (Finset.univ.filter fun v : Fin n => T'.degree v = 1).card
                ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := Finset.card_fin n
          have hd' : n - numLeaves T' < d := by omega
          obtain ⟨hle_S, _⟩ := ih (n - numLeaves T') hd' T' hT' rfl
          exact ⟨fun k hk => le_trans (hle_S k hk) (hle' k hk),
                 fun _ => lt_of_le_of_lt (hle_S 2 (by omega)) hlt2'⟩
    exact hstar (n - numLeaves T) T hT rfl
  · have hpath : ∀ (l : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → numLeaves T = l →
        (∀ k < n, lapCoeff T k ≤ lapCoeff (pathGraph n) k) ∧
        (¬Nonempty (T ≃g pathGraph n) → lapCoeff T 2 < lapCoeff (pathGraph n) 2) := by
      intro l
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        intro T _ hT hl
        by_cases hiso : Nonempty (T ≃g pathGraph n)
        · rcases hiso with ⟨e⟩
          exact ⟨fun k _ => le_of_eq (lapCoeff_eq_of_iso e k), fun h => absurd ⟨e⟩ h⟩
        · obtain ⟨T_up, _, hT_up, hlv_up, hle_up, hlt2_up⟩ := exists_reverse_gts_step_to_path hn T hT hiso
          have hl' : numLeaves T_up < l := by omega
          obtain ⟨hle_P, _⟩ := ih (numLeaves T_up) hl' T_up hT_up rfl
          exact ⟨fun k hk => le_trans (hle_up k hk) (hle_P k hk),
                 fun _ => lt_of_lt_of_le hlt2_up (hle_P 2 (by omega))⟩
    exact hpath (numLeaves T) T hT rfl

/-- **Dairyko et al. (2017) Conjecture 1.3 on `(0, 2]` (Full Resolution)**:
For every `n >= 3`, every tree `T` on `Fin n`, and every `alpha in (0, 2]`:
1. `graphRenyiEntropy alpha (starGraph n) <= graphRenyiEntropy alpha T`, with strict inequality
   iff `¬Nonempty (T ≃g starGraph n)`.
2. `graphRenyiEntropy alpha T <= graphRenyiEntropy alpha (pathGraph n)`, with strict inequality
   iff `¬Nonempty (T ≃g pathGraph n)`. -/
theorem conjecture1_3_trees_le_two {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    (graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α T ∧
      (graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
    (graphRenyiEntropy α T ≤ graphRenyiEntropy α (pathGraph n) ∧
      (graphRenyiEntropy α T < graphRenyiEntropy α (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n))) := by
  obtain ⟨⟨hleS, hlt2S⟩, ⟨hleP, hlt2P⟩⟩ := lapCoeff_tree_extremal hn T hT
  have hmS : (starGraph n).edgeFinset.card = T.edgeFinset.card := by
    have h1 := (starGraph_isTree (by omega : 0 < n)).card_edgeFinset
    have h2 := hT.card_edgeFinset; omega
  have hmP : T.edgeFinset.card = (pathGraph n).edgeFinset.card := by
    have h1 := hT.card_edgeFinset
    have h2 := (pathGraph_isTree (by omega : 0 < n)).card_edgeFinset; omega
  constructor
  · by_cases hiso : Nonempty (T ≃g starGraph n)
    · rcases hiso with ⟨e⟩
      have heq := graphRenyiEntropy_eq_of_iso α e.symm
      exact ⟨le_of_eq heq, ⟨fun h => absurd heq (ne_of_lt h), fun h => absurd ⟨e⟩ h⟩⟩
    · have h2 := hlt2S hiso
      have hthm := theorem1_laplacian_coeff_stieltjes (by omega) (starGraph n) T
        (starGraph_connected (by omega)) hT.connected hmS hleS ⟨2, by omega, h2⟩
      have hlt : graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α T := by
        rcases lt_or_eq_of_le hα2 with hα_lt | rfl
        · exact hthm.1 α hα0 hα_lt
        · exact hthm.2.2.mpr h2
      exact ⟨le_of_lt hlt, ⟨fun _ => hiso, fun _ => hlt⟩⟩
  · by_cases hiso : Nonempty (T ≃g pathGraph n)
    · rcases hiso with ⟨e⟩
      have heq := graphRenyiEntropy_eq_of_iso α e
      exact ⟨le_of_eq heq, ⟨fun h => absurd heq (ne_of_lt h), fun h => absurd ⟨e⟩ h⟩⟩
    · have h2 := hlt2P hiso
      have hthm := theorem1_laplacian_coeff_stieltjes (by omega) T (pathGraph n)
        hT.connected (pathGraph_connected (by omega)) hmP hleP ⟨2, by omega, h2⟩
      have hlt : graphRenyiEntropy α T < graphRenyiEntropy α (pathGraph n) := by
        rcases lt_or_eq_of_le hα2 with hα_lt | rfl
        · exact hthm.1 α hα0 hα_lt
        · exact hthm.2.2.mpr h2
      exact ⟨le_of_lt hlt, ⟨fun _ => hiso, fun _ => hlt⟩⟩

/-- **Von Neumann Entropy (`alpha = 1`) Extremality on Trees**:
`graphVNEntropy (starGraph n) <= graphVNEntropy T <= graphVNEntropy (pathGraph n)`
with strict inequality iff non-isomorphic. -/
theorem conjecture1_3_trees_vn {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    (graphVNEntropy (starGraph n) ≤ graphVNEntropy T ∧
      (graphVNEntropy (starGraph n) < graphVNEntropy T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
    (graphVNEntropy T ≤ graphVNEntropy (pathGraph n) ∧
      (graphVNEntropy T < graphVNEntropy (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n))) := by
  have h1 : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      graphRenyiEntropy 1 H = graphVNEntropy H := fun H _ => by
    unfold graphRenyiEntropy graphVNEntropy; exact renyiEntropy_one _
  have h := conjecture1_3_trees_le_two hn T hT zero_lt_one (by norm_num)
  simpa [h1] using h

/-! ## Section 4: Min-Entropy (`alpha = ∞`) Extremality on Trees (`mu_1(P_n) < 4 <= Delta(T) + 1 <= mu_1(T)`) -/

/-- Elementary quadratic form identity for the combinatorial Laplacian:
`2 * (x ⬝ᵥ L(G) *ᵥ x) = ∑ u, ∑ w, if G.Adj u w then (x u - x w)^2 else 0`. -/
lemma two_mul_quad_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) :
    2 * dotProduct x (G.lapMatrix ℝ *ᵥ x) =
      ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w then (x u - x w) ^ 2 else 0 := by
  have h1 : ∀ u w : Fin n, (if G.Adj u w then (x u - x w) ^ 2 else 0) =
      (if G.Adj u w then (x u) ^ 2 else 0) + (if G.Adj u w then (x w) ^ 2 else 0) -
      2 * (if G.Adj u w then x u * x w else 0) := fun u w => by
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdeg_l : ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then (x u) ^ 2 else 0) =
      ∑ u : Fin n, (G.degree u : ℝ) * (x u) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hf : Finset.univ.filter (fun w => G.Adj u w) = G.neighborFinset u := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hf]
  have hdeg_r : ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then (x w) ^ 2 else 0) =
      ∑ w : Fin n, (G.degree w : ℝ) * (x w) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hf : Finset.univ.filter (fun u => G.Adj u w) = G.neighborFinset w := by
      ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    rw [hf]
  have hadj_sum : ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then x u * x w else 0) =
      dotProduct x (G.adjMatrix ℝ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hL_quad : dotProduct x (G.lapMatrix ℝ *ᵥ x) =
      (∑ u : Fin n, (G.degree u : ℝ) * (x u) ^ 2) - dotProduct x (G.adjMatrix ℝ *ᵥ x) := by
    simp only [SimpleGraph.lapMatrix, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hdeg_l, hdeg_r, hadj_sum, hL_quad]
  ring

/-- **Grone-Merris Spectral Lower Bound**: For any simple graph `G` on `Fin n` and any vertex `v`
with `1 <= G.degree v`, the largest Laplacian eigenvalue satisfies `(G.degree v : ℝ) + 1 <= lapEig G 0`. -/
lemma grone_merris_deg_add_one {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (hd : 1 ≤ G.degree v) :
    (G.degree v : ℝ) + 1 ≤ lapEig G ⟨0, hn⟩ := by
  set d : ℝ := (G.degree v : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hd
  let x : Fin n → ℝ := fun u => if u = v then d else if G.Adj v u then -1 else 0
  have hnorm : dotProduct x x = d * (d + 1) := by
    simp only [dotProduct, x]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    have hrest : ∑ u ∈ Finset.univ.erase v,
        (if u = v then d else if G.Adj v u then (-1 : ℝ) else 0) *
        (if u = v then d else if G.Adj v u then (-1 : ℝ) else 0) = d := by
      have h1 : ∀ u ∈ Finset.univ.erase v,
          (if u = v then d else if G.Adj v u then (-1 : ℝ) else 0) *
          (if u = v then d else if G.Adj v u then (-1 : ℝ) else 0) =
          if u ∈ G.neighborFinset v then (1 : ℝ) else 0 := fun u hu => by
        have hne : u ≠ v := (Finset.mem_erase.mp hu).1
        rw [ite_eq_right hne]
        by_cases hadj : G.Adj v u <;> simp [hadj, SimpleGraph.mem_neighborFinset]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hfilt : (Finset.univ.erase v).filter (fun u => u ∈ G.neighborFinset v) = G.neighborFinset v := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hrest]; ring
  have hquad_ge : d * (d + 1) ^ 2 ≤ dotProduct x (G.lapMatrix ℝ *ᵥ x) := by
    have h2 := two_mul_quad_lapMatrix G x
    have hge2 : 2 * (d * (d + 1) ^ 2) ≤
        ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w then (x u - x w) ^ 2 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hrow_v : ∑ w : Fin n, (if G.Adj v w then (x v - x w) ^ 2 else 0) = d * (d + 1) ^ 2 := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun w => G.Adj v w) = G.neighborFinset v := by
          ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [hfilt]
        have hterm : ∀ w ∈ G.neighborFinset v, (x v - x w) ^ 2 = (d + 1) ^ 2 := fun w hw => by
          have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
          have hne : w ≠ v := (G.ne_of_adj hadj).symm
          simp only [x, ↓reduceIte, ite_eq_right hne, ite_eq_left hadj]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          SimpleGraph.card_neighborFinset_eq_degree]
      have hcol_v : d * (d + 1) ^ 2 ≤
          ∑ u ∈ Finset.univ.erase v, ∑ w : Fin n, if G.Adj u w then (x u - x w) ^ 2 else 0 := by
        calc d * (d + 1) ^ 2
            = ∑ u ∈ Finset.univ.erase v, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ.erase v).filter (fun u => G.Adj u v) = G.neighborFinset v := by
                ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                  SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
                exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
              rw [hfilt]
              have hterm : ∀ u ∈ G.neighborFinset v, (x u - x v) ^ 2 = (d + 1) ^ 2 := fun u hu => by
                have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
                have hne : u ≠ v := (G.ne_of_adj hadj).symm
                simp only [x, ↓reduceIte, ite_eq_right hne, ite_eq_left hadj]; ring
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
                SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ ∑ u ∈ Finset.univ.erase v, ∑ w : Fin n, if G.Adj u w then (x u - x w) ^ 2 else 0 := by
              refine Finset.sum_le_sum fun u _ => ?_
              exact Finset.single_le_sum (f := fun w => if G.Adj u w then (x u - x w) ^ 2 else 0)
                (fun w _ => by split_ifs <;> [exact sq_nonneg _; exact le_refl 0]) (Finset.mem_univ v)
      linarith
    linarith
  have hray : dotProduct x (G.lapMatrix ℝ *ᵥ x) ≤ lapEig G ⟨0, hn⟩ * dotProduct x x := by
    set hL := G.isHermitian_lapMatrix (R := ℝ)
    set U : Matrix (Fin n) (Fin n) ℝ := (hL.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
    have hUt_eq : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
    have hL_eq : G.lapMatrix ℝ = U * Matrix.diagonal hL.eigenvalues * Uᵀ := by
      rw [← hUt_eq]
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hL.spectral_theorem
    let c := Uᵀ *ᵥ x
    have hcc : dotProduct c c = dotProduct x x := by
      dsimp only [c]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        ← hUt_eq, hUUstar, Matrix.one_mulVec]
    have hquad : dotProduct x (G.lapMatrix ℝ *ᵥ x) = ∑ i : Fin n, hL.eigenvalues i * (c i) ^ 2 := by
      conv_lhs => rw [hL_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [c, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hle_eig : ∀ i : Fin n, hL.eigenvalues i ≤ lapEig G ⟨0, hn⟩ := fun i => by
      have h := lapEig_eq_eigenvalues_comp G ((lapEigEquiv n).symm i)
      rw [Equiv.apply_symm_apply] at h
      rw [← h]
      exact (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [hquad, ← hcc]
    calc ∑ i : Fin n, hL.eigenvalues i * (c i) ^ 2
        ≤ ∑ i : Fin n, lapEig G ⟨0, hn⟩ * (c i) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle_eig i) (sq_nonneg _)
      _ = lapEig G ⟨0, hn⟩ * dotProduct c c := by
          rw [← Finset.mul_sum]; congr 1; simp [dotProduct, sq]
  have hprod_pos : 0 < d * (d + 1) := mul_pos hd_pos (by linarith)
  rw [hnorm] at hray
  nlinarith

/-- Strict spectral upper bound for the path graph: `lapEig (pathGraph n) 0 < 4` for `n >= 1`. -/
lemma lapEig_pathGraph_lt_four {n : ℕ} (hn : 1 ≤ n) :
    lapEig (pathGraph n) ⟨0, hn⟩ < 4 := by
  set G := pathGraph n
  set hL := G.isHermitian_lapMatrix (R := ℝ)
  set j₀ := lapEigEquiv n ⟨0, hn⟩
  have heig : hL.eigenvalues j₀ = lapEig G ⟨0, hn⟩ := (lapEig_eq_eigenvalues_comp G ⟨0, hn⟩).symm
  let x : Fin n → ℝ := ⇑(hL.eigenvectorBasis j₀)
  have hnorm1 : dotProduct x x = 1 := by
    have h := hL.eigenvectorBasis.orthonormal.1 j₀
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [x, dotProduct, sq, Real.norm_eq_abs, sq_abs] using h
  have hLx : G.lapMatrix ℝ *ᵥ x = lapEig G ⟨0, hn⟩ • x := by
    rw [← heig]; exact hL.mulVec_eigenvectorBasis j₀
  have hquad : dotProduct x (G.lapMatrix ℝ *ᵥ x) = lapEig G ⟨0, hn⟩ := by
    rw [hLx, dotProduct_smul, smul_eq_mul, hnorm1, mul_one]
  have hquad_path : dotProduct x (G.lapMatrix ℝ *ᵥ x) =
      ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 := by
    have h2 := two_mul_quad_lapMatrix G x
    have hsplit : ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then (x u - x w) ^ 2 else 0) =
        (∑ u : Fin n, ∑ w : Fin n, if u.1 + 1 = w.1 then (x u - x w) ^ 2 else 0) +
        (∑ u : Fin n, ∑ w : Fin n, if w.1 + 1 = u.1 then (x u - x w) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (if u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 then (x u - x w) ^ 2 else 0) = _
      by_cases h1 : u.1 + 1 = w.1
      · have h2' : ¬(w.1 + 1 = u.1) := by omega
        simp [h1, h2']
      · by_cases h2' : w.1 + 1 = u.1
        · simp [h1, h2']
        · simp [h1, h2']
    have hfwd : ∑ u : Fin n, ∑ w : Fin n, (if u.1 + 1 = w.1 then (x u - x w) ^ 2 else 0) =
        ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 := by
      have hinner : ∀ u : Fin n, (∑ w : Fin n, if u.1 + 1 = w.1 then (x u - x w) ^ 2 else 0) =
          if hu : u.1 + 1 < n then (x u - x ⟨u.1 + 1, hu⟩) ^ 2 else 0 := fun u => by
        by_cases hu : u.1 + 1 < n
        · rw [dite_eq_left hu]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u.1 + 1, hu⟩ : Fin n))]
          have hrest : ∑ w ∈ Finset.univ.erase (⟨u.1 + 1, hu⟩ : Fin n),
              (if u.1 + 1 = w.1 then (x u - x w) ^ 2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun w hw => ?_
            have hne : w ≠ ⟨u.1 + 1, hu⟩ := (Finset.mem_erase.mp hw).1
            rw [ite_eq_right (fun h => hne (Fin.ext h.symm))]
          rw [hrest, add_zero, ite_eq_left rfl]
        · rw [dite_eq_right hu]
          exact Finset.sum_eq_zero fun w _ => ite_eq_right (by have := w.isLt; omega)
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
      have hlast : (if hu : (⟨n - 1, by omega⟩ : Fin n).1 + 1 < n then
          (x ⟨n - 1, by omega⟩ - x ⟨(⟨n - 1, by omega⟩ : Fin n).1 + 1, hu⟩) ^ 2 else (0 : ℝ)) = 0 :=
        dite_eq_right (by dsimp; omega)
      rw [hlast, zero_add]
      refine Finset.sum_bij (fun u hu => ⟨u.1, by
          have hne : u ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hu).1
          have hne' : u.1 ≠ n - 1 := fun h => hne (Fin.ext h)
          have := u.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        exact ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega, Finset.mem_univ _⟩,
          Fin.ext rfl⟩
      · intro u hu
        have hu' : u.1 + 1 < n := by
          have hne : u ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hu).1
          have hne' : u.1 ≠ n - 1 := fun h => hne (Fin.ext h)
          have := u.isLt; omega
        rw [dite_eq_left hu']
    have hbwd : ∑ u : Fin n, ∑ w : Fin n, (if w.1 + 1 = u.1 then (x u - x w) ^ 2 else 0) =
        ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 := by
      rw [Finset.sum_comm, ← hfwd]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    linarith
  have hident : 4 * dotProduct x x - dotProduct x (G.lapMatrix ℝ *ᵥ x) =
      2 * (x ⟨0, hn⟩) ^ 2 + 2 * (x ⟨n - 1, by omega⟩) ^ 2 +
      ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩) ^ 2 := by
    rw [hquad_path]
    have hsum_sq : ∑ i : Fin (n - 1), ((x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 +
          (x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩) ^ 2) =
        2 * (∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩) ^ 2) +
        2 * (∑ i : Fin (n - 1), (x ⟨i.1 + 1, by omega⟩) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hshift1 : (∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩) ^ 2) + (x ⟨n - 1, by omega⟩) ^ 2 =
        dotProduct x x := by
      simp only [dotProduct, ← sq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)), add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro u hu
        have hne : u.1 ≠ n - 1 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
        exact ⟨⟨u.1, by have := u.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hshift2 : (x ⟨0, hn⟩) ^ 2 + (∑ i : Fin (n - 1), (x ⟨i.1 + 1, by omega⟩) ^ 2) =
        dotProduct x x := by
      simp only [dotProduct, ← sq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      congr 1
      refine Finset.sum_bij (fun i _ => (⟨i.1 + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      · intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro u hu
        have hne : u.1 ≠ 0 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
        exact ⟨⟨u.1 - 1, by have := u.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    rw [Finset.sum_add_distrib] at hsum_sq
    linarith
  rw [hnorm1, mul_one, hquad] at hident
  have hpos : 0 < 2 * (x ⟨0, hn⟩) ^ 2 + 2 * (x ⟨n - 1, by omega⟩) ^ 2 +
      ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩) ^ 2 := by
    have hnn : 0 ≤ 2 * (x ⟨0, hn⟩) ^ 2 + 2 * (x ⟨n - 1, by omega⟩) ^ 2 +
        ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩) ^ 2 := by
      have h1 : 0 ≤ ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_nonneg (x ⟨0, hn⟩), sq_nonneg (x ⟨n - 1, by omega⟩)]
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have h0' := h0.symm
    have hsum_nn : 0 ≤ ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hx0 : x ⟨0, hn⟩ = 0 := by nlinarith [sq_nonneg (x ⟨0, hn⟩), sq_nonneg (x ⟨n - 1, by omega⟩)]
    have hsum0 : ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ⟨0, hn⟩), sq_nonneg (x ⟨n - 1, by omega⟩)]
    have hstep : ∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ + x ⟨i.1 + 1, by omega⟩ = 0 := fun i => by
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    have hall0 : ∀ k (hk : k < n), x ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hx0
      | succ k ih =>
        intro hk
        have hs := hstep ⟨k, by omega⟩
        have hk0 := ih (by omega)
        linarith
    have hdot0 : dotProduct x x = 0 := by
      simp only [dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [hall0 i.1 i.isLt, mul_zero]
    linarith
  linarith

/-- **Conjecture 1.3 at `alpha = ∞` (Min-Entropy Extremality on Trees)**:
For every `n >= 3` and every tree `T` on `Fin n`:
1. `graphMinEntropy hn0 (starGraph n) <= graphMinEntropy hn0 T`, with strict inequality iff
   `¬Nonempty (T ≃g starGraph n)`.
2. `graphMinEntropy hn0 T <= graphMinEntropy hn0 (pathGraph n)`, with strict inequality iff
   `¬Nonempty (T ≃g pathGraph n)`. -/
theorem conjecture1_3_trees_inf {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    (graphMinEntropy (by omega) (starGraph n) ≤ graphMinEntropy (by omega) T ∧
      (graphMinEntropy (by omega) (starGraph n) < graphMinEntropy (by omega) T ↔
        ¬Nonempty (T ≃g starGraph n))) ∧
    (graphMinEntropy (by omega) T ≤ graphMinEntropy (by omega) (pathGraph n) ∧
      (graphMinEntropy (by omega) T < graphMinEntropy (by omega) (pathGraph n) ↔
        ¬Nonempty (T ≃g pathGraph n))) := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · have hstar := graphMinEntropy_ge_star (by omega : 2 ≤ n) T hT.connected
    refine ⟨hstar.1, ?_⟩
    constructor
    · intro hlt ⟨e⟩
      exact ne_of_lt hlt (graphMinEntropy_eq_of_iso (by omega) e.symm)
    · intro hnot
      exact lt_of_le_of_ne hstar.1 fun heq => hnot (hstar.2.mp heq.symm)
  · by_cases hiso : Nonempty (T ≃g pathGraph n)
    · rcases hiso with ⟨e⟩
      have heq := graphMinEntropy_eq_of_iso (by omega) e
      exact ⟨le_of_eq heq, ⟨fun h => absurd heq (ne_of_lt h), fun h => absurd ⟨e⟩ h⟩⟩
    · have hex3 : ∃ v : Fin n, 3 ≤ T.degree v := by
        by_contra h; push Not at h
        exact hiso ((isTree_path_iff_deg_le_two (by omega) T hT).mpr fun v => by have := h v; omega)
      rcases hex3 with ⟨v, hv3⟩
      have hge4 : (4 : ℝ) ≤ lapEig T ⟨0, hn1⟩ := by
        have hgm := grone_merris_deg_add_one hn1 T v (by omega)
        have hv' : (3 : ℝ) ≤ (T.degree v : ℝ) := by exact_mod_cast hv3
        linarith
      have hP_lt4 : lapEig (pathGraph n) ⟨0, hn1⟩ < 4 := lapEig_pathGraph_lt_four hn1
      have hmu_lt : lapEig (pathGraph n) ⟨0, hn1⟩ < lapEig T ⟨0, hn1⟩ := lt_of_lt_of_le hP_lt4 hge4
      have hmT : (T.edgeFinset.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        have := hT.card_edgeFinset; rw [Fintype.card_fin] at this
        exact_mod_cast (by omega : T.edgeFinset.card = n - 1)
      have hmP : ((pathGraph n).edgeFinset.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        rw [pathGraph_card_edgeFinset (by omega)]
      have hm_pos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
        linarith
      have hlt : graphMinEntropy (by omega) T < graphMinEntropy (by omega) (pathGraph n) := by
        rw [graphMinEntropy_eq (by omega) T, graphMinEntropy_eq (by omega) (pathGraph n)]
        unfold rhoEig
        rw [hmT, hmP]
        have hposP : 0 < lapEig (pathGraph n) ⟨0, hn1⟩ / (2 * ((n - 1 : ℕ) : ℝ)) := by
          have h0 : 0 < lapEigPos (pathGraph n) ⟨0, by omega⟩ :=
            lapEig_pos_of_connected (pathGraph n) (pathGraph_connected (by omega)) ⟨0, by omega⟩
          exact div_pos h0 hm_pos
        have hdiv_lt := div_lt_div_of_pos_right hmu_lt hm_pos
        linarith [log2_lt_log2 hposP hdiv_lt]
      exact ⟨le_of_lt hlt, ⟨fun _ => hiso, fun _ => hlt⟩⟩

end DairykoEntropy
