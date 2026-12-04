import OMAStatements.S_mo_46708

open OMA.S_mo_46708
open Filter Topology

namespace Mo46708

theorem mem_edges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Edge n} :
    e ∈ edges G ↔ G.Adj e.val.1 e.val.2 := by
  classical
  simp [edges]

theorem edges_bot (n : ℕ) : edges (⊥ : SimpleGraph (Fin n)) = ∅ := by
  ext e
  simp [mem_edges]

theorem spin_one_bot {q : ℕ} (W : Fin q → Fin q → ℝ) :
    spinValue W (⊥ : SimpleGraph (Fin 1)) = (q : ℝ) := by
  classical
  simp [spinValue, edges_bot]

theorem cycle_edges :
    edges (SimpleGraph.cycleGraph 4) =
      ({⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩,
        ⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by
  classical
  ext ⟨⟨a, b⟩, hab⟩
  rw [mem_edges]
  change (a - b = 1 ∨ b - a = 1) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> first | decide | exact ((not_lt_of_ge (by decide)) hab).elim

def fourLabels (q : ℕ) : (Fin 4 → Fin q) ≃ Fin q × Fin q × Fin q × Fin q where
  toFun x := (x 0, x 2, x 1, x 3)
  invFun x := ![x.1, x.2.2.1, x.2.1, x.2.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, c, b, d⟩; rfl

-- Opposite vertices of the cycle have two independently summed common neighbors.
theorem cycle_square {q : ℕ} (W : Fin q → Fin q → ℝ) (hs : ∀ i j, W i j = W j i) :
    spinValue W (SimpleGraph.cycleGraph 4) =
      ∑ a : Fin q, ∑ c : Fin q, (∑ b : Fin q, W a b * W c b) ^ 2 := by
  classical
  unfold spinValue
  rw [cycle_edges]
  have hprod (x : Fin 4 → Fin q) :
      (∏ e ∈ ({⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩,
        ⟨(0, 3), by decide⟩} : Finset (Edge 4)), W (x e.val.1) (x e.val.2)) =
        (W (x 0) (x 1) * W (x 2) (x 1)) * (W (x 0) (x 3) * W (x 2) (x 3)) := by
    have h₁ : (⟨(0, 1), by decide⟩ : Edge 4) ∉
        ({⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by decide
    have h₂ : (⟨(1, 2), by decide⟩ : Edge 4) ∉
        ({⟨(2, 3), by decide⟩, ⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by decide
    have h₃ : (⟨(2, 3), by decide⟩ : Edge 4) ∉
        ({⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by decide
    rw [Finset.prod_insert h₁, Finset.prod_insert h₂, Finset.prod_insert h₃,
      Finset.prod_singleton]
    change W (x 0) (x 1) * (W (x 1) (x 2) * (W (x 2) (x 3) * W (x 0) (x 3))) = _
    rw [hs (x 1) (x 2)]
    ring
  simp only [hprod]
  calc
    _ = ∑ t : Fin q × Fin q × Fin q × Fin q,
        (W t.1 t.2.2.1 * W t.2.1 t.2.2.1) * (W t.1 t.2.2.2 * W t.2.1 t.2.2.2) :=
      Fintype.sum_equiv (fourLabels q) _ _ (by intro x; rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type, pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      exact mul_comm _ _

theorem cycle_nonneg {q : ℕ} (W : Fin q → Fin q → ℝ) (hs : ∀ i j, W i j = W j i) :
    0 ≤ spinValue W (SimpleGraph.cycleGraph 4) := by
  rw [cycle_square W hs]
  apply Finset.sum_nonneg
  intro a _
  exact Finset.sum_nonneg (fun c _ => sq_nonneg _)

theorem cycle_bound {q : ℕ} (W : Fin q → Fin q → ℝ) (hs : ∀ i j, W i j = W j i)
    (i j : Fin q) :
    |W i j| ≤ Real.sqrt (Real.sqrt (spinValue W (SimpleGraph.cycleGraph 4))) := by
  have h₁ : W i j ^ 2 ≤ ∑ b : Fin q, W i b * W i b := by
    simpa only [pow_two] using
      (Finset.single_le_sum (s := Finset.univ) (f := fun b : Fin q => W i b * W i b)
        (fun b _ => mul_self_nonneg _) (Finset.mem_univ j))
  have h₂ : (∑ b : Fin q, W i b * W i b) ^ 2 ≤ spinValue W (SimpleGraph.cycleGraph 4) := by
    rw [cycle_square W hs]
    calc
      _ ≤ ∑ c : Fin q, (∑ b : Fin q, W i b * W c b) ^ 2 :=
        Finset.single_le_sum (fun c _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum
        (f := fun a : Fin q => ∑ c : Fin q, (∑ b : Fin q, W a b * W c b) ^ 2)
        (fun a _ => Finset.sum_nonneg (fun c _ => sq_nonneg _)) (Finset.mem_univ i)
  apply (Real.le_sqrt (abs_nonneg _) (Real.sqrt_nonneg _)).2
  rw [sq_abs]
  apply (Real.le_sqrt (sq_nonneg _) (cycle_nonneg W hs)).2
  exact (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans h₂

theorem continuous_spin {n q : ℕ} (G : SimpleGraph (Fin n)) :
    Continuous (fun W : Fin q → Fin q → ℝ => spinValue W G) := by
  unfold spinValue
  fun_prop

theorem uniform_iff (f : GraphParameter) : HasUniformEdgeModel f ↔
      ∃ q : ℕ, f 1 ⊥ = (q : ℝ) ∧ 0 ≤ f 4 (SimpleGraph.cycleGraph 4) ∧
        ∀ N : ℕ, ∃ W : Fin q → Fin q → ℝ,
          (∀ i j, W i j = W j i ∧
            |W i j| ≤ Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))) ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N →
            |spinValue W G - f n G| ≤ 1 / ((N : ℝ) + 1) := by
  constructor
  · rintro ⟨q, W, hs, hf⟩
    refine ⟨q, (hf 1 ⊥).symm.trans (spin_one_bot W), ?_, fun N => ⟨W, ?_, ?_⟩⟩
    · rw [← hf]
      exact cycle_nonneg W hs
    · intro i j
      exact ⟨hs i j, by rw [← hf]; exact cycle_bound W hs i j⟩
    · intro n G hn
      rw [hf, sub_self, abs_zero]
      positivity
  · rintro ⟨q, _, _, h⟩
    choose W hW happrox using h
    let B := Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))
    let lower : Fin q → Fin q → ℝ := fun _ _ => -B
    let upper : Fin q → Fin q → ℝ := fun _ _ => B
    have hmem (N : ℕ) : W N ∈ Set.Icc lower upper := by
      exact ⟨fun i j => (abs_le.mp (hW N i j).2).1,
        fun i j => (abs_le.mp (hW N i j).2).2⟩
    -- A single convergent subsequence works for every fixed finite graph.
    obtain ⟨U, _, φ, hφ, hlim⟩ :=
      (isCompact_Icc (a := lower) (b := upper)).isSeqCompact hmem
    have hcoord (i j : Fin q) :
        Tendsto (fun N => W (φ N) i j) atTop (𝓝 (U i j)) := by
      have hc : Continuous (fun x : Fin q → Fin q → ℝ => x i j) := by fun_prop
      exact (hc.tendsto U).comp hlim
    refine ⟨q, U, fun i j => ?_, fun n G => ?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq (hcoord i j) (hcoord j i)
        (Eventually.of_forall (fun N => (hW (φ N) i j).1))
    · have hleft : Tendsto (fun N => |spinValue (W (φ N)) G - f n G|) atTop
          (𝓝 |spinValue U G - f n G|) :=
        ((((continuous_spin G).tendsto U).comp hlim).sub tendsto_const_nhds).abs
      have hcast : Tendsto (fun N => (φ N : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
      have hright : Tendsto (fun N => 1 / ((φ N : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) hcast)
      have hbound := le_of_tendsto_of_tendsto hleft hright
        ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).mono (fun N hN => happrox (φ N) n G hN))
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

theorem spanning_adj_iff {n : ℕ} {A : Finset (Edge n)} {u v : Fin n} :
    (spanningGraph A).Adj u v ↔
      ∃ e ∈ A, (u = e.val.1 ∧ v = e.val.2) ∨ (u = e.val.2 ∧ v = e.val.1) := by
  rw [spanningGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, huv⟩, _⟩
    exact ⟨e, he, Sym2.eq_iff.mp huv⟩
  · rintro ⟨e, he, huv⟩
    refine ⟨⟨e, he, Sym2.eq_iff.mpr huv⟩, ?_⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ne_of_lt e.property
    · exact ne_of_gt e.property

theorem mem_spanning_iff {n : ℕ} {A : Finset (Edge n)} {e : Edge n} :
    e ∈ A ↔ (spanningGraph A).Adj e.val.1 e.val.2 := by
  rw [spanning_adj_iff]
  constructor
  · exact fun he => ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨f, hf, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · have h : e = f := Subtype.ext (Prod.ext h₁ h₂)
      simpa only [h] using hf
    · exact ((h₁ ▸ h₂ ▸ e.property).not_gt f.property).elim

def ConstantOnEdges {n q : ℕ} (A : Finset (Edge n)) (x : Fin n → Fin q) : Prop :=
  ∀ e ∈ A, x e.val.1 = x e.val.2

theorem constant_on_walk {n q : ℕ} {A : Finset (Edge n)} {x : Fin n → Fin q}
    (hx : ConstantOnEdges A x) {u v : Fin n} (p : (spanningGraph A).Walk u v) :
    x u = x v := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    refine Eq.trans ?_ ih
    rcases spanning_adj_iff.mp h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hx e he
    · exact (hx e he).symm

-- The selected edges impose exactly the identification of vertices in each component.
def componentLabels {n q : ℕ} (A : Finset (Edge n)) :
    {x : Fin n → Fin q // ConstantOnEdges A x} ≃ ((spanningGraph A).ConnectedComponent → Fin q) where
  toFun x := Quot.lift x.val (fun _ _ h => h.elim (constant_on_walk x.property))
  invFun y := ⟨fun u => y ((spanningGraph A).connectedComponentMk u),
    fun e he => congrArg y (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (mem_spanning_iff.mp he)))⟩
  left_inv x := Subtype.ext (by funext u; rfl)
  right_inv y := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind
    rfl

theorem cluster_sum {n q : ℕ} (v : ℝ) (A : Finset (Edge n)) :
    (∑ x : Fin n → Fin q, ∏ e ∈ A, if x e.val.1 = x e.val.2 then v else 0) =
      (q : ℝ) ^ Nat.card (spanningGraph A).ConnectedComponent * v ^ A.card := by
  classical
  have hc : (Finset.univ.filter (ConstantOnEdges (q := q) A)).card =
      q ^ Nat.card (spanningGraph A).ConnectedComponent := by
    let s := Finset.univ.filter (ConstantOnEdges (q := q) A)
    have hEquiv : (↥s) ≃ {x : Fin n → Fin q // ConstantOnEdges A x} :=
      Equiv.subtypeEquivRight (fun x => by simp [s])
    calc
      s.card = Nat.card ↥s := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card ((spanningGraph A).ConnectedComponent → Fin q) :=
        Nat.card_congr (hEquiv.trans (componentLabels A))
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        Nat.card_eq_fintype_card]
  have hp (x : Fin n → Fin q) :
      (∏ e ∈ A, if x e.val.1 = x e.val.2 then v else 0) =
        if ConstantOnEdges A x then v ^ A.card else 0 := by
    by_cases hx : ConstantOnEdges A x
    · rw [if_pos hx, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun e he => if_pos (hx e he))
    · rw [if_neg hx]
      have hbad : ∃ e ∈ A, x e.val.1 ≠ x e.val.2 := by
        by_contra! h
        exact hx h
      obtain ⟨e, he, hne⟩ := hbad
      exact Finset.prod_eq_zero he (if_neg hne)
  simp only [hp]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_pow]

theorem cluster_eq_spin (n q : ℕ) (v : ℝ) (G : SimpleGraph (Fin n)) :
    randomCluster (q : ℝ) v n G =
      spinValue (fun i j : Fin q => 1 + (if i = j then v else 0)) G := by
  classical
  unfold randomCluster spinValue
  symm
  calc
    _ = ∑ x : Fin n → Fin q, ∑ A ∈ (edges G).powerset,
        ∏ e ∈ A, if x e.val.1 = x e.val.2 then v else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [add_comm (1 : ℝ), Finset.prod_add, Finset.prod_const_one, mul_one]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun A _ => cluster_sum v A)

theorem cluster_one_bot (q v : ℝ) : randomCluster q v 1 ⊥ = q := by
  let G := spanningGraph (∅ : Finset (Edge 1))
  let : Unique G.ConnectedComponent :=
    ⟨⟨G.connectedComponentMk 0⟩, fun c => c.ind (fun u =>
      congrArg G.connectedComponentMk (Subsingleton.elim u 0))⟩
  have hc : Nat.card G.ConnectedComponent = 1 := by
    rw [Nat.card_congr (Equiv.ofUnique G.ConnectedComponent (Fin 1)), Nat.card_fin]
  unfold randomCluster
  rw [edges_bot]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, mul_one]
  change q ^ Nat.card G.ConnectedComponent = q
  rw [hc, pow_one]

theorem cluster_uniform_iff (q v : ℝ) :
    HasUniformEdgeModel (randomCluster q v) ↔ ∃ m : ℕ, q = (m : ℝ) := by
  constructor
  · rintro ⟨m, W, _, hW⟩
    refine ⟨m, ?_⟩
    simpa only [spin_one_bot, cluster_one_bot] using (hW 1 ⊥).symm
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun i j => 1 + (if i = j then v else 0), ?_, ?_⟩
    · intro i j
      by_cases h : i = j
      · subst j
        rfl
      · simp [h, Ne.symm h]
    · intro n G
      exact (cluster_eq_spin n m v G).symm

theorem spanning_subgraph {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Edge n)}
    (hA : A ⊆ edges G) : spanningGraph A ≤ G := by
  intro u v huv
  rcases spanning_adj_iff.mp huv with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact mem_edges.mp (hA he)
  · exact (mem_edges.mp (hA he)).symm

theorem disjoint_iff_functional {n : ℕ} {A : Finset (Edge n)} :
    DisjointEdges A ↔ ∀ u v w, (spanningGraph A).Adj u v →
      (spanningGraph A).Adj u w → v = w := by
  constructor
  · intro h u v w hv hw
    obtain ⟨e, he, hve⟩ := spanning_adj_iff.mp hv
    obtain ⟨f, hf, hwf⟩ := spanning_adj_iff.mp hw
    have hef : e = f := by
      by_contra hne
      have hd := h e he f hf hne
      rcases hve with hv | hv <;> rcases hwf with hw | hw <;> grind
    subst f
    have hn := ne_of_lt e.property
    rcases hve with hv | hv <;> rcases hwf with hw | hw <;> grind
  · intro h e he f hf hne
    have he' := mem_spanning_iff.mp he
    have hf' := mem_spanning_iff.mp hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have hf'' : (spanningGraph A).Adj e.val.1 f.val.2 := heq ▸ hf'
      exact hne (Subtype.ext (Prod.ext heq (h _ _ _ he' hf'')))
    · intro heq
      have hf'' : (spanningGraph A).Adj e.val.1 f.val.1 := heq ▸ hf'.symm
      have hv := h _ _ _ he' hf''
      exact (lt_asymm e.property (by simpa only [heq, hv] using f.property)).elim
    · intro heq
      have hf'' : (spanningGraph A).Adj e.val.2 f.val.2 := heq ▸ hf'
      have hv := h _ _ _ he'.symm hf''
      exact (lt_asymm e.property (by simpa only [heq, hv] using f.property)).elim
    · intro heq
      have hf'' : (spanningGraph A).Adj e.val.2 f.val.1 := heq ▸ hf'.symm
      exact hne (Subtype.ext (Prod.ext (h _ _ _ he'.symm hf'') heq))

theorem points_adj {n : ℕ} {G : SimpleGraph (Fin n)} {x : LocalLabels G} {u v : Fin n}
    (h : PointsTo x u v) : G.Adj u v := by
  obtain ⟨a, _, rfl⟩ := h
  exact a.property

theorem points_unique {n : ℕ} {G : SimpleGraph (Fin n)} {x : LocalLabels G}
    {u v w : Fin n} (hv : PointsTo x u v) (hw : PointsTo x u w) : v = w := by
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨b, hb, rfl⟩ := hw
  exact congrArg Subtype.val (Option.some.inj (ha.symm.trans hb))

theorem labels_ext {n : ℕ} {G : SimpleGraph (Fin n)} {x y : LocalLabels G}
    (h : ∀ u v, PointsTo x u v ↔ PointsTo y u v) : x = y := by
  funext u
  cases hx : x u with
  | none =>
    cases hy : y u with
    | none => rfl
    | some b =>
      obtain ⟨a, ha, _⟩ := (h u b.val).mpr ⟨b, hy, rfl⟩
      simp [hx] at ha
  | some a =>
    obtain ⟨b, hb, hab⟩ := (h u a.val).mp ⟨a, hx, rfl⟩
    rw [hb, Subtype.ext hab]

def Coherent {n : ℕ} {G : SimpleGraph (Fin n)} (x : LocalLabels G) : Prop :=
  ∀ e ∈ edges G, PointsTo x e.val.1 e.val.2 ↔ PointsTo x e.val.2 e.val.1

noncomputable def mutualEdges {n : ℕ} {G : SimpleGraph (Fin n)} (x : LocalLabels G) :
    Finset (Edge n) := by
  classical
  exact (edges G).filter (fun e => PointsTo x e.val.1 e.val.2 ∧ PointsTo x e.val.2 e.val.1)

theorem mem_mutual {n : ℕ} {G : SimpleGraph (Fin n)} {x : LocalLabels G} {e : Edge n} :
    e ∈ mutualEdges x ↔ e ∈ edges G ∧ PointsTo x e.val.1 e.val.2 ∧ PointsTo x e.val.2 e.val.1 := by
  classical
  simp [mutualEdges]

theorem points_iff_spanning {n : ℕ} {G : SimpleGraph (Fin n)} {x : LocalLabels G}
    (hx : Coherent x) (u v : Fin n) : PointsTo x u v ↔ (spanningGraph (mutualEdges x)).Adj u v := by
  constructor
  · intro hp
    have hadj := points_adj hp
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with huv | hvu
    · let e : Edge n := ⟨(u, v), huv⟩
      have he : e ∈ edges G := mem_edges.mpr hadj
      exact (mem_spanning_iff (e := e)).mp (mem_mutual.mpr ⟨he, hp, (hx e he).mp hp⟩)
    · let e : Edge n := ⟨(v, u), hvu⟩
      have he : e ∈ edges G := mem_edges.mpr hadj.symm
      exact ((mem_spanning_iff (e := e)).mp (mem_mutual.mpr ⟨he, (hx e he).mpr hp, hp⟩)).symm
  · intro h
    rcases spanning_adj_iff.mp h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (mem_mutual.mp he).2.1
    · exact (mem_mutual.mp he).2.2

theorem mutual_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {x : LocalLabels G}
    (hx : Coherent x) : DisjointEdges (mutualEdges x) := by
  refine disjoint_iff_functional.mpr (fun u v w hv hw => ?_)
  exact points_unique ((points_iff_spanning hx u v).mpr hv) ((points_iff_spanning hx u w).mpr hw)

theorem labels_of_matching {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Edge n))
    (hA : A ⊆ edges G) (hd : DisjointEdges A) :
    ∃ x : LocalLabels G, Coherent x ∧ mutualEdges x = A := by
  classical
  have hex (u : Fin n) : ∃ l : Option (G.neighborSet u), ∀ v : Fin n,
      (∃ b : G.neighborSet u, l = some b ∧ b.val = v) ↔ (spanningGraph A).Adj u v := by
    by_cases h : ∃ v : Fin n, (spanningGraph A).Adj u v
    · obtain ⟨a, ha⟩ := h
      let b : G.neighborSet u := ⟨a, spanning_subgraph hA ha⟩
      refine ⟨some b, fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨c, hc, rfl⟩
        rw [← Option.some.inj hc]
        exact ha
      · intro hv
        exact ⟨b, rfl, disjoint_iff_functional.mp hd u a v ha hv⟩
    · refine ⟨none, fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨b, hb, _⟩
        cases hb
      · intro hv
        exact (h ⟨v, hv⟩).elim
  choose x hx using hex
  have hpoint (u v : Fin n) : PointsTo x u v ↔ (spanningGraph A).Adj u v := hx u v
  refine ⟨x, fun e _ => ?_, ?_⟩
  · rw [hpoint, hpoint]
    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
  · ext e
    rw [mem_mutual, hpoint, hpoint, ← mem_spanning_iff]
    exact ⟨fun h => h.2.1, fun he => ⟨hA he, he, (mem_spanning_iff.mp he).symm⟩⟩

theorem matching_term {n : ℕ} {G : SimpleGraph (Fin n)} (w : Edge n → ℝ)
    (x : LocalLabels G) : (by
    classical
    exact (∏ e ∈ edges G, if PointsTo x e.val.1 e.val.2 then
      (if PointsTo x e.val.2 e.val.1 then w e else 0)
      else (if PointsTo x e.val.2 e.val.1 then 0 else 1)) =
    if Coherent x then ∏ e ∈ mutualEdges x, w e else 0) := by
  classical
  by_cases hx : Coherent x
  · rw [if_pos hx, mutualEdges, Finset.prod_filter]
    refine Finset.prod_congr rfl fun e he => ?_
    have heq := hx e he
    by_cases hp : PointsTo x e.val.1 e.val.2
    · simp [hp, heq.mp hp]
    · have hq : ¬ PointsTo x e.val.2 e.val.1 := fun h => hp (heq.mpr h)
      simp [hp, hq]
  · rw [if_neg hx]
    have hbad : ∃ e ∈ edges G, ¬ (PointsTo x e.val.1 e.val.2 ↔ PointsTo x e.val.2 e.val.1) := by
      by_contra! h
      exact hx h
    obtain ⟨e, he, hne⟩ := hbad
    apply Finset.prod_eq_zero he
    by_cases hp : PointsTo x e.val.1 e.val.2 <;>
      by_cases hq : PointsTo x e.val.2 e.val.1 <;> simp_all

-- Inconsistent labelings have zero weight. The remaining labelings index the matchings.
theorem matching_eq_spin (n : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) :
    matchingSpinValue G w = matchingValue G w := by
  classical
  unfold matchingSpinValue matchingValue
  calc
    _ = ∑ x ∈ Finset.univ.filter Coherent, ∏ e ∈ mutualEdges x, w e := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => matching_term w x
    _ = _ := by
      refine Finset.sum_bij (fun x _ => mutualEdges x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · exact fun e he => (mem_mutual.mp he).1
        · exact mutual_disjoint (Finset.mem_filter.mp hx).2
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        apply labels_ext
        intro u v
        rw [points_iff_spanning hx', points_iff_spanning hy', hxy]
      · intro A hA
        obtain ⟨hsub, hdis⟩ := Finset.mem_filter.mp hA
        obtain ⟨x, hx, heq⟩ := labels_of_matching G A (Finset.mem_powerset.mp hsub) hdis
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, heq⟩

end Mo46708

theorem OMA.solution : type_of% @OMA.S_mo_46708.main := by
  exact ⟨Mo46708.uniform_iff, Mo46708.cluster_eq_spin, Mo46708.cluster_uniform_iff,
    Mo46708.matching_eq_spin⟩
