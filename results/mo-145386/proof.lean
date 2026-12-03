import OMAStatements.S_mo_145386

open scoped Classical

open scoped ENNReal BigOperators
open MeasureTheory Filter Set
open OMA.S_mo_145386

namespace Mo145386

noncomputable section

theorem cylinder_le {V : Type} [Fintype V] (p : unitInterval)
    (s : Finset (Sym2 V)) (b : Prop)
    (hs : ∀ e ∈ s, ¬ e.IsDiag) :
    SimpleGraph.binomialRandom V p {G | ∀ e ∈ s, (e ∈ G.edgeSet) ↔ b}
      ≤ (if b then (unitInterval.toNNReal p : ℝ≥0∞)
         else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)) ^ s.card := by
  classical
  rw [SimpleGraph.binomialRandom_apply]
  let μ : Sym2 V → Measure Prop := fun e =>
    unitInterval.toNNReal p • Measure.dirac (¬e.IsDiag) +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False
  have : ∀ e, IsProbabilityMeasure (μ e) := by
    intro e
    constructor
    have hNN : unitInterval.toNNReal p + unitInterval.toNNReal (unitInterval.symm p) = 1 := by
      apply Subtype.ext
      change (p : ℝ) + (1 - (p : ℝ)) = 1
      ring
    simp only [μ, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _)]
    change (↑(unitInterval.toNNReal p) : ℝ≥0∞) * 1 +
      (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) * 1 = 1
    rw [mul_one, mul_one, ← ENNReal.coe_add, hNN, ENNReal.coe_one]
  have hsub : ((fun (G : SimpleGraph V) e => e ∈ G.edgeSet) ''
      {G | ∀ e ∈ s, (e ∈ G.edgeSet) ↔ b}) ⊆ (↑s : Set (Sym2 V)).pi (fun _ => {b}) := by
    rintro _ ⟨G, hG, rfl⟩ e he
    exact propext (hG e he)
  change Measure.infinitePi μ _ ≤ _
  refine (measure_mono hsub).trans_eq ?_
  rw [Measure.infinitePi_pi μ (fun _ _ => measurableSet_singleton _)]
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro e he
  by_cases hb : b
  · rw [if_pos hb]
    have H : b = True := eq_true hb
    simp [μ, H, hs e he]
  · rw [if_neg hb]
    have H : b = False := eq_false hb
    simp [μ, H, hs e he]

theorem finite_union_const {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (E : ι → Set Ω) (q : ℝ≥0∞)
    (h : ∀ i, μ (E i) ≤ q) :
    μ (⋃ i, E i) ≤ Fintype.card ι * q := by
  classical
  refine (measure_iUnion_fintype_le μ E).trans ?_
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

theorem enough_edges_le {n : ℕ} (p : unitInterval) (s : Finset (Sym2 (Fin n)))
    (hs : ∀ e ∈ s, ¬ e.IsDiag) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    SimpleGraph.binomialRandom (Fin n) p
      {G | ∃ u ∈ s.powersetCard k, ∀ e ∈ u, e ∈ G.edgeSet} ≤
      ENNReal.ofReal (Real.exp ((s.card : ℝ) * (p : ℝ) * t) / t ^ k) := by
  classical
  let E : (s.powersetCard k) → Set (SimpleGraph (Fin n)) :=
    fun u => {G | ∀ e ∈ u.val, e ∈ G.edgeSet}
  have hsub : {G : SimpleGraph (Fin n) | ∃ u ∈ s.powersetCard k,
      ∀ e ∈ u, e ∈ G.edgeSet} ⊆ ⋃ u, E u := by
    rintro G ⟨u, hu, hg⟩
    exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hg⟩
  have hp := p.property.1
  have hu (u : s.powersetCard k) := Finset.mem_powersetCard.mp u.property
  have he (u : s.powersetCard k) :
      SimpleGraph.binomialRandom (Fin n) p (E u) ≤
        (unitInterval.toNNReal p : ℝ≥0∞) ^ k := by
    simpa [E, (hu u).2] using cylinder_le p u.val True (fun e he => hs e ((hu u).1 he))
  refine (measure_mono hsub).trans ((finite_union_const _ _ _ he).trans ?_)
  rw [Fintype.card_coe, Finset.card_powersetCard]
  have hq : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
    rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  rw [hq, ← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (pow_pos ht _)).2
  rw [mul_assoc, ← mul_pow]
  let x : ℝ := (p : ℝ) * t
  change (s.card.choose k : ℝ) * x ^ k ≤ Real.exp ((s.card : ℝ) * (p : ℝ) * t)
  have hx : 0 ≤ x := mul_nonneg hp ht.le
  have hfac : (k.factorial : ℝ) * (s.card.choose k : ℝ) ≤ (s.card : ℝ) ^ k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose s.card k) ▸
      Nat.descFactorial_le_pow s.card k
  calc
    (s.card.choose k : ℝ) * x ^ k ≤ ((s.card : ℝ) * x) ^ k / k.factorial := by
      apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).2
      calc
        (s.card.choose k : ℝ) * x ^ k * k.factorial =
            ((k.factorial : ℝ) * s.card.choose k) * x ^ k := by ring
        _ ≤ (s.card : ℝ) ^ k * x ^ k := mul_le_mul_of_nonneg_right hfac (pow_nonneg hx _)
        _ = _ := (mul_pow _ _ _).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact Real.pow_div_factorial_le_exp _ (mul_nonneg (Nat.cast_nonneg _) hx) _

def nbr {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => G.Adj x y

def ball {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ → Fin n → Finset (Fin n)
  | 0, x => {x}
  | r + 1, x => (insert x (nbr G x)).biUnion (ball G r)

def degreeGood {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∀ x, (nbr G x).card < m

theorem mem_ball {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (w : G.Walk x y) {r : ℕ} (h : w.length ≤ r) : y ∈ ball G r x := by
  classical
  induction r generalizing x y with
  | zero =>
    cases w with
    | nil => simp [ball]
    | cons a w => simp at h
  | succ r ih =>
    rw [ball, Finset.mem_biUnion]
    cases w with
    | nil => exact ⟨x, Finset.mem_insert_self _ _, ih .nil (by simp)⟩
    | cons a w =>
      exact ⟨_, Finset.mem_insert_of_mem (by simp [nbr, a]), ih w (by
        simpa only [SimpleGraph.Walk.length_cons, Nat.succ_le_succ_iff] using h)⟩

theorem card_ball {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    (hg : degreeGood G m) (r : ℕ) (x : Fin n) : (ball G r x).card ≤ m ^ r := by
  classical
  induction r generalizing x with
  | zero => simp [ball]
  | succ r ih =>
    have hcard : (insert x (nbr G x)).card ≤ m :=
      (Finset.card_insert_le _ _).trans (hg x)
    rw [ball, pow_succ']
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ y ∈ insert x (nbr G x), m ^ r := Finset.sum_le_sum fun y _ => ih y
      _ = (insert x (nbr G x)).card * m ^ r := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard

def vertices {n : ℕ} {G : SimpleGraph (Fin n)} (A : G.ConnectedComponent) :
    Finset (Fin n) :=
  A.supp.toFinite.toFinset

@[simp]
theorem mem_vertices {n : ℕ} {G : SimpleGraph (Fin n)} (A : G.ConnectedComponent)
    (x : Fin n) : x ∈ vertices A ↔ x ∈ A.supp := by simp [vertices]

theorem card_vertices {n : ℕ} {G : SimpleGraph (Fin n)} (A : G.ConnectedComponent) :
    (vertices A).card = A.supp.ncard := (Set.ncard_eq_toFinset_card _).symm

def holeGood {n : ℕ} (G : SimpleGraph (Fin n)) (b : ℕ) : Prop :=
  ∀ s t : Finset (Fin n), s.card = b → t.card = b → Disjoint s t →
    ∃ x ∈ s, ∃ y ∈ t, G.Adj x y

theorem has_cross {n b : ℕ} {G : SimpleGraph (Fin n)} (hg : holeGood G b)
    {s t : Finset (Fin n)} (hs : b ≤ s.card) (ht : b ≤ t.card)
    (hd : Disjoint s t) : ∃ x ∈ s, ∃ y ∈ t, G.Adj x y := by
  obtain ⟨s', hss', hs'⟩ := Finset.exists_subset_card_eq hs
  obtain ⟨t', htt', ht'⟩ := Finset.exists_subset_card_eq ht
  obtain ⟨x, hx, y, hy, hadj⟩ := hg s' t' hs' ht' (hd.mono hss' htt')
  exact ⟨x, hss' hx, y, htt' hy, hadj⟩

theorem union_reaches {ι α : Type} [DecidableEq α] (F : ι → Finset α) {b : ℕ} (hb : 0 < b)
    (s : Finset ι) (hsmall : ∀ i ∈ s, (F i).card < b)
    (hbig : b ≤ (s.biUnion F).card) :
    ∃ t ⊆ s, b ≤ (t.biUnion F).card ∧ (t.biUnion F).card < 2 * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hbig; omega
  | @insert i s hi ih =>
    by_cases h : b ≤ (s.biUnion F).card
    · obtain ⟨t, hts, htb, htb'⟩ := ih (fun j hj => hsmall j (Finset.mem_insert_of_mem hj)) h
      exact ⟨t, hts.trans (Finset.subset_insert _ _), htb, htb'⟩
    · refine ⟨insert i s, Subset.rfl, hbig, ?_⟩
      rw [Finset.biUnion_insert]
      have hFi := hsmall i (Finset.mem_insert_self _ _)
      have := Finset.card_union_le (F i) (s.biUnion F)
      omega

theorem closed_large {n b : ℕ} {G : SimpleGraph (Fin n)} (hg : holeGood G b)
    {s : Finset (Fin n)} (hs : b ≤ s.card)
    (hclosed : ∀ ⦃x y⦄, x ∈ s → G.Adj x y → y ∈ s) :
    n - b < s.card := by
  classical
  by_contra! h
  have hc : (sᶜ : Finset (Fin n)).card = n - s.card := by simp [Finset.card_compl]
  obtain ⟨x, hx, y, hy, hadj⟩ := has_cross hg hs (show b ≤ (sᶜ : Finset _).card by omega)
    (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_compl.mp hy) hx)
  exact (Finset.mem_compl.mp hy) (hclosed hx hadj)

theorem largest_large {n b : ℕ} {G : SimpleGraph (Fin n)} (hg : holeGood G b)
    (hb : 0 < b) (hn : 3 * b ≤ n) {A : G.ConnectedComponent} (hA : IsUniqueLargest A) :
    n - b < (vertices A).card := by
  classical
  have hclosed (B : G.ConnectedComponent) {x y : Fin n} :
      x ∈ vertices B → G.Adj x y → y ∈ vertices B := by
    intro hx hxy
    exact (mem_vertices B y).2 ((B.mem_supp_congr_adj hxy).1 ((mem_vertices B x).1 hx))
  apply closed_large hg _ (by
    intro x y hx hadj
    exact hclosed A hx hadj)
  by_contra! hsmall
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hs (B : G.ConnectedComponent) : (vertices B).card < b := by
    by_cases he : B = A
    · simpa [he] using hsmall
    · have hlt := hA B he
      rw [← card_vertices B, ← card_vertices A] at hlt
      omega
  have hu : (Finset.univ : Finset G.ConnectedComponent).biUnion (@vertices n G) = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨G.connectedComponentMk x, (mem_vertices _ _).2
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl)⟩
  obtain ⟨t, _, ht, ht'⟩ := union_reaches vertices hb (Finset.univ : Finset G.ConnectedComponent)
    (fun B _ => hs B) (by rw [hu, Finset.card_univ, Fintype.card_fin]; omega)
  have hc := closed_large hg ht (s := t.biUnion vertices) (by
    intro x y hx hxy
    obtain ⟨B, hB, hBx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨B, hB, hclosed B hBx hxy⟩)
  omega

theorem dense_inside {n b : ℕ} {G J : SimpleGraph (Fin n)} (hg : holeGood G b)
    (hn : n = 256 * b) (A : Finset (Fin n)) (hA : 128 * b ≤ A.card)
    (hinside : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → J.Adj x y) :
    4 * n ≤ J.edgeFinset.card := by
  classical
  let low := A.filter fun x => J.degree x < 64
  have hlow : low.card < b := by
    by_contra! h
    obtain ⟨s, hs, hsb⟩ := Finset.exists_subset_card_eq h
    let neigh := s.biUnion fun x => J.neighborFinset x
    have hc : neigh.card ≤ 64 * b := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ x ∈ s, 64 := Finset.sum_le_sum fun x hx => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact (Finset.mem_filter.mp (hs hx)).2.le
        _ = _ := by simp [hsb, Nat.mul_comm]
    have hsA : s ⊆ A := hs.trans (Finset.filter_subset _ _)
    have hbound := Finset.card_union_le s neigh
    have hcomp : b ≤ (A \ (s ∪ neigh)).card := by
      rw [Finset.card_sdiff]
      have hi := Finset.card_le_card (Finset.inter_subset_left (s₁ := s ∪ neigh) (s₂ := A))
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := has_cross hg (le_of_eq hsb.symm) hcomp
      (Finset.disjoint_left.mpr fun z hz hz' =>
        (Finset.mem_sdiff.mp hz').2 (Finset.mem_union_left _ hz))
    have hj := hinside x (hsA hx) y (Finset.mem_sdiff.mp hy).1 hxy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hx, (J.mem_neighborFinset x y).2 hj⟩))
  let high := A \ low
  have hhigh : 127 * b ≤ high.card := by
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := low) (s₂ := A))
    simp only [high, Finset.card_sdiff]
    omega
  have hdeg : 64 * high.card ≤ ∑ x ∈ high, J.degree x := by
    rw [Nat.mul_comm, ← Finset.sum_const_nat (fun (_ : Fin n) _ => rfl : ∀ x ∈ high, (64 : ℕ) = 64)]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := Finset.mem_sdiff.mp hx
    exact Nat.le_of_not_gt fun hlt => h.2 (Finset.mem_filter.mpr ⟨h.1, hlt⟩)
  have hsum : (∑ x ∈ high, J.degree x) ≤ 2 * J.edgeFinset.card := by
    rw [← J.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem induce_reachable {n : ℕ} {G : SimpleGraph (Fin n)} (A : G.ConnectedComponent)
    (x y : A.supp) : (G.induce A.supp).Reachable x y := by
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact
    (((A.mem_supp_iff x).1 x.property).trans ((A.mem_supp_iff y).1 y.property).symm)
  have hw : ∀ z ∈ w.support, z ∈ A.supp := by
    intro z hz
    exact (A.mem_supp_iff z).2 ((SimpleGraph.ConnectedComponent.sound
      (w.takeUntil z hz).reachable).symm.trans ((A.mem_supp_iff x).1 x.property))
  exact ⟨w.induce A.supp hw⟩

theorem mem_ball_of_induce_dist {n : ℕ} {G : SimpleGraph (Fin n)} {A : G.ConnectedComponent}
    {x y : A.supp} {r : ℕ} (h : (G.induce A.supp).dist x y ≤ r) :
    y.val ∈ ball G r x.val := by
  obtain ⟨w, hw⟩ := (induce_reachable A x y).exists_walk_length_eq_dist
  let ι : (G.induce A.supp) →g G := ⟨Subtype.val, fun h => h⟩
  apply mem_ball (w.map ι)
  rwa [SimpleGraph.Walk.length_map, hw]

def fiber {n : ℕ} (a : Finset (Fin n)) (f : Fin n → Fin n) (z : Fin n) :
    Finset (Fin n) :=
  a.filter fun x => f x = z

def edgePairs {n : ℕ} (H : SimpleGraph (Fin n)) (a : Finset (Fin n))
    (f : Fin n → Fin n) (S : ℕ) : Finset (Sym2 (Fin n)) :=
  (a.biUnion fun x => (ball H S (f x)).biUnion fun z =>
    (fiber a f z).image fun y => s(x, y)).filter fun e => ¬ e.IsDiag

theorem edgePairs_card {n m S R : ℕ} {H : SimpleGraph (Fin n)}
    (hh : degreeGood H m) (a : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ z, (fiber a f z).card ≤ m ^ R) :
    (edgePairs H a f S).card ≤ n * m ^ (S + R) := by
  classical
  have hrow (x : Fin n) :
      ((ball H S (f x)).biUnion fun z => (fiber a f z).image fun y => s(x, y)).card
        ≤ m ^ S * m ^ R := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ z ∈ ball H S (f x), m ^ R :=
        Finset.sum_le_sum fun z _ => Finset.card_image_le.trans (hf z)
      _ = (ball H S (f x)).card * m ^ R := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_ball hh S (f x))
  rw [edgePairs, pow_add]
  refine Finset.card_filter_le _ _ |>.trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ x ∈ a, m ^ S * m ^ R := Finset.sum_le_sum fun x _ => hrow x
    _ = a.card * (m ^ S * m ^ R) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_card (Finset.subset_univ a))

theorem map_encodes {n m b : ℕ} {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent}
    {B : H.ConnectedComponent} {C L : ℝ} (hC : 1 ≤ C) (hn : n = 256 * b) (hb : 0 < b)
    (hg : degreeGood G m) (hj : holeGood G b)
    (hA : IsUniqueLargest A) (f : A.supp → B.supp) (hf : HasDistanceBounds A B C L f)
    {R S : ℕ} (hR : C * L ≤ R) (hS : C + L ≤ S) :
    ∃ (a : Finset (Fin n)) (F : Fin n → Fin n),
      (∀ z, (fiber a F z).card ≤ m ^ R) ∧
      ∃ u ∈ (edgePairs H a F S).powersetCard (4 * n), ∀ e ∈ u, e ∈ G.edgeSet := by
  classical
  let a := vertices A
  let F : Fin n → Fin n := fun x => if h : x ∈ A.supp then (f ⟨x, h⟩).val else x
  have hF {x : Fin n} (hx : x ∈ a) :
      F x = (f ⟨x, (mem_vertices A x).1 hx⟩).val := dif_pos _
  refine ⟨a, F, ?_, ?_⟩
  · intro z
    by_cases hz : (fiber a F z).Nonempty
    · obtain ⟨x, hx⟩ := hz
      have hx' := Finset.mem_filter.mp hx
      let xA : A.supp := ⟨x, (mem_vertices A x).1 hx'.1⟩
      refine (Finset.card_le_card (t := ball G R x) ?_).trans (card_ball hg R x)
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      let yA : A.supp := ⟨y, (mem_vertices A y).1 hy'.1⟩
      have hxy : f xA = f yA := Subtype.ext (by
        rw [← hF hx'.1, ← hF hy'.1, hx'.2, hy'.2])
      have hbound := (hf xA yA).1
      rw [hxy, SimpleGraph.dist_self, Nat.cast_zero] at hbound
      have hCp : 0 < C := by linarith
      have hd : ((G.induce A.supp).dist xA yA : ℝ) ≤ C * L := by
        have hdiv : ((G.induce A.supp).dist xA yA : ℝ) / C ≤ L := by
          rw [div_eq_mul_inv, mul_comm, ← one_div]
          linarith
        exact ((div_le_iff₀ hCp).1 hdiv).trans_eq (mul_comm _ _)
      exact mem_ball_of_induce_dist (show (G.induce A.supp).dist xA yA ≤ R by
        exact_mod_cast hd.trans hR)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hz]
  · let es := edgePairs H a F S
    let J := G ⊓ SimpleGraph.fromEdgeSet (es : Set (Sym2 (Fin n)))
    have hinside : ∀ x ∈ a, ∀ y ∈ a, G.Adj x y → J.Adj x y := by
      intro x hx y hy hxy
      let xA : A.supp := ⟨x, (mem_vertices A x).1 hx⟩
      let yA : A.supp := ⟨y, (mem_vertices A y).1 hy⟩
      have hxy' : (G.induce A.supp).Adj xA yA := hxy
      have hd : (G.induce A.supp).dist xA yA ≤ 1 :=
        (G.induce A.supp).dist_le (.cons hxy' .nil)
      have hd' : ((H.induce B.supp).dist (f xA) (f yA) : ℝ) ≤ S := by
        refine (hf xA yA).2.trans ?_
        have hdm : ((G.induce A.supp).dist xA yA : ℝ) ≤ 1 := by exact_mod_cast hd
        have hCp : 0 ≤ C := by linarith
        linarith [mul_le_mul_of_nonneg_left hdm hCp]
      have hball : F y ∈ ball H S (F x) := by
        rw [hF hx, hF hy]
        apply mem_ball_of_induce_dist
        exact_mod_cast hd'
      have hdiag : ¬ (s(x, y) : Sym2 (Fin n)).IsDiag := by
        simpa using hxy.ne
      have he : s(x, y) ∈ es := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
          ⟨F y, hball, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩⟩⟩, hdiag⟩
      exact ⟨hxy, (SimpleGraph.fromEdgeSet_adj _).2 ⟨he, hxy.ne⟩⟩
    have hbig := largest_large hj hb (by omega) hA
    have hcard := dense_inside hj hn a (by change 128 * b ≤ (vertices A).card; omega) hinside
    obtain ⟨u, hu, huc⟩ := Finset.exists_subset_card_eq hcard
    have hmem {e} (he : e ∈ u) : e ∈ G.edgeSet ∧ e ∈ es := by
      let inst : Fintype J.edgeSet :=
        @SimpleGraph.fintypeEdgeSet _ J _ (fun x y => Classical.propDecidable (J.Adj x y))
      have hje := (@SimpleGraph.mem_edgeFinset _ J e inst).1 (hu he)
      change e ∈ (G ⊓ SimpleGraph.fromEdgeSet (es : Set (Sym2 (Fin n)))).edgeSet at hje
      rw [SimpleGraph.edgeSet_inf, SimpleGraph.edgeSet_fromEdgeSet] at hje
      exact ⟨hje.1, hje.2.1⟩
    exact ⟨u, Finset.mem_powersetCard.mpr ⟨fun _ h => (hmem h).2, huc⟩,
      fun _ h => (hmem h).1⟩

theorem degree_bad_le {n m : ℕ} (p : unitInterval)
    (hp : (p : ℝ) * n = 1048576) :
    SimpleGraph.binomialRandom (Fin n) p {G | ¬ degreeGood G m} ≤
      ENNReal.ofReal ((n : ℝ) * (Real.exp 2097152 / (2 : ℝ) ^ m)) := by
  classical
  let star (x : Fin n) : Finset (Sym2 (Fin n)) :=
    (Finset.univ.erase x).image fun y => s(x, y)
  let E (x : Fin n) : Set (SimpleGraph (Fin n)) :=
    {G | ∃ u ∈ (star x).powersetCard m, ∀ e ∈ u, e ∈ G.edgeSet}
  have hsub : {G : SimpleGraph (Fin n) | ¬ degreeGood G m} ⊆ ⋃ x, E x := by
    intro G hG
    change ¬ degreeGood G m at hG
    have hex : ∃ x, m ≤ (nbr G x).card := by
      simpa only [degreeGood, not_forall, not_lt] using hG
    obtain ⟨x, hx⟩ := hex
    obtain ⟨v, hvs, hvc⟩ := Finset.exists_subset_card_eq hx
    let u := v.image fun y => s(x, y)
    have huc : u.card = m := by
      rw [← hvc]
      apply Finset.card_image_iff.mpr
      intro y _ z _ he
      rcases Sym2.eq_iff.mp he with h | h
      · exact h.2
      · exact h.2.trans h.1
    have hmem {y} (hy : y ∈ v) : G.Adj x y := (Finset.mem_filter.mp (hvs hy)).2
    refine Set.mem_iUnion.mpr ⟨x, u, Finset.mem_powersetCard.mpr ⟨?_, huc⟩, ?_⟩
    · intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨(hmem hy).ne.symm,
        Finset.mem_univ _⟩, rfl⟩
    · intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact (G.mem_edgeSet).2 (hmem hy)
  have he (x : Fin n) :
      SimpleGraph.binomialRandom (Fin n) p (E x) ≤
        ENNReal.ofReal (Real.exp 2097152 / (2 : ℝ) ^ m) := by
    have hnodiag : ∀ e ∈ star x, ¬ e.IsDiag := by
      intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      simpa using (Finset.mem_erase.mp hy).1.symm
    have hcard : (star x).card ≤ n :=
      Finset.card_image_le.trans (by
        simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.erase x)))
    refine (enough_edges_le p (star x) hnodiag m (by norm_num : (0 : ℝ) < 2)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hh : ((star x).card : ℝ) * (p : ℝ) ≤ n * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) p.property.1
    rw [mul_comm (n : ℝ), hp] at hh
    linarith
  refine (measure_mono hsub).trans ((finite_union_const _ _ _ he).trans_eq ?_)
  rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

def cross {n : ℕ} (a d : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (a ×ˢ d).image fun x => s(x.1, x.2)

theorem cross_card {n : ℕ} {a d : Finset (Fin n)} (h : Disjoint a d) :
    (cross a d).card = a.card * d.card := by
  classical
  rw [cross, ← Finset.card_product]
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  rcases Sym2.eq_iff.mp he with e | e
  · exact Prod.ext e.1 e.2
  · exact False.elim (Finset.disjoint_left.mp h (Finset.mem_product.mp hx).1
      (e.1.symm ▸ (Finset.mem_product.mp hy).2))

theorem cross_not_diag {n : ℕ} {a d : Finset (Fin n)} (h : Disjoint a d) :
    ∀ e ∈ cross a d, ¬ e.IsDiag := by
  intro e he
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
  have hn : x ≠ y := fun heq => Finset.disjoint_left.mp h (Finset.mem_product.mp hxy).1
    (heq.symm ▸ (Finset.mem_product.mp hxy).2)
  simpa using hn

theorem hole_bad_le {n b : ℕ} (p : unitInterval) (hn : n = 256 * b)
    (hp : (p : ℝ) * n = 1048576) (hb : 0 < b) :
    SimpleGraph.binomialRandom (Fin n) p {G | ¬ holeGood G b} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  classical
  let E (a : Finset (Fin n) × Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    if a.1.card = b ∧ a.2.card = b ∧ Disjoint a.1 a.2 then
      {G | ∀ e ∈ cross a.1 a.2, e ∉ G.edgeSet}
    else ∅
  have hsub : {G : SimpleGraph (Fin n) | ¬ holeGood G b} ⊆ ⋃ a, E a := by
    intro G hG
    change ¬ holeGood G b at hG
    unfold holeGood at hG
    push Not at hG
    obtain ⟨a, d, ha, hd, had, hnone⟩ := hG
    refine Set.mem_iUnion.mpr ⟨(a, d), ?_⟩
    have hvalid : a.card = b ∧ d.card = b ∧ Disjoint a d := ⟨ha, hd, had⟩
    simp only [E, if_pos hvalid]
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
    exact fun h => hnone x (Finset.mem_product.mp hxy).1 y
      (Finset.mem_product.mp hxy).2 ((G.mem_edgeSet).1 h)
  have hE (a : Finset (Fin n) × Finset (Fin n)) :
      SimpleGraph.binomialRandom (Fin n) p (E a) ≤ ENNReal.ofReal (Real.exp (-16) ^ n) := by
    by_cases h : a.1.card = b ∧ a.2.card = b ∧ Disjoint a.1 a.2
    · simp only [E, if_pos h]
      have hcy := cylinder_le p (cross a.1 a.2) False (cross_not_diag h.2.2)
      simp only [iff_false, if_false, cross_card h.2.2, h.1, h.2.1] at hcy
      refine hcy.trans ?_
      have hc : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) =
          ENNReal.ofReal (1 - (p : ℝ)) := by
        change _ = ENNReal.ofReal ((unitInterval.symm p : unitInterval) : ℝ)
        rw [← unitInterval.coe_toNNReal (unitInterval.symm p), ENNReal.ofReal_coe_nnreal]
      rw [hc, ← ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2)]
      apply ENNReal.ofReal_le_ofReal
      have hnr : (n : ℝ) = 256 * (b : ℝ) := by exact_mod_cast hn
      have hpb : (p : ℝ) * b = 4096 := by nlinarith only [hp, hnr, congrArg (fun x : ℝ => (p : ℝ) * x) hnr]
      calc
        _ ≤ Real.exp (-(p : ℝ)) ^ (b * b) :=
          pow_le_pow_left₀ (sub_nonneg.mpr p.property.2) (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (-16) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          push_cast
          nlinarith only [hnr, congrArg (fun x : ℝ => (b : ℝ) * x) hpb]
    · simp [E, h]
  refine (measure_mono hsub).trans ((finite_union_const _ _ _ hE).trans ?_)
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  rw [← mul_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ _
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  linarith [Real.add_one_le_exp (16 : ℝ)]

theorem map_slice_le {n m b D R S : ℕ} {C L : ℝ} (p : unitInterval)
    (hC : 1 ≤ C) (hR : C * L ≤ R) (hS : C + L ≤ S)
    (hn : n = 256 * b) (hb : b = m ^ (2 * D)) (hD : S + R < D)
    (hm : 1048576 ≤ m) (hp : (p : ℝ) * n = 1048576)
    (H : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) p
      {G | (H, G) ∈ giantComparisonEvent n C L ∧ degreeGood H m ∧
        degreeGood G m ∧ holeGood G b} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  classical
  by_cases hh : degreeGood H m
  swap
  · simp [hh]
  let t : ℝ := (m : ℝ) ^ D
  have ht : 0 < t := pow_pos (by exact_mod_cast (show 0 < m by omega)) _
  let E (af : Finset (Fin n) × (Fin n → Fin n)) : Set (SimpleGraph (Fin n)) :=
    if ∀ z, (fiber af.1 af.2 z).card ≤ m ^ R then
      {G | ∃ u ∈ (edgePairs H af.1 af.2 S).powersetCard (4 * n), ∀ e ∈ u, e ∈ G.edgeSet}
    else ∅
  have hsub : {G | (H, G) ∈ giantComparisonEvent n C L ∧ degreeGood H m ∧
        degreeGood G m ∧ holeGood G b} ⊆ ⋃ af, E af := by
    rintro G ⟨⟨B, A, _, hA, _, f, _, hf⟩, _, hg, hj⟩
    have hbp : 0 < b := by rw [hb]; exact pow_pos (by omega : 0 < m) _
    obtain ⟨a, F, hF, hu⟩ := map_encodes hC hn hbp hg hj hA f hf hR hS
    exact Set.mem_iUnion.mpr ⟨(a, F), by simpa [E, hF] using hu⟩
  have hE (af : Finset (Fin n) × (Fin n → Fin n)) :
      SimpleGraph.binomialRandom (Fin n) p (E af) ≤
        ENNReal.ofReal (Real.exp (n : ℝ) / t ^ (4 * n)) := by
    by_cases h : ∀ z, (fiber af.1 af.2 z).card ≤ m ^ R
    · simp only [E, if_pos h]
      let s := edgePairs H af.1 af.2 S
      have hnd : ∀ e ∈ s, ¬ e.IsDiag := fun e he => (Finset.mem_filter.mp he).2
      refine (enough_edges_le p s hnd (4 * n) ht).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hc : (s.card : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ (S + R) := by
        exact_mod_cast edgePairs_card hh af.1 af.2 h
      have hval : (n : ℝ) = 256 * (m : ℝ) ^ (2 * D) := by
        have hnat : n = 256 * m ^ (2 * D) := hn.trans (congrArg (fun x => 256 * x) hb)
        exact_mod_cast hnat
      calc
        (s.card : ℝ) * (p : ℝ) * t ≤ ((n : ℝ) * (m : ℝ) ^ (S + R)) * (p : ℝ) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc p.property.1) ht.le
        _ = 1048576 * (m : ℝ) ^ (S + R + D) := by
          rw [pow_add (m : ℝ) (S + R) D, ← hp]
          dsimp [t]
          ring
        _ ≤ (m : ℝ) ^ (S + R + D + 1) := by
          rw [pow_succ, mul_comm ((m : ℝ) ^ (S + R + D))]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
        _ ≤ (m : ℝ) ^ (2 * D) :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by omega)
        _ ≤ n := by
          rw [hval]
          linarith only [show 0 ≤ (m : ℝ) ^ (2 * D) by positivity]
    · simp [E, h]
  refine (measure_mono hsub).trans ((finite_union_const _ _ _ hE).trans ?_)
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun]
  rw [← mul_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hex : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simpa using Real.exp_nat_mul 1 n
  have ht2 : (n : ℝ) = 256 * t ^ 2 := by
    have hnat : n = 256 * (m ^ D) ^ 2 := by
      rw [hn, hb, ← pow_mul, Nat.mul_comm 2 D]
    dsimp [t]
    exact_mod_cast hnat
  have hnp : 0 < (n : ℝ) := by rw [ht2]; positivity
  have hnc : (1048576 : ℝ) ≤ n := by
    rw [← hp]
    exact mul_le_of_le_one_left hnp.le p.property.2
  rw [hex, pow_mul t 4 n, ← div_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ _
  have hid : (2 * (n : ℝ) * Real.exp 1) / t ^ 4 =
      131072 * Real.exp 1 / (n : ℝ) := by
    field_simp
    rw [ht2]
    ring
  rw [← mul_div_assoc, hid]
  apply (div_le_iff₀ hnp).2
  linarith [Real.exp_one_lt_d9]

instance graphSingleton (n : ℕ) : MeasurableSingletonClass (SimpleGraph (Fin n)) where
  measurableSet_singleton G := by
    have h : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) := by
      ext H
      exact ⟨fun h => congrArg SimpleGraph.edgeSet h,
        fun h => SimpleGraph.edgeSet_injective h⟩
    rw [h]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)

theorem comparison_le {n m b D R S : ℕ} {C L : ℝ} (p : unitInterval)
    (hC : 1 ≤ C) (hR : C * L ≤ R) (hS : C + L ≤ S)
    (hn : n = 256 * b) (hb : b = m ^ (2 * D)) (hD : S + R < D)
    (hm : 1048576 ≤ m) (hp : (p : ℝ) * n = 1048576)
    (hsmall : (n : ℝ) * (Real.exp 2097152 / (2 : ℝ) ^ m) ≤ 1 / 8) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    (μ.prod μ) (giantComparisonEvent n C L) ≤ 1 / 2 := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let Bad : Set (SimpleGraph (Fin n)) := {G | ¬ degreeGood G m}
  let Hole : Set (SimpleGraph (Fin n)) := {G | ¬ holeGood G b}
  let Good : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    {gh | gh ∈ giantComparisonEvent n C L ∧ degreeGood gh.1 m ∧
      degreeGood gh.2 m ∧ holeGood gh.2 b}
  have hbp : 0 < b := by rw [hb]; exact pow_pos (by omega) _
  have hn3 : 3 ≤ n := by omega
  let q := ENNReal.ofReal (1 / 8 : ℝ)
  have hnum : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ q := by
    have hnum' : (1 / 2 : ℝ) ^ n ≤ 1 / 8 := by
      calc
        _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn3
        _ = _ := by norm_num
    exact ENNReal.ofReal_le_ofReal hnum'
  have hbad : μ Bad ≤ q := (degree_bad_le p hp).trans (ENNReal.ofReal_le_ofReal hsmall)
  have hhole : μ Hole ≤ q := (hole_bad_le p hn hp hbp).trans hnum
  have hgood : (μ.prod μ) Good ≤ q := by
    have hmeas : MeasurableSet Good := (Set.to_countable Good).measurableSet
    rw [Measure.prod_apply hmeas]
    calc
      _ ≤ ∫⁻ H, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ∂μ :=
        lintegral_mono fun H => map_slice_le p hC hR hS hn hb hD hm hp H
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by simp
      _ ≤ _ := hnum
  have hsub : giantComparisonEvent n C L ⊆
      ((Bad ×ˢ univ ∪ univ ×ˢ Bad) ∪ univ ×ˢ Hole) ∪ Good := by
    rintro ⟨x, y⟩ h
    by_cases h₁ : degreeGood x m <;> by_cases h₂ : degreeGood y m <;>
      by_cases h₃ : holeGood y b <;> simp [Bad, Hole, Good, h, h₁, h₂, h₃]
  change (μ.prod μ) (giantComparisonEvent n C L) ≤ _
  refine (measure_mono hsub).trans (measure_union_le _ _ |>.trans ?_)
  calc
    _ ≤ (((μ.prod μ) (Bad ×ˢ univ) + (μ.prod μ) (univ ×ˢ Bad)) +
        (μ.prod μ) (univ ×ˢ Hole)) + (μ.prod μ) Good := by
      refine add_le_add ((measure_union_le _ _).trans ?_) le_rfl
      exact add_le_add (measure_union_le _ _) le_rfl
    _ ≤ q + q + q + q := by
      simp only [Measure.prod_prod, measure_univ, one_mul, mul_one]
      exact add_le_add (add_le_add (add_le_add hbad hbad) hhole) hgood
    _ = 1 / 2 := by
      dsimp [q]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]

theorem no_limit_one (f : ℕ → ℝ≥0∞) (hf : Tendsto f atTop (nhds 1))
    (hsmall : ∀ N, ∃ n ≥ N, f n ≤ 1 / 2) : False := by
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
  have hev := (tendsto_order.mp hf).1 (1 / 2) hhalf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, hfn⟩ := hsmall N
  exact (not_lt_of_ge hfn) (hN n hn)

theorem degree_eventually_small (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((256 * m ^ (2 * D) : ℕ) : ℝ) *
      (Real.exp 2097152 / (2 : ℝ) ^ m) ≤ 1 / 8 := by
  let k := 2 * D
  let a : ℝ := (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)
  let E := Real.exp 2097152
  have ha : 0 < a := by
    have h : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    dsimp [a]
    positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * (256 * E * a))
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_one_lt_d9, sq_nonneg (Real.exp (1 / 2 : ℝ) - 2)]
  filter_upwards [eventually_ge_atTop (max 1 M)] with m hm
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
  have hp : Real.exp ((m : ℝ) / 2) ≤ (2 : ℝ) ^ m := by
    have he : Real.exp ((m : ℝ) / 2) = Real.exp (1 / 2) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hhalf _
  have hpower : (m : ℝ) ^ (k + 1) / a ≤ (2 : ℝ) ^ m := by
    have he : (m : ℝ) ^ (k + 1) / a =
        ((m : ℝ) / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [div_pow, div_div]
    rw [he]
    exact (Real.pow_div_factorial_le_exp _ (by positivity) _).trans hp
  have hbound : (m : ℝ) ^ k / (2 : ℝ) ^ m ≤ a / m := by
    apply (div_le_div_iff₀ (by positivity) hm₀).2
    simpa [pow_succ, mul_comm ((2 : ℝ) ^ m) a] using (div_le_iff₀ ha).1 hpower
  calc
    _ = (256 * E) * ((m : ℝ) ^ k / (2 : ℝ) ^ m) := by
      push_cast
      dsimp [k, E]
      ring
    _ ≤ (256 * E) * (a / m) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ 1 / 8 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hm₀).2 (by linarith)

end
end Mo145386

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145386.main) := by
  intro h
  obtain ⟨C, L, hC, _, hc⟩ := h 1048576 (by norm_num)
  apply Mo145386.no_limit_one _ hc
  intro N
  obtain ⟨R, hR⟩ := exists_nat_gt (C * L)
  obtain ⟨S, hS⟩ := exists_nat_gt (C + L)
  let D := S + R + 1
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Mo145386.degree_eventually_small D)
  let m := max M (max (N + 1) 1048576)
  have hm : 1048576 ≤ m := by dsimp [m]; omega
  have hmM : M ≤ m := le_max_left _ _
  let b := m ^ (2 * D)
  let n := 256 * b
  have hmb : m ≤ b := Nat.le_self_pow (by dsimp [D]; omega) _
  have hmn : m ≤ n := by dsimp only [n]; omega
  have hN : N ≤ n := by
    have : N + 1 ≤ m := by dsimp [m]; omega
    omega
  have hv : 0 < n ∧ (0 : ℝ) ≤ 1048576 ∧ (1048576 : ℝ) ≤ n :=
    ⟨by omega, by norm_num, by exact_mod_cast hm.trans hmn⟩
  let p : unitInterval := ⟨1048576 / (n : ℝ), by positivity,
    (div_le_one (Nat.cast_pos.mpr hv.1)).2 hv.2.2⟩
  have hp : (p : ℝ) * n = 1048576 :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨n, hN, ?_⟩
  rw [giantComparisonProbability, dif_pos hv]
  exact Mo145386.comparison_le p hC hR.le hS.le rfl rfl (by dsimp [D]; omega) hm hp (hM m hmM)
