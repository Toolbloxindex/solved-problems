-- sprint: S75
-- Folded-disk construction from factory job 6de2351aeca2474990d67938264ec7d4.
import OMAStatements.S_mo_364554

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace OMA

theorem mo364554_push_off
    {X K : Type*} [MetricSpace X] [MetricSpace K] [CompactSpace K]
    (p : X) (V : Set (X × X)) (f : C(V × unitInterval, X))
    (hf : ∀ q : V, f (q, 0) = q.val.1 ∧ f (q, 1) = q.val.2)
    (hi : ∀ q : V, (q.val.1 ≠ q.val.2 → Function.Injective (fun t => f (q, t))))
    (g : C(K, X)) (hg : ∀ k, (g k, p) ∈ V) (hne : ∀ k, g k ≠ p)
    (N : Set X) (hN : N ∈ 𝓝 p) :
    ∃ H : C(K × unitInterval, X),
      (∀ k, H (k, 0) = g k) ∧ (∀ z, H z ≠ p) ∧ (∀ k, H (k, 1) ∈ N) := by
  let G : C(K, V) :=
    ⟨fun k => ⟨(g k, p), hg k⟩, (g.continuous.prodMk continuous_const).subtype_mk _⟩
  let F : C(K × unitInterval, X) :=
    f.comp ⟨fun z => (G z.1, z.2),
      (G.continuous.comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hu : UniformContinuous (fun z => F z) := CompactSpace.uniformContinuous_of_continuous F.continuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  let a : ℝ := min (δ / 2) (1 / 2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : a ≤ 1 / 2 := min_le_right _ _
  have haδ : a < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let t : unitInterval := ⟨1 - a, by constructor <;> linarith⟩
  let scale : K × unitInterval → unitInterval :=
    fun z => ⟨(z.2 : ℝ) * (t : ℝ), unitInterval.mul_mem z.2.property t.property⟩
  have hc : Continuous scale :=
    ((continuous_subtype_val.comp continuous_snd).mul continuous_const).subtype_mk _
  refine ⟨F.comp ⟨fun z => (z.1, scale z), continuous_fst.prodMk hc⟩, ?_, ?_, ?_⟩
  · intro k
    have hs : scale (k, 0) = 0 := Subtype.ext (zero_mul _)
    change F (k, scale (k, 0)) = g k
    rw [hs]
    exact (hf (G k)).1
  · rintro ⟨k, s⟩ hs
    change f (G k, scale (k, s)) = p at hs
    have heq : scale (k, s) = 1 := hi (G k) (hne k) (hs.trans (hf (G k)).2.symm)
    have hlt : ((scale (k, s) : unitInterval) : ℝ) < 1 := by
      change (s : ℝ) * (1 - a) < 1
      calc
        (s : ℝ) * (1 - a) ≤ 1 * (1 - a) :=
          mul_le_mul_of_nonneg_right s.property.2 (by linarith)
        _ < 1 := by linarith
    rw [heq] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  · intro k
    have hs : scale (k, 1) = t := Subtype.ext (one_mul _)
    change F (k, scale (k, 1)) ∈ N
    rw [hs]
    apply hball
    have hd : dist (k, t) (k, (1 : unitInterval)) < δ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hδ, ?_⟩
      change |1 - a - 1| < δ
      rw [show 1 - a - 1 = -a by ring, abs_neg, abs_of_pos ha]
      exact haδ
    have hh := hclose hd
    change dist (F (k, t)) p < ε
    rwa [show F (k, 1) = p from (hf (G k)).2] at hh

def mo364554_Bad {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    (p : X) : Prop :=
  ∀ W ∈ 𝓝 p, ∃ g : C(K, X),
    (∀ k, g k ∈ W ∧ g k ≠ p) ∧
      ∃ N ∈ 𝓝 p, ∀ H : C(K × unitInterval, X),
        (∀ k, H (k, 0) = g k) → (∀ z, H z ≠ p) → ∃ k, H (k, 1) ∉ N

theorem mo364554_obstruction
    {X K : Type*} [MetricSpace X] [MetricSpace K] [CompactSpace K]
    (p : X)
    (hbad : mo364554_Bad (K := K) p) :
    ¬ ∃ (V : Set (X × X)) (hV : V ∈ 𝓝ˢ (Set.diagonal X))
        (f : C(V × unitInterval, X)),
        (∀ q : V, f (q, 0) = q.val.1 ∧ f (q, 1) = q.val.2) ∧
        (∀ (x : X) (t : unitInterval),
          f (⟨(x, x), subset_of_mem_nhdsSet hV rfl⟩, t) = x) ∧
        (∀ q : V, (q.val.1 ≠ q.val.2 → Function.Injective (fun t => f (q, t)))) := by
  rintro ⟨V, hV, f, hf, _, hi⟩
  have hp : V ∈ 𝓝 (p, p) := mem_nhdsSet_iff_forall.mp hV (p, p) rfl
  have hW : (fun x : X => (x, p)) ⁻¹' V ∈ 𝓝 p :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hp
  obtain ⟨g, hg, N, hN, hbad'⟩ := hbad _ hW
  obtain ⟨H, H₀, Hne, H₁⟩ :=
    mo364554_push_off p V f hf hi g (fun k => (hg k).1) (fun k => (hg k).2) N hN
  obtain ⟨k, hk⟩ := hbad' H H₀ Hne
  exact hk (H₁ k)

theorem mo364554_covering_obstruction
    {X K E B : Type*} [MetricSpace X] [MetricSpace K] [CompactSpace K]
    [TopologicalSpace E] [TopologicalSpace B]
    (p : X) (c : E → B) (hc : IsCoveringMap c)
    (N : Set X)
    (m : C({x : X // x ≠ p}, B))
    (s : C({x : X // x ∈ N ∧ x ≠ p}, E))
    (hs : ∀ x, c (s x) = m ⟨x.val, x.property.2⟩)
    (g : C(K, X)) (hne : ∀ k, g k ≠ p)
    (hg : ¬ ∃ l : C(K, E), ∀ k, c (l k) = m ⟨g k, hne k⟩)
    (H : C(K × unitInterval, X)) (H₀ : ∀ k, H (k, 0) = g k)
    (Hne : ∀ z, H z ≠ p) :
    ∃ k, H (k, 1) ∉ N := by
  by_contra! h
  let base : C(unitInterval × K, {x : X // x ≠ p}) :=
    ⟨fun z => ⟨H (z.2, σ z.1), Hne _⟩,
      (H.continuous.comp (continuous_snd.prodMk
        (unitInterval.continuous_symm.comp continuous_fst))).subtype_mk _⟩
  let init : C(K, E) := s.comp ⟨fun k => ⟨H (k, 1), h k, Hne _⟩,
    (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hc₀ : ∀ k, (m.comp base) (0, k) = c (init k) := by
    intro k
    rw [show c (init k) = m ⟨H (k, 1), Hne _⟩ from hs _]
    change m ⟨H (k, σ 0), Hne _⟩ = _
    congr 1
    apply Subtype.ext
    simp
  let lift := hc.liftHomotopy (m.comp base) init hc₀
  apply hg
  refine ⟨lift.comp ⟨fun k => (1, k), continuous_const.prodMk continuous_id⟩, ?_⟩
  intro k
  have hl := congrFun (hc.liftHomotopy_lifts (m.comp base) init hc₀) (1, k)
  change c (lift (1, k)) = m ⟨H (k, σ 1), Hne _⟩ at hl
  change c (lift (1, k)) = _
  rw [hl]
  congr 1
  apply Subtype.ext
  simpa using H₀ k

def mo364554_axes {P : Type*} (p : P) : Set (ℕ → P) :=
  {x | ∀ i j, x i ≠ p → x j ≠ p → i = j}

def mo364554_axesPt {P : Type*} (p : P) : mo364554_axes p :=
  ⟨fun _ => p, fun _ _ h _ => (h rfl).elim⟩

def mo364554_axis {P : Type*} [TopologicalSpace P] (p : P) (n : ℕ) :
    C(P, mo364554_axes p) := by
  let f : P → ℕ → P := fun q i => if i = n then q else p
  have hc : Continuous f := continuous_pi fun i => by
    by_cases h : i = n
    · have hI : Continuous (fun x : P => x) := continuous_id
      simpa only [f, if_pos h] using hI
    · simpa [f, h] using (continuous_const : Continuous fun _ : P => p)
  have hm : ∀ q, f q ∈ mo364554_axes p := by
    intro q i j hi hj
    have hi' : i = n := by by_contra h; exact hi (by simp [f, h])
    have hj' : j = n := by by_contra h; exact hj (by simp [f, h])
    exact hi'.trans hj'.symm
  exact ⟨fun q => ⟨f q, hm q⟩, hc.subtype_mk hm⟩

theorem mo364554_axis_apply {P : Type*} [TopologicalSpace P]
    (p q : P) (n i : ℕ) :
    (mo364554_axis p n q).val i = if i = n then q else p := rfl

theorem mo364554_axes_closed {P : Type*} [TopologicalSpace P] [T1Space P] (p : P) :
    IsClosed (mo364554_axes p) := by
  have heq : mo364554_axes p =
      ⋂ (i : ℕ), ⋂ (j : ℕ), if i = j then univ else
        ((fun x : ℕ → P => x i) ⁻¹' {p}) ∪ ((fun x : ℕ → P => x j) ⁻¹' {p}) := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx i j
      split_ifs with h
      · trivial
      · exact not_not.mp (fun h' => h (hx i j
          (fun hi => h' (Or.inl hi)) (fun hj => h' (Or.inr hj))))
    · intro hx i j hi hj
      by_contra h
      specialize hx i j
      rw [if_neg h] at hx
      exact hx.elim hi hj
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  split_ifs
  · exact isClosed_univ
  · exact (isClosed_singleton.preimage (continuous_apply i)).union
      (isClosed_singleton.preimage (continuous_apply j))

theorem mo364554_axes_shrink {P : Type*} [TopologicalSpace P] (p : P)
    (W : Set (mo364554_axes p)) (hW : W ∈ 𝓝 (mo364554_axesPt p)) :
    ∃ n, ∀ q, mo364554_axis p n q ∈ W := by
  let G : ℕ × P → mo364554_axes p := fun z => mo364554_axis p z.1 z.2
  have hG : Tendsto G (atTop ×ˢ (⊤ : Filter P)) (𝓝 (mo364554_axesPt p)) := by
    rw [nhds_subtype_eq_comap, tendsto_comap_iff]
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h : (fun z : ℕ × P => (G z).val i) =ᶠ[atTop ×ˢ (⊤ : Filter P)]
        (fun _ => p) := by
      refine eventually_prod_iff.mpr ⟨fun n => i < n, eventually_gt_atTop i,
        fun _ => True, eventually_top.mpr fun _ => trivial, ?_⟩
      intro n hn q _
      change (mo364554_axis p n q).val i = p
      rw [mo364554_axis_apply, if_neg (ne_of_lt hn)]
    exact Tendsto.congr' h.symm tendsto_const_nhds
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp (hG.eventually hW)
  obtain ⟨n, hn⟩ := ha.exists
  exact ⟨n, fun q => hab hn (eventually_top.mp hb q)⟩

theorem mo364554_axes_transfer
    {P K : Type*} [TopologicalSpace P] [T1Space P] [TopologicalSpace K]
    (p : P) (g : C(K, P)) (hne : ∀ k, g k ≠ p)
    (N : Set P) (hN : N ∈ 𝓝 p)
    (hbad : ∀ H : C(K × unitInterval, P),
      (∀ k, H (k, 0) = g k) → (∀ z, H z ≠ p) → ∃ k, H (k, 1) ∉ N)
    (W : Set (mo364554_axes p)) (hW : W ∈ 𝓝 (mo364554_axesPt p)) :
    ∃ g' : C(K, mo364554_axes p),
      (∀ k, g' k ∈ W ∧ g' k ≠ mo364554_axesPt p) ∧
        ∃ N' ∈ 𝓝 (mo364554_axesPt p), ∀ H : C(K × unitInterval, mo364554_axes p),
          (∀ k, H (k, 0) = g' k) → (∀ z, H z ≠ mo364554_axesPt p) →
            ∃ k, H (k, 1) ∉ N' := by
  obtain ⟨n, hn⟩ := mo364554_axes_shrink p W hW
  let pr : C(mo364554_axes p, P) :=
    ⟨fun x => x.val n, (continuous_apply n).comp continuous_subtype_val⟩
  have hpr : ∀ q, pr (mo364554_axis p n q) = q := by
    intro q
    change (mo364554_axis p n q).val n = q
    simp [mo364554_axis_apply]
  refine ⟨(mo364554_axis p n).comp g, ?_, pr ⁻¹' N,
    pr.continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
  · refine fun k => ⟨hn _, ?_⟩
    intro he
    have := congrArg pr he
    change pr (mo364554_axis p n (g k)) = p at this
    exact hne k ((hpr _).symm.trans this)
  · intro H h₀ hH
    apply hbad (pr.comp H)
    · intro k
      change pr (H (k, 0)) = g k
      rw [h₀ k]
      exact hpr _
    · rintro ⟨k, t⟩
      let S : ℕ → Set unitInterval := fun i => {s | (H (k, s)).val i ≠ p}
      have hopen : ∀ i, IsOpen (S i) := fun i => isClosed_singleton.isOpen_compl.preimage
        ((continuous_apply i).comp (continuous_subtype_val.comp
          (H.continuous.comp (continuous_const.prodMk continuous_id))))
      have hs : (S n)ᶜ = ⋃ i : {i : ℕ // i ≠ n}, S i.val := by
        ext u
        simp only [mem_compl_iff, mem_iUnion]
        constructor
        · intro hu
          have hex : ∃ i, (H (k, u)).val i ≠ p := by
            by_contra! h
            exact hH (k, u) (Subtype.ext (funext h))
          obtain ⟨i, hi⟩ := hex
          have hu' : (H (k, u)).val n = p := by
            by_contra hnu
            exact hu hnu
          exact ⟨⟨i, fun hei => hi (hei.symm ▸ hu')⟩, hi⟩
        · rintro ⟨i, hi⟩ hn'
          exact i.property ((H (k, u)).property i.val n hi hn')
      have hclosed : IsClosed (S n) := isOpen_compl_iff.mp (hs ▸ isOpen_iUnion
        (fun i : {i : ℕ // i ≠ n} => hopen i.val))
      have hmem : (0 : unitInterval) ∈ S n := by
        change pr (H (k, 0)) ≠ p
        rw [h₀ k]
        exact (hpr _).symm ▸ hne k
      have ht : t ∈ S n := by
        rw [IsClopen.eq_univ ⟨hclosed, hopen n⟩ ⟨0, hmem⟩]
        trivial
      exact ht

theorem mo364554_axes_retract
    {P : Type*} [MetricSpace P] [CompactSpace P] (p : P)
    (H : C(P × unitInterval, P))
    (h₀ : ∀ q, H (q, 0) = q) (h₁ : ∀ q, H (q, 1) = p)
    (hp : ∀ t, H (p, t) = p) :
    ∃ r : C((ℕ → P), mo364554_axes p), ∀ x : mo364554_axes p, r x.val = x := by
  let w : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ i
  have hw (i) : 0 < w i := by dsimp [w]; positivity
  have hws : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let a : ℕ → (ℕ → P) → ℝ := fun i x => w i * min (dist (x i) p) 1
  have ha (i : ℕ) (x : ℕ → P) : 0 ≤ a i x :=
    mul_nonneg (hw i).le (le_min dist_nonneg zero_le_one)
  have hal (i : ℕ) (x : ℕ → P) : a i x ≤ w i :=
    mul_le_of_le_one_right (hw i).le (min_le_right _ _)
  have haz (i : ℕ) (x : ℕ → P) : a i x = 0 ↔ x i = p := by
    change w i * min (dist (x i) p) 1 = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (ne_of_gt (hw i))]
    constructor
    · intro h
      by_contra hn
      have hh := lt_min (dist_pos.mpr hn) zero_lt_one
      linarith
    · intro h
      rw [h, dist_self, min_eq_left zero_le_one]
  have hat (j : ℕ) : Continuous (a j) := continuous_const.mul
    (((continuous_apply j).dist continuous_const).min continuous_const)
  let b : ℕ → ℕ → (ℕ → P) → ℝ := fun i j x => if j = i then 0 else a j x
  have hb (i j : ℕ) (x : ℕ → P) : 0 ≤ b i j x := by
    by_cases h : j = i <;> simp [b, h, ha]
  have hbl (i j : ℕ) (x : ℕ → P) : b i j x ≤ w j := by
    by_cases h : j = i
    · simpa only [b, if_pos h] using (hw j).le
    · simpa only [b, if_neg h] using hal j x
  let B : ℕ → (ℕ → P) → ℝ := fun i x => ∑' j, b i j x
  have hB (i : ℕ) : Continuous (B i) := by
    refine continuous_tsum (f := b i) ?_ hws ?_
    · intro j
      by_cases h : j = i
      · simpa [b, h] using (continuous_const : Continuous fun _ : ℕ → P => (0 : ℝ))
      · simpa only [b, if_neg h] using hat j
    · intro j x
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb i j x)] using hbl i j x
  have hBn (i : ℕ) (x : ℕ → P) : 0 ≤ B i x := tsum_nonneg fun j => hb i j x
  have hBa {i j : ℕ} (h : j ≠ i) (x : ℕ → P) : a j x ≤ B i x := by
    have hs : Summable fun k => b i k x :=
      hws.of_nonneg_of_le (fun k => hb i k x) (fun k => hbl i k x)
    simpa [b, h] using hs.le_tsum j (fun k _ => hb i k x)
  let T : ℕ → (ℕ → P) → unitInterval := fun i x =>
    ⟨min 1 (B i x / a i x),
      le_min zero_le_one (div_nonneg (hBn i x) (ha i x)), min_le_left _ _⟩
  let F : (ℕ → P) → ℕ → P := fun x i => H (x i, T i x)
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x i = p
    · have huc : UniformContinuous (fun z => H z) :=
        CompactSpace.uniformContinuous_of_continuous H.continuous
      refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc ε hε
      have hn : (fun y : ℕ → P => y i) ⁻¹' Metric.ball (x i) δ ∈ 𝓝 x :=
        (continuous_apply i).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
      filter_upwards [hn] with y hy
      change dist (y i) (x i) < δ at hy
      change dist (H (y i, T i y)) (H (x i, T i x)) < ε
      have hr : H (x i, T i x) = H (x i, T i y) := by rw [h, hp, hp]
      rw [hr]
      apply hdist
      simpa [Prod.dist_eq, dist_self, max_lt_iff, hδ] using hy
    · have hd : ContinuousAt (fun y => B i y / a i y) x :=
        (hB i).continuousAt.div (hat i).continuousAt (mt (haz i x).mp h)
      have htc : ContinuousAt (T i) x := by
        change Tendsto (T i) (𝓝 x) (𝓝 (T i x))
        have hnhds : 𝓝 (T i x) = comap Subtype.val (𝓝 (T i x).val) :=
          nhds_subtype_eq_comap (x := (T i x).val) (h := (T i x).property)
        rw [hnhds, tendsto_comap_iff]
        exact (continuous_const : Continuous fun _ : ℕ → P => (1 : ℝ)).continuousAt.min hd
      exact H.continuous.continuousAt.comp ((continuous_apply i).continuousAt.prodMk htc)
  have hsupport (x : ℕ → P) (i : ℕ) (h : F x i ≠ p) : B i x < a i x := by
    have hne : a i x ≠ 0 := by
      intro hz
      have hxi := (haz i x).mp hz
      exact h (show H (x i, T i x) = p by rw [hxi, hp])
    have hpos := lt_of_le_of_ne (ha i x) hne.symm
    by_contra! hle
    have ht : T i x = 1 := Subtype.ext (min_eq_left ((le_div_iff₀ hpos).mpr (by simpa)))
    exact h (show H (x i, T i x) = p by rw [ht, h₁])
  have hm (x : ℕ → P) : F x ∈ mo364554_axes p := by
    intro i j hi hj
    by_contra h
    have hi' := hsupport x i hi
    have hj' := hsupport x j hj
    linarith [hBa h x, hBa (Ne.symm h) x]
  refine ⟨⟨fun x => ⟨F x, hm x⟩, hF.subtype_mk hm⟩, ?_⟩
  intro x
  apply Subtype.ext
  funext i
  change H (x.val i, T i x.val) = x.val i
  by_cases h : x.val i = p
  · rw [h, hp]
  · have hz : B i x.val = 0 := by
      suffices hz : (fun j => b i j x.val) = (fun _ => 0) by simp [B, hz]
      funext j
      by_cases he : j = i
      · simp [b, he]
      · have hxj : x.val j = p := by
          by_contra hj
          exact he (x.property j i hj h)
        simp [b, he, (haz j x.val).mpr hxj]
    have ht : T i x.val = 0 := by
      apply Subtype.ext
      change min 1 (B i x.val / a i x.val) = 0
      rw [hz, zero_div, min_eq_right zero_le_one]
    rw [ht, h₀]

universe u

theorem mo364554_compatible_metric (X : Type u) [t : TopologicalSpace X]
    [MetrizableSpace X] :
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t := by
  obtain ⟨v, hv, hc⟩ := PseudoMetrizableSpace.exists_countably_generated (X := X)
  have ht : @T0Space X v.toTopologicalSpace := by rw [hv]; infer_instance
  let : UniformSpace X := v
  let : (uniformity X).IsCountablyGenerated := hc
  let : @T0Space X v.toTopologicalSpace := ht
  exact ⟨UniformSpace.metricSpace X, hv⟩

theorem mo364554_axes_ANR {P : Type u} [MetricSpace P]
    [TietzeExtension.{u,u} P] (p : P)
    (R : C((ℕ → P), mo364554_axes p)) (hR : ∀ x : mo364554_axes p, R x.val = x)
    (m : MetricSpace (mo364554_axes p))
    (hm : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (mo364554_axes p))) :
    @OMA.S_mo_364554.IsMetricANR (mo364554_axes p) m := by
  intro Y _ e he
  have he' : IsClosedEmbedding e := by
    change @IsClosedEmbedding (mo364554_axes p) Y inferInstance _ e
    rw [← hm]
    exact he
  let incl : C(mo364554_axes p, ℕ → P) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨G, hG⟩ := incl.exists_extension he'
  refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
  rw [hm]
  refine ⟨R.comp (G.comp ⟨Subtype.val, continuous_subtype_val⟩), fun x => ?_⟩
  have hx := ContinuousMap.congr_fun hG x
  change G (e x) = x.val at hx
  change R (G (e x)) = x
  rw [hx, hR]

theorem mo364554_piece_disproof
    {P : Type u} [MetricSpace P] [CompactSpace P] [TietzeExtension.{u,u} P]
    {K : Type} [MetricSpace K] [CompactSpace K]
    (p : P) (D : C(P × unitInterval, P))
    (h₀ : ∀ q, D (q, 0) = q) (h₁ : ∀ q, D (q, 1) = p)
    (hp : ∀ t, D (p, t) = p)
    (g : C(K, P)) (hne : ∀ k, g k ≠ p)
    (N : Set P) (hN : N ∈ 𝓝 p)
    (hbad : ∀ H : C(K × unitInterval, P),
      (∀ k, H (k, 0) = g k) → (∀ z, H z ≠ p) → ∃ k, H (k, 1) ∉ N) :
    ¬ (type_of% @OMA.S_mo_364554.main.{u}) := by
  intro proposed
  let X := ↥(mo364554_axes p)
  obtain ⟨m, hm⟩ := mo364554_compatible_metric X
  have hcX : @CompactSpace X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [hm]
    exact isCompact_iff_compactSpace.mp (mo364554_axes_closed p).isCompact
  obtain ⟨R, hR⟩ := mo364554_axes_retract p D h₀ h₁ hp
  have hX := mo364554_axes_ANR p R hR m hm
  have hb : @mo364554_Bad X K m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (mo364554_axesPt p) := by
    rw [hm]
    exact mo364554_axes_transfer p g hne N hN hbad
  exact @mo364554_obstruction X K m inferInstance inferInstance
    (mo364554_axesPt p) hb (@proposed X m hcX hX)



def mo364554_simplex {ι : Type*} [Fintype ι] (s : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, i ∉ s → x i = 0}

theorem mo364554_simplex_compact {ι : Type*} [Fintype ι] (s : Finset ι) :
    IsCompact (mo364554_simplex s) := by
  classical
  have he : mo364554_simplex s =
      {x | ∀ i, 0 ≤ x i} ∩ ({x | (∑ i, x i) = 1} ∩
        {x | ∀ i, i ∉ s → x i = 0}) := by ext x; rfl
  have hclosed : IsClosed (mo364554_simplex s) := by
    rw [he]
    have hn : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
      have he₀ : {x : ι → ℝ | ∀ i, 0 ≤ x i} =
          ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} := by ext x; simp
      rw [he₀]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    refine hn.inter
      ((isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
        continuous_const).inter ?_)
    have he' : {x : ι → ℝ | ∀ i, i ∉ s → x i = 0} =
        ⋂ i : {i // i ∉ s}, {x : ι → ℝ | x i.val = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [he']
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i.val) continuous_const
  apply (isCompact_Icc (α := ι → ℝ) (a := 0) (b := 1)).of_isClosed_subset hclosed
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  have hi : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  rwa [hx.2.1] at hi

def mo364554_poly {ι : Type*} [Fintype ι] (S : Finset (Finset ι)) : Set (ι → ℝ) :=
  ⋃ s : {s // s ∈ S}, mo364554_simplex s.val

theorem mo364554_poly_compact {ι : Type*} [Fintype ι] (S : Finset (Finset ι)) :
    IsCompact (mo364554_poly S) :=
  isCompact_iUnion fun s => mo364554_simplex_compact s.val

theorem mo364554_poly_neighborhood {ι : Type*} [Fintype ι] (S : Finset (Finset ι))
    (p : mo364554_poly S) :
    ∃ (U : Set (ι → ℝ)) (_ : IsOpen U) (hU : mo364554_poly S ⊆ U)
      (r : C(U, mo364554_poly S)), ∀ z : mo364554_poly S, r ⟨z.val, hU z.property⟩ = z := by
  classical
  let d : (ι → ℝ) → ℝ := fun x => Metric.infDist x (mo364554_poly S)
  let a : (ι → ℝ) → ι → ℝ := fun x i => max 0 (x i - d x)
  let D : (ι → ℝ) → ℝ := fun x => ∑ i, a x i
  have ha (i : ι) : Continuous (fun x => a x i) :=
    continuous_const.max ((continuous_apply i).sub (Metric.continuous_infDist_pt _))
  have hD : Continuous D := continuous_finsetSum _ (fun i _ => ha i)
  let U : Set (ι → ℝ) := {x | 0 < D x}
  have hon (z : mo364554_poly S) : ∀ i, a z.val i = z.val i := by
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp z.property
    intro i
    change max 0 (z.val i - d z.val) = z.val i
    rw [show d z.val = 0 from Metric.infDist_zero_of_mem z.property, sub_zero]
    exact max_eq_right (hs.1 i)
  have hsum (z : mo364554_poly S) : D z.val = 1 := by
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp z.property
    change (∑ i, a z.val i) = 1
    simp only [hon z, hs.2.1]
  have hU : mo364554_poly S ⊆ U := fun z hz => by
    change 0 < D z
    rw [hsum ⟨z, hz⟩]
    exact zero_lt_one
  let F : U → ι → ℝ := fun x i => a x.val i / D x.val
  have hF : Continuous F := continuous_pi fun i =>
    ((ha i).comp continuous_subtype_val).div
      (hD.comp continuous_subtype_val) (fun x => ne_of_gt x.property)
  have hm (x : U) : F x ∈ mo364554_poly S := by
    obtain ⟨y, hy, hmin⟩ := (mo364554_poly_compact S).exists_isMinOn
      ⟨p.val, p.property⟩ (continuous_const.dist continuous_id).continuousOn
    have hdy : dist x.val y = d x.val := le_antisymm
      ((Metric.le_infDist ⟨p.val, p.property⟩).mpr (fun z hz => hmin hz))
      (Metric.infDist_le_dist_of_mem hy)
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨s, ?_⟩
    refine ⟨fun i => div_nonneg (le_max_left _ _) x.property.le, ?_, ?_⟩
    · change (∑ i, a x.val i / D x.val) = 1
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt x.property)
    · intro i hi
      have hh := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist x.val y)) i
      rw [Real.dist_eq, hs.2.2 i hi, sub_zero, hdy] at hh
      change max 0 (x.val i - d x.val) / D x.val = 0
      rw [max_eq_left (sub_nonpos.mpr (le_trans (le_abs_self _) hh)), zero_div]
  refine ⟨U, isOpen_lt continuous_const hD, hU,
    ⟨fun x => ⟨F x, hm x⟩, hF.subtype_mk hm⟩, ?_⟩
  intro x
  apply Subtype.ext
  funext i
  change a x.val i / D x.val = x.val i
  rw [hon x, hsum x, div_one]


theorem mo364554_global_retract
    {E : Type*} [MetricSpace E] {S : Set E} (hS : IsCompact S)
    (p : S) (H : C(S × unitInterval, S)) (h₀ : ∀ q, H (q, 0) = q)
    (h₁ : ∀ q, H (q, 1) = p)
    (U : Set E) (ho : IsOpen U) (hU : S ⊆ U)
    (r : C(U, S)) (hr : ∀ q : S, r ⟨q.val, hU q.property⟩ = q) :
    ∃ R : C(E, S), ∀ q : S, R q.val = q := by
  obtain ⟨ε, hε, hball⟩ := hS.exists_thickening_subset_open ho hU
  let d : E → ℝ := fun x => Metric.infDist x S
  let L : Set E := {x | d x ≤ ε / 2}
  let M : Set E := {x | ε / 2 ≤ d x}
  have hd : Continuous d := Metric.continuous_infDist_pt S
  have hL : IsClosed L := isClosed_le hd continuous_const
  have hM : IsClosed M := isClosed_le continuous_const hd
  have hsub : L ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_thickening_iff_infDist_lt ⟨p.val, p.property⟩]
    exact lt_of_le_of_lt hx (by linarith)
  let t : E → unitInterval := fun x => ⟨min 1 (d x / (ε / 2)),
    le_min zero_le_one (div_nonneg Metric.infDist_nonneg (by positivity)),
    min_le_left _ _⟩
  have ht : Continuous t :=
    (continuous_const.min (hd.div_const _)).subtype_mk _
  let f : L → S := fun x => H (r ⟨x.val, hsub x.property⟩, t x.val)
  have hf : Continuous f :=
    H.continuous.comp ((r.continuous.comp (continuous_subtype_val.subtype_mk _)).prodMk
      (ht.comp continuous_subtype_val))
  let R : E → S := fun x => if hx : x ∈ L then f ⟨x, hx⟩ else p
  have htop : ∀ x ∈ M, R x = p := by
    intro x hx
    by_cases h : x ∈ L
    · have he : d x = ε / 2 := le_antisymm h hx
      have he' : t x = 1 := by
        apply Subtype.ext
        change min 1 (d x / (ε / 2)) = 1
        rw [he, div_self (by positivity : ε / 2 ≠ 0), min_self]
      simpa only [R, dif_pos h, f, he'] using h₁ (r ⟨x, hsub h⟩)
    · simp [R, h]
  have hc : Continuous R := by
    have hc₁ : ContinuousOn R L := continuousOn_iff_continuous_domRestrict.mpr (by
      convert hf using 1
      funext x
      exact dif_pos x.property)
    have hc₂ : ContinuousOn R M :=
      continuous_const.continuousOn.congr htop
    have hu : L ∪ M = univ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => le_total (d x) (ε / 2)⟩
    exact continuousOn_univ.mp (hu ▸ hc₁.union_of_isClosed hc₂ hL hM)
  refine ⟨⟨R, hc⟩, fun q => ?_⟩
  have he : d q.val = 0 := Metric.infDist_zero_of_mem q.property
  have hq : q.val ∈ L := by
    change d q.val ≤ ε / 2
    rw [he]
    positivity
  have htz : t q.val = 0 := by
    apply Subtype.ext
    change min 1 (d q.val / (ε / 2)) = 0
    rw [he, zero_div, min_eq_right zero_le_one]
  show R q.val = q
  simp only [R, dif_pos hq, f, htz, hr, h₀]

universe v

theorem mo364554_poly_Tietze {ι : Type v} [Fintype ι] (S : Finset (Finset ι))
    (p : mo364554_poly S) (H : C(mo364554_poly S × unitInterval, mo364554_poly S))
    (h₀ : ∀ q, H (q, 0) = q) (h₁ : ∀ q, H (q, 1) = p) :
    TietzeExtension.{v,v} (mo364554_poly S) := by
  obtain ⟨U, hU, hsub, r, hr⟩ := mo364554_poly_neighborhood S p
  obtain ⟨R, hR⟩ := mo364554_global_retract (mo364554_poly_compact S) p H h₀ h₁ U hU hsub r hr
  exact TietzeExtension.of_retract ⟨Subtype.val, continuous_subtype_val⟩ R
    (ContinuousMap.ext hR)

theorem mo364554_poly_piece_disproof
    {ι : Type u} [Fintype ι] (S : Finset (Finset ι))
    {K : Type} [MetricSpace K] [CompactSpace K]
    (p : mo364554_poly S) (H : C(mo364554_poly S × unitInterval, mo364554_poly S))
    (h₀ : ∀ q, H (q, 0) = q) (h₁ : ∀ q, H (q, 1) = p)
    (g : C(K, mo364554_poly S)) (hne : ∀ k, g k ≠ p)
    (N : Set (mo364554_poly S)) (hN : N ∈ 𝓝 p)
    (hbad : ∀ F : C(K × unitInterval, mo364554_poly S),
      (∀ k, F (k, 0) = g k) → (∀ z, F z ≠ p) → ∃ k, F (k, 1) ∉ N) :
    ¬ (type_of% @OMA.S_mo_364554.main.{u}) := by
  let : CompactSpace (mo364554_poly S) :=
    isCompact_iff_compactSpace.mp (mo364554_poly_compact S)
  let : TietzeExtension.{u,u} (mo364554_poly S) := mo364554_poly_Tietze S p H h₀ h₁
  obtain ⟨U, hU, hsub, r, hr⟩ := mo364554_poly_neighborhood S p
  obtain ⟨R, hR⟩ := mo364554_global_retract (mo364554_poly_compact S) p H h₀ h₁ U hU hsub r hr
  let interp : mo364554_poly S × unitInterval → ι → ℝ :=
    fun z => (1 - (z.2 : ℝ)) • z.1.val + (z.2 : ℝ) • p.val
  have ht : Continuous (fun z : mo364554_poly S × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun z : mo364554_poly S × unitInterval => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hI : Continuous interp :=
    ((continuous_const.sub ht).smul hx).add (ht.smul continuous_const)
  let D : C(mo364554_poly S × unitInterval, mo364554_poly S) :=
    R.comp ⟨interp, hI⟩
  have d₀ (q : mo364554_poly S) : D (q, 0) = q := by
    change R ((1 - (0 : ℝ)) • q.val + (0 : ℝ) • p.val) = q
    simpa using hR q
  have d₁ (q : mo364554_poly S) : D (q, 1) = p := by
    change R ((1 - (1 : ℝ)) • q.val + (1 : ℝ) • p.val) = p
    simpa using hR p
  have dp (t : unitInterval) : D (p, t) = p := by
    change R ((1 - (t : ℝ)) • p.val + (t : ℝ) • p.val) = p
    rw [← add_smul, sub_add_cancel, one_smul, hR]
  exact mo364554_piece_disproof p D d₀ d₁ dp g hne N hN hbad



def mo364554_square : Set (unitInterval × unitInterval) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

theorem mo364554_square_closed : IsClosed mo364554_square := by
  change IsClosed ({z : unitInterval × unitInterval | z.1 = 0} ∪
    ({z | z.1 = 1} ∪ ({z | z.2 = 0} ∪ {z | z.2 = 1})))
  exact (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const)))

def mo364554_square_bottom : C(unitInterval, mo364554_square) :=
  ⟨fun t => ⟨(t, 0), Or.inr (Or.inr (Or.inl rfl))⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

def mo364554_square_top : C(unitInterval, mo364554_square) :=
  ⟨fun t => ⟨(t, 1), Or.inr (Or.inr (Or.inr rfl))⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

def mo364554_square_left : C(unitInterval, mo364554_square) :=
  ⟨fun t => ⟨(0, t), Or.inl rfl⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

def mo364554_square_right : C(unitInterval, mo364554_square) :=
  ⟨fun t => ⟨(1, t), Or.inr (Or.inl rfl)⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

theorem mo364554_square_loop {B : Type*} [TopologicalSpace B] (x y : B)
    (a b : C(unitInterval, B)) (ha₀ : a 0 = x) (hb₀ : b 0 = x)
    (ha₁ : a 1 = y) (hb₁ : b 1 = y) :
    ∃ g : C(mo364554_square, B),
      (∀ t, g (mo364554_square_bottom t) = a t) ∧
      (∀ t, g (mo364554_square_top t) = b t) ∧
      (∀ t, g (mo364554_square_left t) = x) ∧
      (∀ t, g (mo364554_square_right t) = y) := by
  let L : Set mo364554_square := {z | z.val.1 = 0}
  let R : Set mo364554_square := {z | z.val.1 = 1}
  let A : Set mo364554_square := {z | z.val.2 = 0}
  let B' : Set mo364554_square := {z | z.val.2 = 1}
  have hfst : Continuous (fun z : mo364554_square => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun z : mo364554_square => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hL : IsClosed L := isClosed_eq hfst continuous_const
  have hR : IsClosed R := isClosed_eq hfst continuous_const
  have hA : IsClosed A := isClosed_eq hsnd continuous_const
  have hB : IsClosed B' := isClosed_eq hsnd continuous_const
  classical
  let g : mo364554_square → B := fun z =>
    if z.val.1 = 0 then x else if z.val.1 = 1 then y
      else if z.val.2 = 0 then a z.val.1 else b z.val.1
  have hne : (0 : unitInterval) ≠ 1 := by
    intro h
    exact zero_ne_one (congrArg Subtype.val h : (0 : ℝ) = 1)
  have hgL : EqOn g (fun _ => x) L := by
    intro z hz
    change z.val.1 = 0 at hz
    simp [g, hz]
  have hgR : EqOn g (fun _ => y) R := by
    intro z hz
    change z.val.1 = 1 at hz
    simp [g, hz, hne.symm]
  have hgA : EqOn g (fun z => a z.val.1) A := by
    intro z hz
    change z.val.2 = 0 at hz
    by_cases h₀ : z.val.1 = 0
    · simp [g, h₀, ha₀]
    by_cases h₁ : z.val.1 = 1
    · simp [g, h₁, ha₁]
    · simp [g, h₀, h₁, hz]
  have hgB : EqOn g (fun z => b z.val.1) B' := by
    intro z hz
    change z.val.2 = 1 at hz
    by_cases h₀ : z.val.1 = 0
    · simp [g, h₀, hb₀]
    by_cases h₁ : z.val.1 = 1
    · simp [g, h₁, hb₁]
    · simp [g, h₀, h₁, hz, hne.symm]
  have hcover : L ∪ (R ∪ (A ∪ B')) = univ := by
    ext z
    exact ⟨fun _ => trivial, fun _ => z.property⟩
  have hg : Continuous g := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact (continuous_const.continuousOn.congr hgL).union_of_isClosed
      ((continuous_const.continuousOn.congr hgR).union_of_isClosed
        (((a.continuous.comp hfst).continuousOn.congr hgA).union_of_isClosed
          ((b.continuous.comp hfst).continuousOn.congr hgB) hA hB)
        hR (hA.union hB)) hL (hR.union (hA.union hB))
  exact ⟨⟨g, hg⟩, fun t => hgA rfl, fun t => hgB rfl,
    fun t => hgL rfl, fun t => hgR rfl⟩

theorem mo364554_disc_const {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (f : C(unitInterval, J)) : f 0 = f 1 := by
  have himg := isConnected_univ.image f f.continuous.continuousOn
  have hsub : (f '' (univ : Set unitInterval)).Subsingleton := himg.isPreconnected.subsingleton
  exact hsub ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩

theorem mo364554_two_paths_no_lift
    {E B J : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace J]
    [DiscreteTopology J] (c : E → B) (U V : Set B)
    (u : C(c ⁻¹' U, J)) (v : C(c ⁻¹' V, J))
    (x y : B) (a b : C(unitInterval, B)) (ha : ∀ t, a t ∈ U) (hb : ∀ t, b t ∈ V)
    (ha₀ : a 0 = x) (hb₀ : b 0 = x) (ha₁ : a 1 = y) (hb₁ : b 1 = y)
    (permX permY : J → J) (hpermX : ∀ z hu hv, c z = x → u ⟨z, hu⟩ = permX (v ⟨z, hv⟩))
    (hpermY : ∀ z hu hv, c z = y → u ⟨z, hu⟩ = permY (v ⟨z, hv⟩))
    (hneq : ∀ j, permX j ≠ permY j) :
    ∃ g : C(mo364554_square, B), ¬ ∃ l : C(mo364554_square, E),
      ∀ k, c (l k) = g k := by
  obtain ⟨g, gA, gB, gL, gR⟩ := mo364554_square_loop x y a b ha₀ hb₀ ha₁ hb₁
  refine ⟨g, ?_⟩
  rintro ⟨l, hl⟩
  have hAu (t : unitInterval) : l (mo364554_square_bottom t) ∈ c ⁻¹' U := by
    change c (l _) ∈ U
    rw [hl, gA]
    exact ha t
  have hBv (t : unitInterval) : l (mo364554_square_top t) ∈ c ⁻¹' V := by
    change c (l _) ∈ V
    rw [hl, gB]
    exact hb t
  have hxU : x ∈ U := ha₀ ▸ ha 0
  have hyU : y ∈ U := ha₁ ▸ ha 1
  have hxV : x ∈ V := hb₀ ▸ hb 0
  have hyV : y ∈ V := hb₁ ▸ hb 1
  have hLu (t : unitInterval) : l (mo364554_square_left t) ∈ c ⁻¹' U := by
    change c (l _) ∈ U
    rwa [hl, gL]
  have hRu (t : unitInterval) : l (mo364554_square_right t) ∈ c ⁻¹' U := by
    change c (l _) ∈ U
    rwa [hl, gR]
  have hLv (t : unitInterval) : l (mo364554_square_left t) ∈ c ⁻¹' V := by
    change c (l _) ∈ V
    rwa [hl, gL]
  have hRv (t : unitInterval) : l (mo364554_square_right t) ∈ c ⁻¹' V := by
    change c (l _) ∈ V
    rwa [hl, gR]
  have hpath {W : Set B} (d : C(c ⁻¹' W, J)) (s : C(unitInterval, mo364554_square))
      (hs : ∀ t, l (s t) ∈ c ⁻¹' W) :
      d ⟨l (s 0), hs 0⟩ = d ⟨l (s 1), hs 1⟩ :=
    mo364554_disc_const (d.comp
      ⟨fun t => ⟨l (s t), hs t⟩, (l.continuous.comp s.continuous).subtype_mk _⟩)
  have hVeq : v ⟨l (mo364554_square_left 0), hLv 0⟩ =
      v ⟨l (mo364554_square_right 0), hRv 0⟩ :=
    (hpath v mo364554_square_left hLv).trans
      ((hpath v mo364554_square_top hBv).trans (hpath v mo364554_square_right hRv).symm)
  have hUeq : u ⟨l (mo364554_square_left 0), hLu 0⟩ =
      u ⟨l (mo364554_square_right 0), hRu 0⟩ := hpath u mo364554_square_bottom hAu
  apply hneq (v ⟨l (mo364554_square_left 0), hLv 0⟩)
  rw [← hpermX (l (mo364554_square_left 0)) (hLu 0) (hLv 0)
    ((hl _).trans (gL _)), hUeq, hVeq]
  exact hpermY (l (mo364554_square_right 0)) (hRu 0) (hRv 0) ((hl _).trans (gR _))


def mo364554_sheet (i : Fin 5) : Fin 3 → Fin 3 :=
  ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![2, 0, 1], ![0, 1, 2]] i

def mo364554_sector : Fin 5 → Fin 3 := ![0, 1, 2, 2, 0]

def mo364554_enter : Fin 5 → Fin 3 := ![1, 1, 1, 0, 0]

def mo364554_exit : Fin 5 → Fin 3 := ![0, 0, 1, 1, 0]

theorem mo364554_sheet_bijective (i : Fin 5) : Function.Bijective (mo364554_sheet i) := by
  fin_cases i <;> decide

theorem mo364554_sheet_sector (i : Fin 5) :
    mo364554_sheet i (mo364554_enter i) = mo364554_sector i ∧
    mo364554_sheet i (mo364554_exit i) = mo364554_sector (i + 1) := by
  fin_cases i <;> decide

theorem mo364554_sheet_distinct (j : Fin 3) : mo364554_sheet 0 j ≠ mo364554_sheet 1 j := by
  fin_cases j <;> decide



theorem mo364554_glue_le {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (r : Z → ℝ) (hr : Continuous r) (s : ℝ) (f g : Z → Y)
    (hf : Continuous f) (hg : Continuous g) (he : ∀ z, r z = s → f z = g z) :
    Continuous (fun z => if r z ≤ s then f z else g z) := by
  let L : Set Z := {z | r z ≤ s}
  let R : Set Z := {z | s ≤ r z}
  have hl : IsClosed L := isClosed_le hr continuous_const
  have hh : IsClosed R := isClosed_le continuous_const hr
  have hcov : L ∪ R = univ := by
    ext z
    exact ⟨fun _ => trivial, fun _ => le_total (r z) s⟩
  apply continuousOn_univ.mp
  rw [← hcov]
  refine (hf.continuousOn.congr ?_).union_of_isClosed
    (hg.continuousOn.congr ?_) hl hh
  · intro z hz
    exact if_pos hz
  · intro z hz
    change (if r z ≤ s then f z else g z) = g z
    by_cases h : r z ≤ s
    · rw [if_pos h, he z (le_antisymm h hz)]
    · exact if_neg h

theorem mo364554_factor_compact
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] (q : C(X, Y)) (hq : Function.Surjective q)
    (F : C(X, Z)) (hF : ∀ x y, q x = q y → F x = F y) :
    ∃ G : C(Y, Z), ∀ x, G (q x) = F x := by
  let G : Y → Z := fun y => F (Function.surjInv hq y)
  have he (x : X) : G (q x) = F x := hF _ _ (Function.rightInverse_surjInv hq _)
  have hc : Continuous G :=
    ((IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff).mpr
      (F.continuous.congr (fun x => (he x).symm))
  exact ⟨⟨G, hc⟩, he⟩

theorem mo364554_factor_cylinder
    {A P : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace P] [T2Space P]
    (d : C(A × unitInterval, P)) (hd : Function.Surjective d)
    (f : A → A)
    (hfib : ∀ (a b : A) (r s : unitInterval), d (a, r) = d (b, s) →
      r = s ∧ (a = b ∨ r = 0 ∨ (r = 1 ∧ f a = f b)))
    (F : C(unitInterval × (A × unitInterval), P))
    (hbottom : ∀ t a b, F (t, a, 0) = F (t, b, 0))
    (htop : ∀ t a b, f a = f b → F (t, a, 1) = F (t, b, 1)) :
    ∃ G : C(unitInterval × P, P), ∀ t a r, G (t, d (a, r)) = F (t, a, r) := by
  let q : C(unitInterval × (A × unitInterval), unitInterval × P) :=
    ⟨fun z => (z.1, d z.2), continuous_fst.prodMk (d.continuous.comp continuous_snd)⟩
  have hq : Function.Surjective q := by
    rintro ⟨t, x⟩
    obtain ⟨z, rfl⟩ := hd x
    exact ⟨(t, z), rfl⟩
  obtain ⟨G, gG⟩ := mo364554_factor_compact q hq F (by
    rintro ⟨t, a, r⟩ ⟨s, b, v⟩ h
    have hs : t = s := congrArg Prod.fst h
    subst s
    have hd' : d (a, r) = d (b, v) := congrArg Prod.snd h
    clear h
    obtain ⟨hr, h⟩ := hfib a b r v hd'
    clear hd'
    subst v
    change F (t, a, r) = F (t, b, r)
    rcases h with h | h | ⟨h, hb⟩
    · rw [h]
    · rw [h]
      exact hbottom t a b
    · rw [h]
      exact htop t a b hb)
  exact ⟨G, fun t a r => gG (t, a, r)⟩

theorem mo364554_additive_cone_contract
    {A P : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CompactSpace A] [TopologicalSpace P] [T2Space P]
    (d : C(A × unitInterval, P)) (hd : Function.Surjective d)
    (i : C(A, P)) (p : P) (hbot : ∀ a, d (a, 0) = p)
    (l : ℝ →+ A) (hl : Continuous l) (e : C(A, ℝ))
    (f : A → A) (hf : ∀ a, f a = a + l (e a))
    (htop : ∀ a, d (a, 1) = i (f a))
    (hfib : ∀ (a b : A) (r s : unitInterval), d (a, r) = d (b, s) →
      r = s ∧ (a = b ∨ r = 0 ∨ (r = 1 ∧ f a = f b))) :
    ∃ H : C(P × unitInterval, P), (∀ q, H (q, 0) = q) ∧ (∀ q, H (q, 1) = p) := by
  let Q := unitInterval × (A × unitInterval)
  let t : Q → ℝ := fun z => z.1.val
  let a : Q → A := fun z => z.2.1
  let r : Q → ℝ := fun z => z.2.2.val
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  have ca : Continuous a := continuous_fst.comp continuous_snd
  have cr : Continuous r := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let c : Q → unitInterval := fun z =>
    ⟨min 1 (r z / (1 - t z / 2)), le_min zero_le_one
      (div_nonneg z.2.2.property.1 (by dsimp [t]; linarith [z.1.property.2])),
      min_le_left _ _⟩
  have cc : Continuous c := (continuous_const.min (cr.div
    (continuous_const.sub (ct.div_const 2))
    (fun z => by dsimp [t]; linarith [z.1.property.2]))).subtype_mk _
  let F₀ : C(Q, P) := ⟨fun z => d (a z, c z), d.continuous.comp (ca.prodMk cc)⟩
  have c₀ (s : unitInterval) (b : A) : c (s, b, 0) = 0 := by
    apply Subtype.ext
    change min 1 (0 / (1 - (s : ℝ) / 2)) = 0
    rw [zero_div, min_eq_right zero_le_one]
  have c₁ (s : unitInterval) (b : A) : c (s, b, 1) = 1 := by
    apply Subtype.ext
    change min 1 (1 / (1 - (s : ℝ) / 2)) = 1
    apply min_eq_left
    apply (le_div_iff₀ (by linarith [s.property.2])).mpr
    linarith [s.property.1]
  obtain ⟨G₀, hg₀⟩ := mo364554_factor_cylinder d hd f hfib F₀
    (fun s b b' => by change d (b, c (s, b, 0)) = d (b', c (s, b', 0)); simp only [c₀, hbot])
    (fun s b b' h => by change d (b, c (s, b, 1)) = d (b', c (s, b', 1)); simp only [c₁, htop, h])
  let up : ℝ → ℝ := fun x => min 1 (2 * x)
  let upI : unitInterval → unitInterval := fun v =>
    ⟨up v.val, le_min zero_le_one (by exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) v.property.1), min_le_left _ _⟩
  have cup : Continuous upI := (continuous_const.min
    ((continuous_const : Continuous fun _ : unitInterval => (2 : ℝ)).mul
      continuous_subtype_val)).subtype_mk _
  have up₀ : upI 0 = 0 := by apply Subtype.ext; norm_num [upI, up]
  have up_mid (v : unitInterval) (h : (v : ℝ) = 1 / 2) : upI v = 1 := by
    apply Subtype.ext
    change min 1 (2 * (v : ℝ)) = 1
    rw [h]
    norm_num
  have w_cone (v : unitInterval) (h : 1 / 2 < (v : ℝ)) : upI v = 1 := by
    apply Subtype.ext
    exact min_eq_left (by change 1 ≤ 2 * (v : ℝ); linarith)
  let α : Q → A := fun z => a z + l (t z * e (a z))
  have cα : Continuous α := ca.add (hl.comp (ct.mul (e.continuous.comp ca)))
  let w : Q → ℝ := fun z => 2 * (1 - r z)
  have cw : Continuous w := continuous_const.mul (continuous_const.sub cr)
  let L : Q → P := fun z => d (α z, upI z.2.2)
  let R : Q → P := fun z =>
    i (f (a z) - l ((1 - t z) * (w z * e (a z))) + l (w z * e (α z)))
  have cf : Continuous f := by
    exact (continuous_id.add (hl.comp e.continuous)).congr (fun z => (hf z).symm)
  have cL : Continuous L := d.continuous.comp
    (cα.prodMk (cup.comp (continuous_snd.comp continuous_snd)))
  have cR : Continuous R := i.continuous.comp
    (((cf.comp ca).sub (hl.comp ((continuous_const.sub ct).mul (cw.mul
      (e.continuous.comp ca))))).add (hl.comp (cw.mul (e.continuous.comp cα))))
  have hLR (z : Q) (hz : r z = 1 / 2) : L z = R z := by
    have hw : w z = 1 := by dsimp [w]; rw [hz]; norm_num
    change d (α z, upI z.2.2) = _
    rw [up_mid _ hz, htop]
    change i (f (α z)) = i (f (a z) - l ((1 - t z) * (w z * e (a z))) + l (w z * e (α z)))
    rw [hw, one_mul, one_mul, hf (α z), hf (a z)]
    congr 2
    change a z + l (t z * e (a z)) = a z + l (e (a z)) - l ((1 - t z) * e (a z))
    rw [add_sub_assoc, ← map_sub]
    congr 2
    ring
  let F₁ : C(Q, P) := ⟨fun z => if r z ≤ 1 / 2 then L z else R z,
    mo364554_glue_le r cr _ L R cL cR hLR⟩
  have F₁bot (s : unitInterval) (b : A) : F₁ (s, b, 0) = p := by
    change (if (0 : ℝ) ≤ 1 / 2 then d (α (s, b, 0), upI 0) else R (s, b, 0)) = p
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), up₀, hbot]
  have F₁top (s : unitInterval) (b : A) : F₁ (s, b, 1) = i (f b) := by
    change (if (1 : ℝ) ≤ 1 / 2 then L (s, b, 1) else R (s, b, 1)) = i (f b)
    rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    have hw : w (s, b, 1) = 0 := by norm_num [w, r]
    change i (f b - l ((1 - (s : ℝ)) * (w (s, b, 1) * e b)) +
      l (w (s, b, 1) * e (α (s, b, 1)))) = _
    simp [hw]
  obtain ⟨G₁, hg₁⟩ := mo364554_factor_cylinder d hd f hfib F₁
    (fun s b b' => (F₁bot s b).trans (F₁bot s b').symm)
    (fun s b b' h => by rw [F₁top, F₁top, h])
  let JL : A × unitInterval → P := fun z => d (z.1, upI z.2)
  let JR : A × unitInterval → P := fun z =>
    i (z.1 + l ((2 * (1 - (z.2 : ℝ))) * e z.1))
  have cjr : Continuous JR := i.continuous.comp
    (continuous_fst.add (hl.comp
      ((continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).mul
        (e.continuous.comp continuous_fst))))
  have hjr (z : A × unitInterval) (hz : (z.2 : ℝ) = 1 / 2) : JL z = JR z := by
    change d (z.1, upI z.2) = _
    rw [up_mid _ hz, htop, hf]
    change i (z.1 + l (e z.1)) = i (z.1 + l ((2 * (1 - (z.2 : ℝ))) * e z.1))
    rw [hz]
    norm_num
  let J : C(A × unitInterval, P) :=
    ⟨fun z => if (z.2 : ℝ) ≤ 1 / 2 then JL z else JR z,
      mo364554_glue_le _ (continuous_subtype_val.comp continuous_snd) _ _ _
        (d.continuous.comp (continuous_fst.prodMk (cup.comp continuous_snd))) cjr hjr⟩
  have J₀ (b : A) : J (b, 0) = p := by
    change (if (0 : ℝ) ≤ 1 / 2 then d (b, upI 0) else JR (b, 0)) = p
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), up₀, hbot]
  let scale : Q → unitInterval := fun z => ⟨(1 - t z) * r z,
    mul_nonneg (by dsimp [t]; linarith [z.1.property.2]) z.2.2.property.1,
    by
      change (1 - z.1.val) * z.2.2.val ≤ 1
      exact mul_le_one₀ (by linarith [z.1.property.1])
        z.2.2.property.1 z.2.2.property.2⟩
  have cs : Continuous scale := ((continuous_const.sub ct).mul cr).subtype_mk _
  let F₂ : C(Q, P) := ⟨fun z => J (f (a z), scale z),
    J.continuous.comp ((cf.comp ca).prodMk cs)⟩
  have cs₀ (s : unitInterval) (b : A) : scale (s, b, 0) = 0 :=
    Subtype.ext (mul_zero _)
  obtain ⟨G₂, hg₂⟩ := mo364554_factor_cylinder d hd f hfib F₂
    (fun s b b' => by
      change J (f b, scale (s, b, 0)) = J (f b', scale (s, b', 0))
      simp only [cs₀, J₀])
    (fun s b b' h => by
      change J (f b, scale (s, b, 1)) = J (f b', scale (s, b', 1))
      rw [h])
  let g₀ : C(P, P) := G₀.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  let g₁ : C(P, P) := G₁.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have H₀ : (ContinuousMap.id P).Homotopy g₀ := by
    refine ⟨G₀, ?_, fun _ => rfl⟩
    intro x
    obtain ⟨⟨b, v⟩, rfl⟩ := hd x
    change G₀ (0, d (b, v)) = d (b, v)
    rw [hg₀]
    change d (b, c (0, b, v)) = d (b, v)
    have hc' : c (0, b, v) = v := by
      apply Subtype.ext
      change min 1 ((v : ℝ) / (1 - 0 / 2)) = v
      simpa using min_eq_right v.property.2
    rw [hc']
  have H₁ : g₀.Homotopy g₁ := by
    refine ⟨G₁, ?_, fun _ => rfl⟩
    intro x
    obtain ⟨⟨b, v⟩, rfl⟩ := hd x
    change G₁ (0, d (b, v)) = G₀ (1, d (b, v))
    rw [hg₁, hg₀]
    have hc' : c (1, b, v) = upI v := by
      apply Subtype.ext
      change min 1 ((v : ℝ) / (1 - 1 / 2)) = min 1 (2 * (v : ℝ))
      congr 1
      ring
    have hα : α (0, b, v) = b := by simp [α, t, a]
    change (if (v : ℝ) ≤ 1 / 2 then d (α (0, b, v), upI v) else R (0, b, v)) =
      d (b, c (1, b, v))
    rw [hc', hα]
    split_ifs with h
    · rfl
    · rw [w_cone _ (lt_of_not_ge h), htop]
      change i (f b - l ((1 - 0) * (w (0, b, v) * e b)) +
        l (w (0, b, v) * e (α (0, b, v)))) = i (f b)
      simp [hα]
  have H₂ : g₁.Homotopy (ContinuousMap.const P p) := by
    refine ⟨G₂, ?_, ?_⟩
    · intro x
      obtain ⟨⟨b, v⟩, rfl⟩ := hd x
      change G₂ (0, d (b, v)) = G₁ (1, d (b, v))
      rw [hg₂, hg₁]
      have hscale : scale (0, b, v) = v := by
        apply Subtype.ext
        change (1 - 0) * (v : ℝ) = v
        ring
      have hα : α (1, b, v) = f b := by simp [α, t, a, hf]
      change J (f b, scale (0, b, v)) =
        (if (v : ℝ) ≤ 1 / 2 then d (α (1, b, v), upI v) else R (1, b, v))
      rw [hscale, hα]
      change (if (v : ℝ) ≤ 1 / 2 then d (f b, upI v) else JR (f b, v)) = _
      split_ifs with h
      · rfl
      · change i (f b + l ((2 * (1 - (v : ℝ))) * e (f b))) =
          i (f b - l ((1 - 1) * (w (1, b, v) * e b)) +
            l (w (1, b, v) * e (α (1, b, v))))
        simp [hα, w, r]
    · intro x
      obtain ⟨⟨b, v⟩, rfl⟩ := hd x
      change G₂ (1, d (b, v)) = p
      rw [hg₂]
      have hscale : scale (1, b, v) = 0 := by
        apply Subtype.ext
        change (1 - 1) * (v : ℝ) = 0
        ring
      change J (f b, scale (1, b, v)) = p
      rw [hscale, J₀]
  let H := (H₀.trans H₁).trans H₂
  exact ⟨H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩,
    H.apply_zero, H.apply_one⟩



abbrev Mo364554Vertex := Option (Fin 20 ⊕ Fin 4)

def mo364554_a (i : Fin 20) : Mo364554Vertex := some (.inl i)

def mo364554_b (j : Fin 4) : Mo364554Vertex := some (.inr j)

def mo364554_fold (i : Fin 20) : Fin 4 :=
  if i.val ≤ 12 then ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  else ⟨(24 - i.val) % 4, Nat.mod_lt _ (by decide)⟩

def mo364554_cone_face (i : Fin 20) : Finset Mo364554Vertex :=
  {none, mo364554_a i, mo364554_a (i + 1)}

def mo364554_band_face (i : Fin 20) : Finset Mo364554Vertex :=
  {mo364554_a i, mo364554_a (i + 1), mo364554_b (mo364554_fold i),
    mo364554_b (mo364554_fold (i + 1))}

def mo364554_fold_faces : Finset (Finset Mo364554Vertex) :=
  Finset.univ.image mo364554_cone_face ∪ Finset.univ.image mo364554_band_face

def mo364554_interval (i : Fin 20) : Fin 5 :=
  ⟨((i.val + 18) % 20) / 4, by omega⟩

def mo364554_crossing (i : Fin 20) : Fin 5 := ⟨i.val / 4, by omega⟩

def mo364554_side (b : Fin 4) : Fin 3 := if b = 1 then 0 else 1

def mo364554_inc_sheet (i : Fin 5) : Fin 3 → Fin 3 :=
  ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![2, 0, 1], ![0, 1, 2]] i

def mo364554_inc_sector : Fin 5 → Fin 3 := ![0, 1, 2, 2, 0]

theorem mo364554_inc_neigh (i : Fin 20) :
    mo364554_fold i ≠ mo364554_fold (i + 1) ∧
    (mo364554_fold i + 1 = mo364554_fold (i + 1) ∨
     mo364554_fold (i + 1) + 1 = mo364554_fold i) := by
  fin_cases i <;> decide

theorem mo364554_inc_adjacent (i j : Fin 20) :
    (∃ a : Fin 20, mo364554_a a ∈ mo364554_band_face i ∧
      mo364554_a a ∈ mo364554_band_face j) →
    i = j ∨ i + 1 = j ∨ j + 1 = i := by
  rintro ⟨a, hi, hj⟩
  simp only [mo364554_band_face, Finset.mem_insert, Finset.mem_singleton,
    mo364554_a, mo364554_b, Option.some.injEq, Sum.inl.injEq,
    Sum.inl_ne_inr, or_false] at hi hj
  rcases hi with h | h <;> rcases hj with h' | h'
  · exact Or.inl (h.symm.trans h')
  · exact Or.inr (Or.inr (h'.symm.trans h))
  · exact Or.inr (Or.inl (h.symm.trans h'))
  · exact Or.inl (add_right_cancel (h.symm.trans h'))

theorem mo364554_inc_overlap (i j : Fin 20) :
    (∃ a : Fin 20, mo364554_a a ∈ mo364554_band_face i ∧
      mo364554_a a ∈ mo364554_band_face j) →
    (∃ b : Fin 4, b ≠ 2 ∧ mo364554_b b ∈ mo364554_band_face i ∧
      mo364554_b b ∈ mo364554_band_face j) →
    mo364554_interval i = mo364554_interval j := by
  intro ha hb
  rcases mo364554_inc_adjacent i j ha with rfl | h | h
  · rfl
  · subst j
    revert hb
    fin_cases i <;> decide
  · subst i
    revert hb
    fin_cases j <;> decide

theorem mo364554_inc_sector_separation (i j : Fin 20) :
    mo364554_b 2 ∈ mo364554_band_face i →
    mo364554_b 2 ∈ mo364554_band_face j →
    (∃ a : Fin 20, mo364554_a a ∈ mo364554_band_face i ∧
      mo364554_a a ∈ mo364554_band_face j) →
    mo364554_crossing i = mo364554_crossing j := by
  intro h₁ h₂ ha
  rcases mo364554_inc_adjacent i j ha with rfl | h | h
  · rfl
  · subst j
    revert h₁ h₂
    fin_cases i <;> decide
  · subst i
    revert h₁ h₂
    fin_cases j <;> decide

theorem mo364554_inc_side (i : Fin 20) (b : Fin 4) :
    mo364554_b 2 ∈ mo364554_band_face i → b ≠ 2 →
    mo364554_b b ∈ mo364554_band_face i → (b = 1 ∨ b = 3) ∧
    mo364554_inc_sheet (mo364554_interval i) (mo364554_side b) =
      mo364554_inc_sector (mo364554_crossing i) := by
  fin_cases i <;> fin_cases b <;> decide

theorem mo364554_inc_side_separation (i : Fin 20) :
    ¬ (mo364554_b 1 ∈ mo364554_band_face i ∧ mo364554_b 3 ∈ mo364554_band_face i) := by
  fin_cases i <;> decide


theorem mo364554_finite_labels {X J ι : Type*} [TopologicalSpace X] [TopologicalSpace J]
    [Finite ι] (s : ι → Set X) (hs : ∀ i, IsClosed (s i))
    (hcover : ∀ x, ∃ i, x ∈ s i) (j : ι → J)
    (hj : ∀ x i i', x ∈ s i → x ∈ s i' → j i = j i') :
    ∃ f : C(X, J), ∀ x i, x ∈ s i → f x = j i := by
  let f : X → J := fun x => j (Classical.choose (hcover x))
  have hf (i x) (hx : x ∈ s i) : f x = j i :=
    hj x _ _ (Classical.choose_spec (hcover x)) hx
  have hc : Continuous f := (locallyFinite_of_finite s).continuous
    (Set.iUnion_eq_univ_iff.mpr hcover) hs
    (fun i => continuous_const.continuousOn.congr (hf i))
  exact ⟨⟨f, hc⟩, fun x i => hf i x⟩

abbrev Mo364554FoldPoly := ↥(mo364554_poly mo364554_fold_faces)

def mo364554_basis {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ :=
  fun j => if j = i then 1 else 0

theorem mo364554_basis_simplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (s : Finset ι) (h : i ∈ s) :
    mo364554_basis i ∈ mo364554_simplex s := by
  refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
  · simp [mo364554_basis, apply_ite]
  · simp [mo364554_basis]
  · exact if_neg (by intro eq; exact hj (eq ▸ h))

def mo364554_fold_p : Mo364554FoldPoly :=
  ⟨mo364554_basis (mo364554_b 2), Set.mem_iUnion.mpr
    ⟨⟨mo364554_band_face 1, Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))⟩,
      mo364554_basis_simplex _ _ (by decide)⟩⟩

theorem mo364554_fold_poly_cases (x : Mo364554FoldPoly) :
    (∃ i, x.val ∈ mo364554_simplex (mo364554_cone_face i)) ∨
    (∃ i, x.val ∈ mo364554_simplex (mo364554_band_face i)) := by
  obtain ⟨⟨s, hs⟩, hx⟩ := Set.mem_iUnion.mp x.property
  rcases Finset.mem_union.mp hs with hh | hh
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact Or.inl ⟨i, hx⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact Or.inr ⟨i, hx⟩

theorem mo364554_coord_mem {ι : Type*} [Fintype ι] {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ mo364554_simplex s) {i : ι} (hi : 0 < x i) : i ∈ s :=
  Classical.byContradiction fun h => (ne_of_gt hi) (hx.2.2 i h)

theorem mo364554_coord (x : Mo364554FoldPoly) :
    (∀ i, 0 ≤ x.val i) ∧ (∑ i, x.val i) = 1 := by
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp x.property
  exact ⟨hs.1, hs.2.1⟩

def mo364554_chart_U : Set Mo364554FoldPoly :=
  {x | 0 < x.val none ∨ ∃ a : Fin 20, 0 < x.val (mo364554_a a)}

def mo364554_chart_V : Set Mo364554FoldPoly :=
  {x | ∃ b : Fin 4, b ≠ 2 ∧ 0 < x.val (mo364554_b b)}

def mo364554_fold_N : Set Mo364554FoldPoly :=
  {x | 1 / 2 < x.val (mo364554_b 2)}

theorem mo364554_fold_openU : IsOpen mo364554_chart_U := by
  have he : mo364554_chart_U =
      {x : Mo364554FoldPoly | 0 < x.val none} ∪
        ⋃ a : Fin 20, {x : Mo364554FoldPoly | 0 < x.val (mo364554_a a)} := by
    ext x; simp [mo364554_chart_U]
  rw [he]
  exact (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)).union
    (isOpen_iUnion fun _ => isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val))

theorem mo364554_fold_openV : IsOpen mo364554_chart_V := by
  have he : mo364554_chart_V =
      ⋃ b : {b : Fin 4 // b ≠ 2}, {x : Mo364554FoldPoly | 0 < x.val (mo364554_b b.val)} := by
    ext x; simp [mo364554_chart_V, and_comm]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)

theorem mo364554_fold_N_nhds : mo364554_fold_N ∈ 𝓝 mo364554_fold_p := by
  refine (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)).mem_nhds ?_
  norm_num [mo364554_fold_p, mo364554_basis]

theorem mo364554_fold_cover (x : Mo364554FoldPoly) (h : x ≠ mo364554_fold_p) :
    x ∈ mo364554_chart_U ∨ x ∈ mo364554_chart_V := by
  classical
  by_contra! h'
  apply h
  have hh (i : Mo364554Vertex) (hi : i ≠ mo364554_b 2) : x.val i = 0 := by
    apply le_antisymm _ ((mo364554_coord x).1 i)
    rcases i with _ | ab
    · exact le_of_not_gt (fun hz => h'.1 (Or.inl hz))
    rcases ab with a | b
    · exact le_of_not_gt (fun hz => h'.1 (Or.inr ⟨a, hz⟩))
    · exact le_of_not_gt (fun hz => h'.2 ⟨b, fun h => hi (congrArg mo364554_b h), hz⟩)
  have he : x.val (mo364554_b 2) = 1 := by
    rw [← (mo364554_coord x).2]
    exact (Finset.sum_eq_single (mo364554_b 2)
      (fun i _ h => hh i h) (fun h => (h (Finset.mem_univ _)).elim)).symm
  apply Subtype.ext
  funext i
  change x.val i = mo364554_basis (mo364554_b 2) i
  by_cases hi : i = mo364554_b 2
  · simpa [hi, mo364554_basis] using he
  · simpa [mo364554_basis, hi] using hh i hi

theorem mo364554_band_V (x : Mo364554FoldPoly) (h : x ∈ mo364554_chart_V) :
    ∃ i, x.val ∈ mo364554_simplex (mo364554_band_face i) := by
  rcases mo364554_fold_poly_cases x with ⟨i, hi⟩ | h'
  · obtain ⟨b, _, hb⟩ := h
    have hh := mo364554_coord_mem hi hb
    simp [mo364554_cone_face, mo364554_a, mo364554_b] at hh
  · exact h'

theorem mo364554_band_N (x : Mo364554FoldPoly) (h : x ∈ mo364554_fold_N) :
    ∃ i, x.val ∈ mo364554_simplex (mo364554_band_face i) := by
  rcases mo364554_fold_poly_cases x with ⟨i, hi⟩ | h'
  · change 1 / 2 < x.val (mo364554_b 2) at h
    have hh := mo364554_coord_mem hi (by linarith : 0 < x.val (mo364554_b 2))
    simp [mo364554_cone_face, mo364554_a, mo364554_b] at hh
  · exact h'

theorem mo364554_band_U (x : Mo364554FoldPoly) (h : x ∈ mo364554_chart_U)
    {i : Fin 20} (hi : x.val ∈ mo364554_simplex (mo364554_band_face i)) :
    ∃ a : Fin 20, 0 < x.val (mo364554_a a) := by
  rcases h with hn | ha
  · have hh := mo364554_coord_mem hi hn
    simp [mo364554_band_face, mo364554_a, mo364554_b] at hh
  · exact ha

def mo364554_face_patch {X : Type*} [TopologicalSpace X]
    (p : C(X, Mo364554FoldPoly)) (i : Fin 20) : Set X :=
  (fun x => (p x).val) ⁻¹' mo364554_simplex (mo364554_band_face i)

theorem mo364554_face_patch_closed {X : Type*} [TopologicalSpace X]
    (p : C(X, Mo364554FoldPoly)) (i : Fin 20) :
    IsClosed (mo364554_face_patch p i) :=
  (mo364554_simplex_compact _).isClosed.preimage (continuous_subtype_val.comp p.continuous)

theorem mo364554_chart_transition :
    ∃ lab : C({x : Mo364554FoldPoly // x ∈ mo364554_chart_U ∧ x ∈ mo364554_chart_V}, Fin 5),
      ∀ x i, x.val.val ∈ mo364554_simplex (mo364554_band_face i) →
        lab x = mo364554_interval i := by
  let p : C({x : Mo364554FoldPoly // x ∈ mo364554_chart_U ∧ x ∈ mo364554_chart_V},
      Mo364554FoldPoly) := ⟨Subtype.val, continuous_subtype_val⟩
  apply mo364554_finite_labels (mo364554_face_patch p) (mo364554_face_patch_closed p)
    (fun x => mo364554_band_V x.val x.property.2) mo364554_interval
  intro x i j hi hj
  obtain ⟨a, ha⟩ := mo364554_band_U x.val x.property.1 hi
  obtain ⟨b, hbn, hb⟩ := x.property.2
  exact mo364554_inc_overlap i j
    ⟨a, mo364554_coord_mem hi ha, mo364554_coord_mem hj ha⟩
    ⟨b, hbn, mo364554_coord_mem hi hb, mo364554_coord_mem hj hb⟩

theorem mo364554_chart_local_U :
    ∃ lab : C({x : Mo364554FoldPoly // x ∈ mo364554_fold_N ∧ x ∈ mo364554_chart_U}, Fin 3),
      ∀ x i, x.val.val ∈ mo364554_simplex (mo364554_band_face i) →
        lab x = mo364554_inc_sector (mo364554_crossing i) := by
  let p : C({x : Mo364554FoldPoly // x ∈ mo364554_fold_N ∧ x ∈ mo364554_chart_U},
      Mo364554FoldPoly) := ⟨Subtype.val, continuous_subtype_val⟩
  apply mo364554_finite_labels (mo364554_face_patch p) (mo364554_face_patch_closed p)
    (fun x => mo364554_band_N x.val x.property.1) (mo364554_inc_sector ∘ mo364554_crossing)
  intro x i j hi hj
  have hp : 0 < x.val.val (mo364554_b 2) := by have hx := x.property.1; dsimp [mo364554_fold_N] at hx; linarith
  obtain ⟨a, ha⟩ := mo364554_band_U x.val x.property.2 hi
  exact congrArg mo364554_inc_sector (mo364554_inc_sector_separation i j
    (mo364554_coord_mem hi hp) (mo364554_coord_mem hj hp)
    ⟨a, mo364554_coord_mem hi ha, mo364554_coord_mem hj ha⟩)

theorem mo364554_chart_local_V :
    ∃ lab : C({x : Mo364554FoldPoly // x ∈ mo364554_fold_N ∧ x ∈ mo364554_chart_V}, Fin 3),
      ∀ x b, b ≠ 2 → 0 < x.val.val (mo364554_b b) → lab x = mo364554_side b := by
  let X := {x : Mo364554FoldPoly // x ∈ mo364554_fold_N ∧ x ∈ mo364554_chart_V}
  have witness (x : X) : ∃ b : Fin 4, b ≠ 2 ∧ 0 < x.val.val (mo364554_b b) := x.property.2
  have hon (x : X) (b c : Fin 4) (hbn : b ≠ 2) (hcn : c ≠ 2)
      (hb : 0 < x.val.val (mo364554_b b)) (hc : 0 < x.val.val (mo364554_b c)) : b = c := by
    obtain ⟨i, hi⟩ := mo364554_band_V x.val x.property.2
    have hp : 0 < x.val.val (mo364554_b 2) := by have hx := x.property.1; dsimp [mo364554_fold_N] at hx; linarith
    have him := mo364554_coord_mem hi hp
    have hbm := mo364554_coord_mem hi hb
    have hcm := mo364554_coord_mem hi hc
    rcases (mo364554_inc_side i b him hbn hbm).1 with rfl | rfl <;>
      rcases (mo364554_inc_side i c him hcn hcm).1 with rfl | rfl
    · rfl
    · exact (mo364554_inc_side_separation i ⟨hbm, hcm⟩).elim
    · exact (mo364554_inc_side_separation i ⟨hcm, hbm⟩).elim
    · rfl
  let f : X → Fin 3 := fun x => mo364554_side (Classical.choose (witness x))
  have hf (x : X) (b : Fin 4) (hbn : b ≠ 2) (hb : 0 < x.val.val (mo364554_b b)) :
      f x = mo364554_side b := congrArg mo364554_side (hon x _ b
        (Classical.choose_spec (witness x)).1 hbn (Classical.choose_spec (witness x)).2 hb)
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨b, hn, hb⟩ := witness x
    have hopen : IsOpen {x : X | 0 < x.val.val (mo364554_b b)} :=
      isOpen_lt continuous_const ((continuous_apply _).comp
        (continuous_subtype_val.comp continuous_subtype_val))
    apply continuous_const.continuousAt.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hb] with y hy
    exact hf y b hn hy
  exact ⟨⟨f, hc⟩, hf⟩


theorem mo364554_interp_simplex {ι : Type*} [Fintype ι]
    {s : Finset ι} {x y : ι → ℝ} (hx : x ∈ mo364554_simplex s)
    (hy : y ∈ mo364554_simplex s) (t : unitInterval) :
    (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ mo364554_simplex s := by
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hx.1 i))
      (mul_nonneg t.property.1 (hy.1 i))
  · change (∑ i, ((1 - (t : ℝ)) * x i + (t : ℝ) * y i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1, hy.2.1]
    ring
  · change (1 - (t : ℝ)) * x i + (t : ℝ) * y i = 0
    rw [hx.2.2 i hi, hy.2.2 i hi]
    ring

theorem mo364554_interp_pos {ι : Type*} {x y : ι → ℝ} {i : ι}
    (hx : 0 < x i) (hy : 0 < y i) (t : unitInterval) :
    0 < ((1 - (t : ℝ)) • x + (t : ℝ) • y) i := by
  change 0 < (1 - (t : ℝ)) * x i + (t : ℝ) * y i
  by_cases h : (t : ℝ) = 0
  · simpa [h] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hx.le)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm h)) hy)

def mo364554_fold_point (i : Fin 20) (b : Bool) (x : Mo364554Vertex → ℝ)
    (h : x ∈ mo364554_simplex (if b then mo364554_band_face i else mo364554_cone_face i)) :
    Mo364554FoldPoly := by
  refine ⟨x, Set.mem_iUnion.mpr ⟨⟨_, ?_⟩, h⟩⟩
  cases b
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

def mo364554_fold_segment (i : Fin 20) (b : Bool)
    (x y : Mo364554FoldPoly)
    (hx : x.val ∈ mo364554_simplex (if b then mo364554_band_face i else mo364554_cone_face i))
    (hy : y.val ∈ mo364554_simplex (if b then mo364554_band_face i else mo364554_cone_face i)) :
    Path x y := by
  let f : unitInterval → Mo364554Vertex → ℝ :=
    fun t => (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val
  have hf : Continuous f :=
    (((continuous_const : Continuous fun _ : unitInterval => (1 : ℝ)).sub
      continuous_subtype_val).smul (continuous_const :
        Continuous fun _ : unitInterval => x.val)).add
        (continuous_subtype_val.smul continuous_const)
  let g : unitInterval → Mo364554FoldPoly := fun t =>
    mo364554_fold_point i b (f t) (mo364554_interp_simplex hx hy t)
  have hc : Continuous g := hf.subtype_mk _
  refine ⟨⟨g, hc⟩, ?_, ?_⟩
  · apply Subtype.ext
    change (1 - (0 : ℝ)) • x.val + (0 : ℝ) • y.val = x.val
    simp
  · apply Subtype.ext
    change (1 - (1 : ℝ)) • x.val + (1 : ℝ) • y.val = y.val
    simp

theorem mo364554_fold_notU : mo364554_fold_p ∉ mo364554_chart_U := by
  simp [mo364554_chart_U, mo364554_fold_p, mo364554_basis, mo364554_a, mo364554_b]

theorem mo364554_fold_notV : mo364554_fold_p ∉ mo364554_chart_V := by
  rintro ⟨b, hb, h⟩
  have hn : mo364554_b b ≠ mo364554_b 2 := by simpa [mo364554_b] using hb
  simpa [mo364554_fold_p, mo364554_basis, hn] using h

noncomputable def mo364554_fold_mid (i : Fin 20) :
    Mo364554FoldPoly :=
  mo364554_fold_point i true
    ((1 - ((1 / 2 : ℝ))) • mo364554_basis (mo364554_a i) +
      (1 / 2 : ℝ) • mo364554_basis (mo364554_b (mo364554_fold i)))
    (mo364554_interp_simplex
      (mo364554_basis_simplex _ _ (by simp [mo364554_band_face]))
      (mo364554_basis_simplex _ _ (by simp [mo364554_band_face]))
      ⟨1 / 2, by norm_num⟩)

theorem mo364554_fold_mid_band (i : Fin 20) :
    (mo364554_fold_mid i).val ∈ mo364554_simplex (mo364554_band_face i) := by
  exact mo364554_interp_simplex
      (mo364554_basis_simplex _ _ (by simp [mo364554_band_face]))
      (mo364554_basis_simplex _ _ (by simp [mo364554_band_face]))
      ⟨1 / 2, by norm_num⟩

theorem mo364554_fold_mid_a (i : Fin 20) :
    0 < (mo364554_fold_mid i).val (mo364554_a i) := by
  change 0 < (1 - (1 / 2 : ℝ)) *
    mo364554_basis (mo364554_a i) (mo364554_a i) +
    (1 / 2 : ℝ) * mo364554_basis (mo364554_b (mo364554_fold i)) (mo364554_a i)
  norm_num [mo364554_basis, mo364554_a, mo364554_b, Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem mo364554_fold_mid_b (i : Fin 20) :
    0 < (mo364554_fold_mid i).val (mo364554_b (mo364554_fold i)) := by
  change 0 < (1 - (1 / 2 : ℝ)) *
    mo364554_basis (mo364554_a i) (mo364554_b (mo364554_fold i)) +
    (1 / 2 : ℝ) * mo364554_basis (mo364554_b (mo364554_fold i)) (mo364554_b (mo364554_fold i))
  norm_num [mo364554_basis, mo364554_a, mo364554_b, Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem mo364554_path_trans_mem {X : Type*} [TopologicalSpace X] {x y z : X}
    (a : Path x y) (b : Path y z) (W : Set X)
    (ha : ∀ t, a t ∈ W) (hb : ∀ t, b t ∈ W) : ∀ t, (a.trans b) t ∈ W := by
  intro t
  have hm : (a.trans b) t ∈ Set.range a ∪ Set.range b := by
    rw [← Path.trans_range]
    exact Set.mem_range_self t
  rcases hm with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact ha s
  · rw [← hs]
    exact hb s

theorem mo364554_fold_paths :
    ∃ (a b : Path (mo364554_fold_mid 3) (mo364554_fold_mid 7)),
      (∀ t, a t ∈ mo364554_chart_U) ∧ (∀ t, b t ∈ mo364554_chart_V) := by
  let q := mo364554_fold_mid 3
  let r := mo364554_fold_mid 7
  let xa := mo364554_fold_point 3 false (mo364554_basis (mo364554_a 3))
    (mo364554_basis_simplex _ _ (by decide))
  let ya := mo364554_fold_point 7 false (mo364554_basis (mo364554_a 7))
    (mo364554_basis_simplex _ _ (by decide))
  let o := mo364554_fold_point 3 false (mo364554_basis none)
    (mo364554_basis_simplex _ _ (by decide))
  let bb := mo364554_fold_point 3 true (mo364554_basis (mo364554_b 3))
    (mo364554_basis_simplex _ _ (by decide))
  let a₁ := mo364554_fold_segment 3 true q xa (mo364554_fold_mid_band _)
    (mo364554_basis_simplex _ _ (by decide))
  let a₂ := mo364554_fold_segment 3 false xa o (mo364554_basis_simplex _ _ (by decide))
    (mo364554_basis_simplex _ _ (by decide))
  let a₃ := mo364554_fold_segment 7 false o ya (mo364554_basis_simplex _ _ (by decide))
    (mo364554_basis_simplex _ _ (by decide))
  let a₄ := mo364554_fold_segment 7 true ya r (mo364554_basis_simplex _ _ (by decide))
    (mo364554_fold_mid_band _)
  let b₁ := mo364554_fold_segment 3 true q bb (mo364554_fold_mid_band _)
    (mo364554_basis_simplex _ _ (by decide))
  let b₂ := mo364554_fold_segment 7 true bb r (mo364554_basis_simplex _ _ (by decide))
    (mo364554_fold_mid_band _)
  refine ⟨((a₁.trans a₂).trans a₃).trans a₄, b₁.trans b₂, ?_, ?_⟩
  · apply mo364554_path_trans_mem
    · apply mo364554_path_trans_mem
      · apply mo364554_path_trans_mem
        · intro t
          exact Or.inr ⟨3, mo364554_interp_pos (mo364554_fold_mid_a 3)
            (by norm_num [xa, mo364554_fold_point, mo364554_basis]) t⟩
        · intro t
          by_cases h : (t : ℝ) = 1
          · have ht : t = 1 := Subtype.ext h
            subst t
            exact Or.inl (by norm_num [a₂, mo364554_fold_segment, o,
              mo364554_fold_point, mo364554_basis])
          · refine Or.inr ⟨3, ?_⟩
            change 0 < (1 - (t : ℝ)) * mo364554_basis (mo364554_a 3) (mo364554_a 3) +
              (t : ℝ) * mo364554_basis none (mo364554_a 3)
            have ht := lt_of_le_of_ne t.property.2 h
            simp [mo364554_basis, mo364554_a, sub_pos.mpr ht]
      · intro t
        by_cases h : (t : ℝ) = 0
        · have ht : t = 0 := Subtype.ext h
          subst t
          exact Or.inl (by norm_num [a₃, mo364554_fold_segment, o,
            mo364554_fold_point, mo364554_basis])
        · refine Or.inr ⟨7, ?_⟩
          change 0 < (1 - (t : ℝ)) * mo364554_basis none (mo364554_a 7) +
            (t : ℝ) * mo364554_basis (mo364554_a 7) (mo364554_a 7)
          have ht := lt_of_le_of_ne t.property.1 (Ne.symm h)
          simp [mo364554_basis, mo364554_a, ht]
    · intro t
      exact Or.inr ⟨7, mo364554_interp_pos
        (by norm_num [ya, mo364554_fold_point, mo364554_basis])
        (mo364554_fold_mid_a 7) t⟩
  · apply mo364554_path_trans_mem
    · intro t
      exact ⟨3, by decide, mo364554_interp_pos (show 0 < (mo364554_fold_mid 3).val (mo364554_b 3) from mo364554_fold_mid_b 3)
        (by norm_num [bb, mo364554_fold_point, mo364554_basis]) t⟩
    · intro t
      exact ⟨3, by decide, mo364554_interp_pos
        (by norm_num [bb, mo364554_fold_point, mo364554_basis])
        (show 0 < (mo364554_fold_mid 7).val (mo364554_b 3) from mo364554_fold_mid_b 7) t⟩



def mo364554_chart_set {B : Type*} (U V : Set B) : Bool → Set B
  | false => U
  | true => V

def mo364554_change {B J : Type*} (q : B → Equiv.Perm J) :
    Bool → Bool → B → J → J
  | false, true, x, j => (q x).symm j
  | true, false, x, j => q x j
  | _, _, _, j => j

noncomputable def mo364554_bundle_core {B J : Type*} [TopologicalSpace B] [TopologicalSpace J]
    (U V : Set B) (hoU : IsOpen U) (hoV : IsOpen V) (hcov : ∀ x : B, x ∈ U ∨ x ∈ V)
    (q : B → Equiv.Perm J)
    (hq : ContinuousOn (fun z : B × J => q z.1 z.2) ((U ∩ V) ×ˢ univ))
    (hqi : ContinuousOn (fun z : B × J => (q z.1).symm z.2) ((U ∩ V) ×ˢ univ)) :
    FiberBundleCore Bool B J := by
  classical
  refine ⟨mo364554_chart_set U V, ?_, fun x => if x ∈ U then false else true, ?_,
    mo364554_change q, ?_, ?_, ?_⟩
  · intro j
    cases j
    · exact hoU
    · exact hoV
  · intro x
    by_cases h : x ∈ U
    · simpa only [if_pos h, mo364554_chart_set] using h
    · simpa only [if_neg h, mo364554_chart_set] using (hcov x).resolve_left h
  · intro i x _ j
    cases i <;> rfl
  · intro i j
    cases i <;> cases j
    · exact continuous_snd.continuousOn
    · exact hqi
    · simpa only [inter_comm, mo364554_chart_set, mo364554_change] using hq
    · exact continuous_snd.continuousOn
  · intro i j k x _ t
    cases i <;> cases j <;> cases k <;> simp [mo364554_change]

noncomputable def mo364554_extended_label {B : Type*} (U V : Set B)
    [TopologicalSpace B] (f : C(↥(U ∩ V), Fin 5)) : B → Fin 5 := by
  classical
  exact fun x => if h : x ∈ U ∩ V then f ⟨x, h⟩ else 0

noncomputable def mo364554_inc_perm (i : Fin 5) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (mo364554_inc_sheet i) (by fin_cases i <;> decide)

theorem mo364554_label_continuousOn {B : Type*} [TopologicalSpace B]
    (U V : Set B) (f : C(↥(U ∩ V), Fin 5)) (M : Fin 5 × Fin 3 → Fin 3) :
    ContinuousOn (fun z : B × Fin 3 => M (mo364554_extended_label U V f z.1, z.2))
      ((U ∩ V) ×ˢ univ) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let T := ((U ∩ V) ×ˢ (univ : Set (Fin 3)))
  let a : T → ↥(U ∩ V) := fun x => ⟨x.val.1, x.property.1⟩
  have ha : Continuous a :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous (fun x : T => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hM : Continuous M := continuous_of_discreteTopology
  apply (hM.comp ((f.continuous.comp ha).prodMk hb)).congr
  intro x
  change M (f (a x), x.val.2) =
    M (mo364554_extended_label U V f x.val.1, x.val.2)
  simp [mo364554_extended_label, x.property.1, a]




set_option maxHeartbeats 600000 in
theorem mo364554_bundle_section
    {B : Type u} [TopologicalSpace B] (U V N : Set B)
    (hU : IsOpen U) (hV : IsOpen V) (hcov : ∀ x : B, x ∈ U ∨ x ∈ V)
    (l : C(↥(U ∩ V), Fin 5))
    (pU : C({x : B // x ∈ N ∧ x ∈ U}, Fin 3))
    (pV : C({x : B // x ∈ N ∧ x ∈ V}, Fin 3))
    (hcompat : ∀ x (hn : x ∈ N) (hu : x ∈ U) (hv : x ∈ V),
      pU ⟨x, hn, hu⟩ = mo364554_inc_perm (l ⟨x, hu, hv⟩) (pV ⟨x, hn, hv⟩)) :
    ∃ (E : Type u) (tE : TopologicalSpace E) (c : E → B),
      letI : TopologicalSpace E := tE
      IsCoveringMap c ∧
      ∃ (s : C(N, E)),
        (∀ x, c (s x) = x.val) ∧
        ∃ (u : C(c ⁻¹' U, Fin 3)) (v : C(c ⁻¹' V, Fin 3)),
          ∀ z (hu : c z ∈ U) (hv : c z ∈ V),
            u ⟨z, hu⟩ = mo364554_inc_perm (l ⟨c z, hu, hv⟩) (v ⟨z, hv⟩) := by
  classical
  let q : B → Equiv.Perm (Fin 3) := mo364554_inc_perm ∘ mo364554_extended_label U V l
  let Z : FiberBundleCore Bool B (Fin 3) :=
    mo364554_bundle_core U V hU hV hcov q
      (mo364554_label_continuousOn U V l (fun z => mo364554_inc_perm z.1 z.2))
      (mo364554_label_continuousOn U V l (fun z => (mo364554_inc_perm z.1).symm z.2))
  let E := Z.TotalSpace
  let c : E → B := Z.proj
  letI : FiberBundle (Fin 3) Z.Fiber := Z.fiberBundle
  have hc : IsCoveringMap c := FiberBundle.isCoveringMap
  have iU (x : B) (h : x ∈ U) : Z.indexAt x = false := if_pos h
  have iV (x : B) (h : x ∉ U) : Z.indexAt x = true := if_neg h
  let eu := Z.localTriv false
  let ev := Z.localTriv true
  let u : C(c ⁻¹' U, Fin 3) :=
    ⟨fun x => (eu x.val).2, continuous_snd.comp
      (eu.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property))⟩
  let v : C(c ⁻¹' V, Fin 3) :=
    ⟨fun x => (ev x.val).2, continuous_snd.comp
      (ev.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property))⟩
  have hlabel (z : E) (hu : c z ∈ U) (hv : c z ∈ V) :
      u ⟨z, hu⟩ = mo364554_inc_perm (l ⟨c z, hu, hv⟩) (v ⟨z, hv⟩) := by
    change ((Z.localTriv false) z).2 =
      mo364554_inc_perm (l ⟨c z, hu, hv⟩) ((Z.localTriv true) z).2
    rw [FiberBundleCore.localTriv_apply, FiberBundleCore.localTriv_apply, iU _ hu]
    change z.snd = mo364554_inc_perm (l ⟨c z, hu, hv⟩) ((q (c z)).symm z.snd)
    simp only [q, Function.comp_apply, mo364554_extended_label, dif_pos (show c z ∈ U ∩ V from ⟨hu, hv⟩)]
    exact ((mo364554_inc_perm (l ⟨c z, hu, hv⟩)).apply_symm_apply z.snd).symm
  let S : N → E := fun x =>
    if h : x.val ∈ U then ⟨x.val, pU ⟨x.val, x.property, h⟩⟩
    else ⟨x.val, pV ⟨x.val, x.property, (hcov x.val).resolve_left h⟩⟩
  have Sproj (x : N) : c (S x) = x.val := by
    dsimp [S]
    split_ifs <;> rfl
  let uN : Set N := Subtype.val ⁻¹' U
  let vN : Set N := Subtype.val ⁻¹' V
  have huN : IsOpen uN := hU.preimage continuous_subtype_val
  have hvN : IsOpen vN := hV.preimage continuous_subtype_val
  let Lu : uN → B × Fin 3 :=
    fun z => (z.val.val, pU ⟨z.val.val, z.val.property, z.property⟩)
  let Lv : vN → B × Fin 3 :=
    fun z => (z.val.val, pV ⟨z.val.val, z.val.property, z.property⟩)
  have cLu : Continuous Lu := by
    have hh := continuous_subtype_val.comp (continuous_subtype_val : Continuous ((↑) : uN → N))
    exact hh.prodMk (pU.continuous.comp (hh.subtype_mk _))
  have cLv : Continuous Lv := by
    have hh := continuous_subtype_val.comp (continuous_subtype_val : Continuous ((↑) : vN → N))
    exact hh.prodMk (pV.continuous.comp (hh.subtype_mk _))
  have huS : ContinuousOn S uN := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcont := eu.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous cLu
      (fun z => show Lu z ∈ eu.toOpenPartialHomeomorph.target from ⟨z.property, trivial⟩)
    apply hcont.congr
    intro x
    change eu.toOpenPartialHomeomorph.symm (Lu x) = S x.val
    rw [show (eu.toOpenPartialHomeomorph.symm (Lu x)) =
      (Z.localTriv false).toOpenPartialHomeomorph.symm (Lu x) from rfl,
      FiberBundleCore.localTriv_symm_apply, iU _ x.property]
    rw [Z.coordChange_self false _ x.property]
    change (⟨x.val.val, pU ⟨x.val.val, x.val.property, x.property⟩⟩ : E) = S x.val
    dsimp only [S]
    rw [dif_pos (show x.val.val ∈ U from x.property)]
  have hvS : ContinuousOn S vN := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcont := ev.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous cLv
      (fun z => show Lv z ∈ ev.toOpenPartialHomeomorph.target from ⟨z.property, trivial⟩)
    apply hcont.congr
    intro x
    change ev.toOpenPartialHomeomorph.symm (Lv x) = S x.val
    rw [show (ev.toOpenPartialHomeomorph.symm (Lv x)) =
      (Z.localTriv true).toOpenPartialHomeomorph.symm (Lv x) from rfl,
      FiberBundleCore.localTriv_symm_apply]
    by_cases h : x.val.val ∈ U
    · rw [iU _ h]
      change (⟨x.val.val, q x.val.val (pV ⟨x.val.val, x.val.property, x.property⟩)⟩ : E) =
        if h' : x.val.val ∈ U then ⟨x.val.val, pU ⟨x.val.val, x.val.property, h'⟩⟩
        else ⟨x.val.val, pV ⟨x.val.val, x.val.property, (hcov _).resolve_left h'⟩⟩
      rw [dif_pos h, hcompat _ x.val.property h x.property]
      simp [q, mo364554_extended_label, show x.val.val ∈ U ∩ V from ⟨h, x.property⟩]
    · rw [iV _ h]
      rw [Z.coordChange_self true _ x.property]
      change (⟨x.val.val, pV ⟨x.val.val, x.val.property, x.property⟩⟩ : E) = S x.val
      dsimp only [S]
      rw [dif_neg h]
  have cs : Continuous S := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases hcov x.val with h | h
    · exact huS.continuousAt (huN.mem_nhds h)
    · exact hvS.continuousAt (hvN.mem_nhds h)
  exact ⟨E, inferInstance, c, hc, ⟨S, cs⟩, Sproj, u, v, hlabel⟩



theorem mo364554_fold_obstruction :
    ∃ g : C(mo364554_square, Mo364554FoldPoly),
      (∀ k, g k ≠ mo364554_fold_p) ∧
        ∀ H : C(mo364554_square × unitInterval, Mo364554FoldPoly),
          (∀ k, H (k, 0) = g k) → (∀ z, H z ≠ mo364554_fold_p) →
          ∃ k, H (k, 1) ∉ mo364554_fold_N := by
  let : CompactSpace mo364554_square :=
    isCompact_iff_compactSpace.mp mo364554_square_closed.isCompact
  let B := {x : Mo364554FoldPoly // x ≠ mo364554_fold_p}
  let U : Set B := Subtype.val ⁻¹' mo364554_chart_U
  let V : Set B := Subtype.val ⁻¹' mo364554_chart_V
  let N : Set B := Subtype.val ⁻¹' mo364554_fold_N
  have cov (x : B) : x ∈ U ∨ x ∈ V := mo364554_fold_cover x.val x.property
  obtain ⟨l₀, hl₀⟩ := mo364554_chart_transition
  obtain ⟨lU, hlU⟩ := mo364554_chart_local_U
  obtain ⟨lV, hlV⟩ := mo364554_chart_local_V
  let l : C(↥(U ∩ V), Fin 5) := l₀.comp
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let pU : C({x : B // x ∈ N ∧ x ∈ U}, Fin 3) := lU.comp
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let pV : C({x : B // x ∈ N ∧ x ∈ V}, Fin 3) := lV.comp
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hp (x : B) (hn : x ∈ N) (hu : x ∈ U) (hv : x ∈ V) :
      pU ⟨x, hn, hu⟩ = mo364554_inc_perm (l ⟨x, hu, hv⟩) (pV ⟨x, hn, hv⟩) := by
    obtain ⟨i, hi⟩ := mo364554_band_V x.val hv
    have hv' := hv
    obtain ⟨b, hb, hb'⟩ := hv
    have hpos : 0 < x.val.val (mo364554_b 2) := by
      change 1 / 2 < x.val.val (mo364554_b 2) at hn
      linarith
    change lU ⟨x.val, hn, hu⟩ =
      mo364554_inc_perm (l₀ ⟨x.val, hu, hv'⟩) (lV ⟨x.val, hn, hv'⟩)
    rw [hlU _ i hi, hl₀ _ i hi, hlV _ b hb hb']
    exact (mo364554_inc_side i b (mo364554_coord_mem hi hpos) hb
      (mo364554_coord_mem hi hb')).2.symm
  obtain ⟨E, tE, c, hc, s, hs, u, v, huv⟩ := mo364554_bundle_section U V N
    (mo364554_fold_openU.preimage continuous_subtype_val)
    (mo364554_fold_openV.preimage continuous_subtype_val) cov l pU pV hp
  letI : TopologicalSpace E := tE
  obtain ⟨a₀, b₀, ha, hb⟩ := mo364554_fold_paths
  have hna (t : unitInterval) : a₀ t ≠ mo364554_fold_p :=
    fun h => mo364554_fold_notU (h ▸ ha t)
  have hnb (t : unitInterval) : b₀ t ≠ mo364554_fold_p :=
    fun h => mo364554_fold_notV (h ▸ hb t)
  let a : C(unitInterval, B) := ⟨fun t => ⟨a₀ t, hna t⟩, a₀.continuous.subtype_mk _⟩
  let b : C(unitInterval, B) := ⟨fun t => ⟨b₀ t, hnb t⟩, b₀.continuous.subtype_mk _⟩
  let x := a 0
  let y := a 1
  have bx : b 0 = x := Subtype.ext (b₀.source.trans a₀.source.symm)
  have by' : b 1 = y := Subtype.ext (b₀.target.trans a₀.target.symm)
  have hux : ∀ z (hu : c z ∈ U) (hv : c z ∈ V), c z = x →
      u ⟨z, hu⟩ = mo364554_inc_sheet 0 (v ⟨z, hv⟩) := by
    intro z hu hv hz
    rw [huv z hu hv]
    have hx : (c z).val.val ∈ mo364554_simplex (mo364554_band_face 3) := by
      rw [hz]
      change (a₀ 0).val ∈ _
      rw [a₀.source]
      exact mo364554_fold_mid_band _
    have hlabel : l ⟨c z, hu, hv⟩ = 0 := hl₀ _ 3 hx
    rw [hlabel]
    rfl
  have huy : ∀ z (hu : c z ∈ U) (hv : c z ∈ V), c z = y →
      u ⟨z, hu⟩ = mo364554_inc_sheet 1 (v ⟨z, hv⟩) := by
    intro z hu hv hz
    rw [huv z hu hv]
    have hy : (c z).val.val ∈ mo364554_simplex (mo364554_band_face 7) := by
      rw [hz]
      change (a₀ 1).val ∈ _
      rw [a₀.target]
      exact mo364554_fold_mid_band _
    have hlabel : l ⟨c z, hu, hv⟩ = 1 := hl₀ _ 7 hy
    rw [hlabel]
    rfl
  obtain ⟨g, ng⟩ := mo364554_two_paths_no_lift c U V u v x y a b ha hb rfl bx rfl by'
    (mo364554_inc_sheet 0) (mo364554_inc_sheet 1) hux huy (by intro j; fin_cases j <;> decide)
  let g' : C(mo364554_square, Mo364554FoldPoly) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Mo364554FoldPoly)).comp g
  have gne : ∀ k, g' k ≠ mo364554_fold_p := fun k => (g k).property
  let W := {x : Mo364554FoldPoly | x ∈ mo364554_fold_N ∧ x ≠ mo364554_fold_p}
  let inc : C(W, B) := ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  let s' : C(W, E) := s.comp ⟨fun x => ⟨inc x, x.property.1⟩, inc.continuous.subtype_mk _⟩
  refine ⟨g', gne, ?_⟩
  exact mo364554_covering_obstruction mo364554_fold_p c hc mo364554_fold_N
    (ContinuousMap.id B) s' (fun x => hs _) g' gne ng




theorem mo364554_small_poly_retract
    (S : Finset (Finset Mo364554Vertex)) (p : mo364554_poly S)
    (H : C(mo364554_poly S × unitInterval, mo364554_poly S))
    (h₀ : ∀ q, H (q, 0) = q) (h₁ : ∀ q, H (q, 1) = p) :
    TietzeExtension.{u,0} (mo364554_poly S) := by
  obtain ⟨U, hU, hsub, r, hr⟩ := mo364554_poly_neighborhood S p
  obtain ⟨R, hR⟩ := mo364554_global_retract (mo364554_poly_compact S) p H h₀ h₁ U hU hsub r hr
  exact TietzeExtension.of_retract ⟨Subtype.val, continuous_subtype_val⟩ R
    (ContinuousMap.ext hR)

theorem mo364554_small_piece_disproof
    {P K : Type} [MetricSpace P] [CompactSpace P] [TietzeExtension.{u,0} P]
    [MetricSpace K] [CompactSpace K]
    (p : P) (D : C(P × unitInterval, P))
    (h₀ : ∀ q, D (q, 0) = q) (h₁ : ∀ q, D (q, 1) = p)
    (hp : ∀ t, D (p, t) = p)
    (g : C(K, P)) (hne : ∀ k, g k ≠ p)
    (N : Set P) (hN : N ∈ 𝓝 p)
    (hbad : ∀ H : C(K × unitInterval, P),
      (∀ k, H (k, 0) = g k) → (∀ z, H z ≠ p) → ∃ k, H (k, 1) ∉ N) :
    ¬ (type_of% @OMA.S_mo_364554.main.{u}) := by
  let P' := ULift.{u} P
  let : MetricSpace P' := MetricSpace.induced ULift.down ULift.down_injective inferInstance
  have hup : Isometry (ULift.up : P → P') := fun _ _ => rfl
  have hdown : Isometry (ULift.down : P' → P) := fun _ _ => rfl
  let up : C(P, P') := ⟨ULift.up, hup.continuous⟩
  let down : C(P', P) := ⟨ULift.down, hdown.continuous⟩
  have hcomp : up.comp down = ContinuousMap.id P' := ContinuousMap.ext fun _ => rfl
  let : TietzeExtension.{u,u} P' := TietzeExtension.of_retract down up hcomp
  have hcu : IsCompact (univ : Set P') := by
    have hh := isCompact_univ.image up.continuous
    have hsurj : Function.Surjective up := fun x => ⟨x.down, rfl⟩
    rwa [Set.image_univ, Set.range_eq_univ.mpr hsurj] at hh
  let : CompactSpace P' := ⟨hcu⟩
  let D' : C(P' × unitInterval, P') := up.comp (D.comp
    ⟨fun z => (down z.1, z.2), (down.continuous.comp continuous_fst).prodMk continuous_snd⟩)
  let g' := up.comp g
  let p' := up p
  let N' : Set P' := down ⁻¹' N
  have hN' : N' ∈ 𝓝 p' := down.continuous.continuousAt.preimage_mem_nhds hN
  have D₀ (q : P') : D' (q,0) = q := by
    change up (D (down q,0)) = q
    rw [h₀]
    rfl
  have D₁ (q : P') : D' (q,1) = p' := congrArg up (h₁ (down q))
  have Dp (t : unitInterval) : D' (p',t) = p' := congrArg up (hp t)
  have gne' (k : K) : g' k ≠ p' := fun he => hne k (congrArg down he)
  apply mo364554_piece_disproof p' D' D₀ D₁ Dp g' gne' N' hN'
  intro H h0 hne'
  apply hbad (down.comp H)
  · intro k
    exact congrArg down (h0 k)
  · intro z hz
    exact hne' z (congrArg up hz)




theorem mo364554_fold_contraction_disproof
    (hc : ∃ (q : Mo364554FoldPoly) (H : C(Mo364554FoldPoly × unitInterval, Mo364554FoldPoly)),
      (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = q)) :
    ¬ (type_of% @OMA.S_mo_364554.main.{u}) := by
  obtain ⟨q, H, h₀, h₁⟩ := hc
  let : CompactSpace Mo364554FoldPoly :=
    isCompact_iff_compactSpace.mp (mo364554_poly_compact mo364554_fold_faces)
  let : CompactSpace mo364554_square :=
    isCompact_iff_compactSpace.mp mo364554_square_closed.isCompact
  let : TietzeExtension.{u,0} Mo364554FoldPoly :=
    mo364554_small_poly_retract mo364554_fold_faces q H h₀ h₁
  obtain ⟨U, hU, hsub, r, hr⟩ := mo364554_poly_neighborhood mo364554_fold_faces q
  obtain ⟨R, hR⟩ := mo364554_global_retract (mo364554_poly_compact _) q H h₀ h₁ U hU hsub r hr
  let p := mo364554_fold_p
  let interp : Mo364554FoldPoly × unitInterval → Mo364554Vertex → ℝ :=
    fun z => (1 - (z.2 : ℝ)) • z.1.val + (z.2 : ℝ) • p.val
  have ht : Continuous (fun z : Mo364554FoldPoly × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun z : Mo364554FoldPoly × unitInterval => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hi : Continuous interp :=
    ((continuous_const.sub ht).smul hx).add (ht.smul continuous_const)
  let D : C(Mo364554FoldPoly × unitInterval, Mo364554FoldPoly) := R.comp ⟨interp, hi⟩
  have d₀ (x : Mo364554FoldPoly) : D (x, 0) = x := by
    change R ((1 - (0 : ℝ)) • x.val + (0 : ℝ) • p.val) = x
    simpa using hR x
  have d₁ (x : Mo364554FoldPoly) : D (x, 1) = p := by
    change R ((1 - (1 : ℝ)) • x.val + (1 : ℝ) • p.val) = p
    simpa using hR p
  have dp (t : unitInterval) : D (p, t) = p := by
    change R ((1 - (t : ℝ)) • p.val + (t : ℝ) • p.val) = p
    rw [← add_smul, sub_add_cancel, one_smul, hR]
  obtain ⟨g, hg, hbad⟩ := mo364554_fold_obstruction
  exact mo364554_small_piece_disproof p D d₀ d₁ dp g hg mo364554_fold_N
    mo364554_fold_N_nhds hbad



def mo364554_pack (o : ℝ) (a : Fin 20 → ℝ) (b : Fin 4 → ℝ) :
    Mo364554Vertex → ℝ
  | none => o
  | some (.inl i) => a i
  | some (.inr j) => b j

theorem mo364554_pack_apply (x : Mo364554Vertex → ℝ) :
    mo364554_pack (x none) (fun i => x (mo364554_a i)) (fun j => x (mo364554_b j)) = x := by
  funext i
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

theorem mo364554_pack_sum (o : ℝ) (a : Fin 20 → ℝ) (b : Fin 4 → ℝ) :
    ∑ i, mo364554_pack o a b i = o + (∑ i, a i) + (∑ j, b j) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  change o + ((∑ i, a i) + (∑ j, b j)) = _
  ring

theorem mo364554_pack_cont {Z : Type*} [TopologicalSpace Z]
    {o : Z → ℝ} {a : Z → Fin 20 → ℝ} {b : Z → Fin 4 → ℝ}
    (ho : Continuous o) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => mo364554_pack (o z) (a z) (b z)) := by
  apply continuous_pi
  rintro (_ | (i | j))
  · exact ho
  · exact (continuous_apply i).comp ha
  · exact (continuous_apply j).comp hb

def mo364554_edgeA (i : Fin 20) : Finset (Fin 20) := {i, i + 1}

def mo364554_edgeB (i : Fin 20) : Finset (Fin 4) :=
  {mo364554_fold i, mo364554_fold (i + 1)}

theorem mo364554_push_pack {i : Fin 20} {s : ℝ} {a : Fin 20 → ℝ} {b : Fin 4 → ℝ}
    (hs : 0 ≤ s) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hA : ∀ j ∉ mo364554_edgeA i, a j = 0)
    (hB : ∀ j ∉ mo364554_edgeB i, b j = 0)
    (hSum : (s + ∑ j, a j) + (∑ j, b j) = 1) :
    (s = 0 → mo364554_pack s a b ∈ mo364554_simplex (mo364554_band_face i)) ∧
    ((∀ j, b j = 0) → mo364554_pack s a b ∈ mo364554_simplex (mo364554_cone_face i)) := by
  have hn : ∀ v, 0 ≤ mo364554_pack s a b v := by
    rintro (_ | (j | j))
    exacts [hs, ha j, hb j]
  have htot := (mo364554_pack_sum s a b).trans hSum
  constructor
  · intro hs'
    refine ⟨hn, htot, ?_⟩
    rintro (_ | (j | j)) hj
    · exact hs'
    · apply hA
      intro h
      exact hj (by simpa [mo364554_edgeA, mo364554_band_face, mo364554_a, mo364554_b] using h)
    · apply hB
      intro h
      exact hj (by simpa [mo364554_edgeB, mo364554_band_face, mo364554_a, mo364554_b] using h)
  · intro hb'
    refine ⟨hn, htot, ?_⟩
    rintro (_ | (j | j)) hj
    · exact (hj (by simp [mo364554_cone_face])).elim
    · apply hA
      intro h
      exact hj (by simpa [mo364554_edgeA, mo364554_cone_face, mo364554_a] using h)
    · exact hb' j

def mo364554_push (a : Fin 20 → ℝ) (j : Fin 4) : ℝ :=
  ∑ i, if mo364554_fold i = j then a i else 0

theorem mo364554_push_nonneg {a : Fin 20 → ℝ} (h : ∀ i, 0 ≤ a i) :
    ∀ j, 0 ≤ mo364554_push a j := by
  intro j
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [h]

theorem mo364554_push_support {a : Fin 20 → ℝ} {i : Fin 20}
    (h : ∀ k ∉ mo364554_edgeA i, a k = 0) :
    ∀ j ∉ mo364554_edgeB i, mo364554_push a j = 0 := by
  intro j hj
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with hkj
  · apply h k
    intro hk
    simp [mo364554_edgeA] at hk
    rcases hk with rfl | rfl <;> exact hj (by simp [mo364554_edgeB, hkj])
  · rfl

theorem mo364554_push_sum (a : Fin 20 → ℝ) :
    ∑ j, mo364554_push a j = ∑ i, a i := by
  unfold mo364554_push
  rw [Finset.sum_comm]
  simp

theorem mo364554_push_smul (t : ℝ) (a : Fin 20 → ℝ) :
    mo364554_push (t • a) = t • mo364554_push a := by
  funext j
  change (∑ i, if mo364554_fold i = j then t * a i else 0) =
    t * ∑ i, if mo364554_fold i = j then a i else 0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem mo364554_push_cont : Continuous mo364554_push := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  by_cases h : mo364554_fold i = j
  · simpa [h] using (continuous_apply i : Continuous fun a : Fin 20 → ℝ => a i)
  · simpa [h] using (continuous_const : Continuous fun _ : Fin 20 → ℝ => (0 : ℝ))

set_option maxHeartbeats 600000 in
theorem mo364554_fold_same_face_contraction
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    (angle : C(A, Fin 20 → ℝ)) (base : C(A, Fin 4 → ℝ))
    (hangle : Function.Injective angle) (hbase : Function.Injective base)
    (ha_mem : ∀ a, ∃ i, angle a ∈ mo364554_simplex (mo364554_edgeA i))
    (ha_surj : ∀ i z, z ∈ mo364554_simplex (mo364554_edgeA i) → ∃ a, angle a = z)
    (l : ℝ →+ A) (hl : Continuous l) (e : C(A, ℝ)) (f : A → A)
    (hf : ∀ a, f a = a + l (e a)) (hf_surj : Function.Surjective f)
    (hf_geom : ∀ a, base (f a) = mo364554_push (angle a))
    (hb_surj : ∀ i z, z ∈ mo364554_simplex (mo364554_edgeB i) → ∃ b, base b = z) :
    ∃ (p : Mo364554FoldPoly) (H : C(Mo364554FoldPoly × unitInterval, Mo364554FoldPoly)),
      (∀ q, H (q, 0) = q) ∧ (∀ q, H (q, 1) = p) := by
  let D : A × unitInterval → Mo364554Vertex → ℝ :=
    fun z => mo364554_pack (max 0 (1 - 2 * z.2.val))
      (min (2 * z.2.val) (2 - 2 * z.2.val) • angle z.1)
      (max 0 (2 * z.2.val - 1) • base (f z.1))
  have D_cont : Continuous D := by
    have hr : Continuous (fun z : A × unitInterval => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hr2 := (continuous_const : Continuous (fun _ : A × unitInterval => (2 : ℝ))).mul hr
    have hf_cont : Continuous f :=
      (continuous_id.add (hl.comp e.continuous)).congr (fun a => (hf a).symm)
    exact mo364554_pack_cont
      (continuous_const.max (continuous_const.sub hr2))
      ((hr2.min (continuous_const.sub hr2)).smul (angle.continuous.comp continuous_fst))
      ((continuous_const.max (hr2.sub continuous_const)).smul
        (base.continuous.comp (hf_cont.comp continuous_fst)))
  have Dlow (a : A) (r : unitInterval) (hr : (r : ℝ) ≤ 1 / 2) :
      D (a,r) = mo364554_pack (1 - 2 * r.val) ((2 * r.val) • angle a) 0 := by
    have h₁ : 0 ≤ 1 - 2 * r.val := by linarith
    have h₂ : (2 * r.val) ≤ 2 - 2 * r.val := by linarith
    have h₃ : 2 * r.val - 1 ≤ 0 := by linarith
    simp [D, max_eq_right h₁, min_eq_left h₂, max_eq_left h₃]
  have Dhigh (a : A) (r : unitInterval) (hr : 1 / 2 ≤ (r : ℝ)) :
      D (a,r) = mo364554_pack 0 ((2 - 2 * r.val) • angle a)
        ((2 * r.val - 1) • base (f a)) := by
    have h₁ : 1 - 2 * r.val ≤ 0 := by linarith
    have h₂ : 2 - 2 * r.val ≤ 2 * r.val := by linarith
    have h₃ : 0 ≤ 2 * r.val - 1 := by linarith
    simp [D, max_eq_left h₁, min_eq_right h₂, max_eq_right h₃]
  have Dmem (z : A × unitInterval) : D z ∈ mo364554_poly mo364554_fold_faces := by
    rcases z with ⟨a,r⟩
    obtain ⟨i, hi⟩ := ha_mem a
    rcases le_total (r : ℝ) (1 / 2) with h | h
    · rw [Dlow a r h]
      have h' := (mo364554_push_pack (i := i) (s := 1 - 2 * r.val)
        (a := (2 * r.val) • angle a) (b := 0)
        (by linarith) (fun j => mul_nonneg (mul_nonneg (by norm_num) r.property.1) (hi.1 j))
        (fun _ => le_rfl) (fun j hj => by simp [hi.2.2 _ hj]) (fun _ _ => rfl)
        (by
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_const_zero, add_zero]
          rw [← Finset.mul_sum, hi.2.1]
          ring)).2 (fun _ => rfl)
      exact (mo364554_fold_point i false _ h').property
    · rw [Dhigh a r h]
      have hb₀ := mo364554_push_nonneg hi.1
      have hb₁ := mo364554_push_support hi.2.2
      have hb₂ := (mo364554_push_sum (angle a)).trans hi.2.1
      have h' := (mo364554_push_pack (i := i) (s := 0)
        (a := (2 - 2 * r.val) • angle a) (b := (2 * r.val - 1) • mo364554_push (angle a))
        le_rfl (fun j => mul_nonneg (by linarith [r.property.2]) (hi.1 j))
        (fun j => mul_nonneg (by linarith) (hb₀ j))
        (fun j hj => by simp [hi.2.2 _ hj]) (fun j hj => by simp [hb₁ _ hj])
        (by
          simp only [Pi.smul_apply, smul_eq_mul, zero_add]
          rw [← Finset.mul_sum, ← Finset.mul_sum, hi.2.1, hb₂]
          ring)).1 rfl
      rw [hf_geom]
      exact (mo364554_fold_point i true _ h').property
  let d : C(A × unitInterval, Mo364554FoldPoly) := ⟨fun z => ⟨D z, Dmem z⟩, D_cont.subtype_mk Dmem⟩
  let M := Set.range d
  have dd_mem (z : A × unitInterval) : d z ∈ M := mem_range_self z
  let dd : C(A × unitInterval, M) :=
    ⟨fun z => ⟨d z, dd_mem z⟩, d.continuous.subtype_mk dd_mem⟩
  have hd : Function.Surjective dd := by
    rintro ⟨z, ⟨a,rfl⟩⟩
    exact ⟨a, rfl⟩
  let vertex : M := dd (0,0)
  have hbot (a : A) : dd (a,0) = vertex := by
    apply Subtype.ext
    apply Subtype.ext
    change D (a,0) = D (0,0)
    rw [Dlow _ _ (by norm_num), Dlow _ _ (by norm_num)]
    simp
  have Dtop (a : A) : D (a,1) = mo364554_pack 0 0 (base (f a)) := by
    rw [Dhigh _ _ (by norm_num)]
    norm_num
  have ib_mem (a : A) : mo364554_pack 0 0 (base a) ∈ mo364554_poly mo364554_fold_faces := by
    obtain ⟨b,hb⟩ := hf_surj a
    rw [← hb, ← Dtop]
    exact Dmem (b,1)
  let ib0 : C(A, Mo364554FoldPoly) := ⟨fun a => ⟨mo364554_pack 0 0 (base a), ib_mem a⟩,
    (mo364554_pack_cont continuous_const continuous_const base.continuous).subtype_mk ib_mem⟩
  have ib0_mem (a : A) : ib0 a ∈ M := by
    obtain ⟨b, hb⟩ := hf_surj a
    refine ⟨(b, 1), Subtype.ext ?_⟩
    change D (b, 1) = mo364554_pack 0 0 (base a)
    rw [Dtop, hb]
  let ib : C(A, M) := ⟨fun a => ⟨ib0 a, ib0_mem a⟩, ib0.continuous.subtype_mk ib0_mem⟩
  have htop (a : A) : dd (a,1) = ib (f a) := by
    apply Subtype.ext
    apply Subtype.ext
    exact Dtop a
  have Dh (a : A) (r : unitInterval) :
      2 * (r : ℝ) = 1 - D (a,r) none + ∑ j, D (a,r) (mo364554_b j) := by
    rcases le_total (r : ℝ) (1 / 2) with h | h
    · rw [Dlow a r h]
      simp [mo364554_pack, mo364554_b]
    · rw [Dhigh a r h]
      have hb := (mo364554_push_sum (angle a)).trans (ha_mem a).choose_spec.2.1
      simp only [mo364554_pack, mo364554_b, sub_zero, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, hf_geom, hb]
      ring
  have hfib (a b : A) (r s : unitInterval) (h : dd (a,r) = dd (b,s)) :
      r = s ∧ (a = b ∨ r = 0 ∨ (r = 1 ∧ f a = f b)) := by
    have hD : D (a,r) = D (b,s) := congrArg (fun z : M => z.val.val) h
    have hr : r = s := by
      apply Subtype.ext
      have he := Dh a r
      rw [hD, ← Dh b s] at he
      linarith
    subst s
    refine ⟨rfl, ?_⟩
    by_cases h₀ : r = 0
    · exact Or.inr (Or.inl h₀)
    by_cases h₁ : r = 1
    · refine Or.inr (Or.inr ⟨h₁, hbase ?_⟩)
      subst r
      simp only [Dtop] at hD
      funext j
      exact congrFun hD (mo364554_b j)
    left
    apply hangle
    have hr₀ : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm (fun h => h₀ (Subtype.ext h)))
    have hr₁ : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 (fun h => h₁ (Subtype.ext h))
    have hh : 0 < min (2 * r.val) (2 - 2 * r.val) := lt_min (by positivity) (by linarith)
    funext j
    apply mul_left_cancel₀ (ne_of_gt hh)
    exact congrFun hD (mo364554_a j)
  obtain ⟨H, H₀, H₁⟩ := mo364554_additive_cone_contract dd hd ib vertex hbot l hl e f hf htop hfib
  let C₀ : Set Mo364554FoldPoly :=
    ⋃ i : Fin 20, Subtype.val ⁻¹' mo364554_simplex (mo364554_cone_face i)
  let C₁ : Set Mo364554FoldPoly :=
    ⋃ i : Fin 20, Subtype.val ⁻¹' mo364554_simplex (mo364554_band_face i)
  have hc₀ : IsClosed C₀ := by
    change IsClosed (⋃ i : Fin 20, Subtype.val ⁻¹' mo364554_simplex (mo364554_cone_face i))
    have he : C₀ = Subtype.val ⁻¹' (⋃ i : Fin 20, mo364554_simplex (mo364554_cone_face i)) := by
      ext x
      simp [C₀]
    change IsClosed C₀
    rw [he]
    exact (isCompact_iUnion fun i => mo364554_simplex_compact (mo364554_cone_face i)).isClosed.preimage
      continuous_subtype_val
  have hc₁ : IsClosed C₁ := by
    have he : C₁ = Subtype.val ⁻¹' (⋃ i : Fin 20, mo364554_simplex (mo364554_band_face i)) := by
      ext x
      simp [C₁]
    rw [he]
    exact (isCompact_iUnion fun i => mo364554_simplex_compact (mo364554_band_face i)).isClosed.preimage
      continuous_subtype_val
  have hcov : C₀ ∪ C₁ = univ := by
    ext x
    simp only [mem_union, C₀, C₁, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mo364554_fold_poly_cases x
  let aa : Mo364554FoldPoly → Fin 20 → ℝ := fun x j => x.val (mo364554_a j)
  let bb : Mo364554FoldPoly → Fin 4 → ℝ := fun x j => x.val (mo364554_b j)
  let u : Mo364554FoldPoly → ℝ := fun x => ∑ j, aa x j
  have cua : Continuous aa := continuous_pi fun j => (continuous_apply _).comp continuous_subtype_val
  have cub : Continuous bb := continuous_pi fun j => (continuous_apply _).comp continuous_subtype_val
  have cu : Continuous u := continuous_finsetSum _ (fun j _ => (continuous_apply j).comp cua)
  let A' : Mo364554FoldPoly → ℝ := fun x => max 0 (2 * u x - 1) / max (1 / 2) (u x)
  let B' : Mo364554FoldPoly → ℝ := fun x => 2 * min (1 / 2) (1 - u x) / max (1 / 2) (u x)
  let C' : Mo364554FoldPoly → ℝ := fun x => max 0 (1 - 2 * u x) / max (1 / 2) (1 - u x)
  let F : Mo364554FoldPoly → Mo364554Vertex → ℝ :=
    fun x => mo364554_pack 0 (A' x • aa x)
      (B' x • mo364554_push (aa x) + C' x • bb x)
  have cF : Continuous F := by
    have hu₂ := (continuous_const : Continuous fun _ : Mo364554FoldPoly => (2 : ℝ)).mul cu
    have hu₁ := (continuous_const : Continuous fun _ : Mo364554FoldPoly => (1 : ℝ)).sub cu
    have den (g : Mo364554FoldPoly → ℝ) (x : Mo364554FoldPoly) :
        max (1 / 2 : ℝ) (g x) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    exact mo364554_pack_cont continuous_const
      (((continuous_const.max (hu₂.sub continuous_const)).div
        (continuous_const.max cu) (den _)).smul cua)
      ((((continuous_const.mul (continuous_const.min hu₁)).div
        (continuous_const.max cu) (den _)).smul (mo364554_push_cont.comp cua)).add
        (((continuous_const.max (continuous_const.sub hu₂)).div
          (continuous_const.max hu₁) (den _)).smul cub))
  have ineq (x : Mo364554FoldPoly) (i : Fin 20)
      (hx : x.val ∈ mo364554_simplex (mo364554_band_face i)) :
      0 ≤ u x ∧ u x ≤ 1 ∧ (∑ j, bb x j) = 1 - u x := by
    have h₀ : x.val none = 0 := hx.2.2 _ (by simp [mo364554_band_face, mo364554_a, mo364554_b])
    have hs := mo364554_pack_sum (x.val none) (aa x) (bb x)
    change (∑ j, mo364554_pack (x.val none) (aa x) (bb x) j) = _ at hs
    rw [show mo364554_pack (x.val none) (aa x) (bb x) = x.val from mo364554_pack_apply _,
      hx.2.1, h₀, zero_add] at hs
    have hnon : 0 ≤ ∑ j, bb x j := Finset.sum_nonneg fun j _ => hx.1 _
    refine ⟨Finset.sum_nonneg (fun j _ => hx.1 _), ?_, ?_⟩ <;> dsimp [u] <;> linarith
  have support (x : Mo364554FoldPoly) (i : Fin 20)
      (hx : x.val ∈ mo364554_simplex (mo364554_band_face i)) :
      (∀ j ∉ mo364554_edgeA i, aa x j = 0) ∧ (∀ j ∉ mo364554_edgeB i, bb x j = 0) := by
    constructor <;> intro j hj <;> apply hx.2.2 <;>
      simpa [mo364554_edgeA, mo364554_edgeB, mo364554_band_face, mo364554_a, mo364554_b] using hj
  have FI (x : Mo364554FoldPoly) (i : Fin 20)
      (hx : x.val ∈ mo364554_simplex (mo364554_band_face i)) :
      F x ∈ mo364554_simplex (mo364554_band_face i) ∧ ∃ a r, F x = D (a,r) := by
    obtain ⟨hu₀, hu₁, hs⟩ := ineq x i hx
    obtain ⟨ha', hb'⟩ := support x i hx
    by_cases h : u x ≤ 1 / 2
    · have h₁ : 2 * u x - 1 ≤ 0 := by linarith
      have h₂ : (1 / 2 : ℝ) ≤ 1 - u x := by linarith
      have h₃ : 0 ≤ 1 - 2 * u x := by linarith
      have he : F x = mo364554_pack 0 0
          ((2 : ℝ) • mo364554_push (aa x) + ((1 - 2 * u x) / (1 - u x)) • bb x) := by
        dsimp only [F, A', B', C']
        rw [max_eq_left h₁, max_eq_left h, min_eq_left h₂, max_eq_right h₃, max_eq_right h₂]
        norm_num
      let z : Fin 4 → ℝ := (2 : ℝ) • mo364554_push (aa x) + ((1 - 2 * u x) / (1 - u x)) • bb x
      have hz : z ∈ mo364554_simplex (mo364554_edgeB i) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j
          exact add_nonneg
            (mul_nonneg (by norm_num) (mo364554_push_nonneg (fun j => hx.1 _) j))
            (mul_nonneg (div_nonneg h₃ (by linarith)) (hx.1 _))
        · change (∑ j, (2 * mo364554_push (aa x) j + ((1 - 2 * u x) / (1 - u x)) * bb x j)) = 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            mo364554_push_sum, hs]
          change 2 * u x + (1 - 2 * u x) / (1 - u x) * (1 - u x) = 1
          rw [div_mul_cancel₀ _ (by linarith : 1 - u x ≠ 0)]
          ring
        · intro j hj
          simp [z, mo364554_push_support ha' j hj, hb' j hj]
      have hband := (mo364554_push_pack (i := i) (a := 0) (b := z) (s := 0)
          le_rfl (fun _ => le_rfl) hz.1 (fun _ _ => rfl) hz.2.2
          (by simp [hz.2.1])).1 rfl
      obtain ⟨b, hb⟩ := hb_surj i z hz
      obtain ⟨a, ha⟩ := hf_surj b
      rw [he]
      refine ⟨hband, a, 1, ?_⟩
      rw [Dtop, ha, hb]
    · have h₁ : 0 ≤ 2 * u x - 1 := by linarith
      have h₂ : 1 - u x ≤ (1 / 2 : ℝ) := by linarith
      have h₃ : 1 - 2 * u x ≤ 0 := by linarith
      have hpos : 0 < u x := by linarith
      have he : F x = mo364554_pack 0
          (((2 * u x - 1) / u x) • aa x)
          ((2 * (1 - u x) / u x) • mo364554_push (aa x)) := by
        dsimp only [F, A', B', C']
        rw [max_eq_right h₁, max_eq_right (le_of_not_ge h), min_eq_right h₂, max_eq_left h₃]
        simp
      let z : Fin 20 → ℝ := (1 / u x) • aa x
      have hz : z ∈ mo364554_simplex (mo364554_edgeA i) := by
        refine ⟨fun j => mul_nonneg (by positivity) (hx.1 _), ?_,
          fun j hj => by simp [z, ha' j hj]⟩
        change (∑ j, (1 / u x) * aa x j) = 1
        rw [← Finset.mul_sum]
        exact div_mul_cancel₀ 1 (ne_of_gt hpos)
      obtain ⟨a, ha⟩ := ha_surj i z hz
      let r : unitInterval := ⟨3 / 2 - u x, by constructor <;> linarith⟩
      have eqD : F x = D (a, r) := by
        rw [he, Dhigh a r (by change 1 / 2 ≤ 3 / 2 - u x; linarith),
          ha, hf_geom, ha]
        change mo364554_pack 0 _ _ = mo364554_pack 0
          ((2 - 2 * (3 / 2 - u x)) • z) ((2 * (3 / 2 - u x) - 1) • mo364554_push z)
        dsimp only [z]
        rw [mo364554_push_smul, smul_smul, smul_smul]
        congr 2 <;> ring
      have hband : F x ∈ mo364554_simplex (mo364554_band_face i) := by
        rw [eqD, Dhigh a r (by change 1 / 2 ≤ 3 / 2 - u x; linarith), hf_geom, ha]
        have hzp := mo364554_push_nonneg hz.1
        have hzs := mo364554_push_support hz.2.2
        have hzsum := (mo364554_push_sum z).trans hz.2.1
        exact (mo364554_push_pack (i := i) (s := 0)
          le_rfl (fun j => mul_nonneg (by linarith [r.property.2]) (hz.1 j))
          (fun j => mul_nonneg (by change 0 ≤ 2 * (3 / 2 - u x) - 1; linarith) (hzp j))
          (fun j hj => by simp [hz.2.2 j hj]) (fun j hj => by simp [hzs j hj])
          (by
            simp only [Pi.smul_apply, smul_eq_mul, zero_add]
            rw [← Finset.mul_sum, ← Finset.mul_sum, hz.2.1, hzsum]
            ring)).1 rfl
      exact ⟨hband, a, r, eqD⟩
  have coneD (x : Mo364554FoldPoly) (i : Fin 20)
      (hx : x.val ∈ mo364554_simplex (mo364554_cone_face i)) :
      ∃ a r, x.val = D (a,r) := by
    have hbb : bb x = 0 := by
      funext j
      exact hx.2.2 _ (by simp [mo364554_cone_face, mo364554_a, mo364554_b])
    have hsum : x.val none + u x = 1 := by
      have hs := mo364554_pack_sum (x.val none) (aa x) (bb x)
      rw [show mo364554_pack (x.val none) (aa x) (bb x) = x.val from mo364554_pack_apply _,
        hx.2.1, hbb] at hs
      simpa using hs.symm
    let r : unitInterval := ⟨u x / 2, by
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun j _ => hx.1 _) (by norm_num)
      · linarith [hx.1 none]⟩
    by_cases h : u x = 0
    · refine ⟨0, 0, ?_⟩
      rw [Dlow _ _ (by norm_num)]
      have ha' : aa x = 0 := by
        funext j
        have hle : aa x j ≤ u x := Finset.single_le_sum (fun k _ => hx.1 _) (Finset.mem_univ _)
        rw [h] at hle
        exact le_antisymm hle (hx.1 _)
      conv_lhs => rw [← mo364554_pack_apply x.val]
      change mo364554_pack (x.val none) (aa x) (bb x) = _
      rw [ha', hbb, show x.val none = 1 by linarith]
      norm_num
    have hu : 0 < u x := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hx.1 _) (Ne.symm h)
    let z : Fin 20 → ℝ := (1 / u x) • aa x
    have hz : z ∈ mo364554_simplex (mo364554_edgeA i) := by
      refine ⟨fun j => mul_nonneg (by positivity) (hx.1 _), ?_, ?_⟩
      · change (∑ j, (1 / u x) * aa x j) = 1
        rw [← Finset.mul_sum]
        exact div_mul_cancel₀ 1 h
      · intro j hj
        have hh : aa x j = 0 := hx.2.2 _ (by
          simpa [mo364554_edgeA, mo364554_cone_face, mo364554_a] using hj)
        simp [z, hh]
    obtain ⟨a, ha⟩ := ha_surj i z hz
    refine ⟨a, r, ?_⟩
    rw [Dlow _ _ (by change u x / 2 ≤ 1 / 2; linarith [hx.1 none]), ha]
    conv_lhs => rw [← mo364554_pack_apply x.val]
    change mo364554_pack (x.val none) (aa x) (bb x) =
      mo364554_pack (1 - 2 * (u x / 2)) ((2 * (u x / 2)) • z) 0
    dsimp only [z]
    rw [hbb, smul_smul, show (2 * (u x / 2)) * (1 / u x) = 1 by field_simp, one_smul]
    congr 1
    linarith
  classical
  let G : Mo364554FoldPoly → Mo364554Vertex → ℝ := fun x => if x ∈ C₀ then x.val else F x
  have ec (x : Mo364554FoldPoly) (h₀ : x ∈ C₀) (h₁ : x ∈ C₁) : F x = x.val := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₀
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₁
    have hb' : bb x = 0 := by
      funext b
      exact hi.2.2 _ (by simp [mo364554_cone_face, mo364554_a, mo364554_b])
    have ho' : x.val none = 0 := hj.2.2 _ (by simp [mo364554_band_face, mo364554_a, mo364554_b])
    have hux : u x = 1 := by have := (ineq x j hj).2.2; simp [hb'] at this; linarith
    have hh := mo364554_pack_apply x.val
    change mo364554_pack (x.val none) (aa x) (bb x) = x.val at hh
    rw [ho', hb'] at hh
    rw [← hh]
    dsimp only [F, A', B', C']
    rw [hux]
    norm_num
  have cG : Continuous G := by
    apply continuousOn_univ.mp
    rw [← hcov]
    refine (continuous_subtype_val.continuousOn.congr ?_).union_of_isClosed
      (cF.continuousOn.congr ?_) hc₀ hc₁
    · intro x hx
      exact if_pos hx
    · intro x hx
      by_cases h : x ∈ C₀
      · exact (if_pos h).trans (ec x h hx).symm
      · exact if_neg h
  have hcov' (x : Mo364554FoldPoly) : x ∈ C₀ ∨ x ∈ C₁ := by
    have hx : x ∈ C₀ ∪ C₁ := by rw [hcov]; trivial
    exact hx
  have Gmem (x : Mo364554FoldPoly) : ∃ a r, G x = D (a,r) := by
    rcases hcov' x with h | h
    · simpa only [G, if_pos h] using
        (let ⟨i, hi⟩ := Set.mem_iUnion.mp h; coneD x i hi)
    · by_cases h₀ : x ∈ C₀
      · simpa only [G, if_pos h₀] using
          (let ⟨i, hi⟩ := Set.mem_iUnion.mp h₀; coneD x i hi)
      · simpa only [G, if_neg h₀] using
          (let ⟨i, hi⟩ := Set.mem_iUnion.mp h; (FI x i hi).2)
  have hG (x : Mo364554FoldPoly) : G x ∈ mo364554_poly mo364554_fold_faces := by
    obtain ⟨a, r, ha⟩ := Gmem x
    rw [ha]
    exact Dmem (a,r)
  let R₀ : C(Mo364554FoldPoly, Mo364554FoldPoly) :=
    ⟨fun x => ⟨G x, hG x⟩, cG.subtype_mk hG⟩
  have hR₀ (x : Mo364554FoldPoly) : R₀ x ∈ M := by
    obtain ⟨a, r, hr⟩ := Gmem x
    exact ⟨(a, r), Subtype.ext hr.symm⟩
  let R : C(Mo364554FoldPoly, M) :=
    ⟨fun x => ⟨R₀ x, hR₀ x⟩, R₀.continuous.subtype_mk hR₀⟩
  let F₂ : unitInterval × Mo364554FoldPoly → Mo364554Vertex → ℝ :=
    fun z => (1 - (z.1 : ℝ)) • z.2.val + (z.1 : ℝ) • G z.2
  have F₂mem (z : unitInterval × Mo364554FoldPoly) :
      F₂ z ∈ mo364554_poly mo364554_fold_faces := by
    by_cases h : z.2 ∈ C₀
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      have hi' : z.2.val ∈ mo364554_simplex (mo364554_cone_face i) := hi
      exact (mo364554_fold_point i false _
        (mo364554_interp_simplex hi' (by simpa only [G, if_pos h] using hi') z.1)).property
    · have h' : z.2 ∈ C₁ := (hcov' z.2).resolve_left h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h'
      exact (mo364554_fold_point i true _
        (mo364554_interp_simplex hi (by simpa only [G, if_neg h] using (FI z.2 i hi).1) z.1)).property
  have ct : Continuous (fun z : unitInterval × Mo364554FoldPoly => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have cF₂ : Continuous F₂ :=
    ((continuous_const.sub ct).smul (continuous_subtype_val.comp continuous_snd)).add
      (ct.smul (cG.comp continuous_snd))
  let inc : C(M, Mo364554FoldPoly) := ⟨Subtype.val, continuous_subtype_val⟩
  let H₀' : (ContinuousMap.id Mo364554FoldPoly).Homotopy (inc.comp R) :=
    ⟨⟨fun z => ⟨F₂ z, F₂mem z⟩, cF₂.subtype_mk _⟩,
      (fun x => Subtype.ext (by change F₂ (0,x) = x.val; simp [F₂])),
      (fun x => Subtype.ext (by change F₂ (1,x) = G x; simp [F₂]))⟩
  let H₁' : (inc.comp R).Homotopy (ContinuousMap.const Mo364554FoldPoly vertex.val) :=
    ⟨inc.comp (H.comp ⟨fun z => (R z.2, z.1),
      (R.continuous.comp continuous_snd).prodMk continuous_fst⟩),
      (fun x => congrArg inc (H₀ (R x))), (fun x => congrArg inc (H₁ (R x)))⟩
  let hom := H₀'.trans H₁'
  exact ⟨vertex.val, hom.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩,
    hom.apply_zero, hom.apply_one⟩



theorem mo364554_circle_period : ((1 : ℝ) : UnitAddCircle) = 0 := by
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by simp⟩

theorem mo364554_circle_eq {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (h : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  have hc : ((x - y : ℝ) : UnitAddCircle) = 0 := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc
  have hn' : (n : ℝ) = x - y := by simpa [zsmul_eq_mul] using hn
  have ha : (-1 : ℤ) ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ (n : ℝ) by linarith [hx.1, hy.2])
  have hb : n ≤ (1 : ℤ) := by exact_mod_cast (show (n : ℝ) ≤ (1 : ℝ) by linarith [hx.2, hy.1])
  interval_cases n
  · right; left
    norm_num at hn'
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2]⟩
  · left
    norm_num at hn'
    linarith
  · right; right
    norm_num at hn'
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩

theorem mo364554_circle_I_surj : Function.Surjective
    (fun t : unitInterval => ((t : ℝ) : UnitAddCircle)) := by
  intro a
  let e := AddCircle.equivIco (1 : ℝ) 0
  let t := e a
  have hb : (t : ℝ) ∈ Set.Icc 0 1 :=
    ⟨t.property.1, le_of_lt (by simpa using t.property.2)⟩
  refine ⟨⟨t.val,hb⟩, ?_⟩
  exact e.symm_apply_apply a

def mo364554_circle_quot : C(unitInterval, UnitAddCircle) :=
  ⟨fun t => ((t : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val⟩

theorem mo364554_circle_descend {Y : Type*} [TopologicalSpace Y]
    (F : C(unitInterval,Y)) (h : F 0 = F 1) :
    ∃ G : C(UnitAddCircle,Y), ∀ r : unitInterval, G (mo364554_circle_quot r) = F r := by
  refine mo364554_factor_compact mo364554_circle_quot mo364554_circle_I_surj F ?_
  intro r s hs
  rcases mo364554_circle_eq r.property s.property hs with he | ⟨he,hf⟩ | ⟨he,hf⟩
  · rw [Subtype.ext he]
  · rw [show r = 0 from Subtype.ext he, show s = 1 from Subtype.ext hf, h]
  · rw [show r = 1 from Subtype.ext he, show s = 0 from Subtype.ext hf, h]

theorem mo364554_fold_error :
    ∃ e : C(UnitAddCircle, ℝ), ∀ t : unitInterval,
      e (mo364554_circle_quot t) = min (4 * t.val) (6 - 6 * t.val) := by
  let F : C(unitInterval,ℝ) :=
    ⟨fun t => min (4*t.val) (6 - 6*t.val),
      ((continuous_const : Continuous fun _ : unitInterval => (4 : ℝ)).mul
        continuous_subtype_val).min (continuous_const.sub (continuous_const.mul continuous_subtype_val))⟩
  have h : F 0 = F 1 := by
    change min (4 * 0 : ℝ) (6 - 6 * 0) = min (4 * 1) (6 - 6 * 1)
    norm_num
  exact mo364554_circle_descend F h

noncomputable def mo364554_polygon_segment {n : ℕ} [NeZero n] (i : Fin n) (t : unitInterval) :
    Fin n → ℝ :=
  (1-t.val) • mo364554_basis i + t.val • mo364554_basis (i+1)

theorem mo364554_polygon_segment_cont {n : ℕ} [NeZero n] (i : Fin n) :
    Continuous (mo364554_polygon_segment i) :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

theorem mo364554_polygon_segment_src {n : ℕ} [NeZero n] (i : Fin n) :
    mo364554_polygon_segment i 0 = mo364554_basis i := by
  change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
  simp

theorem mo364554_polygon_segment_tgt {n : ℕ} [NeZero n] (i : Fin n) :
    mo364554_polygon_segment i 1 = mo364554_basis (i+1) := by
  change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
  simp

theorem mo364554_polygon_segment_mem {n : ℕ} [NeZero n] (i : Fin n) (t : unitInterval) :
    mo364554_polygon_segment i t ∈ mo364554_simplex {i,i+1} :=
  mo364554_interp_simplex (mo364554_basis_simplex _ _ (by simp))
    (mo364554_basis_simplex _ _ (by simp)) t

theorem mo364554_polygon_segment_surj {n : ℕ} [NeZero n] (i : Fin n) (hi : i ≠ i+1)
    (z : Fin n → ℝ) (hz : z ∈ mo364554_simplex {i,i+1}) :
    ∃ t, mo364554_polygon_segment i t = z := by
  have hs : z i + z (i+1) = 1 := by
    rw [← hz.2.1, ← Finset.sum_pair hi]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hz.2.2 _ hj)
  let t : unitInterval := ⟨z (i+1), hz.1 _, by linarith [hz.1 i]⟩
  refine ⟨t, ?_⟩
  funext k
  change (1 - z (i+1)) * mo364554_basis i k + z (i+1) * mo364554_basis (i+1) k = z k
  by_cases h : k = i
  · subst k
    simp [mo364554_basis, hi]
    linarith
  by_cases h' : k = i+1
  · subst k
    simp [mo364554_basis, Ne.symm hi]
  · have hk : z k = 0 := hz.2.2 k (by simp [h,h'])
    simp [mo364554_basis, h,h',hk]



noncomputable def mo364554_polygon_q {n : ℕ} (z : Fin n × unitInterval) : ℝ :=
  ((z.1.val : ℝ) + z.2.val) / n

theorem mo364554_polygon_q_bounds {n : ℕ} (z : Fin n × unitInterval) :
    mo364554_polygon_q z ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt z.1.isLt)
  have hi : (z.1.val : ℝ) + 1 ≤ n := by exact_mod_cast z.1.isLt
  have hz₀ := z.2.property.1
  have hz₁ := z.2.property.2
  exact ⟨div_nonneg (by positivity) hn.le, (div_le_iff₀ hn).mpr (by linarith)⟩

theorem mo364554_polygon_q_surj {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun z : Fin n × unitInterval =>
      (mo364554_polygon_q z : UnitAddCircle)) := by
  intro a
  let e := AddCircle.equivIco (1 : ℝ) 0
  let w := e a
  have hw₀ : 0 ≤ (w : ℝ) := w.property.1
  have hw₁ : (w : ℝ) < 1 := by simpa using w.property.2
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let b := (n : ℝ) * w.val
  let i := ⌊b⌋₊
  have hb₀ : 0 ≤ b := mul_nonneg hnr.le hw₀
  have hb₁ : b < n := by change (n : ℝ) * w.val < n; nlinarith
  have hi₀ : (i : ℝ) ≤ b := Nat.floor_le hb₀
  have hi₁ : b < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hin : i < n := by exact_mod_cast (lt_of_le_of_lt hi₀ hb₁)
  let t : unitInterval := ⟨b-i, by constructor <;> linarith⟩
  refine ⟨(⟨i,hin⟩, t), ?_⟩
  have hq : mo364554_polygon_q (⟨i,hin⟩, t) = w.val := by
    change ((i : ℝ) + ((n : ℝ) * w.val - i)) / n = w.val
    apply (div_eq_iff (ne_of_gt hnr)).mpr
    ring
  change (mo364554_polygon_q (⟨i, hin⟩, t) : UnitAddCircle) = a
  rw [hq]
  exact e.symm_apply_apply a

theorem mo364554_fin_next {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1).val = (i.val + 1) % n := by
  simp [Fin.val_add, Fin.val_one, Nat.add_mod_mod]

theorem mo364554_polygon_same_input {n : ℕ} [NeZero n]
    (x y : Fin n × unitInterval)
    (h : (mo364554_polygon_q x : UnitAddCircle) = (mo364554_polygon_q y : UnitAddCircle)) :
    mo364554_polygon_segment x.1 x.2 = mo364554_polygon_segment y.1 y.2 := by
  rcases x with ⟨i,t⟩
  rcases y with ⟨j,s⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hnr : (n : ℝ) ≠ 0 := ne_of_gt hn
  have te₀ := t.property.1
  have te₁ := t.property.2
  have se₀ := s.property.1
  have se₁ := s.property.2
  have ile : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have jle : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have inon : (0 : ℝ) ≤ i.val := by positivity
  have jnon : (0 : ℝ) ≤ j.val := by positivity
  have base (i j : Fin n) (t s : unitInterval)
      (h : mo364554_polygon_q (i,t) = 0)
      (h' : mo364554_polygon_q (j,s) = 1) :
      mo364554_polygon_segment i t = mo364554_polygon_segment j s := by
    have hh : (i.val : ℝ) + t.val = 0 := by
      have := (div_eq_iff hnr).mp h
      simpa using this
    have hh' : (j.val : ℝ) + s.val = n := by
      have := (div_eq_iff hnr).mp h'
      simpa using this
    have hiN : (0 : ℝ) ≤ i.val := by positivity
    have hjN : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hi : i.val = 0 := by exact_mod_cast (show (i.val : ℝ) = 0 by linarith [t.property.1])
    have hj : j.val + 1 = n := by exact_mod_cast (show (j.val : ℝ) + 1 = n by linarith [s.property.2])
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.property.1])
    have hs : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith [s.property.2])
    rw [ht, hs, mo364554_polygon_segment_src, mo364554_polygon_segment_tgt]
    congr 1
    apply Fin.ext
    rw [mo364554_fin_next, hi, hj, Nat.mod_self]
  rcases mo364554_circle_eq (mo364554_polygon_q_bounds (i,t))
    (mo364554_polygon_q_bounds (j,s)) h with he | ⟨he,hf⟩ | ⟨he,hf⟩
  · have hh : (i.val : ℝ) + t.val = (j.val : ℝ) + s.val := (div_left_inj' hnr).mp he
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      have hij : i.val + 1 = j.val := by exact_mod_cast (show (i.val : ℝ) + 1 = j.val by linarith)
      have ht : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith)
      have hs : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith)
      rw [ht, hs, mo364554_polygon_segment_tgt, mo364554_polygon_segment_src]
      congr 1
      apply Fin.ext
      rw [mo364554_fin_next, hij, Nat.mod_eq_of_lt j.isLt]
    · have heq' : i = j := Fin.ext heq
      have ht : t = s := Subtype.ext (by simp only [heq] at hh; linarith)
      rw [heq', ht]
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      have hji : j.val + 1 = i.val := by exact_mod_cast (show (j.val : ℝ) + 1 = i.val by linarith)
      have hs : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith)
      have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
      rw [ht, hs, mo364554_polygon_segment_src, mo364554_polygon_segment_tgt]
      congr 1
      apply Fin.ext
      rw [mo364554_fin_next, hji, Nat.mod_eq_of_lt i.isLt]
  · exact base _ _ _ _ he hf
  · exact (base _ _ _ _ hf he).symm

theorem mo364554_polygon_map (n : ℕ) [NeZero n] :
    ∃ a : C(UnitAddCircle, Fin n → ℝ), ∀ i t,
      a (mo364554_polygon_q (i,t) : UnitAddCircle) = mo364554_polygon_segment i t := by
  let Q : C(Fin n × unitInterval, UnitAddCircle) :=
    ⟨fun z => (mo364554_polygon_q z : UnitAddCircle),
      (AddCircle.continuous_mk' (1 : ℝ)).comp
        (((continuous_of_discreteTopology : Continuous (fun i : Fin n => (i.val : ℝ))).comp
          continuous_fst).add (continuous_subtype_val.comp continuous_snd) |>.div_const _)⟩
  let F : C(Fin n × unitInterval, Fin n → ℝ) :=
    ⟨fun z => mo364554_polygon_segment z.1 z.2, by
      apply continuous_iff_continuousAt.mpr
      rintro ⟨i,t⟩
      have hopen : IsOpen {z : Fin n × unitInterval | z.1 = i} :=
        (isOpen_discrete ({i} : Set (Fin n))).preimage continuous_fst
      apply ((mo364554_polygon_segment_cont i).comp continuous_snd).continuousAt.congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds (show (i,t) ∈ {z : Fin n × unitInterval | z.1 = i} from rfl)] with z hz
      change z.1 = i at hz
      rw [hz]
      rfl⟩
  obtain ⟨a,ha⟩ := mo364554_factor_compact Q (mo364554_polygon_q_surj (Nat.pos_of_ne_zero (NeZero.ne _)))
    F mo364554_polygon_same_input
  exact ⟨a, fun i t => ha (i,t)⟩



theorem mo364554_polygon_q_end {n : ℕ} [NeZero n] (i : Fin n) :
    (mo364554_polygon_q (i,1) : UnitAddCircle) =
      (mo364554_polygon_q (i+1,0) : UnitAddCircle) := by
  by_cases h : i.val + 1 < n
  · have hh : ((i+1).val : ℝ) = (i.val : ℝ) + 1 := by
      exact_mod_cast (show (i+1).val = i.val + 1 by rw [mo364554_fin_next, Nat.mod_eq_of_lt h])
    change ((((i.val : ℝ) + 1) / n : ℝ) : UnitAddCircle) =
      (((((i+1).val : ℝ) + 0) / n : ℝ) : UnitAddCircle)
    rw [add_zero, hh]
  · have hn : i.val + 1 = n := by omega
    have hh : (i+1).val = 0 := by rw [mo364554_fin_next, hn, Nat.mod_self]
    have hn' : (i.val : ℝ) + 1 = n := by exact_mod_cast hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    change ((((i.val : ℝ) + 1) / n : ℝ) : UnitAddCircle) =
      (((((i+1).val : ℝ) + 0) / n : ℝ) : UnitAddCircle)
    rw [hh, hn']
    simp [hn₀, mo364554_circle_period]

theorem mo364554_seg_first {n : ℕ} [NeZero n] (i : Fin n) (hi : i ≠ i+1) (t : unitInterval) :
    mo364554_polygon_segment i t i = 1 - t.val := by
  change (1-t.val) * mo364554_basis i i + t.val * mo364554_basis (i+1) i = _
  simp [mo364554_basis, hi]

theorem mo364554_seg_second {n : ℕ} [NeZero n] (i : Fin n) (hi : i ≠ i+1) (t : unitInterval) :
    mo364554_polygon_segment i t (i+1) = t.val := by
  change (1-t.val) * mo364554_basis i (i+1) + t.val * mo364554_basis (i+1) (i+1) = _
  simp [mo364554_basis, Ne.symm hi]

theorem mo364554_polygon_map_inj {n : ℕ} [NeZero n]
    (hs : ∀ i : Fin n, i ≠ i+1) (hs₂ : ∀ i : Fin n, i ≠ (i+1)+1)
    (a : C(UnitAddCircle, Fin n → ℝ))
    (ha : ∀ i t, a (mo364554_polygon_q (i,t) : UnitAddCircle) = mo364554_polygon_segment i t) :
    Function.Injective a := by
  have hr {i j : Fin n} {s : unitInterval} (h : mo364554_basis i = mo364554_polygon_segment j s) :
      (mo364554_polygon_q (i,0) : UnitAddCircle) =
        (mo364554_polygon_q (j,s) : UnitAddCircle) := by
    have h₀ : 0 ≤ s.val := s.property.1
    have h₁ : s.val ≤ 1 := s.property.2
    have hbas : ∀ k : Fin n, 0 < mo364554_basis i k → k = i := by
      intro k hk
      by_contra hn
      simp [mo364554_basis, hn] at hk
    by_cases hzero : s = 0
    · subst s
      rw [mo364554_polygon_segment_src] at h
      have hh : j = i := hbas j (by rw [h]; simp [mo364554_basis])
      subst j
      rfl
    by_cases hone : s = 1
    · subst s
      rw [mo364554_polygon_segment_tgt] at h
      have hh : j + 1 = i := hbas _ (by rw [h]; simp [mo364554_basis])
      rw [← hh]
      exact (mo364554_polygon_q_end j).symm
    have hpos : 0 < s.val := lt_of_le_of_ne h₀ (Ne.symm (fun he => hzero (Subtype.ext he)))
    have hlt : s.val < 1 := lt_of_le_of_ne h₁ (fun he => hone (Subtype.ext he))
    have hj : j = i := hbas _ (by rwa [h, mo364554_seg_first j (hs j), sub_pos])
    have hj' : j + 1 = i := hbas _ (by rwa [h, mo364554_seg_second j (hs j)])
    exact (hs j (hj.trans hj'.symm)).elim
  intro x y he
  obtain ⟨⟨i,t⟩, rfl⟩ := mo364554_polygon_q_surj (Nat.pos_of_ne_zero (NeZero.ne n)) x
  obtain ⟨⟨j,s⟩, rfl⟩ := mo364554_polygon_q_surj (Nat.pos_of_ne_zero (NeZero.ne n)) y
  change a (mo364554_polygon_q (i,t) : UnitAddCircle) =
    a (mo364554_polygon_q (j,s) : UnitAddCircle) at he
  rw [ha, ha] at he
  by_cases h₀ : t = 0
  · subst t
    rw [mo364554_polygon_segment_src] at he
    exact hr he
  by_cases h₁ : t = 1
  · subst t
    rw [mo364554_polygon_segment_tgt] at he
    exact (mo364554_polygon_q_end i).trans (hr he)
  by_cases g₀ : s = 0
  · subst s
    rw [mo364554_polygon_segment_src] at he
    exact (hr he.symm).symm
  by_cases g₁ : s = 1
  · subst s
    rw [mo364554_polygon_segment_tgt] at he
    exact ((mo364554_polygon_q_end j).trans (hr he.symm)).symm
  have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm (fun he => h₀ (Subtype.ext he)))
  have htlt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he => h₁ (Subtype.ext he))
  have hi : i ∈ ({j,j+1} : Finset (Fin n)) := mo364554_coord_mem
    (mo364554_polygon_segment_mem _ _) (by
      rwa [← he, mo364554_seg_first i (hs i), sub_pos])
  have hi' : i+1 ∈ ({j,j+1} : Finset (Fin n)) := mo364554_coord_mem
    (mo364554_polygon_segment_mem _ _) (by
      rwa [← he, mo364554_seg_second i (hs i)])
  have hij : i = j := by
    rcases (Finset.mem_insert.mp hi) with h | h
    · exact h
    · have h' : i = j+1 := Finset.mem_singleton.mp h
      rcases (Finset.mem_insert.mp hi') with h | h
      · exact (hs₂ j (h.symm.trans (congrArg (fun z => z+1) h'))).elim
      · exact (hs i (h'.trans (Finset.mem_singleton.mp h).symm)).elim
  subst j
  have eq := congrFun he (i+1)
  rw [mo364554_seg_second i (hs i), mo364554_seg_second i (hs i)] at eq
  rw [show t = s from Subtype.ext eq]



theorem mo364554_circle_integer_diff {x y : ℝ} (n : ℤ)
    (h : x - y = n) : (x : UnitAddCircle) = (y : UnitAddCircle) := by
  apply sub_eq_zero.mp
  change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) x -
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) y = 0
  rw [← map_sub]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simpa [zsmul_eq_mul] using h.symm⟩

theorem mo364554_push_basis (i : Fin 20) :
    mo364554_push (mo364554_basis i) = mo364554_basis (mo364554_fold i) := by
  funext j
  change (∑ k, if mo364554_fold k = j then mo364554_basis i k else 0) = _
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [mo364554_basis, hk])
    (fun h => (h (Finset.mem_univ _)).elim)]
  by_cases h : mo364554_fold i = j
  · simp [mo364554_basis, h]
  · simp [mo364554_basis, h, Ne.symm h]

theorem mo364554_push_add (x y : Fin 20 → ℝ) :
    mo364554_push (x+y) = mo364554_push x + mo364554_push y := by
  funext j
  change (∑ i, if mo364554_fold i = j then x i + y i else 0) =
    (∑ i, if mo364554_fold i = j then x i else 0) + (∑ i, if mo364554_fold i = j then y i else 0)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

set_option maxHeartbeats 600000 in
theorem mo364554_fold_match
    (a : C(UnitAddCircle, Fin 20 → ℝ)) (b : C(UnitAddCircle, Fin 4 → ℝ))
    (ha : ∀ i t, a (mo364554_polygon_q (i,t) : UnitAddCircle) = mo364554_polygon_segment i t)
    (hb : ∀ i t, b (mo364554_polygon_q (i,t) : UnitAddCircle) = mo364554_polygon_segment i t)
    (e : C(UnitAddCircle, ℝ))
    (he : ∀ t : unitInterval,
      e (mo364554_circle_quot t) = min (4 * t.val) (6 - 6 * t.val)) :
    ∀ z, b (z + ((e z : ℝ) : UnitAddCircle)) = mo364554_push (a z) := by
  intro z
  obtain ⟨⟨i,t⟩, rfl⟩ := mo364554_polygon_q_surj (show 0 < 20 by decide) z
  let s : unitInterval := ⟨mo364554_polygon_q (i,t), mo364554_polygon_q_bounds _⟩
  have ee : e (mo364554_polygon_q (i,t) : UnitAddCircle) =
      min (4 * (mo364554_polygon_q (i,t))) (6 - 6 * (mo364554_polygon_q (i,t))) := he s
  rw [ha, ee]
  have hsum (x y : ℝ) :
      (x : UnitAddCircle) + (y : UnitAddCircle) = ((x+y : ℝ) : UnitAddCircle) := by
    exact (map_add (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) x y).symm
  rw [hsum]
  let r := mo364554_polygon_q (i,t)
  have heq (j : Fin 4) (n : ℤ) (h : mo364554_fold i = j)
      (h' : mo364554_fold (i+1) = j+1)
      (hr : r + min (4*r) (6-6*r) - mo364554_polygon_q (j,t) = n) :
      b (((r + min (4*r) (6-6*r)) : ℝ) : UnitAddCircle) =
        mo364554_push (mo364554_polygon_segment i t) := by
    rw [mo364554_circle_integer_diff n hr, hb]
    simp [mo364554_polygon_segment, mo364554_push_add, mo364554_push_smul,
      mo364554_push_basis, h, h']
  have heq' (j : Fin 4) (n : ℤ) (h : mo364554_fold i = j+1)
      (h' : mo364554_fold (i+1) = j)
      (hr : r + min (4*r) (6-6*r) - mo364554_polygon_q (j,σ t) = n) :
      b (((r + min (4*r) (6-6*r)) : ℝ) : UnitAddCircle) =
        mo364554_push (mo364554_polygon_segment i t) := by
    rw [mo364554_circle_integer_diff n hr, hb]
    simp [mo364554_polygon_segment, mo364554_push_add, mo364554_push_smul,
      mo364554_push_basis, h, h', unitInterval.symm, add_comm]
  fin_cases i
  · apply heq 0 0 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 1 0 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 2 0 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 3 0 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 0 1 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 1 1 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 2 1 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 3 1 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 0 2 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 1 2 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 2 2 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq 3 2 (by decide) (by decide)
    have hr : 4*r ≤ 6-6*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.2]
    rw [min_eq_left hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 3 2 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 2 2 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 1 2 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 0 2 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 3 1 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 2 1 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 1 1 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring
  · apply heq' 0 1 (by decide) (by decide)
    have hr : 6-6*r ≤ 4*r := by dsimp [r, mo364554_polygon_q]; norm_num; linarith [t.property.1]
    rw [min_eq_right hr]
    norm_num [r, mo364554_polygon_q, unitInterval.symm]
    <;> ring



theorem mo364554_fold_contract :
    ∃ (q : Mo364554FoldPoly) (H : C(Mo364554FoldPoly × unitInterval, Mo364554FoldPoly)),
      (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = q) := by
  obtain ⟨a, ha⟩ := mo364554_polygon_map 20
  obtain ⟨b, hb⟩ := mo364554_polygon_map 4
  obtain ⟨e, he⟩ := mo364554_fold_error
  let l : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hl : Continuous l := AddCircle.continuous_mk' (1 : ℝ)
  let f : UnitAddCircle → UnitAddCircle := fun x => x + l (e x)
  have f_surj : Function.Surjective f := by
    intro x
    obtain ⟨t, rfl⟩ := mo364554_circle_I_surj x
    let s : unitInterval := ⟨t.val / 5,
      div_nonneg t.property.1 (by norm_num), by linarith [t.property.2]⟩
    refine ⟨mo364554_circle_quot s, ?_⟩
    change l ((s : ℝ)) + l (e (mo364554_circle_quot s)) = l ((t : ℝ))
    rw [he, ← map_add]
    congr 1
    have hs : 4 * s.val ≤ 6 - 6 * s.val := by dsimp [s]; linarith [t.property.2]
    rw [min_eq_left hs]
    dsimp [s]
    ring
  have haStep : ∀ i : Fin 20, i ≠ i+1 := by intro i; fin_cases i <;> decide
  have hbStep : ∀ i : Fin 4, i ≠ i+1 := by intro i; fin_cases i <;> decide
  have haStep' : ∀ i : Fin 20, i ≠ (i+1)+1 := by intro i; fin_cases i <;> decide
  have hbStep' : ∀ i : Fin 4, i ≠ (i+1)+1 := by intro i; fin_cases i <;> decide
  refine mo364554_fold_same_face_contraction a b
    (mo364554_polygon_map_inj haStep haStep' a ha)
    (mo364554_polygon_map_inj hbStep hbStep' b hb) ?_ ?_ l hl e f (fun _ => rfl) f_surj
    (mo364554_fold_match a b ha hb e he) ?_
  · intro x
    obtain ⟨⟨i,t⟩, rfl⟩ := mo364554_polygon_q_surj (show 0 < 20 by decide) x
    exact ⟨i, by rw [ha]; exact mo364554_polygon_segment_mem _ _⟩
  · intro i z hz
    obtain ⟨t, ht⟩ := mo364554_polygon_segment_surj i (haStep i) z hz
    exact ⟨_, (ha i t).trans ht⟩
  · intro i z hz
    rcases (mo364554_inc_neigh i).2 with h | h
    · have hset : mo364554_edgeB i = {mo364554_fold i,mo364554_fold i+1} := by
        unfold mo364554_edgeB
        rw [h]
      rw [hset] at hz
      obtain ⟨t, ht⟩ := mo364554_polygon_segment_surj _ (hbStep _) z hz
      exact ⟨_, (hb _ t).trans ht⟩
    · have hset : mo364554_edgeB i = {mo364554_fold (i+1),mo364554_fold (i+1)+1} := by
        unfold mo364554_edgeB
        rw [h, Finset.pair_comm]
      rw [hset] at hz
      obtain ⟨t, ht⟩ := mo364554_polygon_segment_surj _ (hbStep _) z hz
      exact ⟨_, (hb _ t).trans ht⟩

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364554.main) := by
  exact OMA.mo364554_fold_contraction_disproof OMA.mo364554_fold_contract
