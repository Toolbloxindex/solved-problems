import OMAStatements.S_mo_297380

namespace MO297380

open MeasureTheory Set Filter Topology OMA.S_mo_297380

def nonnegativePrefix {Ω : Type*} (ε : ℕ → Ω → ℝ) : ℕ → Set Ω
  | 0 => univ
  | n + 1 => nonnegativePrefix ε n ∩ {ω | 0 ≤ ε (n + 1) ω}

lemma path_measurable {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℕ m)
    (ε : ℕ → Ω → ℝ) (hε : ∀ n, @Measurable Ω ℝ (F n) _ (ε n))
    (β x : ℝ) (n : ℕ) : @Measurable Ω ℝ (F n) _ (path ε β x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hprev : @Measurable Ω ℝ (F (n + 1)) _ (path ε β x n) :=
      ih.mono (F.mono (Nat.le_succ n)) le_rfl
    exact (hprev.const_mul β).add (hε (n + 1))

lemma prefix_measurable {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℕ m)
    (ε : ℕ → Ω → ℝ) (hε : ∀ n, @Measurable Ω ℝ (F n) _ (ε n))
    (n : ℕ) : @MeasurableSet Ω (F n) (nonnegativePrefix ε n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    exact (F.mono (Nat.le_succ n) _ ih).inter (measurableSet_le measurable_const (hε (n + 1)))

lemma path_pos_of_prefix {Ω : Type*} (ε : ℕ → Ω → ℝ) {β x : ℝ} (hβ : 0 < β)
    (hx : 0 < x) {ω : Ω} {N n : ℕ} (hω : ω ∈ nonnegativePrefix ε N) (hn : n ≤ N) :
    0 < path ε β x n ω := by
  induction N generalizing n with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact hx
  | succ N ih =>
    change ω ∈ nonnegativePrefix ε N ∧ 0 ≤ ε (N + 1) ω at hω
    by_cases h : n ≤ N
    · exact ih hω.1 h
    · have heq : n = N + 1 := by omega
      subst n
      exact add_pos_of_pos_of_nonneg (mul_pos hβ (ih hω.1 le_rfl)) hω.2

lemma path_gap {Ω : Type*} (ε : ℕ → Ω → ℝ) (β x y : ℝ) (n : ℕ) (ω : Ω) :
    path ε β y n ω - path ε β x n ω = β ^ n * (y - x) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    change (β * path ε β y n ω + ε (n + 1) ω) -
      (β * path ε β x n ω + ε (n + 1) ω) = β ^ (n + 1) * (y - x)
    calc
      _ = β * (path ε β y n ω - path ε β x n ω) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

lemma geometric_tail_lt_one {β D : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hD : 0 ≤ D) :
    ∃ N : ℕ, (∑' k : ℕ, ENNReal.ofReal (D * β ^ (N + k + 1))) < 1 := by
  have ht : Tendsto (fun n : ℕ => β ^ n * (D * β / (1 - β))) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (D * β / (1 - β))
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  change β ^ N * (D * β / (1 - β)) < 1 at hN
  let A : ℝ := β ^ N * (D * β)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hβ.le _) (mul_nonneg hD hβ.le)
  have hnorm : ‖β‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hβ.le]
  have hsum := (hasSum_geometric_of_norm_lt_one hnorm).mul_left A
  have heq (k : ℕ) : D * β ^ (N + k + 1) = A * β ^ k := by
    dsimp only [A]
    rw [pow_succ, pow_add]
    ring
  refine ⟨N, ?_⟩
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg hA (pow_nonneg hβ.le k)) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_lt_one]
  simpa only [A, div_eq_mul_inv, mul_assoc] using hN

end MO297380

open MeasureTheory Set OMA.S_mo_297380 MO297380

theorem OMA.solution : type_of% @OMA.S_mo_297380.main := by
  classical
  intro Ω m μ hμ F ε hε _ hnonneg hinterval β x y hβ hβ1 hx hy
  obtain ⟨C, hC, hbound⟩ := hinterval
  wlog hxy : x ≤ y generalizing x y with hOrdered
  · have hswap := hOrdered y x hy hx (le_of_lt (lt_of_not_ge hxy))
    have heq :
        {ω | ∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω} =
          {ω | ∀ n, 0 < path ε β y n ω ↔ 0 < path ε β x n ω} := by
      ext ω
      exact forall_congr' (fun _ => iff_comm)
    rw [heq]
    exact hswap
  -- Both paths stay positive on a nonnegative prefix.
  let S := nonnegativePrefix ε
  have hS (n : ℕ) : @MeasurableSet Ω (F n) (S n) := prefix_measurable F ε hε n
  have hSpos (n : ℕ) : 0 < μ (S n) := by
    induction n with
    | zero =>
      change 0 < μ univ
      rw [measure_univ]
      exact zero_lt_one
    | succ n ih => exact hnonneg n (S n) (hS n) ih
  obtain ⟨N, htail⟩ := geometric_tail_lt_one hβ hβ1 (mul_nonneg hC (sub_nonneg.mpr hxy))
  let G : Set Ω := {ω | ∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω}
  let B : ℕ → Set Ω := fun k =>
    S N ∩ {ω | ¬ (0 < path ε β x (N + k + 1) ω ↔ 0 < path ε β y (N + k + 1) ω)}
  -- The sign mismatch at the next step places the innovation in a past-measurable interval.
  have hB (k : ℕ) :
      μ (B k) ≤ ENNReal.ofReal ((C * (y - x)) * β ^ (N + k + 1)) * μ (S N) := by
    let a : Ω → ℝ := fun ω => -(β * path ε β y (N + k) ω)
    let b : Ω → ℝ := fun ω => -(β * path ε β x (N + k) ω)
    have ha : @Measurable Ω ℝ (F (N + k)) _ a :=
      ((path_measurable F ε hε β y (N + k)).const_mul β).neg
    have hb : @Measurable Ω ℝ (F (N + k)) _ b :=
      ((path_measurable F ε hε β x (N + k)).const_mul β).neg
    have hwidth (ω : Ω) : b ω - a ω ≤ (y - x) * β ^ (N + k + 1) := by
      dsimp only [a, b]
      apply le_of_eq
      calc
        _ = β * (path ε β y (N + k) ω - path ε β x (N + k) ω) := by ring
        _ = _ := by rw [path_gap, pow_succ]; ring
    have hsub : B k ⊆ S N ∩ {ω | a ω < ε (N + k + 1) ω ∧ ε (N + k + 1) ω ≤ b ω} := by
      intro ω hω
      change ω ∈ S N ∧ ¬ (0 < path ε β x (N + k + 1) ω ↔
        0 < path ε β y (N + k + 1) ω) at hω
      have hord : path ε β x (N + k + 1) ω ≤ path ε β y (N + k + 1) ω := by
        rw [← sub_nonneg, path_gap]
        exact mul_nonneg (pow_nonneg hβ.le _) (sub_nonneg.mpr hxy)
      have huy : 0 < path ε β y (N + k + 1) ω := by
        by_contra h
        exact hω.2 ⟨fun hp => hp.trans_le hord, fun hp => (h hp).elim⟩
      have hlx : path ε β x (N + k + 1) ω ≤ 0 := by
        apply le_of_not_gt
        intro hp
        exact hω.2 (iff_of_true hp huy)
      refine ⟨hω.1, ?_⟩
      change 0 < β * path ε β y (N + k) ω + ε (N + k + 1) ω at huy
      change β * path ε β x (N + k) ω + ε (N + k + 1) ω ≤ 0 at hlx
      change a ω < ε (N + k + 1) ω ∧ ε (N + k + 1) ω ≤ b ω
      dsimp only [a, b]
      exact ⟨by linarith, by linarith⟩
    have hSN : @MeasurableSet Ω (F (N + k)) (S N) :=
      F.mono (Nat.le_add_right N k) _ (hS N)
    have hi := hbound (N + k) (S N) a b _ hSN ha hb hwidth
    exact (measure_mono hsub).trans (by simpa only [mul_assoc] using hi)
  -- The union of the later mismatches has smaller measure than the prefix event.
  have hUnion : μ (⋃ k, B k) < μ (S N) := by
    calc
      μ (⋃ k, B k) ≤ ∑' k, μ (B k) := measure_iUnion_le B
      _ ≤ ∑' k, ENNReal.ofReal ((C * (y - x)) * β ^ (N + k + 1)) * μ (S N) :=
        ENNReal.tsum_le_tsum hB
      _ < μ (S N) := by
        rw [ENNReal.tsum_mul_right]
        simpa only [one_mul] using
          ENNReal.mul_lt_mul_left (hSpos N).ne' (measure_lt_top μ (S N)).ne htail
  have hcover : S N ⊆ G ∪ ⋃ k, B k := by
    intro ω hω
    by_cases hg : ω ∈ G
    · exact Or.inl hg
    · right
      change ¬ (∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω) at hg
      obtain ⟨n, hn⟩ := Classical.not_forall.mp hg
      have hNn : N + 1 ≤ n := by
        by_contra! h
        have hle : n ≤ N := by omega
        exact hn (iff_of_true (path_pos_of_prefix ε hβ hx hω hle)
          (path_pos_of_prefix ε hβ hy hω hle))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hNn
      have heq : n = N + k + 1 := by omega
      rw [heq] at hn
      exact mem_iUnion.mpr ⟨k, hω, hn⟩
  change 0 < μ G
  by_contra h
  have hz : μ G = 0 := by simpa only [pos_iff_ne_zero, not_ne_iff] using h
  have hle := (measure_mono hcover (μ := μ)).trans (measure_union_le G (⋃ k, B k))
  rw [hz, zero_add] at hle
  exact (not_lt_of_ge hle) hUnion
