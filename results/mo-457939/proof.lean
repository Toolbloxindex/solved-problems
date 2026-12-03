import OMAStatements.S_mo_457939
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace Mo457939

-- The atom at jump size 4^k contributes atom k to the first moment.
-- The telescoping sum gives mean one and an explicit truncated mean.
def scale (k : ℕ) : ℝ := 4 ^ k

noncomputable def deficit (k : ℕ) : ℝ := 1 / (k + 1)

noncomputable def atom (k : ℕ) : ℝ := deficit k - deficit (k + 1)

noncomputable def weight (k : ℕ) : ℝ := atom k / scale k

lemma scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

lemma scale_ge_one (k : ℕ) : 1 ≤ scale k := by
  exact one_le_pow₀ (by norm_num) 

lemma scale_succ (k : ℕ) : scale (k + 1) = 4 * scale k := by
  simp [scale, pow_succ, mul_comm]

lemma deficit_succ (k : ℕ) : deficit (k + 1) = 1 / ((k : ℝ) + 2) := by
  push_cast [deficit]
  congr 1 <;> ring

lemma atom_eq (k : ℕ) : atom k = 1 / (((k : ℝ) + 1) * (k + 2)) := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  rw [atom, deficit_succ, deficit]
  field_simp
  <;> ring

lemma atom_nonneg (k : ℕ) : 0 ≤ atom k := by
  rw [atom_eq]
  positivity

lemma weight_nonneg (k : ℕ) : 0 ≤ weight k :=
  div_nonneg (atom_nonneg k) (scale_pos k).le

lemma weight_mul (k : ℕ) : weight k * scale k = atom k :=
  div_mul_cancel₀ _ (scale_pos k).ne'

lemma weight_le_atom (k : ℕ) : weight k ≤ atom k := by
  exact div_le_self (atom_nonneg k) (scale_ge_one k)

lemma sum_atom (k : ℕ) : (∑ j ∈ Finset.range k, atom j) = 1 - deficit k := by
  induction k with
  | zero => norm_num [deficit]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, atom]
    ring

lemma hasSum_atom : HasSum atom 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => atom_nonneg k) 1).2
  simp_rw [sum_atom]
  have h : Tendsto deficit atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub h

lemma summable_weight : Summable weight :=
  hasSum_atom.summable.of_nonneg_of_le weight_nonneg weight_le_atom

lemma tsum_weight_le : ∑' k, weight k ≤ 1 := by
  rw [← hasSum_atom.tsum_eq]
  exact summable_weight.tsum_le_tsum weight_le_atom hasSum_atom.summable

lemma atom_antitone : Antitone atom := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hi : 0 < ((i : ℝ) + 1) * (i + 2) := by positivity
  simp only [atom_eq]
  apply one_div_le_one_div_of_le hi
  gcongr

lemma atom_step (k : ℕ) : atom k ≤ 3 * atom (k + 1) := by
  have h : 0 ≤ (k : ℝ) := by positivity
  simp only [atom_eq, Nat.cast_add, Nat.cast_one]
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

lemma sum_second (k : ℕ) :
    (∑ j ∈ Finset.range k, atom j * scale j) ≤ 3 * (atom k * scale k) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (atom_nonneg 0) (scale_pos 0).le)
  | succ k ih =>
    rw [Finset.sum_range_succ, scale_succ]
    have h := mul_le_mul_of_nonneg_right (atom_step k) (scale_pos k).le
    linarith

lemma tail_weight (k : ℕ) : (∑' j, weight (k + j)) ≤ 2 * weight k := by
  have hs : Summable (fun j : ℕ => weight (k + j)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff k).2 summable_weight
  have hg : HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ j) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have he (j : ℕ) : weight (k + j) ≤ weight k * (1 / 4) ^ j := by
    rw [weight, weight, scale, pow_add, div_mul_eq_div_div, one_div_pow, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_right (atom_antitone (Nat.le_add_right k j)) (by positivity)
  have h := hs.tsum_le_tsum he (hg.summable.mul_left (weight k))
  rw [tsum_mul_left, hg.tsum_eq] at h
  have hw := weight_nonneg k
  norm_num at h
  linarith

def block (k : ℕ) : ℕ := (k + 1) * 4 ^ k

lemma block_real (k : ℕ) : (block k : ℝ) = (k + 1) * scale k := by
  simp [block, scale]

lemma block_mono : StrictMono block := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [← Nat.cast_lt (α := ℝ), block_real, block_real, scale_succ]
  push_cast
  have hp := scale_pos k
  have hk : 0 ≤ (k : ℝ) := by positivity
  nlinarith

lemma block_upper (k : ℕ) : (block (k + 1) : ℝ) ≤ 8 * (k + 1) * scale k := by
  rw [block_real, scale_succ]
  push_cast
  have hp := (scale_pos k).le
  have hk : 0 ≤ (k : ℝ) := by positivity
  nlinarith

lemma atom_block (k : ℕ) : ((k : ℝ) + 1) * atom k = 1 / ((k : ℝ) + 2) := by
  rw [atom_eq]
  have h : 0 ≤ (k : ℝ) := by positivity
  field_simp

end Mo457939
namespace Mo457939

-- Index zero is the atom at jump size zero. Index k + 1 gives jump size 4^k.
noncomputable def mass : ℕ → ℝ
  | 0 => 1 - ∑' k, weight k
  | k + 1 => weight k

def jumpNat : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 ^ k

def jump (x : ℕ) : ℝ := jumpNat x

lemma jump_succ (j : ℕ) : jump (j + 1) = scale j := by
  simp [jump, jumpNat, scale]

lemma mass_nonneg (j : ℕ) : 0 ≤ mass j := by
  cases j with
  | zero => exact sub_nonneg.mpr tsum_weight_le
  | succ j => exact weight_nonneg j

lemma summable_mass : Summable mass := by
  exact (summable_nat_add_iff 1).1 (by simpa [mass, Nat.add_comm] using summable_weight)

lemma tsum_mass : ∑' n, mass n = 1 := by
  rw [← summable_mass.sum_add_tsum_nat_add 1]
  simp [mass]

noncomputable def law : Measure ℕ :=
  Measure.sum (fun j => ENNReal.ofReal (mass j) • Measure.dirac j)

instance : IsProbabilityMeasure law := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg mass_nonneg summable_mass, tsum_mass, ENNReal.ofReal_one]

lemma law_atom (j : ℕ) : law {j} = ENNReal.ofReal (mass j) := by
  rw [law, Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j]
  · simp [Measure.smul_apply]
  · intro l hl
    simp [Measure.smul_apply, Measure.dirac_apply', hl]

lemma law_integral {f : ℕ → ℝ} (hf : Integrable f law) :
    ∫ x, f x ∂law = ∑' j, mass j * f j := by
  rw [law, integral_sum_measure hf]
  congr 1
  funext j
  rw [integral_smul_measure, integral_dirac f j,
    ENNReal.toReal_ofReal (mass_nonneg j), smul_eq_mul]

lemma jump_integrable : Integrable jump law := by
  apply integrable_sum_measure
  · intro j
    exact (integrable_dirac (a := j) (by exact enorm_lt_top)).smul_measure
      ENNReal.ofReal_ne_top
  · have h (j : ℕ) :
        (∫ x, ‖jump x‖ ∂(ENNReal.ofReal (mass j) • Measure.dirac j)) = mass j * jump j := by
      rw [integral_smul_measure, integral_dirac (fun x => ‖jump x‖) j,
        ENNReal.toReal_ofReal (mass_nonneg j), smul_eq_mul, Real.norm_of_nonneg]
      exact Nat.cast_nonneg _
    simp_rw [h]
    apply (summable_nat_add_iff 1).1
    simpa [Nat.add_comm, mass, jump_succ, weight_mul] using hasSum_atom.summable

lemma jump_mean : ∫ x, jump x ∂law = 1 := by
  rw [law_integral jump_integrable]
  have h (j : ℕ) : mass (j + 1) * jump (j + 1) = atom j := by
    rw [mass, jump_succ, weight_mul]
  have hs : Summable (fun j => mass j * jump j) := by
    apply (summable_nat_add_iff 1).1
    simpa only [h] using hasSum_atom.summable
  rw [← hs.sum_add_tsum_nat_add 1]
  rw [Finset.sum_range_one, show jump 0 = 0 by simp [jump, jumpNat], mul_zero, zero_add]
  simp_rw [h]
  exact hasSum_atom.tsum_eq

lemma law_tail (k : ℕ) : law {j | k < j} ≤ ENNReal.ofReal (2 * weight k) := by
  have he : {j | k < j} = ⋃ l : ℕ, {(k + l + 1)} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨j - (k + 1), by omega⟩, fun ⟨l, h⟩ => by omega⟩
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  simp only [law_atom, mass]
  have hs : Summable (fun j : ℕ => weight (k + j)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff k).2 summable_weight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => weight_nonneg (k + j)) hs]
  exact ENNReal.ofReal_le_ofReal (tail_weight k)

def trunc (k j : ℕ) : ℝ := if j ≤ k then jump j else 0

lemma trunc_nonneg (k j : ℕ) : 0 ≤ trunc k j := by
  unfold trunc jump
  split <;> positivity

lemma trunc_le (k j : ℕ) : trunc k j ≤ scale k := by
  cases j with
  | zero => simp [trunc, jump, jumpNat, (scale_pos k).le]
  | succ j =>
    unfold trunc
    split
    · rw [jump_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact (scale_pos k).le

lemma trunc_integrable (k : ℕ) : Integrable (trunc k) law := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (scale k)
  exact ae_of_all _ fun j => by
    simpa [Real.norm_of_nonneg (trunc_nonneg k j)] using trunc_le k j

lemma trunc_square_integrable (k : ℕ) : Integrable (fun j => (trunc k j)^2) law := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((scale k)^2)
  exact ae_of_all _ fun j => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (trunc_nonneg k j) (trunc_le k j) _

lemma trunc_moment (k : ℕ) (p : ℕ) (hp : 0 < p) :
    (∫ j, (trunc k j)^p ∂law) =
      ∑ j ∈ Finset.range k, weight j * (scale j)^p := by
  have hin : Integrable (fun j => (trunc k j)^p) law := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((scale k)^p)
    refine ae_of_all _ fun j => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (trunc_nonneg k j) _)]
    exact pow_le_pow_left₀ (trunc_nonneg k j) (trunc_le k j) _
  let f : ℕ → ℝ := fun j => mass j * (trunc k j)^p
  have h0 : f 0 = 0 := by simp [f, trunc, jump, jumpNat, Nat.ne_of_gt hp]
  have hval (j : ℕ) : f (j + 1) =
      if j < k then weight j * (scale j)^p else 0 := by
    simp only [f, mass, trunc, Nat.succ_le_iff, jump_succ]
    split <;> simp [Nat.ne_of_gt hp]
  have hs : Summable (fun j => f (j + 1)) :=
    summable_of_ne_finset_zero (s := Finset.range k) (fun j hj => by
      rw [hval, if_neg (by simpa using hj)])
  have hsf : Summable f := (summable_nat_add_iff 1).1 hs
  rw [law_integral hin]
  change ∑' j, f j = _
  rw [← hsf.sum_add_tsum_nat_add 1, Finset.sum_range_one, h0, zero_add,
    tsum_eq_sum (s := Finset.range k) (fun j hj => by rw [hval, if_neg (by simpa using hj)])]
  exact Finset.sum_congr rfl fun j hj => by rw [hval, if_pos (Finset.mem_range.mp hj)]

lemma trunc_mean (k : ℕ) : (∫ j, trunc k j ∂law) = 1 - deficit k := by
  simpa only [pow_one, weight_mul, sum_atom] using trunc_moment k 1 (by decide)

lemma trunc_second (k : ℕ) : (∫ j, (trunc k j)^2 ∂law) ≤ 3 * (atom k * scale k) := by
  rw [trunc_moment k 2 (by decide)]
  simp_rw [pow_two, ← mul_assoc, weight_mul]
  simpa only [mul_assoc] using sum_second k

end Mo457939
namespace Mo457939

-- Freeze the centered sum at its first crossing of a.
-- Independence of the next increment and the past makes the mixed term vanish.
noncomputable def stopped {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun ω => if a ≤ stopped X a n ω then stopped X a n ω
      else stopped X a n ω + X n ω

lemma stopped_agree {Ω : Type*} {X : ℕ → Ω → ℝ} {a : ℝ} {ω η : Ω}
    (n : ℕ) (h : ∀ i < n, X i ω = X i η) :
    stopped X a n ω = stopped X a n η := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stopped, ih (fun i hi => h i (by omega)), h n (by omega)]

lemma stopped_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (a : ℝ) (n : ℕ) : Measurable (stopped X a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.ite (measurableSet_le measurable_const ih) (ih.add (hX n))

lemma stopped_bound {Ω : Type*} {X : ℕ → Ω → ℝ} {a C : ℝ}
    (hX : ∀ i ω, |X i ω| ≤ C) (n : ℕ) (ω : Ω) :
    |stopped X a n ω| ≤ n * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hX 0 ω)
  induction n with
  | zero => simp [stopped]
  | succ n ih =>
    simp only [stopped, Nat.cast_succ, add_mul, one_mul]
    split
    · linarith
    · exact (abs_add_le ..).trans (add_le_add ih (hX n ω))

lemma stopped_cross {Ω : Type*} {X : ℕ → Ω → ℝ} {a : ℝ} {ω : Ω}
    (N : ℕ) (h : ∃ n ≤ N, a ≤ ∑ i ∈ Finset.range n, X i ω) :
    a ≤ stopped X a N ω := by
  by_contra hn
  have aux (n) : ¬ a ≤ stopped X a n ω →
      (stopped X a n ω = ∑ i ∈ Finset.range n, X i ω ∧
        ∀ j ≤ n, ¬ a ≤ ∑ i ∈ Finset.range j, X i ω) := by
    induction n with
    | zero => simp [stopped]
    | succ n ih =>
      intro hno
      have hp : ¬ a ≤ stopped X a n ω := by
        intro hp
        exact hno (by simpa [stopped, hp] using hp)
      obtain ⟨he, hall⟩ := ih hp
      have hs : stopped X a (n + 1) ω = ∑ i ∈ Finset.range (n + 1), X i ω := by
        simp only [stopped, if_neg hp]
        rw [he, Finset.sum_range_succ]
      exact ⟨hs, fun j hj hcross => (Nat.eq_or_lt_of_le hj).elim
        (fun h => hno (by simpa [hs, h] using hcross))
        (fun h => hall j (by omega) hcross)⟩
  obtain ⟨n, hnN, hcross⟩ := h
  exact (aux N hn).2 n hnN hcross

lemma measure_le_second {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hi : Integrable (fun ω => (f ω)^2) P)
    {a : ℝ} (ha : 0 < a) {b : ℝ} (h : (∫ ω, (f ω)^2 ∂P) ≤ b) :
    P {ω | a ≤ f ω} ≤ ENNReal.ofReal (b / a^2) := by
  have hsub : {ω | a ≤ f ω} ⊆ {ω | a^2 ≤ (f ω)^2} := by
    intro ω hw
    change a ≤ f ω at hw
    change a^2 ≤ (f ω)^2
    exact pow_le_pow_left₀ ha.le hw _
  have hb : 0 ≤ b :=
    (integral_nonneg (fun _ => sq_nonneg _)).trans h
  have hh := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) hi (a^2)).trans h
  have hh' : P.real {ω | a^2 ≤ (f ω)^2} ≤ b / a^2 :=
    (le_div_iff₀ (sq_pos_of_pos ha)).2 (by simpa [mul_comm] using hh)
  refine (measure_mono hsub).trans ?_
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hb (sq_nonneg _))).2 hh'

lemma stopped_second {A : Type*} [MeasurableSpace A] [Inhabited A]
    {P : Measure (ℕ → A)} [IsProbabilityMeasure P]
    (hP : iIndepFun (fun i (ω : ℕ → A) => ω i) P)
    (F : ℕ → A → ℝ) (hF : ∀ n, Measurable (F n)) (a C V : ℝ)
    (hb : ∀ n x, |F n x| ≤ C)
    (hm : ∀ n, ∫ ω, F n (ω n) ∂P = 0)
    (hv : ∀ n, (∫ ω, (F n (ω n))^2 ∂P) ≤ V) (N : ℕ) :
    (∫ ω, (stopped (fun n (ω : ℕ → A) => F n (ω n)) a N ω)^2 ∂P) ≤ N * V := by
  let X : ℕ → (ℕ → A) → ℝ := fun n ω => F n (ω n)
  have hX (n) : Measurable (X n) := (hF n).comp (measurable_pi_apply n)
  have hT (n) : Measurable (stopped X a n) := stopped_meas hX a n
  have hrX (n) : Integrable (X n) P :=
    Integrable.of_bound (hX n).aestronglyMeasurable C (ae_of_all _ fun ω => hb n (ω n))
  have hsX (n) : Integrable (fun ω => (X n ω)^2) P := by
    apply Integrable.of_bound ((hX n).pow_const 2).aestronglyMeasurable (C^2)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb n (ω n)) _
  have hsT (n) : Integrable (fun ω => (stopped X a n ω)^2) P := by
    apply Integrable.of_bound ((hT n).pow_const 2).aestronglyMeasurable ((n * C)^2)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (stopped_bound (fun i ω => hb i (ω i)) n ω) _
  change (∫ ω, (stopped X a N ω)^2 ∂P) ≤ N * V
  induction N with
  | zero => simp [stopped]
  | succ n ih =>
    let T := stopped X a n
    let G : (ℕ → A) → ℝ := fun ω => if a ≤ T ω then 0 else T ω
    have hG : Measurable G :=
      measurable_const.ite (measurableSet_le measurable_const (hT n)) (hT n)
    let extend (x : Finset.range n → A) : ℕ → A :=
      fun i => if h : i ∈ Finset.range n then x ⟨i, h⟩ else default
    have he : Measurable extend := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ∈ Finset.range n
      · simpa only [extend, dif_pos hi] using (measurable_pi_apply (⟨i, hi⟩ : Finset.range n)
          : Measurable (fun x : Finset.range n → A => x ⟨i, hi⟩))
      · simpa only [extend, dif_neg hi] using (measurable_const : Measurable (fun _ : Finset.range n → A => (default : A)))
    have hGx : (fun ω => G (extend (fun i : Finset.range n => ω i))) = G := by
      funext ω
      have ht : T (extend (fun i : Finset.range n => ω i)) = T ω := by
        apply stopped_agree
        intro i hi
        simp only [X, extend, dif_pos (Finset.mem_range.mpr hi)]
      simp only [G, ht]
    have hI : G ⟂ᵢ[P] X n := by
      have hd : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
      have hi := hP.indepFun_finset (Finset.range n) {n} hd (fun i => measurable_pi_apply i)
      have hh := hi.comp (hG.comp he) ((hF n).comp (measurable_pi_apply
        (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))))
      change (fun ω => G (extend (fun i : Finset.range n => ω i))) ⟂ᵢ[P] X n at hh
      rwa [hGx] at hh
    have hg : Integrable G P := by
      apply Integrable.of_bound hG.aestronglyMeasurable (n * C)
      refine ae_of_all _ fun ω => ?_
      have ht := stopped_bound (a := a) (fun i ω => hb i (ω i)) n ω
      change |T ω| ≤ n * C at ht
      change |if a ≤ T ω then 0 else T ω| ≤ n * C
      split
      · simpa using (abs_nonneg _).trans ht
      · exact ht
    have hprod := hI.integrable_mul hg (hrX n)
    have hmix : ∫ ω, (G * X n) ω ∂P = 0 := by
      rw [hI.integral_mul_eq_mul_integral hg.aestronglyMeasurable
        (hrX n).aestronglyMeasurable, hm n, mul_zero]
    have hpt (ω) : (stopped X a (n + 1) ω)^2 ≤
        (T ω)^2 + 2 * (G * X n) ω + (X n ω)^2 := by
      change (if a ≤ T ω then T ω else T ω + X n ω)^2 ≤ _
      simp only [Pi.mul_apply, G]
      split
      · nlinarith [sq_nonneg (X n ω)]
      · ring_nf
        exact le_rfl
    calc
      _ ≤ ∫ ω, (T ω)^2 + 2 * (G * X n) ω + (X n ω)^2 ∂P :=
        integral_mono (hsT (n + 1)) (((hsT n).add (hprod.const_mul 2)).add (hsX n)) hpt
      _ = (∫ ω, (T ω)^2 ∂P) + (∫ ω, (X n ω)^2 ∂P) := by
        have h₁ := integral_add ((hsT n).add (hprod.const_mul 2)) (hsX n)
        have h₂ := integral_add (hsT n) (hprod.const_mul 2)
        simp only [Pi.add_apply] at h₁ h₂
        rw [h₁, h₂, integral_const_mul, hmix, mul_zero, add_zero]
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih (hv n)

end Mo457939
namespace Mo457939

noncomputable def pathLaw : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => law)

instance : IsProbabilityMeasure pathLaw := by
  unfold pathLaw
  infer_instance

def bad (k : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∃ n, block k ≤ n ∧ n < block (k + 1) ∧
    (n : ℝ) ≤ ∑ j ∈ Finset.range n, jump (ω j)}

lemma bad_measurable (k : ℕ) : MeasurableSet (bad k) := by
  have he : bad k = ⋃ n : ℕ, {ω : ℕ → ℕ | block k ≤ n ∧ n < block (k + 1)} ∩
      {ω | (n : ℝ) ≤ ∑ j ∈ Finset.range n, jump (ω j)} := by
    ext ω
    simp [bad, and_assoc]
  rw [he]
  refine MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter ?_
  exact measurableSet_le measurable_const
    (Finset.measurable_sum _ fun j _ => (measurable_of_countable jump).comp (measurable_pi_apply j))

noncomputable def centered (k j : ℕ) : ℝ := trunc k j - (1 - deficit k)

lemma deficit_pos (k : ℕ) : 0 < deficit k := by
  unfold deficit
  positivity

lemma centered_bound (k j : ℕ) : |centered k j| ≤ scale k + 1 := by
  have h := trunc_nonneg k j
  have h' := trunc_le k j
  have hp := deficit_pos k
  have hd : deficit k ≤ 1 := by
    unfold deficit
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  unfold centered
  exact abs_le.2 ⟨by linarith [scale_pos k], by linarith⟩

lemma centered_mean (k : ℕ) : (∫ j, centered k j ∂law) = 0 := by
  simp only [centered]
  rw [integral_sub (trunc_integrable k) (integrable_const _),
    integral_const, probReal_univ, one_smul, trunc_mean, sub_self]

lemma centered_second (k : ℕ) :
    (∫ j, (centered k j)^2 ∂law) ≤ 3 * (atom k * scale k) := by
  let c := 1 - deficit k
  have hh : (fun j => (centered k j)^2) =
      fun j => (trunc k j)^2 - (2*c)*trunc k j + c^2 := by
    funext j
    simp only [centered, c]
    ring
  have hs := integral_sub (trunc_square_integrable k) ((trunc_integrable k).const_mul (2*c))
  have ha := integral_add ((trunc_square_integrable k).sub
    ((trunc_integrable k).const_mul (2*c))) (integrable_const (μ := law) (c^2))
  simp only [Pi.sub_apply] at ha
  rw [hh, ha, hs, integral_const_mul, integral_const, probReal_univ, one_smul, trunc_mean]
  have h := trunc_second k
  change _ - (2*c)*c + c^2 ≤ _
  nlinarith [sq_nonneg c]

lemma path_eval (j : ℕ) : Measure.map (fun ω : ℕ → ℕ => ω j) pathLaw = law :=
  Measure.infinitePi_map_eval (fun _ : ℕ => law) j

lemma path_integral (j : ℕ) (f : ℕ → ℝ) :
    ∫ ω, f (ω j) ∂pathLaw = ∫ x, f x ∂law := by
  rw [← path_eval j, integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]

-- Before the end of block k, either a large jump occurs or the stopped
-- centered sum crosses the deficit scale. Bound the two events separately.
lemma bad_bound (k : ℕ) : pathLaw (bad k) ≤ ENNReal.ofReal (40 / ((k : ℝ) + 2)) := by
  let N := block (k+1)
  let a := scale k
  let V := 3 * (atom k * scale k)
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => centered k (ω i)
  let L : Set (ℕ → ℕ) := ⋃ i : Fin N, {ω | k < ω i}
  let T : Set (ℕ → ℕ) := {ω | a ≤ stopped X a N ω}
  have hL : pathLaw L ≤ ENNReal.ofReal (N * (2 * weight k)) := by
    have hh (i : Fin N) : pathLaw {ω : ℕ → ℕ | k < ω i} ≤
        ENNReal.ofReal (2 * weight k) := by
      have he := Measure.map_apply (μ := pathLaw) (measurable_pi_apply (i : ℕ))
        (measurableSet_lt (measurable_const (a := k)) (measurable_id : Measurable (fun j : ℕ => j)))
      rw [path_eval] at he
      exact he ▸ law_tail k
    refine (measure_iUnion_le _).trans ?_
    calc
      _ ≤ ∑' _ : Fin N, ENNReal.ofReal (2 * weight k) := ENNReal.tsum_le_tsum hh
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have hX (i) : Measurable (X i) :=
    (measurable_of_countable (centered k)).comp (measurable_pi_apply i)
  have hc : iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) => ω i) pathLaw :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hm (j : ℕ) : ∫ ω, X j ω ∂pathLaw = 0 := by
    exact (path_integral j (centered k)).trans (centered_mean k)
  have hv (j : ℕ) : (∫ ω, (X j ω)^2 ∂pathLaw) ≤ V := by
    exact (path_integral j (fun x => (centered k x)^2)).le.trans (centered_second k)
  have hT : pathLaw T ≤ ENNReal.ofReal (N * V / a^2) := by
    have hmeas := (stopped_meas hX a N).pow_const 2
    have hi : Integrable (fun ω => (stopped X a N ω)^2) pathLaw := by
      apply Integrable.of_bound hmeas.aestronglyMeasurable ((N * (scale k + 1))^2)
      exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (stopped_bound (X := X) (fun i w => centered_bound k (w i)) N ω) _
    exact measure_le_second pathLaw hi (scale_pos k)
      (stopped_second hc (fun _ => centered k) (fun _ => measurable_of_countable _)
        a (scale k + 1) V (fun _ => centered_bound k) hm hv N)
  have hsub : bad k ⊆ L ∪ T := by
    rintro ω ⟨n, hn, hnN, hsum⟩
    by_cases h : ω ∈ L
    · exact Or.inl h
    · apply Or.inr
      apply stopped_cross N
      refine ⟨n, hnN.le, ?_⟩
      have hj (i : ℕ) (hi : i ∈ Finset.range n) : ω i ≤ k := by
        by_contra hneg
        have hiN : i < N := (Finset.mem_range.mp hi).trans hnN
        exact h (Set.mem_iUnion.mpr ⟨⟨i, hiN⟩, Nat.lt_of_not_ge hneg⟩)
      change a ≤ ∑ i ∈ Finset.range n, (trunc k (ω i) - (1 - deficit k))
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have he : (∑ i ∈ Finset.range n, trunc k (ω i)) =
          ∑ i ∈ Finset.range n, jump (ω i) :=
        Finset.sum_congr rfl fun i hi => if_pos (hj i hi)
      rw [he]
      have hh : a ≤ (n : ℝ) * deficit k := by
        have hp : (block k : ℝ) ≤ n := by exact_mod_cast hn
        rw [block_real] at hp
        calc
          a = (((k : ℝ) + 1) * scale k) * deficit k := by
            dsimp [a, deficit]
            have hk : 0 ≤ (k : ℝ) := by positivity
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hp (deficit_pos k).le
      linarith
  have hb : (N : ℝ) ≤ 8 * ((k : ℝ) + 1) * scale k := block_upper k
  have hp := scale_pos k
  have ha := atom_nonneg k
  have hw := weight_nonneg k
  have red1 : (N : ℝ) * (2 * weight k) ≤ 16 / ((k : ℝ) + 2) := by
    calc
      _ ≤ (8 * ((k : ℝ) + 1) * scale k) * (2 * weight k) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 16 * (((k : ℝ) + 1) * atom k) := by
        rw [← weight_mul k]
        ring
      _ = _ := by rw [atom_block, mul_one_div]
  have red2 : (N : ℝ) * V / a^2 ≤ 24 / ((k : ℝ) + 2) := by
    have hV : 0 ≤ V := by dsimp [V]; positivity
    calc
      _ ≤ (8 * ((k : ℝ) + 1) * scale k) * V / a^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hV) (sq_nonneg _)
      _ = 24 * (((k : ℝ) + 1) * atom k) := by
        dsimp [V, a]
        field_simp [hp.ne']
        <;> ring
      _ = _ := by rw [atom_block, mul_one_div]
  calc
    _ ≤ pathLaw L + pathLaw T := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (16 / ((k : ℝ) + 2)) + ENNReal.ofReal (24 / ((k : ℝ) + 2)) :=
      add_le_add (hL.trans (ENNReal.ofReal_le_ofReal red1))
        (hT.trans (ENNReal.ofReal_le_ofReal red2))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      norm_num

end Mo457939
namespace Mo457939

noncomputable def gridLaw (I J : Type*) : Measure (I → J → ℕ) :=
  Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : J => law))

instance (I J : Type*) : IsProbabilityMeasure (gridLaw I J) := by
  unfold gridLaw
  infer_instance

lemma grid_cell_map (I J : Type*) (i : I) (j : J) :
    Measure.map (fun ω : I → J → ℕ => ω i j) (gridLaw I J) = law := by
  change Measure.map ((fun x : J → ℕ => x j) ∘ (fun ω : I → J → ℕ => ω i)) (gridLaw I J) = _
  rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i), gridLaw,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

-- A finite cylinder of cells splits into one finite cylinder per row.
lemma grid_indep (I J : Type*) :
    iIndepFun (fun (p : I × J) (ω : I → J → ℕ) => ω p.1 p.2) (gridLaw I J) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  let W (i : I) : Finset (I × J) := S.filter fun p => p.1 = i
  let V (i : I) : Finset J := (W i).image Prod.snd
  let U (i : I) : Set (J → ℕ) := (↑(V i) : Set J).pi (fun j => s (i, j))
  have memV (i : I) (j : J) : j ∈ V i ↔ (i, j) ∈ S := by
    constructor
    · intro hj
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hS, he⟩ := Finset.mem_filter.mp hab
      change a = i at he
      simpa only [he] using hS
    · intro hh
      exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨hh,rfl⟩,rfl⟩
  have he : (⋂ p ∈ S, (fun ω : I → J → ℕ => ω p.1 p.2) ⁻¹' s p) =
      (↑(S.image Prod.fst) : Set I).pi U := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, U, memV]
    constructor
    · exact fun h i _ j hj => h (i,j) hj
    · exact fun h p hp => h p.1 (Finset.mem_image_of_mem _ hp) p.2 hp
  have hU (i : I) : MeasurableSet (U i) :=
    MeasurableSet.pi (Finset.finite_toSet _).countable
      (fun j hj => hs _ ((memV i j).mp hj))
  have heval (p : I × J) : gridLaw I J ((fun ω : I → J → ℕ => ω p.1 p.2) ⁻¹' s p)
      = law (s p) := by
    have hh := Measure.map_apply (μ := gridLaw I J)
      ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
      (Set.to_countable (s p)).measurableSet
    change (Measure.map (fun ω : I → J → ℕ => ω p.1 p.2) (gridLaw I J)) (s p) = _ at hh
    rw [grid_cell_map] at hh
    exact hh.symm
  simp only [he, heval]
  change (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : J => law)))
    ((↑(S.image Prod.fst) : Set I).pi U) = _
  rw [Measure.infinitePi_pi _ (fun i _ => hU i)]
  have hprod (i : I) : (Measure.infinitePi (fun _ : J => law)) (U i)
      = ∏ p ∈ W i, law (s p) := by
    change (Measure.infinitePi (fun _ : J => law)) ((↑(V i) : Set J).pi (fun j => s (i,j))) = _
    rw [Measure.infinitePi_pi _ (fun j hj => hs _ ((memV i j).mp hj))]
    change (∏ j ∈ (W i).image Prod.snd, law (s (i,j))) = _
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2
      change law (s (i,p.2)) = law (s (p.1,p.2))
      rw [hh]
    · intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
  simp only [hprod, W]
  exact Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.fst hp) _

def swapGrid {I J : Type*} (ω : I → J → ℕ) (j : J) (i : I) : ℕ := ω i j

lemma swapGrid_meas (I J : Type*) : Measurable (swapGrid (I := I) (J := J)) :=
  measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma swapGrid_map (I J : Type*) : Measure.map (swapGrid (I := I) (J := J)) (gridLaw I J)
    = gridLaw J I := by
  let flat (ω : J → I → ℕ) (p : J × I) := ω p.1 p.2
  let curry (ω : J × I → ℕ) (j : J) (i : I) := ω (j,i)
  have hc : Measurable curry := measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun i => measurable_pi_apply (j,i)
  have hf : Measurable flat := measurable_pi_lambda _ fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hflat : Measure.map flat (gridLaw J I) =
      Measure.infinitePi (fun _ : J × I => law) := by
    have hm (p : J × I) : Measurable (fun ω : J → I → ℕ => ω p.1 p.2) :=
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    simpa only [grid_cell_map] using
      (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp (grid_indep J I)
  have hswap : Measure.map (fun ω (p : J × I) => ω p.2 p.1) (gridLaw I J) =
      Measure.infinitePi (fun _ : J × I => law) := by
    have hh := (grid_indep I J).precomp (g := fun p : J × I => p.swap)
      (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hm (p : J × I) : Measurable (fun ω : I → J → ℕ => ω p.2 p.1) :=
      (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
    simpa only [grid_cell_map] using
      (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hh
  have hff : Measurable (fun (ω : I → J → ℕ) (p : J × I) => ω p.2 p.1) :=
    measurable_pi_lambda _ fun p => (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  calc
    _ = Measure.map curry (Measure.map (fun ω (p : J × I) => ω p.2 p.1) (gridLaw I J)) :=
      (Measure.map_map hc hff).symm
    _ = Measure.map curry (Measure.map flat (gridLaw J I)) := by rw [hswap, hflat]
    _ = _ := by rw [Measure.map_map hc hf]; exact Measure.map_id

end Mo457939
namespace Mo457939

open OMA.S_mo_457939

abbrev StepIndex := Fin 2 × ℕ
abbrev World := Fin 2 → StepIndex → ℕ

noncomputable def model : Measure World := gridLaw (Fin 2) StepIndex

instance : IsProbabilityMeasure model := by
  unfold model
  infer_instance

noncomputable def vectorInputLaw : Measure (Fin 2 → ℕ) :=
  Measure.infinitePi (fun _ : Fin 2 => law)

instance : IsProbabilityMeasure vectorInputLaw := by
  unfold vectorInputLaw
  infer_instance

def vectorIncrement (x : Fin 2 → ℕ) (c : Fin 2) : ℤ := (jumpNat (x c) : ℤ) - 1

lemma vectorIncrement_meas : Measurable vectorIncrement := measurable_of_countable _

noncomputable def vectorLaw : Measure (Fin 2 → ℤ) :=
  Measure.map vectorIncrement vectorInputLaw

instance : IsProbabilityMeasure vectorLaw := by
  constructor
  rw [vectorLaw, Measure.map_apply vectorIncrement_meas MeasurableSet.univ]
  simp

def modelStep (j : StepIndex) (ω : World) : Fin 2 → ℤ :=
  vectorIncrement (swapGrid ω j)

lemma modelStep_meas (j : StepIndex) : Measurable (modelStep j) :=
  vectorIncrement_meas.comp ((measurable_pi_apply j).comp (swapGrid_meas _ _))

lemma modelStep_joint :
    Measure.map (fun ω j => modelStep j ω) model =
      Measure.infinitePi (fun _ : StepIndex => vectorLaw) := by
  let f (z : StepIndex → Fin 2 → ℕ) (j : StepIndex) := vectorIncrement (z j)
  have hf : Measurable f :=
    measurable_pi_lambda _ fun j => vectorIncrement_meas.comp (measurable_pi_apply j)
  change Measure.map (f ∘ swapGrid) (gridLaw (Fin 2) StepIndex) = _
  rw [← Measure.map_map hf (swapGrid_meas _ _), swapGrid_map]
  exact Measure.infinitePi_map_pi _ (fun _ => vectorIncrement_meas)

lemma modelStep_map (j : StepIndex) : Measure.map (modelStep j) model = vectorLaw := by
  have hh : Measurable (fun ω j => modelStep j ω) := measurable_pi_lambda _ modelStep_meas
  change Measure.map ((fun z : StepIndex → Fin 2 → ℤ => z j) ∘
    (fun ω j => modelStep j ω)) model = _
  rw [← Measure.map_map (measurable_pi_apply j) hh, modelStep_joint,
    Measure.infinitePi_map_eval]

lemma scalar_int (c : Fin 2) : Integrable (fun x : Fin 2 → ℕ => jump (x c) - 1) vectorInputLaw := by
  have he : Measure.map (fun x : Fin 2 → ℕ => x c) vectorInputLaw = law :=
    Measure.infinitePi_map_eval (fun _ : Fin 2 => law) c
  have hf : Integrable (fun z => jump z - 1) law := jump_integrable.sub (integrable_const _)
  rw [← he] at hf
  exact hf.comp_measurable (measurable_pi_apply c)

lemma scalar_zero (c : Fin 2) : (∫ x : Fin 2 → ℕ, jump (x c) - 1 ∂vectorInputLaw) = 0 := by
  have he : Measure.map (fun x : Fin 2 → ℕ => x c) vectorInputLaw = law :=
    Measure.infinitePi_map_eval (fun _ : Fin 2 => law) c
  calc
    _ = ∫ z : ℕ, jump z - 1 ∂law := by
      rw [← he, integral_map (measurable_pi_apply c).aemeasurable
        (measurable_of_countable (fun z => jump z - 1)).aestronglyMeasurable]
    _ = _ := by
      rw [integral_sub jump_integrable (integrable_const _), jump_mean,
        integral_const, probReal_univ, one_smul, sub_self]

lemma increment_apply_real (x : Fin 2 → ℕ) (c : Fin 2) :
    (latticeToEuclidean (vectorIncrement x)).ofLp c = jump (x c) - 1 := by
  simp [latticeToEuclidean, vectorIncrement, jump]

lemma vector_int_source : Integrable (latticeToEuclidean ∘ vectorIncrement) vectorInputLaw := by
  let e (c : Fin 2) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single c 1)
  have he : latticeToEuclidean ∘ vectorIncrement =
      fun x => ∑ c : Fin 2, (jump (x c) - 1) • e c := by
    funext x
    ext c
    fin_cases c <;> simp [e, increment_apply_real]
  rw [he]
  exact integrable_finsetSum _ (fun c _ => (scalar_int c).smul_const (e c))

lemma vector_int : Integrable latticeToEuclidean vectorLaw := by
  simpa only [vectorLaw, integrable_map_measure (measurable_of_countable
    (latticeToEuclidean (d := 2))).aestronglyMeasurable vectorIncrement_meas.aemeasurable]
    using vector_int_source

lemma vector_zero : (∫ x, latticeToEuclidean x ∂vectorLaw) = 0 := by
  rw [vectorLaw, integral_map vectorIncrement_meas.aemeasurable
    (measurable_of_countable (latticeToEuclidean (d := 2))).aestronglyMeasurable]
  ext c
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) c
  change L (∫ x, (latticeToEuclidean ∘ vectorIncrement) x ∂vectorInputLaw) = 0
  rw [← L.integral_comp_comm vector_int_source]
  change (∫ x, (latticeToEuclidean (vectorIncrement x)).ofLp c ∂vectorInputLaw) = 0
  simpa only [increment_apply_real] using scalar_zero c

noncomputable def rowLaw : Measure (StepIndex → ℕ) :=
  Measure.infinitePi (fun _ : StepIndex => law)

instance : IsProbabilityMeasure rowLaw := by
  unfold rowLaw
  infer_instance

lemma row_map (c : Fin 2) : Measure.map (fun ω : World => ω c) model = rowLaw :=
  Measure.infinitePi_map_eval (fun _ : Fin 2 => rowLaw) c

def takePath (i : Fin 2) (x : StepIndex → ℕ) (n : ℕ) : ℕ := x (i,n)

lemma takePath_meas (i : Fin 2) : Measurable (takePath i) :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (i,n)

lemma takePath_map (i : Fin 2) : Measure.map (takePath i) rowLaw = pathLaw := by
  have hh : iIndepFun (fun (j : StepIndex) (x : StepIndex → ℕ) => x j) rowLaw :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hi := hh.precomp (g := fun n : ℕ => (i,n)) (fun a b h => congrArg Prod.snd h)
  change Measure.map (fun x : StepIndex → ℕ => fun n : ℕ => x (i,n)) rowLaw = pathLaw
  simpa only [rowLaw, pathLaw, Measure.infinitePi_map_eval] using
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun n : ℕ => measurable_pi_apply (i,n))).mp hi

def rowBad (k : ℕ) : Set (StepIndex → ℕ) :=
  ⋃ i : Fin 2, (takePath i) ⁻¹' bad k

lemma rowBad_meas (k : ℕ) : MeasurableSet (rowBad k) :=
  MeasurableSet.iUnion fun i => (bad_measurable k).preimage (takePath_meas i)

lemma rowBad_bound (k : ℕ) : rowLaw (rowBad k) ≤ ENNReal.ofReal (80 / ((k : ℝ) + 2)) := by
  have h (i : Fin 2) : rowLaw (takePath i ⁻¹' bad k) ≤ ENNReal.ofReal (40 / ((k : ℝ) + 2)) := by
    rw [← Measure.map_apply (takePath_meas i) (bad_measurable k), takePath_map]
    exact bad_bound k
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' _ : Fin 2, ENNReal.ofReal (40 / ((k : ℝ) + 2)) := ENNReal.tsum_le_tsum h
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        two_nsmul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      norm_num

def bothBad (k : ℕ) : Set World :=
  (fun ω => ω 0) ⁻¹' rowBad k ∩ (fun ω => ω 1) ⁻¹' rowBad k

-- A hit requires an exceptional block in each coordinate. The two rows
-- of the grid are independent, so the resulting bounds are summable.
lemma bothBad_bound (k : ℕ) : model (bothBad k) ≤ ENNReal.ofReal ((80 / ((k : ℝ) + 2))^2) := by
  have hh : iIndepFun (fun (c : Fin 2) (ω : World) => ω c) model :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hi : (fun ω : World => ω 0) ⟂ᵢ[model] (fun ω : World => ω 1) :=
    hh.indepFun (by decide : (0 : Fin 2) ≠ 1)
  rw [bothBad, hi.measure_inter_preimage_eq_mul _ _ (rowBad_meas k) (rowBad_meas k)]
  have hrow (c : Fin 2) : model ((fun ω : World => ω c) ⁻¹' rowBad k) = rowLaw (rowBad k) := by
    rw [← Measure.map_apply (measurable_pi_apply c) (rowBad_meas k), row_map]
  simp only [hrow, pow_two]
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (rowBad_bound k) (rowBad_bound k)

lemma eventually_good : ∀ᵐ ω ∂model, ∀ᶠ k in atTop, ω ∉ bothBad k := by
  apply ae_eventually_notMem
  let f (k : ℕ) : ℝ := (80 / ((k : ℝ) + 2))^2
  have hs : Summable f := by
    have hh := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    have h := (summable_nat_add_iff 2).2 hh
    have he : f = fun k : ℕ => (80 : ℝ)^2 * (1 / ((↑(k + 2) : ℝ)^2)) := by
      funext k
      change (80 / ((k : ℝ) + 2))^2 = _
      rw [div_pow, mul_one_div]
      simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [he]
    exact h.mul_left (80^2 : ℝ)
  have h := ENNReal.tsum_le_tsum bothBad_bound
  change (∑' k, model (bothBad k)) ≤ ∑' k, ENNReal.ofReal (f k) at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

end Mo457939
namespace Mo457939

open OMA.S_mo_457939

lemma block_cover (K n : ℕ) (hn : block K ≤ n) :
    ∃ k ≥ K, block k ≤ n ∧ n < block (k + 1) := by
  have hex : ∃ k, n < block (k+1) := by
    use n
    unfold block
    have hp : 0 < (4 : ℕ)^(n+1) := by positivity
    have h := Nat.mul_le_mul_left (n+1+1) (show 1 ≤ (4 : ℕ)^(n+1) by omega)
    simp only [Nat.mul_one] at h
    omega
  let k := Nat.find hex
  have hkn : n < block (k+1) := Nat.find_spec hex
  have hk : K ≤ k := by
    by_contra! h
    exact (not_lt_of_ge ((block_mono.monotone (show k+1 ≤ K by omega)).trans hn)) hkn
  refine ⟨k, hk, ?_, hkn⟩
  by_cases h0 : k = 0
  · exact (block_mono.monotone (by omega : k ≤ K)).trans hn
  · by_contra! hlt
    have he : k - 1 + 1 = k := by omega
    have hm : k-1 < Nat.find hex := by
      change k-1 < k
      omega
    exact (Nat.find_min hex hm) (by rwa [he])

-- If all vertices have a negative integer coordinate, the hull lies
-- in the corresponding half-space at distance at least one from zero.
lemma position_nonneg (ω : World) (n : ℕ)
    (hh : (walkHull modelStep n ω ∩ Metric.ball 0 1).Nonempty) (c : Fin 2) :
    ∃ i : Fin 2, 0 ≤ walkPosition modelStep i n ω c := by
  by_contra! h
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) c
  have hlin : IsLinearMap ℝ L := ⟨L.map_add, L.map_smul⟩
  have hsub : walkHull modelStep n ω ⊆ {x | L x ≤ -1} := by
    unfold walkHull
    apply convexHull_min _ (convex_halfSpace_le hlin (-1))
    rintro _ ⟨i, rfl⟩
    change (walkPosition modelStep i n ω c : ℝ) ≤ -1
    have hi : walkPosition modelStep i n ω c ≤ -1 := by have := h i; omega
    exact_mod_cast hi
  obtain ⟨x, hx, hb⟩ := hh
  have hx' : x.ofLp c ≤ -1 := hsub hx
  have hb' : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hb
  have ha := PiLp.norm_apply_le x c
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : x.ofLp c ≤ 0)] at ha
  linarith

lemma hit_implies_bothBad (ω : World) (n k : ℕ)
    (hk : block k ≤ n) (hn : n < block (k+1))
    (h : (walkHull modelStep n ω ∩ Metric.ball 0 1).Nonempty) : ω ∈ bothBad k := by
  have hc (c : Fin 2) : ω c ∈ rowBad k := by
    obtain ⟨i, hi⟩ := position_nonneg ω n h c
    apply Set.mem_iUnion.mpr
    refine ⟨i, n, hk, hn, ?_⟩
    have he : (walkPosition modelStep i n ω c : ℝ) =
        (∑ j ∈ Finset.range n, jump (ω c (i,j))) - n := by
      simp [walkPosition, Finset.sum_apply, modelStep, vectorIncrement,
        swapGrid, jump, Finset.sum_sub_distrib]
    have hi' : (0 : ℝ) ≤ (walkPosition modelStep i n ω c : ℝ) := by exact_mod_cast hi
    rw [he] at hi'
    exact sub_nonneg.mp hi'
  exact ⟨hc 0, hc 1⟩

lemma finite_hits : ∀ᵐ ω ∂model,
    {n : ℕ | (walkHull modelStep n ω ∩ Metric.ball 0 1).Nonempty}.Finite := by
  filter_upwards [eventually_good] with ω h
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine (Finset.finite_toSet (Finset.range (block K))).subset ?_
  intro n hn
  change n ∈ Finset.range (block K)
  rw [Finset.mem_range]
  by_contra! hN
  obtain ⟨k, hk, hb, hb'⟩ := block_cover K n hN
  exact hK k hk (hit_implies_bothBad ω n k hb hb' hn)

end Mo457939

open OMA.S_mo_457939 Mo457939

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457939.main) := by
  intro hall
  let Ω := ULift.{_} World
  letI : MeasurableSpace Ω := MeasurableSpace.comap ULift.down inferInstance
  have hdown : Measurable (ULift.down : Ω → World) := by
    intro s hs
    exact ⟨s, hs, rfl⟩
  have hup : Measurable (ULift.up : World → Ω) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ht
  let P : Measure Ω := Measure.map ULift.up model
  letI : IsProbabilityMeasure P := by
    constructor
    change Measure.map (ULift.up : World → Ω) model Set.univ = 1
    rw [Measure.map_apply hup MeasurableSet.univ]
    simp
  have hp : Measure.map ULift.down P = model := by
    change Measure.map (ULift.down : Ω → World) (Measure.map (ULift.up : World → Ω) model) = model
    rw [Measure.map_map hdown hup]
    exact Measure.map_id
  let step (j : StepIndex) (z : Ω) := modelStep j z.down
  have hmeas (j) : Measurable (step j) := (modelStep_meas j).comp hdown
  have hmap (j) : Measure.map (step j) P = vectorLaw := by
    change Measure.map (modelStep j ∘ ULift.down) P = _
    rw [← Measure.map_map (modelStep_meas j) hdown, hp, modelStep_map]
  have hind : iIndepFun step P := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).2
    have hm : Measurable (fun ω j => modelStep j ω) := measurable_pi_lambda _ modelStep_meas
    change Measure.map ((fun ω j => modelStep j ω) ∘ ULift.down) P = _
    simp_rw [← Measure.map_map hm hdown, hp, modelStep_joint, hmap]
  have h := hall 2 (by decide) vectorLaw Ω P step
    ⟨fun j => ⟨hmeas j, hmap j⟩, hind, vector_int, vector_zero⟩
  have hbase := ae_of_ae_map hup.aemeasurable h
  have hfalse : ∀ᵐ _ ∂model, False := by
    filter_upwards [hbase, finite_hits] with ω hi hf
    exact hi hf
  simpa [ae_iff] using hfalse
