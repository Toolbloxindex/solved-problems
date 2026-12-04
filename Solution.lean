module

public import OriginalClaim

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace OMA.Mo243711

open Filter Topology ContinuousLinearMap

section Rounding

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma mem_of_commutes (N : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (h : ∀ t ∈ N.commutant, t * a = a * t) : a ∈ N := by
  rw [← N.commutant_commutant]
  exact VonNeumannAlgebra.mem_commutant_iff.mpr h

lemma closed_algebra (N : VonNeumannAlgebra H) : IsClosed (N : Set (H →L[ℂ] H)) := by
  change IsClosed N.carrier
  rw [← N.centralizer_centralizer']
  exact Set.isClosed_centralizer _

lemma real_smul_mem (N : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ N) (r : ℝ) :
    r • a ∈ N := by
  exact N.toStarSubalgebra.toSubalgebra.smul_mem ha (r : ℂ)

lemma smul_symm (a : H →L[ℂ] H) (r : ℝ) :
    star (r • a) = r • star a := by
  change star ((r : ℂ) • a) = (r : ℂ) • star a
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]

lemma fixed_eq_zero {p q : H →L[ℂ] H} (h : ‖q - p‖ < 1)
    {v : H} (hq : q v = v) (hp : p v = 0) : v = 0 := by
  by_contra hv
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb := (q - p).le_opNorm v
  rw [sub_apply, hq, hp, sub_zero] at hb
  nlinarith [mul_lt_mul_of_pos_right h hn]

lemma op_norm_one : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  simp

lemma op_norm_nat (n : ℕ) : ‖(n : H →L[ℂ] H)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le _ _).trans (add_le_add ih op_norm_one)

def improve (a : H →L[ℂ] H) : H →L[ℂ] H :=
  a + (1 - 2 * a) * (a * a - a)

lemma improve_defect (a : H →L[ℂ] H) :
    improve a * improve a - improve a =
      (a * a - a)^2 * (4 * (a * a - a) - 3) := by
  unfold improve
  noncomm_ring

set_option maxHeartbeats 800000 in
lemma round_projection (N : VonNeumannAlgebra H) {a p : H →L[ℂ] H} (ha : a ∈ N)
    (has : IsSelfAdjoint a) (hp : IsStarProjection p) (h : ‖a - p‖ ≤ 1/10000) :
    ∃ q ∈ N, IsStarProjection q ∧ ‖q - p‖ ≤ 1/50 := by
  let f : ℕ → H →L[ℂ] H := fun n => (improve^[n]) a
  have hs : ∀ n, f (n+1) = improve (f n) := by
    intro n
    exact Function.iterate_succ_apply' _ _ _
  have hn : ‖p‖ ≤ 1 := hp.norm_le
  have hpn : p * p = p := hp.1
  have haNorm : ‖a‖ ≤ 1 + 1/10000 := by
    calc
      ‖a‖ = ‖a-p+p‖ := by rw [sub_add_cancel]
      _ ≤ ‖a-p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have he : ‖a * a - a‖ ≤ 1/1000 := by
    rw [show a*a-a = (a-p)*a + p*(a-p) - (a-p) by linear_combination (norm := noncomm_ring) hpn]
    calc
      _ ≤ ‖(a-p)*a + p*(a-p)‖ + ‖a-p‖ := norm_sub_le _ _
      _ ≤ (‖a-p‖ * ‖a‖ + ‖p‖ * ‖a-p‖) + ‖a-p‖ := by
        have hh := (norm_add_le ((a-p)*a) (p*(a-p))).trans
          (add_le_add (norm_mul_le (a-p) a) (norm_mul_le p (a-p)))
        exact add_le_add hh le_rfl
      _ ≤ 1/1000 := by
        have h1 := mul_le_mul h haNorm (norm_nonneg _) (by norm_num)
        have h2 := mul_le_mul hn h (norm_nonneg _) zero_le_one
        linarith
  have hall : ∀ n, ‖f n - a‖ ≤ (1/100 : ℝ) * (1 - (1/2)^n) ∧
      ‖f n * f n - f n‖ ≤ (1/1000 : ℝ) * (1/2)^n := by
    intro n
    induction n with
    | zero => simpa [f] using he
    | succ n ih =>
      have hpow : (0 : ℝ) ≤ (1/2)^n := by positivity
      have hpow₁ : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hfNorm : ‖f n‖ ≤ 2 := by
        calc
          ‖f n‖ = ‖f n - a + a‖ := by rw [sub_add_cancel]
          _ ≤ ‖f n - a‖ + ‖a‖ := norm_add_le _ _
          _ ≤ 2 := by linarith [ih.1]
      have hcoef : ‖1 - 2 * f n‖ ≤ 5 := by
        calc
          _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖2 * f n‖ := norm_sub_le _ _
          _ ≤ 1 + 2 * ‖f n‖ := by
            have htwo : ‖(2 : H →L[ℂ] H)‖ ≤ 2 := op_norm_nat 2
            gcongr
            · exact op_norm_one
            · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right htwo (norm_nonneg _))
          _ ≤ 5 := by linarith
      have heNorm : ‖f n * f n - f n‖ ≤ 1/1000 := by linarith [ih.2]
      have hstep : ‖f (n+1) - f n‖ ≤ (1/200 : ℝ) * (1/2)^n := by
        rw [hs, improve, add_sub_cancel_left]
        exact (norm_mul_le _ _).trans <| by
          calc
            _ ≤ 5 * ((1/1000 : ℝ) * (1/2)^n) :=
              mul_le_mul hcoef ih.2 (norm_nonneg _) (by norm_num)
            _ = _ := by ring
      constructor
      · have ht := norm_add_le (f (n+1) - f n) (f n - a)
        rw [sub_add_sub_cancel] at ht
        rw [pow_succ]
        linarith [ih.1]
      · rw [hs, improve_defect, pow_succ]
        let d := f n * f n - f n
        change ‖d^2 * (4*d-3)‖ ≤ (1/1000 : ℝ) * ((1/2)^n * (1/2))
        have hc : ‖4*d-3‖ ≤ 4 := by
          calc
            _ ≤ ‖4*d‖ + ‖(3 : H →L[ℂ] H)‖ := norm_sub_le _ _
            _ ≤ 4 * ‖d‖ + 3 :=
              add_le_add ((norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (op_norm_nat 4) (norm_nonneg _)))
                (op_norm_nat 3)
            _ ≤ 4 := by dsimp [d]; linarith
        calc
          _ ≤ ‖d^2‖ * ‖4*d-3‖ := norm_mul_le _ _
          _ ≤ (‖d‖ * ‖d‖) * 4 := by
            exact mul_le_mul (by simpa only [pow_two] using norm_mul_le d d) hc
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ ((1/1000 : ℝ) * ((1/1000 : ℝ) * (1/2)^n)) * 4 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul heNorm ih.2 (norm_nonneg _) (by norm_num)) (by norm_num)
          _ ≤ _ := by linarith
  have hstep : ∀ n, dist (f n) (f (n+1)) ≤ (1/200 : ℝ) * (1/2)^n := by
    intro n
    rw [dist_comm, dist_eq_norm, hs, improve, add_sub_cancel_left]
    have hn' : ‖f n‖ ≤ 2 := by
      have hb := norm_add_le (f n - a) a
      rw [sub_add_cancel] at hb
      have hp' : (0 : ℝ) ≤ (1/2)^n := by positivity
      linarith [(hall n).1]
    have hc : ‖1 - 2 * f n‖ ≤ 5 := by
      calc
        _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖2*f n‖ := norm_sub_le _ _
        _ ≤ 1 + 2 * ‖f n‖ := add_le_add op_norm_one <|
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (op_norm_nat 2) (norm_nonneg _))
        _ ≤ 5 := by linarith
    calc
      _ ≤ ‖1-2*f n‖ * ‖f n*f n-f n‖ := norm_mul_le _ _
      _ ≤ 5 * ((1/1000 : ℝ) * (1/2)^n) :=
        mul_le_mul hc (hall n).2 (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hc : CauchySeq f := by
    exact cauchySeq_of_le_geometric (1/2) (1/200) (by norm_num) hstep
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  have hm : ∀ n, f n ∈ N := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [hs, improve]
      exact add_mem ih (mul_mem (sub_mem (one_mem N) (mul_mem (natCast_mem N 2) ih))
        (sub_mem (mul_mem ih ih) ih))
  have hsa : ∀ n, star (f n) = f n := by
    intro n
    induction n with
    | zero => exact has.star_eq
    | succ n ih =>
      rw [hs, improve]
      simp only [star_add, star_mul, star_sub, star_one, show star (2 : H →L[ℂ] H) = 2 by simp [← one_add_one_eq_two], ih]
      noncomm_ring
  have hed : Tendsto (fun n => ‖f n * f n - f n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (hall n).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num :
      (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (1/1000 : ℝ)
  refine ⟨q, (closed_algebra N).mem_of_tendsto hq (Eventually.of_forall hm), ⟨?_, ?_⟩, ?_⟩
  · have hh := tendsto_nhds_unique ((hq.mul hq |>.sub hq).norm) hed
    exact sub_eq_zero.mp (norm_eq_zero.mp hh)
  · exact tendsto_nhds_unique hq.star (by simpa only [hsa] using hq)
  · have ht : ‖q-a‖ ≤ 1/100 := by
      apply le_of_tendsto (hq.sub_const a).norm
      filter_upwards with n
      have hp' : (0 : ℝ) ≤ (1/2)^n := by positivity
      linarith [(hall n).1]
    calc
      ‖q-p‖ = ‖q-a+(a-p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q-a‖ + ‖a-p‖ := norm_add_le _ _
      _ ≤ 1/50 := by linarith

end Rounding

noncomputable section

open Classical ComplexConjugate

abbrev Ix := Set ℕ × ℤ
abbrev Space := ↥(lp (fun _ : Ix => ℂ) 2)
abbrev Op := Space →L[ℂ] Space

lemma op_ext_ix {a b : Op} (h : ∀ v j, a v j = b v j) : a = b :=
  ContinuousLinearMap.ext fun v => lp.ext (funext (h v))

lemma smul_ix (c : ℂ) (v : Space) (j : Ix) : (c • v) j = c * v j := rfl
lemma add_ix (v w : Space) (j : Ix) : (v+w) j = v j + w j := rfl
lemma sub_ix (v w : Space) (j : Ix) : (v-w) j = v j - w j := rfl
lemma zero_ix (j : Ix) : (0 : Space) j = 0 := rfl

lemma sum_sq (v : Space) : Summable (fun j => ‖v j‖ ^ (2 : ℝ)) := by
  simpa [Memℓp] using lp.memℓp v

def coordMap (e : Equiv.Perm Ix) (f : Space → Ix → ℂ)
    (ha : ∀ v w j, f (v+w) j = f v j + f w j)
    (hs : ∀ (c : ℂ) v j, f (c • v) j = c * f v j)
    (hn : ∀ v j, ‖f v j‖ ≤ ‖v (e j)‖) : Op := by
  let hmem (v : Space) : Memℓp (f v) 2 := memℓp_gen <| by
    have h : Summable (fun j => ‖v (e j)‖ ^ (2 : ℝ)) := e.summable_iff.mpr (sum_sq v)
    have hp : (2 : ENNReal).toReal = 2 := by norm_num
    rw [hp]
    exact h.of_nonneg_of_le (fun j => by positivity)
      (fun j => Real.rpow_le_rpow (norm_nonneg _) (hn v j) zero_le_two)
  let l : Space →ₗ[ℂ] Space :=
    { toFun := fun v => ⟨f v, hmem v⟩
      map_add' := fun v w => lp.ext (funext (ha v w))
      map_smul' := fun c v => lp.ext (funext (hs c v)) }
  refine l.mkContinuous 1 fun v => ?_
  rw [one_mul]
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  apply lp.norm_le_of_tsum_le hp (norm_nonneg v)
  rw [lp.norm_rpow_eq_tsum hp v, ← e.tsum_eq (fun j => ‖v j‖ ^ (2 : ENNReal).toReal)]
  have h : Summable (fun j => ‖v (e j)‖ ^ (2 : ℝ)) := e.summable_iff.mpr (sum_sq v)
  rw [show (2 : ENNReal).toReal = 2 by norm_num]
  change (∑' j, ‖f v j‖ ^ (2 : ℝ)) ≤ ∑' j, ‖v (e j)‖ ^ (2 : ℝ)
  exact Summable.tsum_le_tsum (fun j => Real.rpow_le_rpow (norm_nonneg _) (hn v j)
    zero_le_two) (sum_sq (l v)) h

lemma coordMap_apply (e : Equiv.Perm Ix) (f : Space → Ix → ℂ) (ha hs hn)
    (v : Space) (j : Ix) : coordMap e f ha hs hn v j = f v j := rfl

lemma coordMap_norm (e : Equiv.Perm Ix) (f : Space → Ix → ℂ) (ha hs hn) :
    ‖coordMap e f ha hs hn‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  apply lp.norm_le_of_tsum_le hp (norm_nonneg v)
  rw [lp.norm_rpow_eq_tsum hp v, ← e.tsum_eq (fun j => ‖v j‖ ^ (2 : ENNReal).toReal)]
  have h : Summable (fun j => ‖v (e j)‖ ^ (2 : ℝ)) := e.summable_iff.mpr (sum_sq v)
  rw [show (2 : ENNReal).toReal = 2 by norm_num]
  exact Summable.tsum_le_tsum (fun j => by
    rw [coordMap_apply]
    exact Real.rpow_le_rpow (norm_nonneg _) (hn v j) zero_le_two)
    (sum_sq (coordMap e f ha hs hn v)) h

def mask (s : Set Ix) : Op :=
  coordMap (Equiv.refl _) (fun v j => if j ∈ s then v j else 0)
    (by intro v w j; by_cases h : j ∈ s <;> simp [h, add_ix])
    (by intro c v j; by_cases h : j ∈ s <;> simp [h, smul_ix])
    (by intro v j; by_cases h : j ∈ s <;> simp [h])

lemma mask_apply (s : Set Ix) (v : Space) (j : Ix) :
    mask s v j = if j ∈ s then v j else 0 := rfl

lemma mask_mul (s t : Set Ix) : mask s * mask t = mask (s ∩ t) := by
  apply op_ext_ix
  intro v j
  change mask s (mask t v) j = _
  simp only [mask_apply, Set.mem_inter_iff]
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht]

lemma mask_sub (s t : Set Ix) (h : t ⊆ s) : mask s - mask t = mask (s \ t) := by
  apply op_ext_ix
  intro v j
  simp only [sub_apply, sub_ix, mask_apply, Set.mem_sdiff]
  by_cases ht : j ∈ t
  · simp [ht, h ht]
  · by_cases hs : j ∈ s <;> simp [hs, ht]

lemma mask_proj (s : Set Ix) : IsStarProjection (mask s) := by
  refine ⟨?_, isSelfAdjoint_iff_isSymmetric.mpr ?_⟩
  · change mask s * mask s = mask s
    rw [mask_mul, Set.inter_self]
  · intro v w
    change inner ℂ (mask s v) w = inner ℂ v (mask s w)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext j
    by_cases h : j ∈ s <;> simp [mask_apply, h]

def permute (e : Equiv.Perm Ix) : Op :=
  coordMap e (fun v j => v (e j)) (fun v w j => add_ix v w (e j))
    (fun c v j => smul_ix c v (e j)) (by simp)

lemma permute_apply (e : Equiv.Perm Ix) (v : Space) (j : Ix) :
    permute e v j = v (e j) := rfl

lemma permute_star (e : Equiv.Perm Ix) : star (permute e) = permute e.symm := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [star_eq_adjoint, adjoint_inner_left]
  simp only [lp.inner_eq_tsum, permute_apply]
  simpa only [e.symm_apply_apply] using
    e.tsum_eq (fun j => inner ℂ (v (e.symm j)) (w j))

def up : Equiv.Perm Ix := (Equiv.refl _).prodCongr (Equiv.addRight 1)

lemma up_apply (i : Set ℕ) (n : ℤ) : up (i,n) = (i,n+1) := rfl
lemma down_apply (i : Set ℕ) (n : ℤ) : up.symm (i,n) = (i,n-1) := rfl

def block (i : Set ℕ) : Op := mask {j | j.1 = i}
def layer (n : ℤ) : Op := mask {j | j.2 = n}
def head (n : ℕ) : Op := mask {j | Denumerable.eqv ℤ j.2 < n}
def color : Op := mask {j | j.2.toNat ∈ j.1}

def ambient : VonNeumannAlgebra Space :=
  ⟨StarSubalgebra.centralizer ℂ (Set.range block), Set.centralizer_centralizer_centralizer _⟩

lemma ambient_mem (a : Op) : a ∈ ambient ↔ ∀ i, block i * a = a * block i := by
  change a ∈ StarSubalgebra.centralizer ℂ (Set.range block) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  simp [fun i => (mask_proj {j : Ix | j.1 = i}).2.star_eq, block]

lemma mask_mem (s : Set Ix) : mask s ∈ ambient := by
  rw [ambient_mem]
  intro i
  simp only [block, mask_mul, Set.inter_comm s]

lemma shift_mem : permute up ∈ ambient := by
  rw [ambient_mem]
  intro i
  apply op_ext_ix
  rintro v ⟨j,n⟩
  simp [block, mask_apply, permute_apply, up_apply, mul_apply]

-- The shift links neighboring layers, and the diagonal records the bit on each layer.
def signal : Op := star (1 + permute up) * (1 + permute up) + color

lemma signal_mem : signal ∈ ambient :=
  add_mem (mul_mem (star_mem (add_mem (one_mem _) shift_mem))
    (add_mem (one_mem _) shift_mem)) (mask_mem _)

lemma signal_nonneg : 0 ≤ signal :=
  add_nonneg (star_mul_self_nonneg _) (mask_proj _).nonneg

lemma op_norm_star (a : Op) : ‖star a‖ = ‖a‖ := norm_star a

lemma signal_norm : ‖signal‖ ≤ 5 := by
  have hu : ‖permute up‖ ≤ 1 := coordMap_norm _ _ _ _ _
  have hh : ‖(1 : Op) + permute up‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [op_norm_one (H := Space)])
  calc
    _ ≤ ‖star (1 + permute up) * (1 + permute up)‖ + ‖color‖ := norm_add_le _ _
    _ ≤ ‖1 + permute up‖ * ‖1 + permute up‖ + 1 := by
      have h := norm_mul_le (star (1 + permute up)) (1 + permute up)
      rw [op_norm_star] at h
      exact add_le_add h (mask_proj _).norm_le
    _ ≤ 5 := by nlinarith [norm_nonneg ((1 : Op) + permute up)]

lemma signal_apply (v : Space) (i : Set ℕ) (n : ℤ) :
    signal v (i,n) = (2 * v (i,n) + v (i,n+1) + v (i,n-1)) +
      (if n.toNat ∈ i then v (i,n) else 0) := by
  have hunit : permute up.symm * permute up = 1 := by
    apply op_ext_ix
    intro w j
    change permute up.symm (permute up w) j = w j
    rw [permute_apply, permute_apply, Equiv.apply_symm_apply]
  have hsignal : signal = ((1 : Op) + permute up.symm + (permute up + 1)) + color := by
    rw [signal, star_add (1 : Op) (permute up), star_one, permute_star, add_mul, mul_add, mul_add, hunit,
      one_mul, one_mul, mul_one]
    abel
  rw [hsignal]
  change ((v (i,n) + permute up.symm v (i,n)) + (permute up v (i,n) + v (i,n))) +
    color v (i,n) = _
  rw [permute_apply, permute_apply, up_apply, down_apply, color, mask_apply]
  simp only [Set.mem_ofPred_eq]
  ring

def vec (i : Set ℕ) (n : ℤ) : Space := lp.single 2 (i,n) 1

lemma vec_apply (i : Set ℕ) (n : ℤ) (j : Ix) :
    vec i n j = if j = (i,n) then 1 else 0 := by
  by_cases hj : j = (i,n)
  · subst j
    simp [vec, lp.single_apply]
  · simp [vec, lp.single_apply, Pi.single_eq_of_ne hj, hj]

lemma vec_norm (i : Set ℕ) (n : ℤ) : ‖vec i n‖ = 1 := by
  simp [vec, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

lemma coord_norm (v : Space) (j : Ix) : ‖v j‖ ≤ ‖v‖ :=
  lp.norm_apply_le_norm (by norm_num) v j

lemma mask_single_fix (s : Set Ix) (j : Ix) (hj : j ∈ s) (c : ℂ) :
    mask s (lp.single 2 j c) = lp.single 2 j c := by
  apply lp.ext
  funext k
  by_cases hk : k = j
  · subst k
    simp [mask_apply, hj]
  · simp [mask_apply, lp.single_apply, Pi.single_eq_of_ne hk]

lemma block_vec (i : Set ℕ) (n : ℤ) : block i (vec i n) = vec i n :=
  mask_single_fix {j : Ix | j.1 = i} (i,n) rfl 1

lemma layer_vec (i : Set ℕ) (n : ℤ) : layer n (vec i n) = vec i n :=
  mask_single_fix {j : Ix | j.2 = n} (i,n) rfl 1

lemma head_step (n : ℕ) :
    head (n+1) - head n = layer ((Denumerable.eqv ℤ).symm n) := by
  unfold head layer
  have ht : {j : Ix | Denumerable.eqv ℤ j.2 < n} ⊆ {j : Ix | Denumerable.eqv ℤ j.2 < n+1} :=
    fun j hj => Nat.lt_succ_of_lt hj
  rw [mask_sub _ _ ht]
  congr 1
  ext j
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, ← Equiv.apply_eq_iff_eq (Denumerable.eqv ℤ),
    Equiv.apply_symm_apply]
  omega

lemma head_tendsto (v : Space) : Tendsto (fun n => head n v) atTop (𝓝 v) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hh : Tendsto (fun s : Finset Ix => ∑ j ∈ s, lp.single 2 j (v j)) atTop (𝓝 v) :=
    lp.hasSum_single (by norm_num) v
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hh) (ε/2) (by linarith)
  let w : Space := ∑ j ∈ F, lp.single 2 j (v j)
  have hw : ‖v-w‖ < ε/2 := by
    simpa [w, dist_eq_norm, norm_sub_rev] using hF F le_rfl
  refine ⟨∑ j ∈ F, (Denumerable.eqv ℤ j.2 + 1), fun n hn => ?_⟩
  have hfix : head n w = w := by
    dsimp [w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    apply mask_single_fix
    change Denumerable.eqv ℤ j.2 < n
    exact (Nat.lt_succ_self _).trans_le ((Finset.single_le_sum (f := fun k : Ix =>
      Denumerable.eqv ℤ k.2 + 1) (fun k _ => Nat.zero_le _) hj).trans hn)
  have hnorm := (head n).le_opNorm (v-w)
  have hb : ‖head n (v-w)‖ ≤ ‖v-w‖ := by
    have hp : ‖head n‖ ≤ 1 := (mask_proj _).norm_le
    exact hnorm.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hp (norm_nonneg (v-w)))
  rw [dist_eq_norm, show head n v - v = head n (v-w) + (w-v) by
    rw [map_sub, hfix]; abel]
  exact (norm_add_le _ _).trans_lt (by rw [norm_sub_rev w v]; linarith)

def witness : ℕ → Op
  | 0 => (1/16 : ℝ) • signal
  | n+1 => (1/2 : ℝ) • (1 + head n)

lemma witness_mem (n : ℕ) : witness n ∈ ambient := by
  cases n with
  | zero => exact real_smul_mem _ signal_mem _
  | succ n => exact real_smul_mem _ (add_mem (one_mem _) (mask_mem _)) _

open scoped ComplexOrder

lemma real_smul_nonneg (r : ℝ) (hr : 0 ≤ r) {a : Op} (ha : 0 ≤ a) : 0 ≤ r • a := by
  obtain ⟨hs, hp⟩ := (isPositive_iff' a).mp ((nonneg_iff_isPositive (f := a)).mp ha)
  apply nonneg_iff_isPositive.mpr
  refine (isPositive_iff' _).mpr ⟨?_, ?_⟩
  · exact (smul_symm a r).trans (congrArg (fun x : Op => r • x) hs.star_eq)
  · intro v
    change 0 ≤ inner ℂ ((r : ℂ) • a v) v
    rw [inner_smul_left, Complex.conj_ofReal]
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hp v)
    exact Complex.nonneg_iff.mpr ⟨by simpa [Complex.mul_re] using mul_nonneg hr hre,
      by simp [Complex.mul_im, ← him]⟩

lemma real_smul_mono (r : ℝ) (hr : 0 ≤ r) {a b : Op} (hab : a ≤ b) :
    r • a ≤ r • b := by
  rw [← sub_nonneg, show r • b - r • a = r • (b - a) by module]
  exact real_smul_nonneg r hr (sub_nonneg.mpr hab)

lemma witness_nonneg (n : ℕ) : 0 ≤ witness n := by
  cases n with
  | zero => exact real_smul_nonneg (1/16) (by norm_num) signal_nonneg
  | succ n =>
    exact real_smul_nonneg (1/2) (by norm_num) (add_nonneg zero_le_one (mask_proj _).nonneg)

lemma witness_mono : Monotone witness := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero =>
    have hb : ‖witness 0‖ ≤ 1/2 := by
      change ‖(1/16 : ℝ) • signal‖ ≤ 1/2
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/16)]
      linarith [signal_norm]
    have h := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : (0 : ℝ) ≤ 1/2)
      (witness_nonneg 0)).mp hb
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact h.trans (real_smul_mono (1/2) (by norm_num)
      (le_add_of_nonneg_right (mask_proj _).nonneg))
  | succ n =>
    have h := (mask_proj {j : Ix | j.2 = (Denumerable.eqv ℤ).symm n}).nonneg
    change 0 ≤ layer ((Denumerable.eqv ℤ).symm n) at h
    have hh := sub_nonneg.mp (by simpa only [head_step] using h :
      0 ≤ head (n+1) - head n)
    exact real_smul_mono (1/2) (by norm_num) (add_le_add_right hh 1)

lemma witness_weak (v w : Space) :
    Tendsto (fun n => inner ℂ (witness n v) w) atTop (𝓝 (inner ℂ v w)) := by
  have h := (tendsto_const_nhds (x := v)).add (head_tendsto v)
  have h' : Tendsto (fun n => (1/2 : ℝ) • (v + head n v)) atTop (𝓝 v) := by
    have hv : (1/2 : ℝ) • (v+v) = v := by module
    simpa only [hv] using h.const_smul (1/2 : ℝ)
  have hh := h'.inner (tendsto_const_nhds (x := w)) (𝕜 := ℂ)
  have ht : Tendsto (fun n => inner ℂ (witness (n+1) v) w) atTop (𝓝 (inner ℂ v w)) := by
    change Tendsto (fun n => inner ℂ ((1/2 : ℝ) • (v + head n v)) w) atTop _
    exact hh
  exact (tendsto_add_atTop_iff_nat 1).mp ht

lemma witness_diff (n : ℕ) :
    (2 : ℝ) • (witness (n+2) - witness (n+1)) = layer ((Denumerable.eqv ℤ).symm n) := by
  rw [witness, witness, ← head_step]
  module

lemma signal_stay (i : Set ℕ) (n : ℤ) :
    layer n (signal (vec i n)) = (if n.toNat ∈ i then (3 : ℂ) else 2) • vec i n := by
  apply lp.ext
  funext j
  rcases j with ⟨j,m⟩
  by_cases hm : m = n
  · subst m
    by_cases hj : j = i
    · subst j
      simp only [layer, mask_apply, Set.mem_ofPred_eq, if_true, signal_apply, smul_ix]
      have h₁ : n + 1 ≠ n := by omega
      have h₂ : n - 1 ≠ n := by omega
      by_cases h : n.toNat ∈ i <;> simp [vec_apply, h, h₁, h₂] <;> ring
    · by_cases h : n.toNat ∈ i <;> simp [layer, mask_apply, signal_apply, smul_ix, vec_apply, hj, h]
  · by_cases h : n.toNat ∈ i <;> simp [layer, mask_apply, smul_ix, vec_apply, hm, h]

lemma signal_next (i : Set ℕ) (n : ℤ) :
    layer (n+1) (signal (vec i n)) = vec i (n+1) := by
  apply lp.ext
  funext j
  rcases j with ⟨j,m⟩
  by_cases hm : m = n+1
  · subst m
    have h₁ : n + 1 ≠ n := by omega
    have h₂ : n + 1 + 1 ≠ n := by omega
    have h₃ : n + 1 - 1 = n := by omega
    by_cases hj : j = i
    · subst j
      simp [layer, mask_apply, signal_apply, vec_apply, h₁, h₂, h₃]
    · simp [layer, mask_apply, signal_apply, vec_apply, hj]
  · simp [layer, mask_apply, vec_apply, hm]


lemma commute_at {a b : Op} (h : a * b = b * a) (v : Space) :
    a (b v) = b (a v) := DFunLike.congr_fun h v

lemma idem_at {a : Op} (h : IsStarProjection a) (v : Space) : a (a v) = a v :=
  DFunLike.congr_fun h.1 v

lemma apply_bound (a : Op) {r : ℝ} (h : ‖a‖ ≤ r) (v : Space) :
    ‖a v‖ ≤ r * ‖v‖ :=
  (a.le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma block_proj (i : Set ℕ) : IsStarProjection (block i) := mask_proj _
lemma layer_proj (n : ℤ) : IsStarProjection (layer n) := mask_proj _

lemma block_ortho {i j : Set ℕ} (h : i ≠ j) : block i * block j = 0 := by
  apply op_ext_ix
  rintro v ⟨k,m⟩
  change block i (block j v) (k,m) = 0
  by_cases hk : k = i
  · subst k
    simp [block, mask_apply, h]
  · simp [block, mask_apply, hk]

lemma block_ext (v w : Space) (h : ∀ i, block i v = block i w) : v = w := by
  apply lp.ext
  funext j
  rcases j with ⟨i,n⟩
  have hh := congrArg (fun u : Space => u (i,n)) (h i)
  simpa [block, mask_apply] using hh

lemma layer_annihilates {i : Set ℕ} {n : ℤ} {v : Space}
    (h : block i v = v) (hv : v (i,n) = 0) : layer n v = 0 := by
  apply lp.ext
  funext j
  rcases j with ⟨k,m⟩
  by_cases hk : k = i
  · subst k
    by_cases hm : m = n
    · subst m
      simp [layer, mask_apply, hv, zero_ix]
    · simp [layer, mask_apply, hm, zero_ix]
  · have hh := congrArg (fun w : Space => w (k,m)) h
    simp only [block, mask_apply, Set.mem_ofPred_eq, if_neg hk] at hh
    simp [layer, mask_apply, ← hh, zero_ix]

lemma commute_projection {p t : Op} (hp : IsStarProjection p)
    (ht : ∀ v, p v = v → p (t v) = t v)
    (ht' : ∀ v, p v = v → p (star t v) = star t v) : t * p = p * t := by
  have he : p * t * p = t * p := ContinuousLinearMap.ext fun v => ht _ (idem_at hp v)
  have he' : p * star t * p = star t * p :=
    ContinuousLinearMap.ext fun v => ht' _ (idem_at hp v)
  have he'' := congrArg star he'
  simp only [star_mul, star_star, hp.2.star_eq, ← mul_assoc] at he''
  exact he.symm.trans he''

def bit (i : Set ℕ) (n : ℤ) : ℂ := if n.toNat ∈ i then 3 else 2

lemma bit_norm (i : Set ℕ) (n : ℤ) : ‖bit i n‖ ≤ 3 := by
  by_cases h : n.toNat ∈ i <;> simp [bit, h] <;> norm_num

section Perturbation

variable (q : ℤ → Op) (a : Op)

def qvec (i : Set ℕ) (n : ℤ) : Space := q n (vec i n)

lemma qvec_close (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) (i : Set ℕ) (n : ℤ) :
    ‖qvec q i n - vec i n‖ ≤ 1/50 := by
  have h := apply_bound _ (hc n) (vec i n)
  simpa [qvec, sub_apply, layer_vec, vec_norm] using h

lemma qvec_norm (hp : ∀ n, IsStarProjection (q n)) (i : Set ℕ) (n : ℤ) :
    ‖qvec q i n‖ ≤ 1 := by
  simpa [qvec, vec_norm] using apply_bound _ (hp n).norm_le (vec i n)

lemma qvec_lower (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) (i : Set ℕ) (n : ℤ) :
    49/50 ≤ ‖qvec q i n‖ := by
  have h := norm_add_le (vec i n - qvec q i n) (qvec q i n)
  rw [sub_add_cancel, vec_norm, norm_sub_rev] at h
  linarith [qvec_close q hc i n]

lemma qvec_coord_ne (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) (i : Set ℕ) (n : ℤ) :
    qvec q i n (i,n) ≠ 0 := by
  intro h
  have h' := (coord_norm (qvec q i n - vec i n) (i,n)).trans (qvec_close q hc i n)
  rw [sub_ix, h, vec_apply, if_pos rfl] at h'
  norm_num at h'

lemma qvec_block (hq : ∀ n, q n ∈ ambient) (i : Set ℕ) (n : ℤ) :
    block i (qvec q i n) = qvec q i n := by
  unfold qvec
  rw [commute_at ((ambient_mem _).1 (hq n) i), block_vec]

lemma qvec_fixed (hp : ∀ n, IsStarProjection (q n)) (i : Set ℕ) (n : ℤ) :
    q n (qvec q i n) = qvec q i n := idem_at (hp n) _

-- In each block a rounded layer is a line, detected by its original coordinate.
lemma span_qvec (hq : ∀ n, q n ∈ ambient) (hp : ∀ n, IsStarProjection (q n))
    (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) {i : Set ℕ} {n : ℤ} {v : Space}
    (hb : block i v = v) (hf : q n v = v) : ∃ c : ℂ, v = c • qvec q i n := by
  let c : ℂ := v (i,n) / qvec q i n (i,n)
  refine ⟨c, ?_⟩
  let u := v - c • qvec q i n
  have hfix : q n u = u := by simp [u, map_sub, map_smul, hf, qvec_fixed q hp]
  have hblk : block i u = u := by simp [u, map_sub, map_smul, hb, qvec_block q hq]
  have hz : u (i,n) = 0 := by
    change (v - c • qvec q i n) (i,n) = 0
    rw [sub_ix, smul_ix]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (qvec_coord_ne q hc i n)).symm
  exact sub_eq_zero.mp (fixed_eq_zero ((hc n).trans_lt (by norm_num)) hfix
    (layer_annihilates hblk hz))

lemma compression_close (hp : ∀ n, IsStarProjection (q n))
    (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) (ha : ‖a - signal‖ ≤ 1/100)
    (i : Set ℕ) (n m : ℤ) :
    ‖q m (a (qvec q i n)) - layer m (signal (vec i n))‖ ≤ 1/4 := by
  let v := vec i n
  let w := qvec q i n
  have hw : ‖w‖ ≤ 1 := qvec_norm q hp i n
  have hv : ‖v‖ = 1 := vec_norm i n
  have h₁ : ‖a w - signal v‖ ≤ 11/100 := by
    calc
      ‖a w - signal v‖ = ‖(a-signal) w + signal (w-v)‖ := by
        rw [sub_apply, map_sub, sub_add_sub_cancel]
      _ ≤ ‖(a-signal) w‖ + ‖signal (w-v)‖ := norm_add_le _ _
      _ ≤ _ := by
        have h₁ := apply_bound _ ha w
        have h₂ := apply_bound _ signal_norm (w-v)
        linarith [qvec_close q hc i n]
  change ‖q m (a w) - layer m (signal v)‖ ≤ 1/4
  calc
    _ = ‖q m (a w - signal v) + (q m - layer m) (signal v)‖ := by
      rw [map_sub, sub_apply, sub_add_sub_cancel]
    _ ≤ ‖q m (a w - signal v)‖ + ‖(q m - layer m) (signal v)‖ := norm_add_le _ _
    _ ≤ _ := by
      have ha₁ := apply_bound _ (hp m).norm_le (a w - signal v)
      have ha₂ := apply_bound _ (hc m) (signal v)
      have ha₃ := apply_bound _ signal_norm v
      linarith

lemma compression_scalar (hq : ∀ n, q n ∈ ambient) (hp : ∀ n, IsStarProjection (q n))
    (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) (ha : a ∈ ambient)
    (i : Set ℕ) (n m : ℤ) :
    ∃ c : ℂ, q m (a (qvec q i n)) = c • qvec q i m := by
  apply span_qvec q hq hp hc
  · rw [commute_at ((ambient_mem _).1 (hq m) i),
      commute_at ((ambient_mem _).1 ha i), qvec_block q hq]
  · exact idem_at (hp m) _

lemma diagonal_scalar (hp : ∀ n, IsStarProjection (q n))
    (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) (ha : ‖a - signal‖ ≤ 1/100)
    {i : Set ℕ} {n : ℤ} {c : ℂ} (h : q n (a (qvec q i n)) = c • qvec q i n) :
    ‖c - bit i n‖ < 1/3 := by
  have hclose := compression_close q a hp hc ha i n n
  rw [h, signal_stay] at hclose
  change ‖c • qvec q i n - bit i n • vec i n‖ ≤ 1/4 at hclose
  have hb : ‖(c-bit i n) • qvec q i n‖ ≤ 31/100 := by
    calc
      _ = ‖(c • qvec q i n - bit i n • vec i n) +
          bit i n • (vec i n - qvec q i n)‖ := by
        rw [sub_smul, smul_sub, sub_add_sub_cancel]
      _ ≤ ‖c • qvec q i n - bit i n • vec i n‖ +
          ‖bit i n • (vec i n - qvec q i n)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_sub_rev (vec i n) (qvec q i n)]
        have hh := mul_le_mul (bit_norm i n) (qvec_close q hc i n)
          (norm_nonneg _) (by norm_num)
        linarith
  rw [norm_smul] at hb
  have hl := qvec_lower q hc i n
  by_contra hn
  have hh := mul_le_mul (le_of_not_gt hn) hl (by norm_num : (0 : ℝ) ≤ 49/50) (norm_nonneg _)
  linarith

lemma next_ne_zero (hp : ∀ n, IsStarProjection (q n))
    (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50) (ha : ‖a - signal‖ ≤ 1/100)
    (i : Set ℕ) (n : ℤ) : q (n+1) (a (qvec q i n)) ≠ 0 := by
  intro hz
  have hb := compression_close q a hp hc ha i n (n+1)
  rw [hz, signal_next, zero_sub, norm_neg, vec_norm] at hb
  norm_num at hb

-- A differing bit kills the corresponding component, and the links propagate this to layer zero.
set_option maxHeartbeats 600000 in
lemma cross_zero (N : VonNeumannAlgebra Space) (hN : N ≤ ambient)
    (hq : ∀ n, q n ∈ N) (hp : ∀ n, IsStarProjection (q n))
    (hc : ∀ n, ‖q n - layer n‖ ≤ 1/50)
    (ha : a ∈ N) (ha' : ‖a - signal‖ ≤ 1/100)
    (t : Op) (ht : t ∈ N.commutant) {i j : Set ℕ} (hij : i ≠ j) :
    block j (t (qvec q i 0)) = 0 := by
  let C := block j * t
  have hQ : ∀ n, q n * C = C * q n := by
    intro n
    rw [← mul_assoc, ← (ambient_mem _).mp (hN (hq n)) j, mul_assoc,
      VonNeumannAlgebra.mem_commutant_iff.mp ht _ (hq n), ← mul_assoc]
  have hA : a * C = C * a := by
    rw [← mul_assoc, ← (ambient_mem _).mp (hN ha) j, mul_assoc,
      VonNeumannAlgebra.mem_commutant_iff.mp ht _ ha, ← mul_assoc]
  have hspan : ∀ n, ∃ d : ℂ, C (qvec q i n) = d • qvec q j n := by
    intro n
    apply span_qvec q (fun n => hN (hq n)) hp hc
    · exact idem_at (block_proj j) _
    · rw [commute_at (hQ n), qvec_fixed q hp]
  have htransport (n m : ℤ) :
      q m (a (C (qvec q i n))) = C (q m (a (qvec q i n))) := by
    rw [commute_at hA, commute_at (hQ m)]
  have hcommon : ∃ k : ℕ, bit i k ≠ bit j k := by
    by_contra! h
    apply hij
    ext k
    have hh := h k
    by_cases hi : k ∈ i <;> by_cases hj : k ∈ j <;> simp [bit, hi, hj] at hh ⊢
  obtain ⟨k, hk⟩ := hcommon
  have hzero : C (qvec q i k) = 0 := by
    obtain ⟨d, hd⟩ := hspan k
    obtain ⟨ci, hi⟩ := compression_scalar q a (fun n => hN (hq n)) hp hc (hN ha) i k k
    obtain ⟨cj, hj⟩ := compression_scalar q a (fun n => hN (hq n)) hp hc (hN ha) j k k
    have ht' := htransport k k
    rw [hd, hi, map_smul, map_smul, hj, map_smul, hd, smul_smul, smul_smul] at ht'
    have hne : ci ≠ cj := by
      intro h
      have hi' := diagonal_scalar q a hp hc ha' hi
      have hj' := diagonal_scalar q a hp hc ha' hj
      rw [h] at hi'
      have hgap : ‖bit i (k : ℤ) - bit j (k : ℤ)‖ = 1 := by
        by_cases hi'' : k ∈ i <;> by_cases hj'' : k ∈ j <;>
          simp [bit, hi'', hj''] at hk ⊢ <;> norm_num
      have hb := norm_sub_le (bit i (k : ℤ) - cj) (bit j (k : ℤ) - cj)
      rw [sub_sub_sub_cancel_right, hgap, norm_sub_rev (bit i _),
        norm_sub_rev (bit j _)] at hb
      linarith
    have hscalar : d * cj = ci * d := by
      have hh := congrArg (fun v : Space => v (j,(k:ℤ))) ht'
      simp only [smul_ix] at hh
      exact mul_right_cancel₀ (qvec_coord_ne q hc j k) hh
    have hdz : d = 0 := by
      by_contra hd'
      exact hne ((mul_left_cancel₀ hd' (by rwa [mul_comm d ci] : d*cj = d*ci)).symm)
    simp [hd, hdz]
  have hback (n : ℕ) (hn : C (qvec q i ((n+1 : ℕ) : ℤ)) = 0) :
      C (qvec q i (n : ℤ)) = 0 := by
    rw [Nat.cast_succ] at hn
    obtain ⟨d, hd⟩ := hspan n
    obtain ⟨ci, hi⟩ := compression_scalar q a (fun m => hN (hq m)) hp hc (hN ha)
      i (n : ℤ) ((n : ℤ)+1)
    have hh := htransport (n : ℤ) ((n : ℤ)+1)
    rw [hd, map_smul, map_smul, hi, map_smul, hn, smul_zero] at hh
    have hdz : d = 0 := (smul_eq_zero.mp hh).resolve_right (next_ne_zero q a hp hc ha' j n)
    simp [hd, hdz]
  have hfinal (m : ℕ) : C (qvec q i (m : ℤ)) = 0 → C (qvec q i 0) = 0 := by
    induction m with
    | zero => simpa
    | succ m ih => exact fun hm => ih (hback m hm)
  exact hfinal k hzero

end Perturbation


lemma average_close {b p : Op} (hp : IsStarProjection p) (e : ℝ)
    (h : ‖b - p‖ ≤ e) : ‖(1/2 : ℝ) • (b + star b) - p‖ ≤ e := by
  rw [show (1/2 : ℝ) • (b + star b) - p =
      (1/2 : ℝ) • ((b-p) + star (b-p)) by rw [star_sub b p, hp.2.star_eq]; module]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hh := norm_add_le (b-p) (star (b-p))
  rw [op_norm_star] at hh
  linarith

set_option maxHeartbeats 600000 in
lemma no_approximation (N : VonNeumannAlgebra Space) (hN : N ≤ ambient)
    (hcnt : OMA.S_mo_243711.CountablyDecomposable N)
    (y : ℕ → Op) (hy : ∀ n, y n ∈ N) (hd : ∀ n, ‖witness n - y n‖ ≤ 1/100000) :
    False := by
  let a := (16 : ℝ) • y 0
  have ha : a ∈ N := real_smul_mem _ (hy 0) _
  have ha' : ‖a - signal‖ ≤ 1/100 := by
    have hh := hd 0
    rw [norm_sub_rev] at hh
    change ‖y 0 - (1/16 : ℝ) • signal‖ ≤ 1/100000 at hh
    rw [show a - signal = (16 : ℝ) • (y 0 - (1/16 : ℝ) • signal) by dsimp [a]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    linarith
  have hround (m : ℤ) :
      ∃ q ∈ N, IsStarProjection q ∧ ‖q - layer m‖ ≤ 1/50 := by
    let n := Denumerable.eqv ℤ m
    let b := (2 : ℝ) • (y (n+2) - y (n+1))
    have hb : b ∈ N := real_smul_mem _ (sub_mem (hy _) (hy _)) _
    have hl := witness_diff n
    change _ = layer ((Denumerable.eqv ℤ).symm ((Denumerable.eqv ℤ) m)) at hl
    rw [Equiv.symm_apply_apply] at hl
    have hb' : ‖b - layer m‖ ≤ 1/10000 := by
      change ‖(2 : ℝ) • (y (n+2) - y (n+1)) - layer m‖ ≤ _
      rw [← hl, show (2 : ℝ) • (y (n+2) - y (n+1)) - (2 : ℝ) • (witness (n+2) - witness (n+1)) =
        (2 : ℝ) • ((y (n+2) - y (n+1)) - (witness (n+2) - witness (n+1))) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hh := norm_sub_le (y (n+2) - witness (n+2)) (y (n+1) - witness (n+1))
      have hd₂ := hd (n+2)
      have hd₁ := hd (n+1)
      rw [norm_sub_rev] at hd₂ hd₁
      change 2 * ‖(y (n+2) - y (n+1)) - (witness (n+2) - witness (n+1))‖ ≤ _
      rw [show (y (n+2) - y (n+1)) - (witness (n+2) - witness (n+1)) =
        (y (n+2) - witness (n+2)) - (y (n+1) - witness (n+1)) by abel]
      linarith
    apply round_projection N (real_smul_mem _ (add_mem hb (star_mem hb)) (1/2))
    · rw [isSelfAdjoint_iff, smul_symm, star_add, star_star, add_comm]
    · exact layer_proj m
    · exact average_close (layer_proj m) _ hb'
  choose q hq hproj hclose using hround
  let p : Set ℕ → Op := fun i => block i * q 0
  have hqa : ∀ n, q n ∈ ambient := fun n => hN (hq n)
  have hcomm (i : Set ℕ) : block i * q 0 = q 0 * block i := (ambient_mem _).mp (hqa 0) _
  have hp (i : Set ℕ) : IsStarProjection (p i) := by
    refine ⟨?_, ?_⟩
    · change p i * p i = p i
      change (block i * q 0) * (block i * q 0) = block i * q 0
      calc
        _ = block i * (q 0 * block i) * q 0 := by simp only [mul_assoc]
        _ = (block i * block i) * (q 0 * q 0) := by
          rw [← hcomm i]
          simp only [mul_assoc]
        _ = _ := by rw [show block i * block i = block i from (block_proj i).1,
          show q 0 * q 0 = q 0 from (hproj 0).1]
    · change star (block i * q 0) = block i * q 0
      rw [star_mul, (block_proj i).2.star_eq, (hproj 0).2.star_eq, hcomm i]
  have hfix (i : Set ℕ) : p i (qvec q i 0) = qvec q i 0 := by
    change block i (q 0 (qvec q i 0)) = _
    rw [qvec_fixed q hproj, qvec_block q hqa]
  have hnon (i : Set ℕ) : p i ≠ 0 := by
    intro hh
    have he := hfix i
    rw [hh, zero_apply] at he
    have hl := qvec_lower q hclose i 0
    rw [← he, norm_zero] at hl
    norm_num at hl
  have hdis {i j : Set ℕ} (h : i ≠ j) : p i * p j = 0 := by
    change (block i * q 0) * (block j * q 0) = 0
    calc
      _ = block i * (q 0 * block j) * q 0 := by simp only [mul_assoc]
      _ = (block i * block j) * (q 0 * q 0) := by
        rw [← hcomm j]
        simp only [mul_assoc]
      _ = _ := by rw [block_ortho h, zero_mul]
  have hmem (i : Set ℕ) : p i ∈ N := by
    apply mem_of_commutes N
    have hinv (t : Op) (ht : t ∈ N.commutant) (v : Space) (hv : p i v = v) :
        p i (t v) = t v := by
      have hqi : q 0 v = v := by
        calc
          q 0 v = q 0 (p i v) := congrArg (q 0) hv.symm
          _ = p i v := by
            change q 0 (block i (q 0 v)) = block i (q 0 v)
            rw [← commute_at (hcomm i), idem_at (hproj 0)]
          _ = v := hv
      have hbi : block i v = v := by
        calc
          block i v = block i (p i v) := congrArg (block i) hv.symm
          _ = p i v := idem_at (block_proj i) _
          _ = v := hv
      have htq := VonNeumannAlgebra.mem_commutant_iff.mp ht _ (hq 0)
      have hqv : q 0 (t v) = t v := by rw [commute_at htq, hqi]
      change block i (q 0 (t v)) = _
      rw [hqv]
      apply block_ext
      intro j
      by_cases hj : j = i
      · subst j
        exact idem_at (block_proj i) _
      · have ho := commute_at (a := block j) (b := block i)
          (show block j * block i = block i * block j by
            rw [block_ortho hj, block_ortho (Ne.symm hj)]) (t v)
        rw [ho]
        obtain ⟨c, hc⟩ := span_qvec q hqa hproj hclose hbi hqi
        have hcross := cross_zero q a N hN hq hproj hclose ha ha' t ht (Ne.symm hj)
        rw [hc]
        simp only [map_smul, hcross, smul_zero, map_zero]
    intro t ht
    exact commute_projection (hp i)
      (fun v => hinv t ht v) (fun v => hinv (star t) (star_mem ht) v)
  have hinj : Function.Injective p := by
    intro i j hh
    by_contra hn
    have hz := hdis hn
    rw [← hh, show p i * p i = p i from (hp i).1] at hz
    exact hnon i hz
  have hpc : (Set.range p).Countable := by
    apply hcnt
    · rintro _ ⟨i, rfl⟩
      exact ⟨hmem i, hp i, hnon i⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hdis (fun h => hij (congrArg p h))
  obtain ⟨⟨f, hf⟩⟩ := hpc.to_subtype
  let g : Set ℕ → ℕ := fun i => f ⟨p i, ⟨i, rfl⟩⟩
  have hg : Function.Injective g := fun i j h => hinj (congrArg Subtype.val (hf h))
  let D : Set ℕ := {n | ¬ ∃ i : Set ℕ, g i = n ∧ n ∈ i}
  have hD (h : g D ∈ D) : False := h ⟨D, rfl, h⟩
  apply hD
  rintro ⟨i, hi, hm⟩
  exact hD (hg hi ▸ hm)

end

end OMA.Mo243711

open OMA.Mo243711 in
theorem OMA.disproof : ¬ (@OMA.S_mo_243711.claim) := by
  intro h
  obtain ⟨N, hN, hcnt, y, hy, hd⟩ := h Space ambient witness witness_mem witness_nonneg
    witness_mono witness_weak (1/100000) (by norm_num)
  exact no_approximation N hN hcnt y hy hd
