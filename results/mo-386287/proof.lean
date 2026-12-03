-- sprint: S117
-- model: gpt-6.2-sol
-- Adapted from the preceding factory Sol proof attempt.
import OMAStatements.S_mo_386287

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
open OMA.S_mo_386287

namespace OMA.Mo386287

noncomputable abbrev CurlLp := Lp Space 2 (volume : Measure Space)

noncomputable def weakPair (f ψ : Space → ℝ) : ℝ := ∫ x, f x * ψ x

noncomputable def coordinate (i : Fin 3) : Space →L[ℝ] ℝ :=
  EuclideanSpace.proj i

noncomputable def direction (i : Fin 3) : Space :=
  EuclideanSpace.single i 1

noncomputable def derivativeTest (i : Fin 3) (φ : Test) : Test :=
  TestFunction.lineDerivCLM ℝ (direction i) φ

def WeakDivZero (g : Space → Space) : Prop :=
  ∀ φ : Test, ∑ i : Fin 3, weakPair (fun x => (g x) i) (testPartial i φ) = 0

lemma curlLp_norm (g : CurlLp) : ‖g‖ = Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg g), ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma testVector_memLp (i : Fin 3) (ψ : Test) :
    MemLp (fun x : Space => ψ x • direction i) 2 (volume : Measure Space) :=
  (ψ.continuous.smul continuous_const).memLp_of_hasCompactSupport
    (by simpa only [Pi.smul_apply] using
      (ψ.hasCompactSupport.smul_right (f' := fun _ => direction i)))

noncomputable def testVector (i : Fin 3) (ψ : Test) : CurlLp :=
  (testVector_memLp i ψ).toLp _

lemma weakPair_eq_inner (g : CurlLp) (i : Fin 3) (φ : Test) :
    weakPair (fun x => (g x) i) φ = inner ℝ g (testVector i φ) := by
  rw [L2.inner_def]
  unfold weakPair
  apply integral_congr_ae
  filter_upwards [(testVector_memLp i φ).coeFn_toLp] with x hx
  unfold testVector
  rw [hx, inner_smul_right]
  simp [direction, EuclideanSpace.inner_single_right, mul_comm]

lemma local_zero {E : Type*} [NormedAddCommGroup E] :
    LocallySquareIntegrable (0 : Space → E) := by
  intro K hK
  exact MemLp.zero

lemma local_add {E : Type*} [NormedAddCommGroup E] {f g : Space → E}
    (hf : LocallySquareIntegrable f) (hg : LocallySquareIntegrable g) :
    LocallySquareIntegrable (f + g) := fun K hK => (hf K hK).add (hg K hK)

lemma local_sub {E : Type*} [NormedAddCommGroup E] {f g : Space → E}
    (hf : LocallySquareIntegrable f) (hg : LocallySquareIntegrable g) :
    LocallySquareIntegrable (f - g) := fun K hK => (hf K hK).sub (hg K hK)

lemma local_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : LocallySquareIntegrable f) (c : ℝ) :
    LocallySquareIntegrable (c • f) := fun K hK => (hf K hK).const_smul c

lemma local_coord {f : Space → Space} (hf : LocallySquareIntegrable f) (i : Fin 3) :
    LocallySquareIntegrable (fun x => (f x) i) :=
  by
    intro K hK
    have hm := hf K hK
    refine ((coordinate i).comp_memLp (hm.toLp f)).ae_eq ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    change coordinate i ((hm.toLp f) x) = (f x) i
    rw [hx]
    rfl

lemma product_integrable {f : Space → ℝ} (hf : LocallySquareIntegrable f) (φ : Test) :
    Integrable (fun x => f x * φ x) := by
  have hp := hf _ φ.hasCompactSupport
  have hφ : MemLp (⇑φ) 2 ((volume : Measure Space).restrict (tsupport ⇑φ)) :=
    (φ.continuous.memLp_of_hasCompactSupport (μ := volume) φ.hasCompactSupport).mono_measure
      Measure.restrict_le_self
  have hi : IntegrableOn (fun x => f x * φ x) (tsupport ⇑φ) := by
    exact hp.integrable_mul hφ
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro x hx
  exact subset_tsupport _ (fun h => hx (by simp [h]))

lemma weakPair_add {f g : Space → ℝ} (hf : LocallySquareIntegrable f)
    (hg : LocallySquareIntegrable g) (φ : Test) :
    weakPair (f + g) φ = weakPair f φ + weakPair g φ := by
  simp only [weakPair, Pi.add_apply, add_mul]
  exact integral_add (product_integrable hf φ) (product_integrable hg φ)

lemma weakPair_sub {f g : Space → ℝ} (hf : LocallySquareIntegrable f)
    (hg : LocallySquareIntegrable g) (φ : Test) :
    weakPair (f - g) φ = weakPair f φ - weakPair g φ := by
  simp only [weakPair, Pi.sub_apply, sub_mul]
  exact integral_sub (product_integrable hf φ) (product_integrable hg φ)

lemma weakPair_smul (c : ℝ) (f : Space → ℝ) (φ : Test) :
    weakPair (c • f) φ = c * weakPair f φ := by
  simp only [weakPair, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma weakPair_congr {f g : Space → ℝ} (h : f =ᵐ[(volume : Measure Space)] g) (φ : Test) :
    weakPair f φ = weakPair g φ := by
  unfold weakPair
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

lemma weakPair_zero (φ : Test) : weakPair 0 φ = 0 := by
  simp [weakPair]

lemma derivativeTest_apply (i : Fin 3) (φ : Test) :
    ⇑(derivativeTest i φ) = testPartial i φ := by
  funext x
  rw [derivativeTest, TestFunction.lineDerivCLM_apply, if_pos (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

lemma derivativeTest_comm (i j : Fin 3) (φ : Test) :
    derivativeTest i (derivativeTest j φ) = derivativeTest j (derivativeTest i φ) := by
  ext x
  simp only [derivativeTest_apply, testPartial]
  have h : ContDiff ℝ 2 (⇑φ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hc := (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (⇑φ)) x :=
    (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by simp) x
  have hfd (k : Fin 3) : fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (direction k)) x =
      (fderiv ℝ (fderiv ℝ (⇑φ)) x).flip (direction k) := by
    simpa using (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (x := x) (direction k))).fderiv
  change fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (direction j)) x (direction i) =
    fderiv ℝ (fun y => fderiv ℝ (⇑φ) y (direction i)) x (direction j)
  rw [hfd, hfd]
  exact hc.eq _ _

lemma hasWeakCurl_iff (u : Space → Space) (hu : LocallySquareIntegrable u) (g : CurlLp) :
    HasWeakCurl u g ↔ ∀ (φ : Test) (i : Fin 3),
      weakPair (fun x => (g x) i) φ =
        weakPair (fun x => (u x) (i + 1)) (derivativeTest (i + 2) φ) -
        weakPair (fun x => (u x) (i + 2)) (derivativeTest (i + 1) φ) := by
  unfold HasWeakCurl
  refine forall_congr' fun φ => forall_congr' fun i => ?_
  unfold weakPair
  simp only [derivativeTest_apply]
  rw [integral_sub (by simpa only [derivativeTest_apply] using
      product_integrable (local_coord hu (i + 1)) (derivativeTest (i + 2) φ))
    (by simpa only [derivativeTest_apply] using
      product_integrable (local_coord hu (i + 2)) (derivativeTest (i + 1) φ))]

lemma field_pair (u : CurlField) (φ : Test) (i : Fin 3) :
    weakPair (fun x => (u.curl x) i) φ =
      weakPair (fun x => (u.field x) (i + 1)) (derivativeTest (i + 2) φ) -
      weakPair (fun x => (u.field x) (i + 2)) (derivativeTest (i + 1) φ) :=
  (hasWeakCurl_iff _ u.localField _).mp u.weakCurl φ i

lemma lpPair_zero (φ : Test) (i : Fin 3) :
    weakPair (fun x => ((0 : CurlLp) x) i) φ = 0 := by
  rw [← weakPair_zero φ]
  apply weakPair_congr
  filter_upwards [Lp.coeFn_zero (E := Space) (p := 2) (μ := volume)] with x hx
  rw [hx]
  rfl

lemma lpPair_add (g h : CurlLp) (φ : Test) (i : Fin 3) :
    weakPair (fun x => ((g + h : CurlLp) x) i) φ =
      weakPair (fun x => (g x) i) φ + weakPair (fun x => (h x) i) φ := by
  rw [← weakPair_add
    (local_coord (fun K _ => (Lp.memLp g).mono_measure Measure.restrict_le_self) i)
    (local_coord (fun K _ => (Lp.memLp h).mono_measure Measure.restrict_le_self) i)]
  apply weakPair_congr
  filter_upwards [Lp.coeFn_add g h] with x hx
  rw [hx]
  rfl

lemma lpPair_sub (g h : CurlLp) (φ : Test) (i : Fin 3) :
    weakPair (fun x => ((g - h : CurlLp) x) i) φ =
      weakPair (fun x => (g x) i) φ - weakPair (fun x => (h x) i) φ := by
  rw [← weakPair_sub
    (local_coord (fun K _ => (Lp.memLp g).mono_measure Measure.restrict_le_self) i)
    (local_coord (fun K _ => (Lp.memLp h).mono_measure Measure.restrict_le_self) i)]
  apply weakPair_congr
  filter_upwards [Lp.coeFn_sub g h] with x hx
  rw [hx]
  rfl

lemma lpPair_smul (c : ℝ) (g : CurlLp) (φ : Test) (i : Fin 3) :
    weakPair (fun x => ((c • g : CurlLp) x) i) φ =
      c * weakPair (fun x => (g x) i) φ := by
  rw [← weakPair_smul]
  apply weakPair_congr
  filter_upwards [Lp.coeFn_smul c g] with x hx
  rw [hx]
  rfl

noncomputable def zeroField : CurlField where
  field := 0
  curl := 0
  localField := local_zero
  weakCurl := (hasWeakCurl_iff _ local_zero _).mpr (by
    intro φ i
    rw [lpPair_zero]
    change 0 = weakPair 0 _ - weakPair 0 _
    simp only [weakPair_zero, sub_zero])

noncomputable def addField (u v : CurlField) : CurlField where
  field := u.field + v.field
  curl := u.curl + v.curl
  localField := local_add u.localField v.localField
  weakCurl := (hasWeakCurl_iff _ (local_add u.localField v.localField) _).mpr (by
    intro φ i
    rw [lpPair_add, field_pair u, field_pair v]
    change _ = weakPair ((fun x => (u.field x) (i + 1)) + (fun x => (v.field x) (i + 1))) _ -
      weakPair ((fun x => (u.field x) (i + 2)) + (fun x => (v.field x) (i + 2))) _
    rw [weakPair_add (local_coord u.localField _) (local_coord v.localField _),
      weakPair_add (local_coord u.localField _) (local_coord v.localField _)]
    ring)

noncomputable def subField (u v : CurlField) : CurlField where
  field := u.field - v.field
  curl := u.curl - v.curl
  localField := local_sub u.localField v.localField
  weakCurl := (hasWeakCurl_iff _ (local_sub u.localField v.localField) _).mpr (by
    intro φ i
    rw [lpPair_sub, field_pair u, field_pair v]
    change _ = weakPair ((fun x => (u.field x) (i + 1)) - (fun x => (v.field x) (i + 1))) _ -
      weakPair ((fun x => (u.field x) (i + 2)) - (fun x => (v.field x) (i + 2))) _
    rw [weakPair_sub (local_coord u.localField _) (local_coord v.localField _),
      weakPair_sub (local_coord u.localField _) (local_coord v.localField _)]
    ring)

noncomputable def smulField (c : ℝ) (u : CurlField) : CurlField where
  field := c • u.field
  curl := c • u.curl
  localField := local_smul u.localField c
  weakCurl := (hasWeakCurl_iff _ (local_smul u.localField c) _).mpr (by
    intro φ i
    rw [lpPair_smul, field_pair]
    change _ = weakPair (c • (fun x => (u.field x) (i + 1))) _ -
      weakPair (c • (fun x => (u.field x) (i + 2))) _
    rw [weakPair_smul, weakPair_smul]
    ring)

lemma hasWeakDivZero_of_curl (u : CurlField) : WeakDivZero u.curl := by
  intro φ
  simp only [Fin.sum_univ_three, ← derivativeTest_apply]
  rw [field_pair u (derivativeTest 0 φ) 0, field_pair u (derivativeTest 1 φ) 1,
    field_pair u (derivativeTest 2 φ) 2]
  change
    (weakPair (fun x => (u.field x) 1) (derivativeTest 2 (derivativeTest 0 φ)) -
     weakPair (fun x => (u.field x) 2) (derivativeTest 1 (derivativeTest 0 φ))) +
    (weakPair (fun x => (u.field x) 2) (derivativeTest 0 (derivativeTest 1 φ)) -
     weakPair (fun x => (u.field x) 0) (derivativeTest 2 (derivativeTest 1 φ))) +
    (weakPair (fun x => (u.field x) 0) (derivativeTest 1 (derivativeTest 2 φ)) -
     weakPair (fun x => (u.field x) 1) (derivativeTest 0 (derivativeTest 2 φ))) = 0
  rw [derivativeTest_comm 2 0, derivativeTest_comm 1 0, derivativeTest_comm 2 1]
  ring

lemma gradient_pair {p : Space → ℝ} {w : Space → Space}
    (h : IsLocalSobolevGradient p w) (φ : Test) (i : Fin 3) :
    weakPair (fun x => (w x) i) φ = -weakPair p (derivativeTest i φ) :=
  h.2.2 φ i

lemma zero_gradient : IsLocalSobolevGradient 0 0 := by
  refine ⟨local_zero, local_zero, ?_⟩
  intro φ i
  simp

lemma sub_gradient {p q : Space → ℝ} {v w : Space → Space}
    (hp : IsLocalSobolevGradient p v) (hq : IsLocalSobolevGradient q w) :
    IsLocalSobolevGradient (p - q) (v - w) := by
  refine ⟨local_sub hp.1 hq.1, local_sub hp.2.1 hq.2.1, ?_⟩
  intro φ i
  change weakPair ((fun x => (v x) i) - (fun x => (w x) i)) φ =
    -weakPair (p - q) (derivativeTest i φ)
  rw [weakPair_sub (local_coord hp.2.1 i) (local_coord hq.2.1 i),
    weakPair_sub hp.1 hq.1, gradient_pair hp, gradient_pair hq]
  ring

lemma add_gradient {p q : Space → ℝ} {v w : Space → Space}
    (hp : IsLocalSobolevGradient p v) (hq : IsLocalSobolevGradient q w) :
    IsLocalSobolevGradient (p + q) (v + w) := by
  refine ⟨local_add hp.1 hq.1, local_add hp.2.1 hq.2.1, ?_⟩
  intro φ i
  change weakPair ((fun x => (v x) i) + (fun x => (w x) i)) φ =
    -weakPair (p + q) (derivativeTest i φ)
  rw [weakPair_add (local_coord hp.2.1 i) (local_coord hq.2.1 i),
    weakPair_add hp.1 hq.1, gradient_pair hp, gradient_pair hq]
  ring

lemma gradientCoset_eq_of_gradient {p : Space → ℝ} {u v : Space → Space}
    (h : IsLocalSobolevGradient p (v - u)) : gradientCoset u = gradientCoset v := by
  ext w
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - p, ?_⟩
    have hw : w - u - (v - u) = w - v := by abel
    simpa only [hw] using sub_gradient hq h
  · rintro ⟨q, hq⟩
    refine ⟨q + p, ?_⟩
    have hw : w - v + (v - u) = w - u := by abel
    simpa only [hw] using add_gradient hq h

lemma exists_gradient_of_gradientCoset_eq {u v : Space → Space}
    (h : gradientCoset u = gradientCoset v) : ∃ p, IsLocalSobolevGradient p (v - u) := by
  change v ∈ gradientCoset u
  rw [h]
  exact ⟨0, by simpa only [sub_self] using zero_gradient⟩

lemma zero_curl_of_gradient {p : Space → ℝ} {v : Space → Space}
    (h : IsLocalSobolevGradient p v) : HasWeakCurl v 0 := by
  apply (hasWeakCurl_iff _ h.2.1 _).mpr
  intro φ i
  rw [lpPair_zero, gradient_pair h, gradient_pair h, derivativeTest_comm (i + 1) (i + 2)]
  ring

lemma curl_ext {u : Space → Space} (hu : LocallySquareIntegrable u) {g h : CurlLp}
    (hg : HasWeakCurl u g) (hh : HasWeakCurl u h) : g = h := by
  apply Lp.ext
  have hc (i : Fin 3) : (fun x => (g x) i) =ᵐ[(volume : Measure Space)] fun x => (h x) i := by
    have hg' := ((coordinate i).comp_memLp g).locallyIntegrable (by norm_num)
    have hh' := ((coordinate i).comp_memLp h).locallyIntegrable (by norm_num)
    change LocallyIntegrable (fun x => (g x) i) at hg'
    change LocallyIntegrable (fun x => (h x) i) at hh'
    refine ae_eq_of_integral_contDiff_smul_eq hg' hh' ?_
    intro ψ hd hs
    let φ : Test := ⟨ψ, hd, hs, by simp⟩
    have ht := ((hasWeakCurl_iff _ hu _).mp hg φ i).trans
      (((hasWeakCurl_iff _ hu _).mp hh φ i).symm)
    change (∫ x, ψ x • (g x) i) = (∫ x, ψ x • (h x) i)
    simpa only [weakPair, smul_eq_mul, mul_comm, φ, TestFunction.coe_mk] using ht
  filter_upwards [ae_all_iff.mpr hc] with x hx
  ext i
  exact hx i

structure CoordinateHomotopy (M : Type*) [AddCommGroup M] [Module ℝ M] where
  d : Fin 3 → M →ₗ[ℝ] M
  a : Fin 3 → M →ₗ[ℝ] M
  p : Fin 3 → M →ₗ[ℝ] M
  d_comm : ∀ i j x, d i (d j x) = d j (d i x)
  d_a : ∀ i x, d i (a i x) = x
  a_d : ∀ i x, a i (d i x) = x - p i x
  d_a_comm : ∀ i j, i ≠ j → ∀ x, d i (a j x) = a j (d i x)

namespace CoordinateHomotopy

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (H : CoordinateHomotopy M)

lemma p_eq (i : Fin 3) (x : M) : H.p i x = x - H.a i (H.d i x) := by
  rw [H.a_d, sub_sub_cancel]

lemma d_p (i : Fin 3) (x : M) : H.d i (H.p i x) = 0 := by
  rw [H.p_eq, map_sub, H.d_a, sub_self]

lemma d_p_comm (i j : Fin 3) (h : i ≠ j) (x : M) : H.d i (H.p j x) = H.p j (H.d i x) := by
  rw [H.p_eq j x, H.p_eq j (H.d i x), map_sub, H.d_a_comm i j h, H.d_comm i j]

lemma primitive_one (S : Submodule ℝ M)
    (ha : ∀ i x, x ∈ S → H.a i x ∈ S)
    (hp : ∀ i x, x ∈ S → H.p i x ∈ S)
    (u : Fin 3 → M) (hu : ∀ i, u i ∈ S)
    (hclosed : ∀ i j, H.d i (u j) = H.d j (u i)) :
    ∃ v ∈ S, ∀ i, H.d i v = u i := by
  let w := H.a 0 (u 0) + H.a 1 (H.p 0 (u 1)) + H.a 2 (H.p 1 (H.p 0 (u 2)))
  refine ⟨w,
    S.add_mem (S.add_mem (ha _ _ (hu _)) (ha _ _ (hp _ _ (hu _))))
      (ha _ _ (hp _ _ (hp _ _ (hu _)))), ?_⟩
  intro i
  fin_cases i
  · change H.d 0 w = u 0
    dsimp only [w]
    simp only [map_add, H.d_a, H.d_a_comm 0 1 (by decide), H.d_a_comm 0 2 (by decide),
      H.d_p_comm 0 1 (by decide), H.d_p, map_zero, add_zero]
  · change H.d 1 w = u 1
    dsimp only [w]
    simp only [map_add, H.d_a, H.d_a_comm 1 0 (by decide), H.d_a_comm 1 2 (by decide),
      H.d_p, map_zero, add_zero]
    rw [hclosed 1 0, H.a_d]
    abel
  · change H.d 2 w = u 2
    dsimp only [w]
    simp only [map_add, H.d_a, H.d_a_comm 2 0 (by decide), H.d_a_comm 2 1 (by decide),
      H.d_p_comm 2 0 (by decide)]
    rw [hclosed 2 0, H.a_d, hclosed 2 1, ← H.d_p_comm 1 0 (by decide), H.a_d]
    abel

lemma primitive_two (S : Submodule ℝ M)
    (ha : ∀ i x, x ∈ S → H.a i x ∈ S)
    (hp : ∀ i x, x ∈ S → H.p i x ∈ S)
    (g : Fin 3 → M) (hg : ∀ i, g i ∈ S)
    (hclosed : H.d 0 (g 0) + H.d 1 (g 1) + H.d 2 (g 2) = 0) :
    ∃ u : Fin 3 → M, (∀ i, u i ∈ S) ∧
      ∀ i, H.d (i + 1) (u (i + 2)) - H.d (i + 2) (u (i + 1)) = g i := by
  let u : Fin 3 → M :=
    ![0, H.a 0 (g 2), -H.a 0 (g 1) + H.a 1 (H.p 0 (g 0))]
  refine ⟨u, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact S.zero_mem
    · exact ha _ _ (hg _)
    · exact S.add_mem (S.neg_mem (ha _ _ (hg _))) (ha _ _ (hp _ _ (hg _)))
  · intro i
    fin_cases i
    · change H.d 1 (-H.a 0 (g 1) + H.a 1 (H.p 0 (g 0))) -
        H.d 2 (H.a 0 (g 2)) = g 0
      rw [map_add, map_neg, H.d_a_comm 1 0 (by decide), H.d_a,
        H.d_a_comm 2 0 (by decide)]
      have hs : -(H.d 1 (g 1) + H.d 2 (g 2)) = H.d 0 (g 0) := by
        have h := eq_neg_of_add_eq_zero_left
          (show H.d 0 (g 0) + (H.d 1 (g 1) + H.d 2 (g 2)) = 0 by simpa [add_assoc] using hclosed)
        exact h.symm
      calc
        _ = H.a 0 (-(H.d 1 (g 1) + H.d 2 (g 2))) + H.p 0 (g 0) := by
          rw [map_neg, map_add]
          abel
        _ = g 0 := by rw [hs, H.a_d, sub_add_cancel]
    · change H.d 2 0 - H.d 0 (-H.a 0 (g 1) + H.a 1 (H.p 0 (g 0))) = g 1
      simp only [map_zero, map_add, map_neg, H.d_a, H.d_a_comm 0 1 (by decide),
        H.d_p, add_zero, zero_sub, neg_neg]
    · change H.d 0 (H.a 0 (g 2)) - H.d 1 0 = g 2
      simp only [H.d_a, map_zero, sub_zero]

end CoordinateHomotopy

abbrev WeakScalar := Test → ℝ

noncomputable def weakDerivative (i : Fin 3) : WeakScalar →ₗ[ℝ] WeakScalar where
  toFun T φ := -T (derivativeTest i φ)
  map_add' T U := by
    funext φ
    change -(T _ + U _) = -T _ + -U _
    ring
  map_smul' c T := by
    funext φ
    change -(c * T _) = c * -T _
    ring

lemma weakDerivative_comm (i j : Fin 3) (T : WeakScalar) :
    weakDerivative i (weakDerivative j T) = weakDerivative j (weakDerivative i T) := by
  funext φ
  change -(-T (derivativeTest j (derivativeTest i φ))) =
    -(-T (derivativeTest i (derivativeTest j φ)))
  rw [derivativeTest_comm j i]

def localScalars : Submodule ℝ WeakScalar where
  carrier := {T | ∃ f : Space → ℝ, LocallySquareIntegrable f ∧
    ∀ φ : Test, T φ = weakPair f φ}
  zero_mem' := ⟨0, local_zero, fun φ => (weakPair_zero φ).symm⟩
  add_mem' := by
    rintro T U ⟨f, hf, hT⟩ ⟨g, hg, hU⟩
    refine ⟨f + g, local_add hf hg, fun φ => ?_⟩
    change T φ + U φ = weakPair (f + g) φ
    rw [hT, hU, weakPair_add hf hg]
  smul_mem' := by
    rintro c T ⟨f, hf, hT⟩
    refine ⟨c • f, local_smul hf c, fun φ => ?_⟩
    change c * T φ = weakPair (c • f) φ
    rw [hT, weakPair_smul]

noncomputable def scalarComponent (f : Space → Space) (i : Fin 3) : WeakScalar :=
  fun φ => weakPair (fun x => (f x) i) φ

lemma scalarComponent_mem {f : Space → Space} (hf : LocallySquareIntegrable f) (i : Fin 3) :
    scalarComponent f i ∈ localScalars :=
  ⟨_, local_coord hf i, fun _ => rfl⟩

lemma scalarComponent_curl (u : CurlField) (i : Fin 3) :
    weakDerivative (i + 1) (scalarComponent u.field (i + 2)) -
      weakDerivative (i + 2) (scalarComponent u.field (i + 1)) = scalarComponent u.curl i := by
  funext φ
  change -weakPair (fun x => (u.field x) (i + 2)) (derivativeTest (i + 1) φ) -
    -weakPair (fun x => (u.field x) (i + 1)) (derivativeTest (i + 2) φ) =
      weakPair (fun x => (u.curl x) i) φ
  rw [field_pair]
  ring

lemma curlFree_has_gradient
    (H : CoordinateHomotopy WeakScalar) (hd : H.d = weakDerivative)
    (ha : ∀ i T, T ∈ localScalars → H.a i T ∈ localScalars)
    (hp : ∀ i T, T ∈ localScalars → H.p i T ∈ localScalars)
    (u : CurlField) (hu : u.curl = 0) :
    ∃ p, IsLocalSobolevGradient p u.field := by
  have hc (i : Fin 3) :
      H.d (i + 1) (scalarComponent u.field (i + 2)) =
        H.d (i + 2) (scalarComponent u.field (i + 1)) := by
    rw [hd, ← sub_eq_zero, scalarComponent_curl, hu]
    funext φ
    exact lpPair_zero φ i
  have hclosed (i j : Fin 3) :
      H.d i (scalarComponent u.field j) = H.d j (scalarComponent u.field i) := by
    fin_cases i <;> fin_cases j <;>
      (first | rfl | exact hc 0 | exact (hc 0).symm | exact hc 1 |
        exact (hc 1).symm | exact hc 2 | exact (hc 2).symm)
  obtain ⟨T, ⟨p, hp₂, hT⟩, hprim⟩ := H.primitive_one localScalars ha hp (scalarComponent u.field)
    (scalarComponent_mem u.localField) hclosed
  refine ⟨p, hp₂, u.localField, fun φ i => ?_⟩
  have h := congrFun (hprim i) φ
  rw [hd] at h
  change -T (derivativeTest i φ) = weakPair (fun x => (u.field x) i) φ at h
  rw [hT] at h
  exact h.symm

lemma coordFunction_local {f : Fin 3 → Space → ℝ}
    (hf : ∀ i, LocallySquareIntegrable (f i)) :
    LocallySquareIntegrable (fun x => WithLp.toLp 2 (fun i => f i x) : Space → Space) := by
  intro K hK
  exact memLp_piLp_iff.mpr (fun i => hf i K hK)

lemma divFree_has_potential
    (H : CoordinateHomotopy WeakScalar) (hd : H.d = weakDerivative)
    (ha : ∀ i T, T ∈ localScalars → H.a i T ∈ localScalars)
    (hp : ∀ i T, T ∈ localScalars → H.p i T ∈ localScalars)
    (g : CurlLp) (hg : WeakDivZero g) :
    ∃ u : CurlField, u.curl = g := by
  have hl : LocallySquareIntegrable (⇑g) :=
    fun K _ => (Lp.memLp g).mono_measure Measure.restrict_le_self
  have hc : H.d 0 (scalarComponent g 0) + H.d 1 (scalarComponent g 1) +
      H.d 2 (scalarComponent g 2) = 0 := by
    rw [hd]
    funext φ
    change -weakPair (fun x => (g x) 0) (derivativeTest 0 φ) +
      -weakPair (fun x => (g x) 1) (derivativeTest 1 φ) +
      -weakPair (fun x => (g x) 2) (derivativeTest 2 φ) = 0
    have hgφ := hg φ
    simp only [Fin.sum_univ_three, ← derivativeTest_apply] at hgφ
    linarith
  obtain ⟨U, hU, hprim⟩ := H.primitive_two localScalars ha hp (scalarComponent g)
    (scalarComponent_mem hl) hc
  change ∀ i, ∃ f, LocallySquareIntegrable f ∧ ∀ φ : Test, U i φ = weakPair f φ at hU
  choose f hf hfp using hU
  let v : Space → Space := fun x => WithLp.toLp 2 (fun i => f i x)
  have hv : LocallySquareIntegrable v := coordFunction_local hf
  refine ⟨⟨v, g, hv, (hasWeakCurl_iff _ hv _).mpr ?_⟩, rfl⟩
  intro φ i
  have he := congrFun (hprim i) φ
  rw [hd] at he
  change -U (i + 2) (derivativeTest (i + 1) φ) - -U (i + 1) (derivativeTest (i + 2) φ) =
    weakPair (fun x => (g x) i) φ at he
  rw [hfp, hfp] at he
  change weakPair (fun x => (g x) i) φ =
    weakPair (f (i + 1)) (derivativeTest (i + 2) φ) -
    weakPair (f (i + 2)) (derivativeTest (i + 1) φ)
  linarith

noncomputable def axisSlice (i : Fin 3) (x : Space) (t : ℝ) : Space :=
  x + (t - x i) • direction i

lemma axisSlice_coord (i : Fin 3) (x : Space) (t : ℝ) : (axisSlice i x t) i = t := by
  change x i + (t - x i) * (direction i) i = t
  simp [direction, EuclideanSpace.single]

lemma axisSlice_self (i : Fin 3) (x : Space) : axisSlice i x (x i) = x := by
  simp [axisSlice]

lemma hasDerivAt_axisSlice (i : Fin 3) (x : Space) (t : ℝ) :
    HasDerivAt (axisSlice i x) (direction i) t := by
  have h := (((hasDerivAt_id t).sub_const (x i)).smul_const (direction i))
  unfold axisSlice
  simpa only [id_eq, one_smul] using h.const_add x

lemma hasDerivAt_test_axisSlice (i : Fin 3) (φ : Test) (x : Space) (t : ℝ) :
    HasDerivAt (fun s => φ (axisSlice i x s)) (derivativeTest i φ (axisSlice i x t)) t := by
  simp only [derivativeTest_apply, testPartial]
  exact ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_axisSlice i x t))

lemma test_axisSlice_boundedSupport (i : Fin 3) (φ : Test) :
    ∃ R : ℝ, ∀ x : Space, ∀ t : ℝ, R ≤ |t| → φ (axisSlice i x t) = 0 := by
  have hc : IsCompact ((coordinate i) '' tsupport (⇑φ)) :=
    φ.hasCompactSupport.image (coordinate i).continuous
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨R + 1, fun x t ht => ?_⟩
  by_contra h
  have ht' : t ∈ (coordinate i) '' tsupport (⇑φ) :=
    ⟨axisSlice i x t, subset_tsupport _ h, axisSlice_coord i x t⟩
  have hh := hR ht'
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hh
  linarith

noncomputable def axisTestPrimitive (i : Fin 3) (ρ : ℝ → ℝ) (φ : Test)
    (x : Space) : ℝ :=
  (∫ t in Ioi (x i), φ (axisSlice i x t)) -
    (∫ t in Ioi (x i), ρ t) * (∫ t, φ (axisSlice i x t))

lemma axisTestPrimitive_on_derivative (i : Fin 3) (ρ : ℝ → ℝ) (φ : Test) (x : Space) :
    axisTestPrimitive i ρ (derivativeTest i φ) x = -φ x := by
  obtain ⟨R₀, hR₀⟩ := test_axisSlice_boundedSupport i φ
  obtain ⟨R₁, hR₁⟩ := test_axisSlice_boundedSupport i (derivativeTest i φ)
  let R : ℝ := max (max R₀ R₁) |x i| + 1
  have hr₀ : R₀ < R := by
    have := le_trans (le_max_left R₀ R₁) (le_max_left (max R₀ R₁) |x i|)
    dsimp [R]
    linarith
  have hr₁ : R₁ < R := by
    have := le_trans (le_max_right R₀ R₁) (le_max_left (max R₀ R₁) |x i|)
    dsimp [R]
    linarith
  have hrx : |x i| < R := by
    have := le_max_right (max R₀ R₁) |x i|
    dsimp [R]
    linarith
  have hxR := (abs_lt.mp hrx).2.le
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg _) hrx
  let f : ℝ → ℝ := fun t => φ (axisSlice i x t)
  let df : ℝ → ℝ := fun t => derivativeTest i φ (axisSlice i x t)
  have hd (t) : HasDerivAt f (df t) t := hasDerivAt_test_axisSlice i φ x t
  have hc : Continuous df := (derivativeTest i φ).continuous.comp
    (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
  have hfr : f R = 0 := hR₀ _ _ (by simpa only [abs_of_pos hR] using hr₀.le)
  have hfl : f (-R) = 0 := hR₀ _ _ (by simpa only [abs_neg, abs_of_pos hR] using hr₀.le)
  have hdf_out (t : ℝ) (h : R ≤ |t|) : df t = 0 :=
    hR₁ _ _ (hr₁.le.trans h)
  have hfull : (∫ t, df t) = 0 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable (μ := volume) (-R) R)
    rw [hfr, hfl, sub_zero, intervalIntegral.integral_of_le (by linarith)] at he
    rw [← he]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hdf_out
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · exact (le_neg.mp ht).trans (neg_le_abs _)
    · exact ht.le.trans (le_abs_self _)
  have htail : (∫ t in Ioi (x i), df t) = -φ x := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable (μ := volume) (x i) R)
    rw [hfr, zero_sub, intervalIntegral.integral_of_le hxR] at he
    change (∫ t in Ioc (x i) R, df t) = -φ (axisSlice i x (x i)) at he
    rw [axisSlice_self] at he
    rw [← he, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases hxt : x i < t
    · by_cases ht : t ≤ R
      · simp [hxt, ht]
      · simp [hxt, ht, hdf_out t ((lt_of_not_ge ht).le.trans (le_abs_self _))]
    · simp [hxt]
  change (∫ t in Ioi (x i), df t) - (∫ t in Ioi (x i), ρ t) * (∫ t, df t) = _
  rw [htail, hfull, mul_zero, sub_zero]

lemma axisSlice_twice (i : Fin 3) (x : Space) (s t : ℝ) :
    axisSlice i (axisSlice i x s) t = axisSlice i x t := by
  unfold axisSlice at ⊢
  rw [show (x + (s - x i) • direction i) i = s from axisSlice_coord i x s]
  rw [add_assoc, ← add_smul]
  ring_nf

lemma axisTestPrimitive_compactSupport (i : Fin 3) (ρ : ℝ → ℝ)
    (hρ : HasCompactSupport ρ) (hρ₁ : (∫ t, ρ t) = 1) (φ : Test) :
    HasCompactSupport (axisTestPrimitive i ρ φ) := by
  obtain ⟨Rφ, hφ⟩ := test_axisSlice_boundedSupport i φ
  obtain ⟨Rρ, hRρ⟩ := hρ.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max (max Rφ Rρ) 0 + 1
  have hrφ : Rφ ≤ R := by
    have := le_trans (le_max_left Rφ Rρ) (le_max_left (max Rφ Rρ) 0)
    dsimp [R]
    linarith
  have hrρ : Rρ < R := by
    have := le_trans (le_max_right Rφ Rρ) (le_max_left (max Rφ Rρ) 0)
    dsimp [R]
    linarith
  have hpos : 0 < R := by
    have := le_max_right (max Rφ Rρ) (0 : ℝ)
    dsimp [R]
    linarith
  have hρ' (t : ℝ) (ht : R ≤ |t|) : ρ t = 0 := by
    by_contra ht'
    have h := hRρ (subset_tsupport _ ht')
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at h
    linarith
  have hφ' (x : Space) (t : ℝ) (ht : R ≤ |t|) : φ (axisSlice i x t) = 0 :=
    hφ x t (hrφ.trans ht)
  let K := (fun z : Space × ℝ => axisSlice i z.1 z.2) '' (tsupport (⇑φ) ×ˢ Icc (-R) R)
  have hc : IsCompact K :=
    (φ.hasCompactSupport.prod isCompact_Icc).image
      (continuous_fst.add ((continuous_snd.sub ((coordinate i).continuous.comp
        continuous_fst)).smul continuous_const))
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro x hx
  have hl : -R < x i := by
    by_contra! h
    have htail_g : (∫ t in Ioi (x i), φ (axisSlice i x t)) = ∫ t, φ (axisSlice i x t) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have ht' : t ≤ x i := le_of_not_gt ht
      exact hφ' x t ((by linarith : R ≤ -t).trans (neg_le_abs t))
    have htail_r : (∫ t in Ioi (x i), ρ t) = ∫ t, ρ t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have ht' : t ≤ x i := le_of_not_gt ht
      exact hρ' t ((by linarith : R ≤ -t).trans (neg_le_abs t))
    exact hx (by simp only [axisTestPrimitive, htail_g, htail_r, hρ₁, one_mul, sub_self])
  have hu : x i < R := by
    by_contra! h
    have htail : (∫ t in Ioi (x i), φ (axisSlice i x t)) = 0 := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_eq_zero_of_ae
      filter_upwards with t
      by_cases ht : x i < t
      · simp [ht, hφ' x t (h.trans (ht.le.trans (le_abs_self t)))]
      · simp [ht]
    have htailρ : (∫ t in Ioi (x i), ρ t) = 0 := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_eq_zero_of_ae
      filter_upwards with t
      by_cases ht : x i < t
      · simp [ht, hρ' t (h.trans (ht.le.trans (le_abs_self t)))]
      · simp [ht]
    exact hx (by simp only [axisTestPrimitive, htail, htailρ, zero_mul, sub_self])
  obtain ⟨t, ht⟩ : ∃ t, φ (axisSlice i x t) ≠ 0 := by
    by_contra! h
    exact hx (by simp [axisTestPrimitive, h])
  refine ⟨(axisSlice i x t, x i), ⟨subset_tsupport _ ht, ⟨hl.le, hu.le⟩⟩, ?_⟩
  change axisSlice i (axisSlice i x t) (x i) = x
  rw [axisSlice_twice, axisSlice_self]

lemma lineIntegral_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (c : E →L[ℝ] ℝ) (hc : c d = 1)
    (ν : Measure ℝ) (hν : ν ≤ volume) {f : E → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcf : HasCompactSupport f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∫ t, f (x + t • d) ∂ν) := by
  let m : ℝ → E := fun t => -(t • d)
  have hm : Continuous m := (continuous_id.smul continuous_const).neg
  let μ : Measure E := Measure.map m ν
  let : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    rw [Measure.map_apply hm.measurable hK.measurableSet]
    have hsub : m ⁻¹' K ⊆ (fun x => -c x) '' K := by
      intro t ht
      refine ⟨m t, ht, ?_⟩
      simp [m, hc]
    exact (hν _).trans_lt ((measure_mono hsub).trans_lt
      (hK.image c.continuous.neg).measure_lt_top)
  have h1 : LocallyIntegrable (fun _ : E => (1 : ℝ)) μ := locallyIntegrable_const 1
  have hconv := hcf.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) h1 hf
  convert hconv using 1
  funext x
  change (∫ t, f (x + t • d) ∂ν) = ∫ y, 1 * f (x - y) ∂(Measure.map m ν)
  have he : Continuous (fun y : E => (1 : ℝ) * f (x - y)) :=
    continuous_const.mul (hf.continuous.comp (continuous_const.sub continuous_id))
  rw [integral_map hm.measurable.aemeasurable he.aestronglyMeasurable]
  simp [m, sub_eq_add_neg]

lemma axisTestPrimitive_smooth (i : Fin 3) (ρ : ℝ → ℝ)
    (hρ : HasCompactSupport ρ) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ) (φ : Test) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (axisTestPrimitive i ρ φ) := by
  have hc : coordinate i (direction i) = 1 := by
    change (direction i) i = 1
    simp [direction, EuclideanSpace.single]
  have hF := lineIntegral_contDiff (direction i) (coordinate i) hc volume le_rfl
    φ.contDiff φ.hasCompactSupport
  have hA := lineIntegral_contDiff (direction i) (coordinate i) hc
    ((volume : Measure ℝ).restrict (Ioi 0)) Measure.restrict_le_self φ.contDiff φ.hasCompactSupport
  have hR := lineIntegral_contDiff (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) rfl
    ((volume : Measure ℝ).restrict (Ioi 0)) Measure.restrict_le_self hs hρ
  convert hA.sub ((hR.comp (coordinate i).contDiff).mul hF) using 1
  funext x
  unfold axisTestPrimitive
  have hφB (t : ℝ) : φ (axisSlice i x (t + x i)) = φ (x + t • direction i) := by
    simp [axisSlice]
  have h1 : (∫ t, φ (axisSlice i x t)) = ∫ t : ℝ, φ (x + t • direction i) := by
    simpa only [hφB] using (integral_add_right_eq_self (fun t => φ (axisSlice i x t)) (x i)).symm
  have htail (f : ℝ → ℝ) : (∫ t in Ioi (x i), f t) = ∫ t in Ioi 0, f (t + x i) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    rw [← integral_add_right_eq_self ((Ioi (x i)).indicator f) (x i)]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : 0 < t
    · have h' : x i < t + x i := by linarith
      simp [ht, h']
    · have h' : ¬ x i < t + x i := by linarith
      simp [ht, h']
  rw [htail (fun t => φ (axisSlice i x t)), htail ρ, h1]
  have he : coordinate i x = x i := rfl
  simp only [Function.comp_apply, hφB, he, smul_eq_mul, mul_one, add_comm (x i)]

lemma axisSlice_continuous (j : Fin 3) (x : Space) : Continuous (axisSlice j x) :=
  continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

lemma test_axisSlice_integrable (j : Fin 3) (x : Space) (φ : Test) (ν : Measure ℝ)
    (hν : ν ≤ volume) : Integrable (fun t => φ (axisSlice j x t)) ν := by
  obtain ⟨R, hR⟩ := test_axisSlice_boundedSupport j φ
  have hc : Continuous (fun t => φ (axisSlice j x t)) := φ.continuous.comp (axisSlice_continuous j x)
  have hs : HasCompactSupport (fun t => φ (axisSlice j x t)) := by
    have hsub : Function.support (fun t => φ (axisSlice j x t)) ⊆ Icc (-R) R := by
      intro t ht
      exact abs_le.mp (lt_of_not_ge (fun hh => ht (hR x t hh))).le
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  exact (hc.integrable_of_hasCompactSupport hs).mono_measure hν

lemma axisSlice_transverse (i j : Fin 3) (hij : i ≠ j) (x : Space) (s t : ℝ) :
    axisSlice j (x + s • direction i) t = axisSlice j x t + s • direction i := by
  have h0 : (direction i) j = 0 := by
    simp [direction, EuclideanSpace.single, Ne.symm hij]
  unfold axisSlice
  have hc : (x + s • direction i) j = x j := by
    change x j + s * (direction i) j = x j
    simp [h0]
  rw [hc, add_right_comm]

lemma sliceIntegral_hasDerivAt (i j : Fin 3) (hij : i ≠ j) (x : Space) (φ : Test)
    (ν : Measure ℝ) (hν : ν ≤ volume) :
    HasDerivAt (fun s : ℝ => ∫ t, φ (axisSlice j (x + s • direction i) t) ∂ν)
      (∫ t, derivativeTest i φ (axisSlice j x t) ∂ν) 0 := by
  let ψ := derivativeTest i φ
  let F (s t : ℝ) := φ (axisSlice j (x + s • direction i) t)
  let F' (s t : ℝ) := ψ (axisSlice j (x + s • direction i) t)
  obtain ⟨R, hR⟩ := test_axisSlice_boundedSupport j ψ
  have hB : Bornology.IsBounded (range (⇑ψ)) := by
    apply ((ψ.hasCompactSupport.image ψ.continuous).isBounded.union (Bornology.isBounded_singleton (x := (0 : ℝ)))).subset
    rintro y ⟨z, rfl⟩
    by_cases hz : ψ z = 0
    · exact Or.inr hz
    · exact Or.inl ⟨z, subset_tsupport _ hz, rfl⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  let bound := (Icc (-R) R).indicator (fun _ => C)
  have hbound : Integrable bound ν := by
    apply Integrable.mono_measure _ hν
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hF (s : ℝ) : AEStronglyMeasurable (F s) ν :=
    (φ.continuous.comp (axisSlice_continuous j _)).aestronglyMeasurable
  have hF' (s : ℝ) : AEStronglyMeasurable (F' s) ν :=
    (ψ.continuous.comp (axisSlice_continuous j _)).aestronglyMeasurable
  have h0 : Integrable (F 0) ν := test_axisSlice_integrable j _ φ ν hν
  have he : ∀ t, F' 0 t = ψ (axisSlice j x t) := by intro t; simp [F']
  have hh : (∫ t, derivativeTest i φ (axisSlice j x t) ∂ν) = ∫ t, F' 0 t ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => (he t).symm)
  rw [hh]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := bound)
    (Filter.Eventually.of_forall (fun _ => trivial)) (Filter.Eventually.of_forall hF) h0 (hF' 0)
    (Filter.Eventually.of_forall ?_) hbound (Filter.Eventually.of_forall ?_)).2
  · intro t s _
    by_cases ht : t ∈ Icc (-R) R
    · simpa only [bound, indicator_of_mem ht] using hC (F' s t) (mem_range_self _)
    · have hrt : R ≤ |t| := le_of_not_gt (fun hl => ht (abs_le.mp hl.le))
      simp only [F', hR _ _ hrt, norm_zero, bound, indicator_of_notMem ht, le_refl]
  · intro t s _
    simp only [F, F', axisSlice_transverse i j hij]
    have hd := ((hasDerivAt_id s).smul_const (direction i)).const_add (axisSlice j x t)
    have hh := ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd)
    simpa only [id_eq, one_smul, ψ, derivativeTest_apply, testPartial, direction, Function.comp_apply] using! hh

lemma axisTestPrimitive_transverse (i j : Fin 3) (hij : i ≠ j) (x : Space)
    (ρ : ℝ → ℝ) (φ : Test) :
    HasDerivAt (fun s : ℝ => axisTestPrimitive j ρ φ (x + s • direction i))
      (axisTestPrimitive j ρ (derivativeTest i φ) x) 0 := by
  have hj : ∀ s : ℝ, (x + s • direction i) j = x j := by
    intro s
    change x j + s * (direction i) j = x j
    simp [direction, EuclideanSpace.single, Ne.symm hij]
  simp only [axisTestPrimitive, hj]
  exact (sliceIntegral_hasDerivAt i j hij x φ (volume.restrict (Ioi (x j))) Measure.restrict_le_self).sub
    ((sliceIntegral_hasDerivAt i j hij x φ volume le_rfl).const_mul (∫ t in Ioi (x j), ρ t))

structure TestPrimitives where
  density : ℝ → ℝ
  compactDensity : HasCompactSupport density
  smoothDensity : ContDiff ℝ (↑(⊤ : ℕ∞)) density
  normalize : (∫ t, density t) = 1
  prim : Fin 3 → Test → Test
  prim_apply : ∀ i φ, ⇑(prim i φ) = axisTestPrimitive i density φ
  commute : ∀ i j, i ≠ j → ∀ φ,
    prim j (derivativeTest i φ) = derivativeTest i (prim j φ)

lemma TestPrimitives.prim_derivative (Q : TestPrimitives) (i : Fin 3) (φ : Test) :
    Q.prim i (derivativeTest i φ) = -φ := by
  ext x
  change ⇑(Q.prim i (derivativeTest i φ)) x = -φ x
  rw [Q.prim_apply, axisTestPrimitive_on_derivative]

noncomputable def TestPrimitives.antiderivative (Q : TestPrimitives) (i : Fin 3) :
    WeakScalar →ₗ[ℝ] WeakScalar where
  toFun T φ := -T (-Q.prim i φ)
  map_add' T U := by
    funext φ
    change -(T _ + U _) = -T _ + -U _
    ring
  map_smul' c T := by
    funext φ
    change -(c * T _) = c * -T _
    ring

noncomputable def TestPrimitives.homotopy (Q : TestPrimitives) : CoordinateHomotopy WeakScalar where
  d := weakDerivative
  a := Q.antiderivative
  p i := LinearMap.id - (Q.antiderivative i).comp (weakDerivative i)
  d_comm := weakDerivative_comm
  d_a i T := by
    funext φ
    change -(-T (-Q.prim i (derivativeTest i φ))) = T φ
    rw [Q.prim_derivative, neg_neg, neg_neg]
  a_d i T := by
    change _ = T - (T - _)
    rw [sub_sub_cancel]
    rfl
  d_a_comm i j hij T := by
    funext φ
    change -(-T (-Q.prim j (derivativeTest i φ))) =
      -(-T (derivativeTest i (-Q.prim j φ)))
    rw [Q.commute i j hij]
    have hn (ψ : Test) : derivativeTest i (-ψ) = -derivativeTest i ψ :=
      (TestFunction.lineDerivCLM ℝ (direction i)).map_neg ψ
    rw [hn]

lemma construct_testPrimitives : Nonempty TestPrimitives := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ρ := b.normed (volume : Measure ℝ)
  let Q (i : Fin 3) (φ : Test) : Test :=
    ⟨axisTestPrimitive i ρ φ,
      axisTestPrimitive_smooth i ρ b.hasCompactSupport_normed b.contDiff_normed φ,
      axisTestPrimitive_compactSupport i ρ b.hasCompactSupport_normed b.integral_normed φ,
      by simp⟩
  refine ⟨⟨ρ, b.hasCompactSupport_normed, b.contDiff_normed, b.integral_normed, Q,
    fun _ _ => rfl, ?_⟩⟩
  intro i j hij φ
  ext x
  change axisTestPrimitive j ρ (derivativeTest i φ) x = testPartial i (Q j φ) x
  unfold testPartial
  have hoff : (coordinate j) (direction i) = 0 := by
    change (direction i) j = 0
    simp [direction, EuclideanSpace.single, Ne.symm hij]
  have hd := axisTestPrimitive_transverse i j hij x ρ φ
  change HasDerivAt (fun s : ℝ => Q j φ (x + s • direction i)) _ 0 at hd
  have hv := ((hasDerivAt_id (0 : ℝ)).smul_const (direction i)).const_add x
  have hdF : HasFDerivAt (⇑(Q j φ)) (fderiv ℝ (⇑(Q j φ)) x)
      (x + (0 : ℝ) • direction i) := by
    simpa only [zero_smul, add_zero] using ((Q j φ).contDiff.differentiable (by simp) x).hasFDerivAt
  have hv' : HasDerivAt (fun s : ℝ => x + s • direction i) (direction i) 0 := by
    simpa only [id_eq, one_smul] using hv
  change _ = (fderiv ℝ (⇑(Q j φ)) x) (direction i)
  exact hd.unique (hdF.comp_hasDerivAt (0 : ℝ) hv')

abbrev AxisPlane := Fin 2 → ℝ

noncomputable def axisJoin (i : Fin 3) : (ℝ × AxisPlane) ≃ᵐ Space :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

lemma axisJoin_measurePreserving (i : Fin 3) :
    MeasurePreserving (axisJoin i)
      ((volume : Measure ℝ).prod (volume : Measure AxisPlane)) volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm

lemma axisJoin_apply (i : Fin 3) (p : ℝ × AxisPlane) :
    axisJoin i p = WithLp.toLp 2 (i.insertNth p.1 p.2) := rfl

lemma axisJoin_continuous (i : Fin 3) : Continuous (axisJoin i) := by
  change Continuous (fun p : ℝ × AxisPlane => axisJoin i p)
  simp only [axisJoin_apply]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
  · simpa only [Fin.insertNth_apply_same] using
      (continuous_fst : Continuous (Prod.fst : ℝ × AxisPlane → ℝ))
  · simp only [Fin.insertNth_apply_succAbove]
    change Continuous ((fun y : AxisPlane => y j) ∘ Prod.snd : ℝ × AxisPlane → ℝ)
    exact (continuous_apply j).comp continuous_snd

lemma axisJoin_coord (i : Fin 3) (p : ℝ × AxisPlane) : (axisJoin i p) i = p.1 := by
  change (@Fin.insertNth 2 (fun _ => ℝ) i p.1 p.2) i = p.1
  simp

lemma axisSlice_join (i : Fin 3) (p : ℝ × AxisPlane) (t : ℝ) :
    axisSlice i (axisJoin i p) t = axisJoin i (t, p.2) := by
  apply PiLp.ext
  intro j
  change (axisJoin i p) j + (t - (axisJoin i p) i) * (direction i) j =
    (axisJoin i (t, p.2)) j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp [axisJoin_coord, direction, EuclideanSpace.single]
  · have hk : i.succAbove k ≠ i := i.succAbove_ne k
    simp [axisJoin_apply, Fin.insertNth_apply_succAbove, direction, EuclideanSpace.single, hk]

lemma square_slice_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {k f : α → ℝ} (hk : Measurable k) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hK : ∀ t, ‖k t‖ ≤ C)
    (hfi : Integrable (fun t => f t ^ 2) μ) :
    (∫ t, k t * f t ∂μ) ^ 2 ≤ C ^ 2 * μ.real univ * (∫ t, f t ^ 2 ∂μ) := by
  have hklp : MemLp k 2 μ := MemLp.of_bound hk.aestronglyMeasurable C
    (Filter.Eventually.of_forall hK)
  have hflp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfi
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (by simpa using hklp) (by simpa using hflp)
  have hk2 : 0 ≤ ∫ t, k t ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hf2 : 0 ≤ ∫ t, f t ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hn := norm_integral_le_integral_norm (fun t => k t * f t) (μ := μ)
  norm_num [← Real.sqrt_eq_rpow, Real.norm_eq_abs] at hH
  simp only [norm_mul, Real.norm_eq_abs] at hn
  have h := pow_le_pow_left₀ (abs_nonneg _) (hn.trans hH) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hk2, Real.sq_sqrt hf2] at h
  have hkc : (∫ t, k t ^ 2 ∂μ) ≤ C ^ 2 * μ.real univ := calc
    (∫ t, k t ^ 2 ∂μ) ≤ ∫ _ : α, C ^ 2 ∂μ := by
      apply integral_mono hklp.integrable_sq (integrable_const _)
      intro t
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hK t) 2
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right hkc hf2)

noncomputable def axisKernel (i : Fin 3) (k : ℝ → ℝ → ℝ) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ t, k (x i) t * f (axisSlice i x t)

lemma axisKernel_join (i : Fin 3) (k : ℝ → ℝ → ℝ) (f : Space → ℝ) (p : ℝ × AxisPlane) :
    axisKernel i k f (axisJoin i p) = ∫ t, k p.1 t * f (axisJoin i (t, p.2)) := by
  simp only [axisKernel, axisJoin_coord, axisSlice_join]

lemma axisKernel_measurable (i : Fin 3) (k : ℝ → ℝ → ℝ) (f : Space → ℝ)
    (hk : Measurable (Function.uncurry k)) (hf : Measurable f) :
    Measurable (axisKernel i k f) := by
  have hm : Measurable (fun p : (ℝ × AxisPlane) × ℝ =>
      k p.1.1 p.2 * f (axisJoin i (p.2, p.1.2))) :=
    (hk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp ((axisJoin i).measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have he : axisKernel i k f = (fun p : ℝ × AxisPlane =>
      ∫ t, k p.1 t * f (axisJoin i (t, p.2))) ∘ (axisJoin i).symm := by
    funext x
    rw [Function.comp_apply, ← axisKernel_join, MeasurableEquiv.apply_symm_apply]
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.comp (axisJoin i).symm.measurable

lemma axisJoin_symm_continuous (i : Fin 3) : Continuous ((axisJoin i).symm) := by
  have he (x : Space) : (axisJoin i).symm x = (x i, fun j => x (i.succAbove j)) := rfl
  simp only [show ⇑(axisJoin i).symm = fun x : Space => (x i, fun j => x (i.succAbove j)) from funext he]
  exact (coordinate i).continuous.prodMk (continuous_pi fun j => (coordinate (i.succAbove j)).continuous)

lemma axisJoin_memLp_on_prod (i : Fin 3) {f : Space → ℝ} (hf : LocallySquareIntegrable f)
    {S : Set ℝ} {K : Set AxisPlane} (hS : IsCompact S) (hK : IsCompact K) :
    MemLp (fun p => f (axisJoin i p)) 2 ((volume.restrict S).prod (volume.restrict K)) := by
  have hp := (axisJoin_measurePreserving i).restrict_image_emb (axisJoin i).measurableEmbedding (S ×ˢ K)
  rw [Measure.prod_restrict] at ⊢
  exact (hf _ ((hS.prod hK).image (axisJoin_continuous i))).comp_measurePreserving hp

lemma axisKernel_locallySquareIntegrable (i : Fin 3) (k : ℝ → ℝ → ℝ) (f : Space → ℝ)
    (hk : Measurable (Function.uncurry k)) (hf : Measurable f) (hfl : LocallySquareIntegrable f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ s t, ‖k s t‖ ≤ C)
    (hsupport : ∀ R : ℝ, ∃ B : ℝ, ∀ s t : ℝ, s ∈ Icc (-R) R → t ∉ Icc (-B) B → k s t = 0) :
    LocallySquareIntegrable (axisKernel i k f) := by
  intro L hL
  let e := axisJoin i
  let N := e.symm '' L
  have hN : IsCompact N := hL.image (axisJoin_symm_continuous i)
  obtain ⟨R, hR⟩ := (hN.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨B, hB⟩ := hsupport R
  let S := Icc (-R) R
  let J := Icc (-B) B
  let K := Prod.snd '' N
  have hK : IsCompact K := hN.image continuous_snd
  let σ : Measure ℝ := volume.restrict S
  let β : Measure ℝ := volume.restrict J
  let ν : Measure AxisPlane := volume.restrict K
  letI : IsFiniteMeasure σ := ⟨by simpa [σ, S, Measure.restrict_apply] using isCompact_Icc.measure_lt_top⟩
  letI : IsFiniteMeasure β := ⟨by simpa [β, J, Measure.restrict_apply] using isCompact_Icc.measure_lt_top⟩
  let g (p : ℝ × AxisPlane) := f (e p)
  let v (p : ℝ × AxisPlane) := axisKernel i k f (e p)
  have hg : Measurable g := hf.comp e.measurable
  have hv : Measurable v := (axisKernel_measurable i k f hk hf).comp e.measurable
  have hg₂ : MemLp g 2 (β.prod ν) := axisJoin_memLp_on_prod i hfl isCompact_Icc hK
  have hslice : ∀ᵐ z ∂ν, Integrable (fun t => g (t, z) ^ 2) β := hg₂.integrable_sq.prod_left_ae
  have htube : MemLp v 2 (σ.prod ν) := by
    apply (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
    have hb : Integrable (fun p : ℝ × AxisPlane => C ^ 2 * β.real univ *
        (∫ t, g (t, p.2) ^ 2 ∂β)) (σ.prod ν) :=
      (hg₂.integrable_sq.integral_prod_right.const_mul _).comp_snd σ
    refine hb.mono' (hv.pow_const 2).aestronglyMeasurable ?_
    have hs : ∀ᵐ s ∂σ, s ∈ S := ae_restrict_mem measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs, Measure.quasiMeasurePreserving_snd.ae hslice]
      with p hp hp'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcut : v p = ∫ t, k p.1 t * g (t, p.2) ∂β := by
      change axisKernel i k f (axisJoin i p) = _
      rw [axisKernel_join]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [show k p.1 t = 0 from hB _ _ hp ht, zero_mul]
    rw [hcut]
    exact square_slice_bound (hk.comp (measurable_const.prodMk measurable_id))
      (hg.comp (measurable_id.prodMk measurable_const)) hC (hbound _) hp'
  have htubeL : MemLp (axisKernel i k f) 2 (volume.restrict (e '' (S ×ˢ K))) := by
    have hp := (axisJoin_measurePreserving i).restrict_image_emb e.measurableEmbedding (S ×ˢ K)
    have htube' : MemLp v 2 ((volume.prod volume).restrict (S ×ˢ K)) := by
      simpa only [σ, ν, Measure.prod_restrict] using htube
    have he := htube'.comp_measurePreserving (hp.symm e)
    exact he.ae_eq (Filter.Eventually.of_forall fun x => by simp [v, e])
  apply htubeL.mono_measure
  apply Measure.restrict_mono (fun x hx => ?_) le_rfl
  refine ⟨e.symm x, ⟨?_, ⟨e.symm x, ⟨x, hx, rfl⟩, rfl⟩⟩, e.apply_symm_apply x⟩
  apply abs_le.mp
  simpa only [Metric.mem_closedBall, Real.dist_0_eq_abs] using hR ⟨e.symm x, ⟨x, hx, rfl⟩, rfl⟩

lemma test_global_bound (φ : Test) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  have hB : Bornology.IsBounded (range (⇑φ)) := by
    apply ((φ.hasCompactSupport.image φ.continuous).isBounded.union (Bornology.isBounded_singleton (x := (0 : ℝ)))).subset
    rintro y ⟨z, rfl⟩
    by_cases hz : φ z = 0
    · exact Or.inr hz
    · exact Or.inl ⟨z, subset_tsupport _ hz, rfl⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  exact ⟨max 0 C, le_max_left _ _, fun x => (hC _ (mem_range_self x)).trans (le_max_right _ _)⟩

lemma axisKernel_adjoint (i : Fin 3) (k : ℝ → ℝ → ℝ) (f : Space → ℝ)
    (hk : Measurable (Function.uncurry k)) (hf : Measurable f) (hfl : LocallySquareIntegrable f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ s t, ‖k s t‖ ≤ C)
    (hsupport : ∀ R : ℝ, ∃ B : ℝ, ∀ s t : ℝ, s ∈ Icc (-R) R → t ∉ Icc (-B) B → k s t = 0)
    (φ ψ : Test) (hψ : ⇑ψ = axisKernel i (fun s t => k t s) (⇑φ)) :
    weakPair (axisKernel i k f) φ = weakPair f ψ := by
  let e := axisJoin i
  let N := e.symm '' tsupport (⇑φ)
  have hN : IsCompact N := φ.hasCompactSupport.image (axisJoin_symm_continuous i)
  obtain ⟨R, hR⟩ := (hN.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨B,hB⟩ := hsupport R
  let S := Icc (-R) R
  let J := Icc (-B) B
  let K := Prod.snd '' N
  have hK : IsCompact K := hN.image continuous_snd
  let σ : Measure ℝ := volume.restrict S
  let β : Measure ℝ := volume.restrict J
  let ν : Measure AxisPlane := volume.restrict K
  letI : IsFiniteMeasure σ := ⟨by simpa [σ, S, Measure.restrict_apply] using isCompact_Icc.measure_lt_top⟩
  letI : IsFiniteMeasure β := ⟨by simpa [β, J, Measure.restrict_apply] using isCompact_Icc.measure_lt_top⟩
  letI : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply, hK.measurableSet] using hK.measure_lt_top⟩
  let F (p : ℝ × AxisPlane) := f (e p)
  let G (p : ℝ × AxisPlane) := φ (e p)
  let L (p : ℝ × AxisPlane) := axisKernel i k f (e p) * G p
  let A (p : ℝ × AxisPlane) := F p * ψ (e p)
  have hG (p : ℝ × AxisPlane) (hp : G p ≠ 0) : p.1 ∈ S ∧ p.2 ∈ K := by
    have hpn : p ∈ N := ⟨e p, subset_tsupport _ hp, e.symm_apply_apply p⟩
    have hh := hR (show p.1 ∈ Prod.fst '' N from ⟨p, hpn, rfl⟩)
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hh
    exact ⟨abs_le.mp hh, ⟨p, hpn, rfl⟩⟩
  have hL0 (p : ℝ × AxisPlane) (hp : p ∉ S ×ˢ K) : L p = 0 := by
    have h : G p = 0 := not_not.mp fun h => hp (hG _ h)
    exact mul_eq_zero_of_right _ h
  have hA0 (p : ℝ × AxisPlane) (hp : p ∉ J ×ˢ K) : A p = 0 := by
    change F p * ψ (axisJoin i p) = 0
    rw [show ψ (axisJoin i p) = axisKernel i (fun s t => k t s) (⇑φ) (axisJoin i p) from congrFun hψ _,
      axisKernel_join]
    suffices h : (∫ s, k s p.1 * G (s,p.2)) = 0 by rw [h, mul_zero]
    apply integral_eq_zero_of_ae
    filter_upwards with s
    by_cases hs : G (s,p.2) = 0
    · simp [hs]
    · have hJ : p.1 ∉ J := fun hJ => hp ⟨hJ,(hG _ hs).2⟩
      simp [hB _ _ (hG _ hs).1 hJ]
  have hσ : σ.prod ν = ((volume : Measure ℝ).prod volume).restrict (S ×ˢ K) := Measure.prod_restrict _ _
  have hβ : β.prod ν = ((volume : Measure ℝ).prod volume).restrict (J ×ˢ K) := Measure.prod_restrict _ _
  have hmeas : Measurable F := hf.comp e.measurable
  have hLi : Integrable L (σ.prod ν) := by
    have hV := axisKernel_locallySquareIntegrable i k f hk hf hfl C hC hbound hsupport
    rw [hσ]
    have hi := product_integrable hV φ
    exact (((axisJoin_measurePreserving i).integrable_comp hi.aestronglyMeasurable).mpr hi).mono_measure
      Measure.restrict_le_self
  have hAi : Integrable A (β.prod ν) := by
    rw [hβ]
    have hi := product_integrable hfl ψ
    exact (((axisJoin_measurePreserving i).integrable_comp hi.aestronglyMeasurable).mpr hi).mono_measure
      Measure.restrict_le_self
  have hLa : weakPair (axisKernel i k f) φ = ∫ p, L p ∂σ.prod ν := by
    rw [hσ]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hL0]
    exact ((axisJoin_measurePreserving i).integral_comp e.measurableEmbedding _).symm
  have hAa : weakPair f ψ = ∫ p, A p ∂β.prod ν := by
    rw [hβ]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hA0]
    exact ((axisJoin_measurePreserving i).integral_comp e.measurableEmbedding _).symm
  have hFi : Integrable F (β.prod ν) := (axisJoin_memLp_on_prod i hfl isCompact_Icc hK).integrable (by norm_num)
  obtain ⟨D,hD,hDb⟩ := test_global_bound φ
  rw [hLa, hAa, integral_prod_symm L hLi, integral_prod_symm A hAi]
  apply integral_congr_ae
  filter_upwards [hFi.prod_left_ae] with z hz
  let H (s t : ℝ) := k s t * F (t,z) * G (s,z)
  have hH : Integrable (Function.uncurry H) (σ.prod β) := by
    refine ((hz.norm.const_mul (C * D)).comp_snd σ).mono' ?_ (Filter.Eventually.of_forall ?_)
    · have hFt : Measurable (fun p : ℝ × ℝ => F (p.2, z)) :=
        hmeas.comp (measurable_snd.prodMk measurable_const)
      have hGs : Measurable (fun p : ℝ × ℝ => G (p.1, z)) :=
        φ.continuous.measurable.comp (e.measurable.comp (measurable_fst.prodMk measurable_const))
      exact ((hk.mul hFt).mul hGs).aestronglyMeasurable
    · intro p
      change ‖k p.1 p.2 * F (p.2,z) * G (p.1,z)‖ ≤ C * D * ‖F (p.2,z)‖
      rw [norm_mul, norm_mul, mul_right_comm C D]
      gcongr
      exacts [hbound _ _, hDb _]
  calc
    (∫ s, L (s,z) ∂σ) = ∫ s, ∫ t, H s t ∂β ∂σ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
      change (axisKernel i k f (axisJoin i (s,z))) * G (s,z) = _
      rw [axisKernel_join, ← integral_mul_const]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      simp only [H, hB s t hs ht, zero_mul]
    _ = ∫ t, ∫ s, H s t ∂σ ∂β := integral_integral_swap hH
    _ = ∫ t, A (t,z) ∂β := by
      apply integral_congr_ae
      filter_upwards with t
      change _ = F (t,z) * ψ (axisJoin i (t,z))
      rw [show ψ (axisJoin i (t,z)) = axisKernel i (fun s t => k t s) (⇑φ) (axisJoin i (t,z))
        from congrFun hψ _, axisKernel_join, ← integral_const_mul]
      have hc : (∫ s, H s t ∂σ) = ∫ s, H s t := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro s hs
        have hs' : G (s,z) = 0 := not_not.mp fun h => hs (hG _ h).1
        change k s t * F (t,z) * G (s,z) = 0
        rw [hs', mul_zero]
      rw [hc]
      apply integral_congr_ae
      filter_upwards with s
      change k s t * F (t,z) * G (s,z) = F (t,z) * (k s t * G (s,z))
      ring

noncomputable def axisTail (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioi s, f t

lemma axisTail_hasDerivAt {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) (s : ℝ) :
    HasDerivAt (axisTail f) (-f s) s := by
  have he (t : ℝ) : axisTail f t = axisTail f s - ∫ x in s..t, f x := by
    have h' := intervalIntegral.integral_Ioi_sub_Ioi' (a := s) (b := t) hf.integrableOn hf.integrableOn
    unfold axisTail
    linarith only [h']
  rw [funext he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

noncomputable def primitiveKernel (ρ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (Ioi t).indicator (fun _ => 1) s - axisTail ρ t

lemma primitiveKernel_measurable (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hi : Integrable ρ) :
    Measurable (Function.uncurry (primitiveKernel ρ)) := by
  have htail : Continuous (axisTail ρ) :=
    (show Differentiable ℝ (axisTail ρ) from fun s => (axisTail_hasDerivAt hρ hi s).differentiableAt).continuous
  have he : Function.uncurry (primitiveKernel ρ) = (fun p : ℝ × ℝ =>
      {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ => 1) p - axisTail ρ p.2) := by
    funext p
    by_cases h : p.2 < p.1 <;> simp [Function.uncurry, primitiveKernel, h]
  rw [he]
  exact (measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst)).sub
    (htail.measurable.comp measurable_snd)

lemma primitiveKernel_bound (ρ : ℝ → ℝ) (hρ : Integrable ρ) (s t : ℝ) :
    ‖primitiveKernel ρ s t‖ ≤ 1 + ∫ u, ‖ρ u‖ := by
  have hi : ‖(Ioi t).indicator (fun _ : ℝ => (1 : ℝ)) s‖ ≤ 1 := by
    by_cases h : s ∈ Ioi t <;> simp [h]
  apply (norm_sub_le _ _).trans
  refine add_le_add hi ((norm_integral_le_integral_norm ρ).trans ?_)
  exact setIntegral_le_integral hρ.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)

lemma primitiveKernel_support (ρ : ℝ → ℝ) (hρ : HasCompactSupport ρ)
    (hρ₁ : ∫ t, ρ t = 1) (R : ℝ) :
    ∃ B : ℝ, ∀ s t : ℝ, s ∈ Icc (-R) R → t ∉ Icc (-B) B → primitiveKernel ρ s t = 0 := by
  obtain ⟨B,hB⟩ := hρ.isBounded.subset_closedBall (0 : ℝ)
  let C := max B R + 1
  have hC1 : B < C := (le_max_left _ _).trans_lt (lt_add_one _)
  have hC2 : R < C := (le_max_right _ _).trans_lt (lt_add_one _)
  have hout (u : ℝ) (hu : B < |u|) : ρ u = 0 := by
    by_contra h
    have hb := hB (subset_tsupport _ h)
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hb
    exact (not_lt_of_ge hb) hu
  refine ⟨C, fun s t hs ht => ?_⟩
  rcases not_and_or.mp ht with ht | ht
  · have ht' : t < -C := lt_of_not_ge ht
    have hts : t < s := by linarith [hs.1]
    have he : axisTail ρ t = 1 := by
      rw [axisTail, ← hρ₁]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      have hu' : u ≤ t := le_of_not_gt hu
      exact hout u ((show B < -u by linarith).trans_le (neg_le_abs _))
    simp [primitiveKernel, he, hts]
  · have ht' : C < t := lt_of_not_ge ht
    have hts : ¬ t < s := by linarith [hs.2]
    have he : axisTail ρ t = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      have hu' : t < u := hu
      exact hout u ((show B < u by linarith).trans_le (le_abs_self _))
    simp [primitiveKernel, he, hts]

lemma axisTestPrimitive_kernel (i : Fin 3) (ρ : ℝ → ℝ) (φ : Test) :
    axisTestPrimitive i ρ φ = axisKernel i (fun s t => primitiveKernel ρ t s) (⇑φ) := by
  funext x
  unfold axisKernel axisTestPrimitive
  simp only [primitiveKernel, sub_mul]
  rw [integral_sub, integral_const_mul, ← integral_indicator measurableSet_Ioi]
  · apply congrArg (fun y : ℝ => y - axisTail ρ (x i) * (∫ t, φ (axisSlice i x t)))
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : x i < t <;> simp [ht]
  · have h := test_axisSlice_integrable i x φ volume le_rfl
    have he : (fun t => ((Ioi (x i)).indicator (fun _ => (1 : ℝ)) t) * φ (axisSlice i x t)) =
        (Ioi (x i)).indicator (fun t => φ (axisSlice i x t)) := by
      funext t
      by_cases ht : x i < t <;> simp [ht]
    rw [he]
    exact h.indicator measurableSet_Ioi
  · exact (test_axisSlice_integrable i x φ volume le_rfl).const_mul _

lemma axisTestPrimitive_sameAxis (i : Fin 3) (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (hρi : Integrable ρ) (φ : Test) (x : Space) :
    HasDerivAt (fun s : ℝ => axisTestPrimitive i ρ φ (x + s • direction i))
      (-φ x + ρ (x i) * (∫ t, φ (axisSlice i x t))) 0 := by
  have hpoint (s : ℝ) : x + s • direction i = axisSlice i x (x i + s) := by
    unfold axisSlice
    rw [add_sub_cancel_left]
  have he (s : ℝ) : axisTestPrimitive i ρ φ (x + s • direction i) =
      axisTail (fun t => φ (axisSlice i x t)) (x i + s) - axisTail ρ (x i + s) *
        (∫ t, φ (axisSlice i x t)) := by
    rw [hpoint, axisTestPrimitive, axisSlice_coord]
    simp_rw [axisSlice_twice]
    rfl
  rw [funext he]
  have ha := axisTail_hasDerivAt (φ.continuous.comp (axisSlice_continuous i x))
    (test_axisSlice_integrable i x φ volume le_rfl) (x i)
  have hb := axisTail_hasDerivAt hρ hρi (x i)
  have hg := (hasDerivAt_id (0 : ℝ)).const_add (x i)
  have ha' := HasDerivAt.comp (0 : ℝ) (by simpa only [add_zero] using! ha)
    (show HasDerivAt (fun s : ℝ => x i + s) 1 0 from hg)
  have hb' := HasDerivAt.comp (0 : ℝ) (by simpa only [add_zero] using! hb)
    (show HasDerivAt (fun s : ℝ => x i + s) 1 0 from hg)
  have ha'' : HasDerivAt (fun s : ℝ => axisTail (fun t => φ (axisSlice i x t)) (x i + s)) (-φ x) 0 := by
    simpa only [Function.comp_apply, mul_one, axisSlice_self] using! ha'
  have hb'' : HasDerivAt (fun s : ℝ => axisTail ρ (x i + s)) (-ρ (x i)) 0 := by
    simpa only [Function.comp_apply, mul_one] using! hb'
  rw [← sub_neg_eq_add, ← neg_mul]
  exact ha''.sub (hb''.mul_const (∫ t, φ (axisSlice i x t)))

lemma testPrimitives_projection_kernel (Q : TestPrimitives) (i : Fin 3) (φ : Test) :
    ⇑(φ + derivativeTest i (Q.prim i φ)) = axisKernel i (fun s _ => Q.density s) (⇑φ) := by
  funext x
  have h := axisTestPrimitive_sameAxis i Q.density Q.smoothDensity.continuous
    (Q.smoothDensity.continuous.integrable_of_hasCompactSupport Q.compactDensity) φ x
  have h₁ : HasDerivAt (fun s : ℝ => Q.prim i φ (x + s • direction i))
      (-φ x + Q.density (x i) * (∫ t, φ (axisSlice i x t))) 0 := by
    simpa only [Q.prim_apply] using h
  have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (direction i)).const_add x
  have hdF : HasFDerivAt (⇑(Q.prim i φ)) (fderiv ℝ (⇑(Q.prim i φ)) x)
      (x + (0 : ℝ) • direction i) := by
    simpa only [zero_smul, add_zero] using ((Q.prim i φ).contDiff.differentiable (by simp) x).hasFDerivAt
  have h₂ := hdF.comp_hasDerivAt (0 : ℝ)
    (show HasDerivAt (fun s : ℝ => x + s • direction i) (direction i) 0 from by
      simpa only [id_eq, one_smul] using hd)
  have he : derivativeTest i (Q.prim i φ) x = -φ x + Q.density (x i) * (∫ t, φ (axisSlice i x t)) := by
    simpa only [derivativeTest_apply, testPartial, direction] using h₂.unique h₁
  change φ x + derivativeTest i (Q.prim i φ) x = _
  rw [he, axisKernel, integral_const_mul]
  ring

lemma localScalar_measurable_rep {f : Space → ℝ} (hf : LocallySquareIntegrable f) :
    ∃ g : Space → ℝ, Measurable g ∧ LocallySquareIntegrable g ∧ f =ᵐ[volume] g := by
  have hi : LocallyIntegrable f (volume : Measure Space) := locallyIntegrable_iff.mpr (fun K hK => by
    letI : IsFiniteMeasure ((volume : Measure Space).restrict K) :=
      ⟨by simpa [Measure.restrict_apply, hK.measurableSet] using hK.measure_lt_top⟩
    exact (hf K hK).integrable (by norm_num))
  let h := hi.aestronglyMeasurable
  exact ⟨h.mk f, h.measurable_mk,
    fun _ hK => (hf _ hK).ae_eq (ae_restrict_of_ae h.ae_eq_mk), h.ae_eq_mk⟩

lemma densityKernel_bound (ρ : ℝ → ℝ) (hc : Continuous ρ) (hs : HasCompactSupport ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, ‖(fun _ x => ρ x) s t‖ ≤ C := by
  have hB : Bornology.IsBounded (range ρ) := by
    apply ((hs.image hc).isBounded.union (Bornology.isBounded_singleton (x := (0 : ℝ)))).subset
    rintro y ⟨z, rfl⟩
    by_cases hz : ρ z = 0
    · exact Or.inr hz
    · exact Or.inl ⟨z, subset_tsupport _ hz, rfl⟩
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hB
  exact ⟨max 0 C, le_max_left _ _, fun _ t => (hC _ (mem_range_self t)).trans (le_max_right _ _)⟩

lemma densityKernel_support (ρ : ℝ → ℝ) (hρ : HasCompactSupport ρ) (R : ℝ) :
    ∃ B : ℝ, ∀ s t : ℝ, s ∈ Icc (-R) R → t ∉ Icc (-B) B → (fun _ x => ρ x) s t = 0 := by
  obtain ⟨B,hB⟩ := hρ.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨B, fun s t hs ht => ?_⟩
  by_contra ht'
  have he := hB (subset_tsupport _ ht')
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at he
  exact ht (abs_le.mp he)

lemma weakPair_neg_test (f : Space → ℝ) (φ : Test) :
    weakPair f ⇑(-φ) = -weakPair f φ := by
  change (∫ x, f x * (-φ x)) = _
  simp only [weakPair, mul_neg, integral_neg]

lemma weakPair_add_test {f : Space → ℝ} (hf : LocallySquareIntegrable f) (φ ψ : Test) :
    weakPair f ⇑(φ+ψ) = weakPair f φ + weakPair f ψ := by
  change (∫ x, f x * (φ x + ψ x)) = _
  simp only [weakPair, mul_add]
  exact integral_add (product_integrable hf φ) (product_integrable hf ψ)

lemma testPrimitives_preserve_localScalars (Q : TestPrimitives) :
    (∀ i T, T ∈ localScalars → Q.homotopy.a i T ∈ localScalars) ∧
    (∀ i T, T ∈ localScalars → Q.homotopy.p i T ∈ localScalars) := by
  set ρ := Q.density
  have hc : Continuous ρ := Q.smoothDensity.continuous
  have hi : Integrable ρ := hc.integrable_of_hasCompactSupport Q.compactDensity
  have hMeasRep (T : WeakScalar) (hT : T ∈ localScalars) :
      ∃ f : Space → ℝ, Measurable f ∧ LocallySquareIntegrable f ∧
        (∀ φ : Test, T φ = weakPair f φ) := by
    obtain ⟨g,hg,hTg⟩ := hT
    obtain ⟨f,hfm,hf,hgf⟩ := localScalar_measurable_rep hg
    exact ⟨f,hfm,hf,fun φ => (hTg φ).trans (weakPair_congr hgf φ)⟩
  constructor
  · intro i T hT
    obtain ⟨f,hfm,hf,hTf⟩ := hMeasRep T hT
    let k := primitiveKernel ρ
    have hk : Measurable (Function.uncurry k) := primitiveKernel_measurable ρ hc hi
    let C : ℝ := 1 + ∫ u, ‖ρ u‖
    have hC : 0 ≤ C := add_nonneg zero_le_one (integral_nonneg (fun _ => norm_nonneg _))
    have hb (s t : ℝ) : ‖k s t‖ ≤ C := primitiveKernel_bound ρ hi s t
    have hs := primitiveKernel_support ρ Q.compactDensity Q.normalize
    refine ⟨axisKernel i k f, axisKernel_locallySquareIntegrable i k f hk hfm hf C hC hb hs, ?_⟩
    intro φ
    change -T (-Q.prim i φ) = _
    rw [hTf, weakPair_neg_test, neg_neg]
    symm
    apply axisKernel_adjoint i k f hk hfm hf C hC hb hs φ (Q.prim i φ)
    exact (Q.prim_apply i φ).trans (axisTestPrimitive_kernel i ρ φ)
  · intro i T hT
    obtain ⟨f,hfm,hf,hTf⟩ := hMeasRep T hT
    let k : ℝ → ℝ → ℝ := fun _ t => ρ t
    have hk : Measurable (Function.uncurry k) := hc.measurable.comp measurable_snd
    obtain ⟨C,hC,hb⟩ := densityKernel_bound ρ hc Q.compactDensity
    have hs := densityKernel_support ρ Q.compactDensity
    refine ⟨axisKernel i k f, axisKernel_locallySquareIntegrable i k f hk hfm hf C hC hb hs, ?_⟩
    intro φ
    change T φ - (-(-T (derivativeTest i (-Q.prim i φ)))) = _
    simp only [hTf, neg_neg, show derivativeTest i (-Q.prim i φ) = -derivativeTest i (Q.prim i φ) from
        (TestFunction.lineDerivCLM ℝ (direction i)).map_neg _, weakPair_neg_test, sub_neg_eq_add,
      ← weakPair_add_test hf]
    symm
    apply axisKernel_adjoint i k f hk hfm hf C hC hb hs φ (φ + derivativeTest i (Q.prim i φ))
    exact testPrimitives_projection_kernel Q i φ

lemma weakCurlFree_gradient (u : CurlField) (h : u.curl = 0) :
    ∃ p, IsLocalSobolevGradient p u.field := by
  obtain ⟨Q⟩ := construct_testPrimitives
  exact curlFree_has_gradient Q.homotopy rfl (testPrimitives_preserve_localScalars Q).1
    (testPrimitives_preserve_localScalars Q).2 u h

lemma weakDivZero_vectorPotential (g : CurlLp) (h : WeakDivZero g) :
    ∃ u : CurlField, u.curl = g := by
  obtain ⟨Q⟩ := construct_testPrimitives
  exact divFree_has_potential Q.homotopy rfl (testPrimitives_preserve_localScalars Q).1
    (testPrimitives_preserve_localScalars Q).2 g h

lemma classOf_eq_iff_curl_eq (u v : CurlField) : classOf u = classOf v ↔ u.curl = v.curl := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_gradient_of_gradientCoset_eq (congrArg Subtype.val h)
    have hc : v.curl - u.curl = 0 :=
      curl_ext (subField v u).localField (subField v u).weakCurl (zero_curl_of_gradient hp)
    exact (sub_eq_zero.mp hc).symm
  · intro h
    obtain ⟨p, hp⟩ := weakCurlFree_gradient (subField v u) (sub_eq_zero.mpr h.symm)
    exact Subtype.ext (gradientCoset_eq_of_gradient hp)

noncomputable def representative (q : CurlQuotient) : CurlField :=
  Classical.choose q.property

lemma classOf_representative (q : CurlQuotient) :
    classOf (representative q) = q :=
  Subtype.ext (Classical.choose_spec q.property)

noncomputable def divergenceFunctional (φ : Test) : CurlLp →L[ℝ] ℝ :=
  ∑ i : Fin 3, innerSL ℝ (testVector i (derivativeTest i φ))

noncomputable def solenoidal : Submodule ℝ CurlLp :=
  ⨅ φ : Test, LinearMap.ker (divergenceFunctional φ).toLinearMap

lemma mem_solenoidal (g : CurlLp) : g ∈ solenoidal ↔ WeakDivZero g := by
  simp only [solenoidal, Submodule.mem_iInf, LinearMap.mem_ker, WeakDivZero]
  apply forall_congr'
  intro φ
  change divergenceFunctional φ g = 0 ↔ _
  unfold divergenceFunctional
  rw [sum_apply]
  have he : (∑ i : Fin 3, innerSL ℝ (testVector i (derivativeTest i φ)) g) =
      ∑ i : Fin 3, weakPair (fun x => (g x) i) (testPartial i φ) := by
    apply Finset.sum_congr rfl
    intro i hi
    change inner ℝ (testVector i (derivativeTest i φ)) g = _
    rw [real_inner_comm, ← weakPair_eq_inner, derivativeTest_apply]
  rw [he]

lemma solenoidal_closed : IsClosed (solenoidal : Set CurlLp) := by
  have heq : (solenoidal : Set CurlLp) =
      ⋂ φ : Test, (LinearMap.ker (divergenceFunctional φ).toLinearMap : Set CurlLp) := by
    ext g
    simp [solenoidal]
  rw [heq]
  exact isClosed_iInter fun φ => (divergenceFunctional φ).isClosed_ker

lemma curl_mem_solenoidal (u : CurlField) : u.curl ∈ solenoidal :=
  (mem_solenoidal _).mpr (hasWeakDivZero_of_curl u)

noncomputable def curlEquiv
    (hmem : ∀ u : CurlField, u.curl ∈ solenoidal)
    (hsep : ∀ u v : CurlField, classOf u = classOf v ↔ u.curl = v.curl) :
    CurlQuotient ≃ solenoidal := by
  let f (q : CurlQuotient) : solenoidal :=
    ⟨(representative q).curl, hmem (representative q)⟩
  have hf (u : CurlField) : f (classOf u) = ⟨u.curl, hmem u⟩ :=
    Subtype.ext ((hsep _ _).mp (classOf_representative (classOf u)))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q r h
    have hc : (representative q).curl = (representative r).curl :=
      congrArg Subtype.val h
    simpa only [classOf_representative] using (hsep _ _).mpr hc
  · intro g
    obtain ⟨u, hu⟩ := weakDivZero_vectorPotential g ((mem_solenoidal g).mp g.property)
    exact ⟨classOf u, (hf u).trans (Subtype.ext hu)⟩

lemma curlEquiv_apply
    (hmem : ∀ u : CurlField, u.curl ∈ solenoidal)
    (hsep : ∀ u v : CurlField, classOf u = classOf v ↔ u.curl = v.curl)
    (u : CurlField) : curlEquiv hmem hsep (classOf u) = ⟨u.curl, hmem u⟩ :=
  Subtype.ext ((hsep _ _).mp (classOf_representative (classOf u)))

end OMA.Mo386287

open OMA.Mo386287

theorem OMA.solution : type_of% @OMA.S_mo_386287.main := by
  let e := curlEquiv curl_mem_solenoidal classOf_eq_iff_curl_eq
  let : NormedAddCommGroup CurlQuotient := e.normedAddCommGroup
  let : NormedSpace ℝ CurlQuotient := e.normedSpace ℝ
  have : IsClosed (solenoidal : Set CurlLp) := solenoidal_closed
  have hei : Isometry e := isometry_iff_dist_eq.mpr (fun x y => rfl)
  have hc : CompleteSpace CurlQuotient :=
    (completeSpace_congr hei.isUniformEmbedding).mpr inferInstance
  refine ⟨e.normedAddCommGroup, e.normedSpace ℝ, hc, ?_, ?_, ?_, ?_⟩
  · have h : (0 : CurlQuotient) = classOf zeroField := by
      apply e.injective
      change e (e.symm 0) = e (classOf zeroField)
      rw [e.apply_symm_apply, curlEquiv_apply]
      rfl
    rw [h]
    rfl
  · intro u v
    have h : classOf u + classOf v = classOf (addField u v) := by
      apply e.injective
      change e (e.symm (e (classOf u) + e (classOf v))) = e (classOf (addField u v))
      rw [e.apply_symm_apply]
      simp only [e, curlEquiv_apply]
      rfl
    rw [h]
    rfl
  · intro c u
    have h : c • classOf u = classOf (smulField c u) := by
      apply e.injective
      change e (e.symm (c • e (classOf u))) = e (classOf (smulField c u))
      rw [e.apply_symm_apply]
      simp only [e, curlEquiv_apply]
      rfl
    rw [h]
    rfl
  · intro u
    change ‖e (classOf u)‖ = _
    rw [curlEquiv_apply]
    exact curlLp_norm u.curl
