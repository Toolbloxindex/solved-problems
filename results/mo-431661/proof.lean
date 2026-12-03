-- sprint: S65
import OMAStatements.S_mo_431661

open Filter Set Topology
open scoped BigOperators

universe u

namespace S65Local
open OMA.S_mo_431661

variable {E : Type u} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] [PosSMulMono ℝ E] [HasSolidNorm E]

abbrev D (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] := StrongDual ℝ F
abbrev DD (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] := D (D F)

def Positive (φ : D E) : Prop := ∀ x : E, 0 ≤ x → 0 ≤ φ x
def PositiveBi (ξ : DD E) : Prop := ∀ φ : D E, Positive φ → 0 ≤ ξ φ

theorem norm_pos_le (x : E) : ‖x ⊔ 0‖ ≤ ‖x‖ := by
  simpa using norm_sup_sub_sup_le_norm x (0 : E) 0

theorem norm_pos_add_le (x y : E) : ‖(x + y) ⊔ 0‖ ≤ ‖x ⊔ 0‖ + ‖y ⊔ 0‖ := by
  apply le_trans _ (norm_add_le _ _)
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (le_sup_right (a := x + y)),
    abs_of_nonneg (add_nonneg le_sup_right le_sup_right), sup_le_iff]
  exact ⟨add_le_add le_sup_left le_sup_left, add_nonneg le_sup_right le_sup_right⟩

theorem norm_pos_smul {a : ℝ} (ha : 0 < a) (x : E) :
    ‖(a • x) ⊔ 0‖ = a * ‖x ⊔ 0‖ := by
  have h := (OrderIso.smulRight (β := E) ha).map_sup x (0 : E)
  change a • (x ⊔ 0) = (a • x) ⊔ a • (0 : E) at h
  rw [smul_zero] at h
  rw [← h, norm_smul, Real.norm_of_nonneg ha.le]

/-- Split a functional on the diagonal into a positive majorant and a nonpositive remainder. -/
theorem exists_positive_majorant (φ : D E) {c : ℝ} (hc : 0 ≤ c)
    (hφ : ∀ x : E, 0 ≤ x → φ x ≤ c * ‖x‖) :
    ∃ ψ : D E, Positive ψ ∧ Positive (ψ - φ) ∧ ‖ψ‖ ≤ c := by
  let diag : E →ₗ[ℝ] E × E := (LinearMap.id : E →ₗ[ℝ] E).prod LinearMap.id
  let domain : Submodule ℝ (E × E) := LinearMap.range diag
  let part := (φ.toLinearMap.comp (LinearMap.fst ℝ E E)).toPMap domain
  let P (p : E × E) := c * ‖p.1 ⊔ 0‖ + ‖φ‖ * ‖(-p.2) ⊔ 0‖
  have Psmul (a : ℝ) (ha : 0 < a) (p : E × E) : P (a • p) = a * P p := by
    change c * ‖(a • p.1) ⊔ 0‖ + ‖φ‖ * ‖(-(a • p.2)) ⊔ 0‖ = _
    rw [← smul_neg, norm_pos_smul ha, norm_pos_smul ha]
    dsimp [P]
    ring
  have Padd (p q : E × E) : P (p + q) ≤ P p + P q := by
    change c * ‖(p.1 + q.1) ⊔ 0‖ + ‖φ‖ * ‖(-(p.2 + q.2)) ⊔ 0‖ ≤ _
    rw [neg_add]
    calc
      _ ≤ c * (‖p.1 ⊔ 0‖ + ‖q.1 ⊔ 0‖) +
           ‖φ‖ * (‖(-p.2) ⊔ 0‖ + ‖(-q.2) ⊔ 0‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_pos_add_le _ _) hc)
          (mul_le_mul_of_nonneg_left (norm_pos_add_le _ _) (norm_nonneg _))
      _ = _ := by dsimp [P]; ring
  have hp (p : part.domain) : part p ≤ P p := by
    obtain ⟨p, ⟨x, rfl⟩⟩ := p
    change φ x ≤ c * ‖x ⊔ 0‖ + ‖φ‖ * ‖(-x) ⊔ 0‖
    have he : x ⊔ 0 - (-x ⊔ 0) = x := posPart_sub_negPart x
    have h₁ := hφ (x ⊔ 0) le_sup_right
    have h₂ : -φ (-x ⊔ 0) ≤ ‖φ‖ * ‖-x ⊔ 0‖ := by
      exact (neg_le_abs _).trans (φ.le_opNorm _)
    have h₃ := congrArg φ he
    rw [map_sub] at h₃
    linarith
  obtain ⟨g, hg, hgb⟩ := exists_extension_of_le_sublinear part P Psmul Padd hp
  let ψ₀ : E →ₗ[ℝ] ℝ := g.comp (LinearMap.inl ℝ E E)
  have hu (x : E) : ψ₀ x ≤ c * ‖x ⊔ 0‖ := by
    simpa [ψ₀, P] using hgb (x, 0)
  have hb (x : E) : ‖ψ₀ x‖ ≤ c * ‖x‖ := by
    rw [Real.norm_eq_abs, abs_le]
    have hneg := (hu (-x)).trans (mul_le_mul_of_nonneg_left (norm_pos_le (-x)) hc)
    rw [map_neg, norm_neg] at hneg
    exact ⟨by linarith, (hu x).trans (mul_le_mul_of_nonneg_left (norm_pos_le x) hc)⟩
  let ψ := ψ₀.mkContinuous c hb
  refine ⟨ψ, ?_, ?_, LinearMap.mkContinuous_norm_le _ hc _⟩
  · intro x hx
    have h := hu (-x)
    rw [map_neg, sup_eq_right.mpr (neg_nonpos.mpr hx), norm_zero, mul_zero] at h
    change 0 ≤ ψ₀ x
    linarith
  · intro x hx
    have hd : g (x, x) = φ x := hg ⟨(x, x), ⟨x, rfl⟩⟩
    have hneg : g (0, x) ≤ 0 := by
      simpa [P, sup_eq_right.mpr (neg_nonpos.mpr hx)] using hgb (0, x)
    have hadd : g (x, x) = g (x, 0) + g (0, x) := by
      simpa using g.map_add (x, 0) (0, x)
    change 0 ≤ ψ₀ x - φ x
    change 0 ≤ g (x, 0) - φ x
    linarith

def Coord (ξ : DD E) : Set E :=
  {x | ‖x‖ ≤ ‖ξ‖ ∧ (PositiveBi ξ → 0 ≤ x)}

theorem coord_convex (ξ : DD E) : Convex ℝ (Coord ξ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(norm_add_le _ _).trans ?_, fun h => ?_⟩
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc
      _ ≤ a * ‖ξ‖ + b * ‖ξ‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = ‖ξ‖ := by rw [← add_mul, hab, one_mul]
  · exact add_nonneg (smul_nonneg ha (hx.2 h)) (smul_nonneg hb (hy.2 h))

theorem support_bound {ξ : DD E} {φ : D E} {r : ℝ}
    (h : ∀ x ∈ Coord ξ, φ x ≤ r) : ξ φ ≤ r := by
  have hr : 0 ≤ r := by simpa using h 0 ⟨by simp, fun _ => le_rfl⟩
  by_cases hξ : ξ = 0
  · simpa [hξ] using hr
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let c := r / ‖ξ‖
  have hc : 0 ≤ c := div_nonneg hr hn.le
  have hs (x : E) (hx : PositiveBi ξ → 0 ≤ x) : φ x ≤ c * ‖x‖ := by
    by_cases hz : x = 0
    · simp [hz]
    have hn' := norm_pos_iff.mpr hz
    let a := ‖ξ‖ / ‖x‖
    have ha : 0 < a := div_pos hn hn'
    have hax : a * ‖x‖ = ‖ξ‖ := div_mul_cancel₀ _ hn'.ne'
    have hh := h (a • x) ⟨by simp [norm_smul, Real.norm_of_nonneg ha.le, hax],
      fun hp => smul_nonneg ha.le (hx hp)⟩
    rw [map_smul, smul_eq_mul] at hh
    calc
      φ x = (a * φ x) / a := by field_simp
      _ ≤ r / a := div_le_div_of_nonneg_right hh ha.le
      _ = c * ‖x‖ := by dsimp [a, c]; field_simp
  have hcut : c * ‖ξ‖ = r := div_mul_cancel₀ _ hn.ne'
  by_cases hp : PositiveBi ξ
  · obtain ⟨ψ, _, hψ, hnorm⟩ := exists_positive_majorant φ hc (fun x hx => hs x fun _ => hx)
    have hle := hp (ψ - φ) hψ
    rw [map_sub] at hle
    calc
      ξ φ ≤ ξ ψ := by linarith
      _ ≤ ‖ξ (ψ)‖ := le_abs_self _
      _ ≤ ‖ξ‖ * ‖ψ‖ := ξ.le_opNorm ψ
      _ ≤ r := by simpa [mul_comm ‖ξ‖ c, hcut] using
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg ξ)
  · have hnorm : ‖φ‖ ≤ c := by
      apply ContinuousLinearMap.opNorm_le_bound _ hc
      intro x
      rw [Real.norm_eq_abs, abs_le]
      have h' := hs (-x) (fun h => (hp h).elim)
      rw [map_neg, norm_neg] at h'
      exact ⟨by linarith, hs x (fun h => (hp h).elim)⟩
    calc
      ξ φ ≤ ‖ξ φ‖ := le_abs_self _
      _ ≤ ‖ξ‖ * ‖φ‖ := ξ.le_opNorm φ
      _ ≤ r := by simpa [mul_comm ‖ξ‖ c, hcut] using
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg ξ)

theorem exists_in_coord_above {ξ : DD E} {φ : D E} {r : ℝ} (h : r < ξ φ) :
    ∃ x ∈ Coord ξ, r < φ x := by
  by_contra! h'
  exact h.not_ge (support_bound h')

section Batch

variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]

def admissible (E : Type u) [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E] :
    Set (DD E → E) := {f | ∀ ξ, f ξ ∈ Coord ξ}

theorem admissible_convex : Convex ℝ (admissible E) := by
  intro f hf g hg a b ha hb hab ξ
  exact coord_convex ξ (hf ξ) (hg ξ) ha hb hab

/-- The expected values for a finite collection of coordinates lie in the norm closure
of the image of the admissible assignments, by convex separation. -/
theorem finite_batch_closure (F : Finset (DD E)) (A : DD E → E →L[ℝ] G) (b : G)
    (h : ∀ ψ : D G, (∑ ξ ∈ F, ξ (ψ.comp (A ξ))) = ψ b) :
    b ∈ closure ((fun f : DD E → E => ∑ ξ ∈ F, A ξ (f ξ)) '' admissible E) := by
  classical
  let L : (DD E → E) →ₗ[ℝ] G :=
    ∑ ξ ∈ F, (A ξ).toLinearMap.comp (LinearMap.proj ξ)
  have he (f : DD E → E) : L f = ∑ ξ ∈ F, A ξ (f ξ) := by
    simp [L, LinearMap.sum_apply]
  change b ∈ closure ((fun f : DD E → E => ∑ ξ ∈ F, A ξ (f ξ)) '' admissible E)
  simp_rw [← he]
  by_contra hm
  obtain ⟨ψ, r, hsep, hr⟩ :=
    geometric_hahn_banach_closed_point ((admissible_convex.linear_image L).closure)
      isClosed_closure hm
  change r < ψ b at hr
  let δ : ℝ := (ψ b - r) / ((F.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
  have hf (ξ : DD E) : ∃ x ∈ Coord ξ, ξ (ψ.comp (A ξ)) - δ < ψ (A ξ x) :=
    exists_in_coord_above (sub_lt_self _ hδ)
  choose f hfa hfb using hf
  have hb : ψ (L f) < r := hsep _ (subset_closure ⟨f, hfa, rfl⟩)
  have hs : (∑ ξ ∈ F, (ξ (ψ.comp (A ξ)) - δ)) ≤ ∑ ξ ∈ F, ψ (A ξ (f ξ)) :=
    Finset.sum_le_sum fun ξ _ => (hfb ξ).le
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul, ← map_sum, ← he] at hs
  have hδ' : ((F.card : ℝ) + 1) * δ = ψ b - r := by
    dsimp [δ]
    field_simp
  nlinarith

end Batch

abbrev Output (E : Type u) := E × ℝ

structure Test (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : DD E →₀ (E →L[ℝ] Output E)
  b : Output E
  correct : ∀ ψ : D (Output E), A.sum (fun ξ a => ξ (ψ.comp a)) = ψ b

def Test.apply (t : Test E) (f : DD E → E) := t.A.sum (fun ξ a => a (f ξ))

theorem approx_tests (S : Finset (Test E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ admissible E, ∀ t ∈ S, ‖t.apply f - t.b‖ < ε := by
  classical
  let F : Finset (DD E) := S.biUnion fun t => t.A.support
  let G := {t // t ∈ S} → Output E
  let A (ξ : DD E) : E →L[ℝ] G := ContinuousLinearMap.pi fun t => t.1.A ξ
  let b : G := fun t => t.1.b
  have hs (t : {t // t ∈ S}) : t.1.A.support ⊆ F :=
    fun ξ hξ => Finset.mem_biUnion.mpr ⟨t.1, t.2, hξ⟩
  have hsum (t : {t // t ∈ S}) (f : DD E → E) :
      (∑ ξ ∈ F, A ξ (f ξ)) t = t.1.apply f := by
    rw [Finset.sum_apply]
    apply (Finset.sum_subset (hs t) _).symm
    intro ξ _ hξ
    change t.1.A ξ (f ξ) = 0
    rw [Finsupp.notMem_support_iff.mp hξ]
    rfl
  have hb : b ∈ closure ((fun f : DD E → E => ∑ ξ ∈ F, A ξ (f ξ)) '' admissible E) := by
    apply finite_batch_closure
    intro ψ
    let ψt (t : {t // t ∈ S}) : D (Output E) :=
      ψ.comp (ContinuousLinearMap.single ℝ (fun _ : {t // t ∈ S} => Output E) t)
    have decompose (y : G) : (∑ t : {t // t ∈ S}, ψt t (y t)) = ψ y := by
      change (∑ t : {t // t ∈ S}, ψ (Pi.single t (y t))) = ψ y
      rw [← map_sum]
      apply congrArg ψ
      funext t
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single t (fun j _ hj => Pi.single_eq_of_ne hj.symm _) (by simp),
        Pi.single_eq_same]
    have hcomp (ξ : DD E) : (∑ t : {t // t ∈ S}, (ψt t).comp (t.1.A ξ)) = ψ.comp (A ξ) := by
      ext x
      simpa only [sum_apply, ContinuousLinearMap.comp_apply] using
        (show (∑ t : {t // t ∈ S}, ψt t (t.1.A ξ x)) = ψ (A ξ x) from decompose (A ξ x))
    simp_rw [← hcomp, map_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t : {t // t ∈ S}, t.1.A.sum (fun ξ a => ξ ((ψt t).comp a)) := by
        apply Finset.sum_congr rfl
        intro t _
        apply (Finset.sum_subset (hs t) _).symm
        intro ξ _ hξ
        rw [Finsupp.notMem_support_iff.mp hξ, ContinuousLinearMap.comp_zero, map_zero]
      _ = ψ b := by simp_rw [Test.correct]; exact decompose b
  obtain ⟨_, ⟨f, hf, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hb ε hε
  refine ⟨f, hf, fun t ht => ?_⟩
  let ti : {t // t ∈ S} := ⟨t, ht⟩
  rw [dist_comm, dist_eq_norm] at hdist
  have hcoord := norm_le_pi_norm ((∑ ξ ∈ F, A ξ (f ξ)) - b) ti
  change ‖(∑ ξ ∈ F, A ξ (f ξ)) ti - t.b‖ ≤ _ at hcoord
  rw [hsum] at hcoord
  exact hcoord.trans_lt hdist

section Tests

def act (f : DD E → E) (a : DD E →₀ (E →L[ℝ] Output E)) : Output E :=
  a.sum (fun ξ m => m (f ξ))

noncomputable def bidAct (φ : D (Output E)) (a : DD E →₀ (E →L[ℝ] Output E)) : ℝ :=
  a.sum (fun ξ m => ξ (φ.comp m))

@[simp] theorem act_add (f : DD E → E) (a b : DD E →₀ (E →L[ℝ] Output E)) :
    act f (a + b) = act f a + act f b := by
  apply Finsupp.sum_add_index'
  · simp
  · simp

@[simp] theorem bidAct_add (φ : D (Output E)) (a b : DD E →₀ (E →L[ℝ] Output E)) :
    bidAct φ (a + b) = bidAct φ a + bidAct φ b := by
  apply Finsupp.sum_add_index'
  · simp
  · simp [ContinuousLinearMap.comp_add]

@[simp] theorem act_single (f : DD E → E) (ξ : DD E) (m : E →L[ℝ] Output E) :
    act f (Finsupp.single ξ m) = m (f ξ) := by
  classical
  exact Finsupp.sum_single_index (by simp)

@[simp] theorem bidAct_single (φ : D (Output E)) (ξ : DD E) (m : E →L[ℝ] Output E) :
    bidAct φ (Finsupp.single ξ m) = ξ (φ.comp m) := by
  classical
  exact Finsupp.sum_single_index (by simp)

noncomputable def addTest (ξ η : DD E) : Test E := by
  classical
  let L : E →L[ℝ] Output E := ContinuousLinearMap.inl ℝ E ℝ
  refine ⟨Finsupp.single (ξ + η) L + Finsupp.single ξ (-L) + Finsupp.single η (-L), 0, ?_⟩
  intro φ
  change bidAct φ _ = _
  rw [bidAct_add, bidAct_add, bidAct_single, bidAct_single, bidAct_single]
  simp [ContinuousLinearMap.comp_neg]

noncomputable def smulTest (a : ℝ) (ξ : DD E) : Test E := by
  classical
  let L : E →L[ℝ] Output E := ContinuousLinearMap.inl ℝ E ℝ
  refine ⟨Finsupp.single (a • ξ) L + Finsupp.single ξ ((-a) • L), 0, ?_⟩
  intro φ
  change bidAct φ _ = _
  simp [ContinuousLinearMap.comp_smulₛₗ]

noncomputable def diagTest (x : E) : Test E := by
  classical
  let L : E →L[ℝ] Output E := ContinuousLinearMap.inl ℝ E ℝ
  refine ⟨Finsupp.single (NormedSpace.inclusionInDoubleDual ℝ E x) L, (x, 0), ?_⟩
  intro φ
  change bidAct φ _ = _
  simp [L]

noncomputable def evalTest (ξ : DD E) (φ : D E) : Test E := by
  classical
  let L : ℝ →L[ℝ] Output E := ContinuousLinearMap.inr ℝ E ℝ
  refine ⟨Finsupp.single ξ (L.comp φ), (0, ξ φ), ?_⟩
  intro ψ
  change bidAct ψ _ = _
  rw [bidAct_single]
  let a := ψ (0, 1)
  have he (r : ℝ) : ψ (L r) = a * r := by
    change ψ (0, r) = a * r
    have h : (0, r) = r • ((0, 1) : Output E) := by simp
    rw [h, map_smul, smul_eq_mul, mul_comm]
  have hcomp : ψ.comp (L.comp φ) = a • φ := by
    ext x
    exact he (φ x)
  rw [hcomp, map_smul]
  exact (he (ξ φ)).symm

@[simp] theorem addTest_apply (f : DD E → E) (ξ η : DD E) :
    (addTest ξ η).apply f - (addTest ξ η).b = (f (ξ + η) - (f ξ + f η), 0) := by
  let L : E →L[ℝ] Output E := ContinuousLinearMap.inl ℝ E ℝ
  change act f (Finsupp.single (ξ + η) L + Finsupp.single ξ (-L) +
    Finsupp.single η (-L)) - 0 = _
  rw [act_add, act_add, act_single, act_single, act_single]
  simp [L, sub_eq_add_neg]
  abel

@[simp] theorem smulTest_apply (f : DD E → E) (a : ℝ) (ξ : DD E) :
    (smulTest a ξ).apply f - (smulTest a ξ).b = (f (a • ξ) - a • f ξ, 0) := by
  change act f _ - _ = _
  simp [smulTest, sub_eq_add_neg]

@[simp] theorem diagTest_apply (f : DD E → E) (x : E) :
    (diagTest x).apply f - (diagTest x).b =
      (f (NormedSpace.inclusionInDoubleDual ℝ E x) - x, 0) := by
  change act f _ - _ = _
  simp [diagTest]

@[simp] theorem evalTest_apply (f : DD E → E) (ξ : DD E) (φ : D E) :
    (evalTest ξ φ).apply f - (evalTest ξ φ).b = (0, φ (f ξ) - ξ φ) := by
  change act f _ - _ = _
  simp [evalTest]

end Tests

section Assemble

variable {I : Type u} (U : Ultrafilter I)

abbrev Vanishes {G : Type*} [TopologicalSpace G] [Zero G] (f : I → G) :=
  Tendsto f (U : Filter I) (𝓝 0)

theorem vanishes_add (F G : I → E) (hF : Vanishes U F) (hG : Vanishes U G) :
    Vanishes U (fun i => F i + G i) := by
  simpa only [zero_add] using hF.add hG

theorem vanishes_smul (a : ℝ) (F : I → E) (hF : Vanishes U F) :
    Vanishes U (fun i => a • F i) := by
  simpa only [smul_zero] using hF.const_smul a

theorem class_eq_iff (f g : BoundedFamily I E) :
    classOf U f = classOf U g ↔ Vanishes U (fun i => f i - g i) := by
  let R (f g : BoundedFamily I E) := NormNull U (f - g)
  have he (f g : BoundedFamily I E) : R f g ↔ Vanishes U (fun i => f i - g i) := by
    change Tendsto (fun i => ‖(f - g) i‖) (U : Filter I) (𝓝 0) ↔ _
    exact tendsto_zero_iff_norm_tendsto_zero.symm
  have hr : Equivalence R := by
    refine ⟨?_, ?_, ?_⟩
    · intro f
      apply (he _ _).mpr
      simp only [sub_self]
      exact tendsto_const_nhds
    · intro f g h
      have hh := ((he _ _).mp h).neg
      apply (he _ _).mpr
      simpa only [neg_sub, neg_zero] using hh
    · intro f g k h₁ h₂
      apply (he _ _).mpr
      simpa only [sub_add_sub_cancel] using
        vanishes_add U _ _ ((he _ _).mp h₁) ((he _ _).mp h₂)
  let s : Setoid (BoundedFamily I E) := ⟨R, hr⟩
  have heq : classOf U f = classOf U g ↔ R f g :=
    ⟨fun h => Quotient.exact (s := s) h, Quot.sound⟩
  exact heq.trans (he f g)

theorem vanishes_eval {F G : BoundedFamily I E} (φ : D E) {r : ℝ}
    (h : Vanishes U (fun i => F i - G i))
    (hF : Tendsto (fun i => φ (F i)) (U : Filter I) (𝓝 r)) :
    Tendsto (fun i => φ (G i)) (U : Filter I) (𝓝 r) := by
  have hh : Tendsto (fun i => φ (F i) - φ (G i)) (U : Filter I) (𝓝 0) := by
    simpa only [Function.comp_def, map_sub, map_zero] using
      (φ.continuous.tendsto 0).comp h
  simpa only [sub_zero, sub_sub_cancel] using hF.sub hh

theorem positive_mono (φ : D E) (hφ : Positive φ) : Monotone φ := by
  intro x y hxy
  have h := hφ (y - x) (sub_nonneg.mpr hxy)
  rw [map_sub] at h
  exact sub_nonneg.mp h

theorem positive_test_bound (φ : D E) (hφ : Positive φ) (x y : E) :
    φ x - φ y ≤ ‖φ‖ * ‖(x - y) ⊔ 0‖ := by
  rw [← map_sub]
  exact ((positive_mono φ hφ) le_sup_left).trans
    ((le_abs_self _).trans (φ.le_opNorm _))

theorem embedding_from_coordinates
    (F : DD E → BoundedFamily I E)
    (hdiag : ∀ x : E, Vanishes U (fun i => F (NormedSpace.inclusionInDoubleDual ℝ E x) i - x))
    (hadd : ∀ ξ η, Vanishes U (fun i => F (ξ + η) i - (F ξ i + F η i)))
    (hsmul : ∀ (a : ℝ) ξ, Vanishes U (fun i => F (a • ξ) i - a • F ξ i))
    (heval : ∀ ξ (φ : D E), Tendsto (fun i => φ (F ξ i)) (U : Filter I) (𝓝 (ξ φ)))
    (hpos : ∀ ξ, PositiveBi ξ → ∀ i, 0 ≤ F ξ i)
    (hbound : ∀ ξ i, ‖F ξ i‖ ≤ ‖ξ‖) :
    ∃ j : DD E → Ultrapower U E,
      (∀ x : E, j (NormedSpace.inclusionInDoubleDual ℝ E x) = diagonal U x) ∧
      (∀ ξ η (f g : BoundedFamily I E),
        (j ξ = classOf U f ∧ j η = classOf U g → j (ξ + η) = classOf U (f + g))) ∧
      (∀ (a : ℝ) ξ (f : BoundedFamily I E),
        (j ξ = classOf U f → j (a • ξ) = classOf U (a • f))) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ,
        ∃ r : ℝ, HasUltrapowerNorm U (j ξ) r ∧ c * ‖ξ‖ ≤ r ∧ r ≤ C * ‖ξ‖) ∧
      (∀ ξ η, (UltrapowerLE U (j ξ) (j η) ↔ BidualLE ξ η)) := by
  refine ⟨fun ξ => classOf U (F ξ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (class_eq_iff U _ _).mpr (hdiag x)
  · intro ξ η f g ⟨hf, hg⟩
    have ha := (class_eq_iff U _ _).mp hf
    have hb := (class_eq_iff U _ _).mp hg
    apply (class_eq_iff U _ _).mpr
    have h := vanishes_add U _ _ (hadd ξ η) (vanishes_add U _ _ ha hb)
    convert h using 1
    funext i
    change F (ξ + η) i - (f i + g i) =
      F (ξ + η) i - (F ξ i + F η i) + (F ξ i - f i + (F η i - g i))
    abel
  · intro a ξ f hf
    have ha := (class_eq_iff U _ _).mp hf
    apply (class_eq_iff U _ _).mpr
    have h := vanishes_add U _ _ (hsmul a ξ) (vanishes_smul U a _ ha)
    convert h using 1
    funext i
    change F (a • ξ) i - a • f i =
      F (a • ξ) i - a • F ξ i + a • (F ξ i - f i)
    rw [smul_sub, sub_add_sub_cancel]
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun ξ => ?_⟩
    let V := U.map (fun i => ‖F ξ i‖)
    have hm : Icc (0 : ℝ) ‖ξ‖ ∈ V :=
      show ∀ᶠ i in (U : Filter I), ‖F ξ i‖ ∈ Icc 0 ‖ξ‖ from
        Eventually.of_forall fun i => ⟨norm_nonneg _, hbound ξ i⟩
    obtain ⟨r, hr, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' V hm
    have ht' : Tendsto (fun i => ‖F ξ i‖) (U : Filter I) (𝓝 r) := ht
    refine ⟨r, ⟨F ξ, rfl, ht'⟩, ?_, by simpa using hr.2⟩
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ hr.1
    intro φ
    apply le_of_tendsto_of_tendsto' (heval ξ φ).norm
      (by simpa only [mul_comm] using (tendsto_const_nhds (x := ‖φ‖)).mul ht')
    intro i
    exact φ.le_opNorm _
  · intro ξ η
    constructor
    · rintro ⟨f, g, hf, hg, hz⟩ φ hφ
      have hF := vanishes_eval U φ ((class_eq_iff U _ _).mp hf) (heval ξ φ)
      have hG := vanishes_eval U φ ((class_eq_iff U _ _).mp hg) (heval η φ)
      have h0 : Tendsto (fun i => ‖φ‖ * ‖(f i - g i) ⊔ 0‖) (U : Filter I) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := ‖φ‖)).mul hz
      have hle := le_of_tendsto_of_tendsto' (hF.sub hG) h0
        (fun i => positive_test_bound φ hφ (f i) (g i))
      linarith
    · intro h
      let ζ := η - ξ
      have hζ : PositiveBi ζ := fun φ hφ => by simpa [ζ] using sub_nonneg.mpr (h φ hφ)
      have hadd' : Vanishes U (fun i => F η i - (F ζ i + F ξ i)) := by
        simpa only [show ζ + ξ = η by simp [ζ]] using hadd ζ ξ
      refine ⟨F ξ, F η, rfl, rfl, ?_⟩
      apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp hadd')
      intro i
      have hp : (-F ζ i) ⊔ 0 = 0 := sup_eq_right.mpr (neg_nonpos.mpr (hpos ζ hζ i))
      have hb := norm_sup_sub_sup_le_norm (F ξ i - F η i) (-F ζ i) 0
      rw [hp, sub_zero, show F ξ i - F η i - -F ζ i =
        -(F η i - (F ζ i + F ξ i)) by abel, norm_neg] at hb
      exact hb

end Assemble

theorem solution : type_of% @OMA.S_mo_431661.main := by
  intro E _ _ _ _ _ _ _
  classical
  let I := Finset (Test E) × ℕ
  let U : Ultrafilter I := Ultrafilter.of (atTop : Filter I)
  have ul : (U : Filter I) ≤ atTop := Ultrafilter.of_le _
  have unon (i : I) : ({i} : Set I) ∉ (U : Filter I) := by
    intro hi
    have hu : ∀ᶠ j in (U : Filter I), ((∅, i.2 + 1) : I) ≤ j :=
      ul (eventually_ge_atTop _)
    have hi' : ∀ᶠ j in (U : Filter I), j ∈ ({i} : Set I) := hi
    obtain ⟨j, hj, hj'⟩ := (hi'.and hu).exists
    have he : j = i := hj
    subst j
    exact (Nat.not_succ_le_self i.2) hj'.2
  have hex (i : I) : ∃ f ∈ admissible E, ∀ t ∈ i.1,
      ‖t.apply f - t.b‖ < 1 / ((i.2 : ℝ) + 1) :=
    approx_tests i.1 (by positivity)
  choose f ha hfa using hex
  have hres (t : Test E) : Vanishes U (fun i => t.apply (f i) - t.b) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hn : Tendsto (fun i : I => i.2) (U : Filter I) atTop := by
      apply tendsto_atTop.mpr
      intro n
      have hu : ∀ᶠ i in (U : Filter I), ((∅, n) : I) ≤ i := ul (eventually_ge_atTop _)
      exact hu.mono fun i hi => hi.2
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
    have hu : ∀ᶠ i in (U : Filter I), (({t}, 0) : I) ≤ i := ul (eventually_ge_atTop _)
    exact hu.mono (fun i hi => (hfa i t (hi.1 (Finset.mem_singleton_self t))).le)
  let F (ξ : DD E) : BoundedFamily I E :=
    @BoundedContinuousFunction.ofNormedAddCommGroupDiscrete I E ⊥ (discreteTopology_bot I) _
      (fun i => f i ξ) ‖ξ‖ (fun i => (ha i ξ).1)
  have hF (ξ : DD E) (i : I) : F ξ i = f i ξ := rfl
  refine ⟨I, U, unon, embedding_from_coordinates U F ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x
    have ht := (continuous_fst.tendsto (0 : Output E)).comp (hres (diagTest x))
    simpa [hF, Function.comp_def] using ht
  · intro ξ η
    have ht := (continuous_fst.tendsto (0 : Output E)).comp (hres (addTest ξ η))
    simpa [hF, Function.comp_def] using ht
  · intro a ξ
    have ht := (continuous_fst.tendsto (0 : Output E)).comp (hres (smulTest a ξ))
    simpa [hF, Function.comp_def] using ht
  · intro ξ φ
    have ht := (continuous_snd.tendsto (0 : Output E)).comp (hres (evalTest ξ φ))
    have ht' : Tendsto (fun i => φ (F ξ i) - ξ φ) (U : Filter I) (𝓝 0) := by
      simpa [hF, Function.comp_def] using ht
    simpa [sub_add_cancel] using ht'.add (tendsto_const_nhds (x := ξ φ))
  · intro ξ hp i
    exact (ha i ξ).2 hp
  · intro ξ i
    exact (ha i ξ).1

end S65Local

theorem OMA.solution : type_of% @OMA.S_mo_431661.main := S65Local.solution
