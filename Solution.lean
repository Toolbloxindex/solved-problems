module

public import Mathlib

/-!
# No surjective continuous map of the proposed homeomorphism groups

There is a Euclidean dimension in which the group of self-homeomorphisms, with the compact-open topology, admits neither a surjective continuous homomorphism to a Lebesgue–Bochner Lᵖ space for any 1 ≤ p < ∞, nor one to the compact-open space of continuous maps. Both target spaces consist of maps from the Euclidean space to itself and use pointwise addition.

Mathematical source: https://mathoverflow.net/questions/346482
-/

@[expose] public section

namespace OMA.S_mo_346482

/-- Real Euclidean space with coordinates indexed by `Fin d`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The compact-open topology on self-homeomorphisms, induced from continuous maps. -/
local instance homeomorphTopology (d : ℕ) :
    TopologicalSpace (Euclidean d ≃ₜ Euclidean d) :=
  TopologicalSpace.induced
    (fun h => (⟨h, h.continuous_toFun⟩ : C(Euclidean d, Euclidean d))) inferInstance

/-- Lebesgue-Bochner Lp with values in the same Euclidean space as the domain. -/
abbrev LebesgueLp (d : ℕ) (p : ENNReal) : Type :=
  MeasureTheory.Lp (Euclidean d) p
    (MeasureTheory.volume : MeasureTheory.Measure (Euclidean d))

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ d : ℕ,
      (∃ p : {p : ENNReal // 1 ≤ p ∧ p < ⊤},
        letI : Fact (1 ≤ (p : ENNReal)) := ⟨p.property.1⟩
        ∃ f : (Euclidean d ≃ₜ Euclidean d) →ₜ* Multiplicative (LebesgueLp d p.val),
          Function.Surjective f) ∨
      (∃ f : (Euclidean d ≃ₜ Euclidean d) →ₜ* Multiplicative C(Euclidean d, Euclidean d),
        Function.Surjective f)

end OMA.S_mo_346482

open Set Filter Topology MeasureTheory
open OMA.S_mo_346482

def mo346482Forget {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) : C(X, X) :=
  ⟨g, g.continuous_toFun⟩

local instance mo346482Topology (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced mo346482Forget inferInstance

theorem mo346482Inducing (X : Type*) [TopologicalSpace X] :
    IsInducing (@mo346482Forget X _) := ⟨rfl⟩

theorem mo346482OfUniform {g : ℝ ≃ₜ ℝ} {F : ℝ → (ℝ ≃ₜ ℝ)}
    (h : ∀ K : Set ℝ, IsCompact K → ∀ ε > 0,
      ∀ᶠ t in atTop, ∀ x ∈ K, dist (g x) (F t x) < ε) :
    Tendsto F atTop (𝓝 g) := by
  apply (mo346482Inducing ℝ).tendsto_nhds_iff.mpr
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  exact Metric.tendstoUniformlyOn_iff.mpr (h K hK)

def mo346482ClampFun (g : ℝ ≃ₜ ℝ) (c x : ℝ) : ℝ :=
  max (x - c) (min (x + c) (g x))

theorem mo346482ClampBounds (g : ℝ ≃ₜ ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    x - c ≤ mo346482ClampFun g c x ∧ mo346482ClampFun g c x ≤ x + c := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

noncomputable def mo346482Clamp (g : ℝ ≃ₜ ℝ) (hg : StrictMono g)
    (c : ℝ) (hc : 0 ≤ c) : ℝ ≃ₜ ℝ := by
  have hm : StrictMono (mo346482ClampFun g c) := by
    intro x y hxy
    unfold mo346482ClampFun
    have hs : min (x + c) (g x) < min (y + c) (g y) :=
      lt_min (lt_of_le_of_lt (min_le_left _ _) (add_lt_add_left hxy _))
        (lt_of_le_of_lt (min_le_right _ _) (hg hxy))
    exact max_lt
      (lt_of_lt_of_le (sub_lt_sub_right hxy _) (le_max_left _ _))
      (lt_of_lt_of_le hs (le_max_right _ _))
  have hs : Function.Surjective (mo346482ClampFun g c) := by
    intro y
    have hcont : Continuous (mo346482ClampFun g c) :=
      (continuous_id.sub continuous_const).max
        ((continuous_id.add continuous_const).min g.continuous_toFun)
    apply intermediate_value_univ (y - c) (y + c) hcont
    constructor
    · have h := (mo346482ClampBounds g hc (y - c)).2
      linarith
    · have h := (mo346482ClampBounds g hc (y + c)).1
      linarith
  exact (hm.orderIsoOfSurjective _ hs).toHomeomorph

theorem mo346482ClampApply (g : ℝ ≃ₜ ℝ) (hg : StrictMono g)
    (c : ℝ) (hc : 0 ≤ c) (x : ℝ) :
    mo346482Clamp g hg c hc x = mo346482ClampFun g c x := rfl

theorem mo346482Bounded {G : Type*} [CommGroup G] [TopologicalSpace G] [T2Space G]
    (f : (ℝ ≃ₜ ℝ) →* G) (hf : Continuous f) (g : ℝ ≃ₜ ℝ)
    (b : ℝ) (h : ∀ x : ℝ, |g x - x| ≤ b) : f g = 1 := by
  let a : ℝ → ℝ := fun t => max t 1
  have ha (t : ℝ) : 0 < a t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s : ℝ → (ℝ ≃ₜ ℝ) := fun t => Homeomorph.mulLeft₀ (a t) (ha t).ne'
  let F : ℝ → (ℝ ≃ₜ ℝ) := fun t => (s t)⁻¹ * g * s t
  have hF : Tendsto F atTop (𝓝 (1 : ℝ ≃ₜ ℝ)) := by
    apply mo346482OfUniform
    intro K hK ε hε
    filter_upwards [eventually_ge_atTop (b / ε + 1)] with t ht x hx
    have ht' : b / ε < a t :=
      lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one)
        (ht.trans (le_max_left _ _))
    have hb : (a t)⁻¹ * b < ε := by
      rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ (ha t)]
      exact (div_lt_iff₀ hε).mp ht' |>.trans_eq (mul_comm _ _)
    change dist x ((a t)⁻¹ * g (a t * x)) < ε
    rw [dist_comm, Real.dist_eq, show
      (a t)⁻¹ * g (a t * x) - x = (a t)⁻¹ * (g (a t * x) - a t * x) by
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (ha t).ne', one_mul],
      abs_mul, abs_of_pos (inv_pos.mpr (ha t))]
    exact (mul_le_mul_of_nonneg_left (h _) (inv_nonneg.mpr (ha t).le)).trans_lt hb
  have hconst : (fun t => f (F t)) = fun _ => f g := by
    funext t
    simp [F, mul_assoc, mul_comm]
  have ht := (hf.tendsto 1).comp hF
  change Tendsto (fun t => f (F t)) atTop (𝓝 (f 1)) at ht
  rw [hconst, map_one] at ht
  exact tendsto_const_nhds_iff.mp ht

theorem mo346482Increasing {G : Type*} [CommGroup G] [TopologicalSpace G] [T2Space G]
    (f : (ℝ ≃ₜ ℝ) →* G) (hf : Continuous f) (g : ℝ ≃ₜ ℝ) (hg : StrictMono g) :
    f g = 1 := by
  let F : ℝ → (ℝ ≃ₜ ℝ) :=
    fun t => mo346482Clamp g hg (max t 0) (le_max_right _ _)
  have he (t : ℝ) : f (F t) = 1 := by
    apply mo346482Bounded f hf _ (max t 0)
    intro x
    change |mo346482Clamp g hg (max t 0) (le_max_right _ _) x - x| ≤ max t 0
    rw [mo346482ClampApply, abs_le]
    have hb := mo346482ClampBounds g (le_max_right t 0) x
    constructor <;> linarith
  have hF : Tendsto F atTop (𝓝 g) := by
    apply mo346482OfUniform
    intro K hK ε hε
    obtain ⟨b, hb⟩ := hK.bddAbove_image
      (g.continuous_toFun.sub continuous_id).abs.continuousOn
    filter_upwards [eventually_ge_atTop b] with t ht x hx
    have hbx : |g x - x| ≤ max t 0 :=
      (hb (mem_image_of_mem (fun y : ℝ => |g y - y|) hx)).trans
        (ht.trans (le_max_left _ _))
    have hb' := abs_le.mp hbx
    have h₁ : x - max t 0 ≤ g x := by linarith
    have h₂ : g x ≤ x + max t 0 := by linarith
    change dist (g x) (mo346482Clamp g hg (max t 0) (le_max_right _ _) x) < ε
    rwa [mo346482ClampApply, mo346482ClampFun, min_eq_right h₂,
      max_eq_right h₁, dist_self]
  have ht := (hf.tendsto g).comp hF
  change Tendsto (fun t => f (F t)) atTop (𝓝 (f g)) at ht
  simp only [he] at ht
  exact (tendsto_const_nhds_iff.mp ht).symm

theorem mo346482Real {G : Type*} [CommGroup G] [TopologicalSpace G] [T2Space G]
    (f : (ℝ ≃ₜ ℝ) →* G) (hf : Continuous f)
    (h₂ : ∀ a : G, a * a = 1 → a = 1) (g : ℝ ≃ₜ ℝ) : f g = 1 := by
  rcases g.continuous_toFun.strictMono_of_inj g.injective with hg | hg
  · exact mo346482Increasing f hf g hg
  · let r := Homeomorph.neg ℝ
    have hr : r * r = 1 := by
      ext x
      exact neg_neg x
    have hr' : f r = 1 := h₂ _ (by rw [← map_mul, hr, map_one])
    have hm : StrictMono (g * r) := by
      intro x y hxy
      exact hg (neg_lt_neg hxy)
    have hgr := mo346482Increasing f hf (g * r) hm
    simpa only [map_mul, hr', mul_one] using hgr


def mo346482Transport {X : Type*} [TopologicalSpace X] (e : ℝ ≃ₜ X) :
    (ℝ ≃ₜ ℝ) →* (X ≃ₜ X) where
  toFun g := e.symm.trans (g.trans e)
  map_one' := by
    ext x
    exact e.apply_symm_apply x
  map_mul' g h := by
    ext x
    change e (g (h (e.symm x))) = e (g (e.symm (e (h (e.symm x)))))
    rw [e.symm_apply_apply]

theorem mo346482TransportContinuous {X : Type*} [TopologicalSpace X] (e : ℝ ≃ₜ X) :
    Continuous (mo346482Transport e) := by
  let e₁ : C(X, ℝ) := ⟨e.symm, e.symm.continuous_toFun⟩
  let e₂ : C(ℝ, X) := ⟨e, e.continuous_toFun⟩
  apply (mo346482Inducing X).continuous_iff.mpr
  change Continuous (fun g : ℝ ≃ₜ ℝ => e₂.comp ((mo346482Forget g).comp e₁))
  exact e₂.continuous_postcomp.comp
    (e₁.continuous_precomp.comp (mo346482Inducing ℝ).continuous)

theorem mo346482TransportSurjective {X : Type*} [TopologicalSpace X] (e : ℝ ≃ₜ X) :
    Function.Surjective (mo346482Transport e) := by
  intro g
  refine ⟨e.trans (g.trans e.symm), ?_⟩
  ext x
  change e (e.symm (g (e (e.symm x)))) = g x
  rw [e.apply_symm_apply, e.apply_symm_apply]

theorem mo346482NotSurj {X V : Type*} [TopologicalSpace X] (e : ℝ ≃ₜ X)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
    (v : V) (hv : v ≠ 0) (f : (X ≃ₜ X) →ₜ* Multiplicative V) :
    ¬ Function.Surjective f := by
  intro hs
  obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd v)
  obtain ⟨k, rfl⟩ := mo346482TransportSurjective e g
  letI : T2Space (Multiplicative V) := ‹T2Space V›
  have h := mo346482Real (f.toMonoidHom.comp (mo346482Transport e))
    (f.continuous.comp (mo346482TransportContinuous e)) (by
      intro a ha
      have ha' : (2 : ℝ) • a.toAdd = 0 := by
        rw [two_smul]
        exact ha
      exact (smul_eq_zero.mp ha').resolve_left (by norm_num)) k
  exact hv (hg.symm.trans h)

noncomputable def mo346482Line : ℝ ≃L[ℝ] Euclidean 1 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))).symm

theorem OMA.disproof : ¬ (@OMA.S_mo_346482.claim) := by
  intro h
  let v : Euclidean 1 := mo346482Line 1
  have hv : v ≠ 0 := by
    intro hz
    exact one_ne_zero (mo346482Line.injective (hz.trans mo346482Line.map_zero.symm))
  rcases h 1 with ⟨p, hp⟩ | ⟨f, hf⟩
  · letI : Fact (1 ≤ (p : ENNReal)) := ⟨p.property.1⟩
    obtain ⟨f, hf⟩ := hp
    let B : Set (Euclidean 1) := Metric.ball 0 1
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have hpos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
    let w : LebesgueLp 1 p.val := indicatorConstLp p.val hB hfin v
    have hw : w ≠ 0 := by
      have hnorm : 0 < ‖w‖ := by
        dsimp only [w]
        rw [norm_indicatorConstLp (zero_lt_one.trans_le p.property.1).ne' p.property.2.ne]
        exact mul_pos (norm_pos_iff.mpr hv)
          (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin) _)
      intro hz
      simpa [hz] using hnorm
    exact mo346482NotSurj mo346482Line.toHomeomorph w hw f hf
  · let w : C(Euclidean 1, Euclidean 1) := ContinuousMap.const _ v
    have hw : w ≠ 0 := by
      intro hz
      exact hv (congrArg (fun u : C(Euclidean 1, Euclidean 1) => u 0) hz)
    exact mo346482NotSurj mo346482Line.toHomeomorph w hw f hf
