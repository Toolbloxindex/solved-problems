module

public import Mathlib

/-!
# A Monge–Ampère comparison with extended-real boundary data can fail

For convex functions on a bounded open convex domain, the stated comparison can fail when the lower envelopes at the boundary can be infinite. The counterexample uses a convex barrier that diverges at the boundary and its translate by a constant.

Mathematical source: https://mathoverflow.net/questions/500073
-/

@[expose] public section

namespace OMA.S_mo_500073

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {n : ℕ}

/-- The extended-real lower limit obtained by approaching a point through the domain. -/
noncomputable def lowerEnvelope (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Filter.liminf (fun y => (u y : EReal)) (𝓝[Ω] x)

/-- The Lebesgue volume of the subgradients at points in the indicated subset of the domain. -/
noncomputable def mongeAmpereMass (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  volume {p : EuclideanSpace ℝ (Fin n) |
    ∃ x ∈ s ∩ Ω, ∀ y ∈ Ω, u x + inner ℝ p (y - x) ≤ u y}

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (n : ℕ) (_ : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (u v : EuclideanSpace ℝ (Fin n) → ℝ),
      (IsOpen Ω → Bornology.IsBounded Ω → ConvexOn ℝ Ω u → ConvexOn ℝ Ω v →
        (∀ x ∈ frontier Ω, lowerEnvelope Ω u x ≤ lowerEnvelope Ω v x) →
        (∀ s : Set (EuclideanSpace ℝ (Fin n)), (MeasurableSet s → s ⊆ Ω →
          mongeAmpereMass Ω v s ≤ mongeAmpereMass Ω u s)) →
        (∀ x ∈ Ω, u x ≤ v x))

end OMA.S_mo_500073

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OMA.Mo500073

open OMA.S_mo_500073

abbrev Space := EuclideanSpace ℝ (Fin 1)

lemma convexOn_reciprocal : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ => t⁻¹) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hz : 0 < a * x + b * y := by
    calc
      0 < min x y := lt_min hx' hy'
      _ = a * min x y + b * min x y := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x + b * y := by gcongr <;> simp
  change (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹
  field_simp [hx', hy', hz]
  calc
    x * y = (a + b)^2 * x * y := by rw [hab]; ring
    _ ≤ (a + b)^2 * x * y + a * b * (x - y)^2 :=
      le_add_of_nonneg_right (by positivity)
    _ = (a * x + b * y) * (a * y + x * b) := by ring

noncomputable def barrier (x : Space) : ℝ := (1 - ‖x‖)⁻¹

lemma convexOn_barrier : ConvexOn ℝ (ball (0 : Space) 1) barrier := by
  have hc : Convex ℝ (ball (0 : Space) 1) := convex_ball _ _
  have hd : ConcaveOn ℝ (ball (0 : Space) 1) (fun x => 1 - ‖x‖) :=
    (concaveOn_const 1 hc).sub (convexOn_norm hc)
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxpos : 1 - ‖x‖ ∈ Ioi (0 : ℝ) := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have hypos : 1 - ‖y‖ ∈ Ioi (0 : ℝ) := sub_pos.mpr (mem_ball_zero_iff.mp hy)
  have hcomb := hc hx hy ha hb hab
  have hpos : 0 < 1 - ‖a • x + b • y‖ :=
    sub_pos.mpr (mem_ball_zero_iff.mp hcomb)
  have hwpos : 0 < a • (1 - ‖x‖) + b • (1 - ‖y‖) :=
    (convex_Ioi (0 : ℝ)) hxpos hypos ha hb hab
  exact ((inv_le_inv₀ hpos hwpos).2 (hd.2 hx hy ha hb hab)).trans
    (convexOn_reciprocal.2 hxpos hypos ha hb hab)

lemma boundary_barrier (x : Space) (hx : x ∈ frontier (ball (0 : Space) 1)) :
    lowerEnvelope (ball (0 : Space) 1) barrier x = ⊤ := by
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)
  by_contra h
  obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real (lt_of_le_of_ne le_top h)
  let m : ℝ := max r 1
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hnear : ∀ᶠ y : Space in 𝓝 x, 1 - m⁻¹ < ‖y‖ := by
    apply ContinuousAt.eventually_lt continuousAt_const continuous_norm.continuousAt
    rw [hxnorm]
    exact sub_lt_self _ (inv_pos.mpr hm)
  have hev : ∀ᶠ y in 𝓝[ball (0 : Space) 1] x, (r : EReal) ≤ (barrier y : EReal) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hnear] with y hy hyball
    have hypos : 0 < 1 - ‖y‖ := sub_pos.mpr (mem_ball_zero_iff.mp hyball)
    have hmle : m ≤ barrier y := by
      simpa only [inv_inv, barrier] using
        (inv_le_inv₀ (inv_pos.mpr hm) hypos).2 (show 1 - ‖y‖ ≤ m⁻¹ by linarith)
    exact EReal.coe_le_coe_iff.mpr ((le_max_left r 1).trans hmle)
  exact (not_lt_of_ge (Filter.le_liminf_of_le (h := hev))) hr

lemma mass_add_const (Ω s : Set Space) (v : Space → ℝ) (c : ℝ) :
    mongeAmpereMass Ω v s = mongeAmpereMass Ω (fun x => v x + c) s := by
  unfold mongeAmpereMass
  congr 1
  ext p
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, fun y hy => by linarith only [hp y hy]⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, fun y hy => by linarith only [hp y hy]⟩

end OMA.Mo500073

open OMA.Mo500073

theorem OMA.disproof : ¬ (@OMA.S_mo_500073.claim) := by
  intro h
  let Ω := ball (0 : Space) 1
  let u := fun x => barrier x + 1
  have hu : ConvexOn ℝ Ω u := convexOn_barrier.add (convexOn_const 1 convexOn_barrier.1)
  have hb : ∀ x ∈ frontier Ω, OMA.S_mo_500073.lowerEnvelope Ω u x ≤
      OMA.S_mo_500073.lowerEnvelope Ω barrier x := by
    intro x hx
    rw [boundary_barrier x hx]
    exact le_top
  have hzero : (0 : Space) ∈ Ω := mem_ball_zero_iff.mpr (by simp)
  have hle := h 1 Nat.zero_lt_one Ω u barrier isOpen_ball isBounded_ball
    hu convexOn_barrier hb (fun s _ _ => (mass_add_const Ω s barrier 1).le) 0 hzero
  change barrier 0 + 1 ≤ barrier 0 at hle
  linarith
