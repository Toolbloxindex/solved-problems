module

public import Mathlib

/-!
# Strong dual irreducibility implies irreducibility

For the specified continuous p-adic Lie algebra action on an infinite-dimensional Hausdorff locally convex space, topological irreducibility of the dual action implies that of the original action.

Mathematical source: https://mathoverflow.net/questions/290399
-/

@[expose] public section

namespace OMA.S_mo_290399

/-- Nonarchimedean local convexity over the p-adics, expressed by open lattices at zero. -/
def IsPadicLocallyConvex {p : ℕ} [Fact (Nat.Prime p)] (V : Type*)
    [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V] : Prop :=
  letI : Module ℤ_[p] V := Module.compHom V (algebraMap ℤ_[p] ℚ_[p])
  (nhds (0 : V)).HasBasis
    (fun W : Submodule ℤ_[p] V => IsOpen (W : Set V))
    (fun W => (W : Set V))

/-- The contragredient action on the strong dual, by negative precomposition. -/
noncomputable def dualAction {p : ℕ} [Fact (Nat.Prime p)] {𝔤 V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
    (action : 𝔤 → V →L[ℚ_[p]] V) (x : 𝔤) :
    StrongDual ℚ_[p] V →L[ℚ_[p]] StrongDual ℚ_[p] V :=
  -(action x).precomp ℚ_[p]

/-- A nonzero representation is topologically irreducible if its closed invariant
linear subspaces are precisely the zero and whole subspaces. -/
def TopologicallyIrreducible {p : ℕ} [Fact (Nat.Prime p)] {𝔤 V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
    (action : 𝔤 → V →L[ℚ_[p]] V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℚ_[p] V,
      (IsClosed (W : Set V) →
        (∀ (x : 𝔤) (v : V), (v ∈ W → action x v ∈ W)) →
        (W = ⊥ ∨ W = ⊤))

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (p : ℕ) [Fact (Nat.Prime p)]
      (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℚ_[p] 𝔤]
      (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
      [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V]
      [LieRingModule 𝔤 V] [LieModule ℚ_[p] 𝔤 V]
      (hContinuous : ∀ x : 𝔤, Continuous (fun v : V => ⁅x, v⁆)),
      (¬ Module.Finite ℚ_[p] V →
        IsPadicLocallyConvex (p := p) V →
        let action : 𝔤 → V →L[ℚ_[p]] V :=
          fun x => ⟨LieModule.toEnd ℚ_[p] 𝔤 V x, hContinuous x⟩
        (TopologicallyIrreducible (dualAction action) → TopologicallyIrreducible action))

end OMA.S_mo_290399

open OMA.S_mo_290399

namespace OMA.Mo290399

open Set

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

structure Lattice (U : Set V) : Prop where
  zero_mem : (0 : V) ∈ U
  sub_mem : ∀ {x y : V}, x ∈ U → y ∈ U → x - y ∈ U
  smul_mem : ∀ {a : ℚ_[p]} {x : V}, ‖a‖ ≤ 1 → x ∈ U → a • x ∈ U

abbrev PartialMap (p : ℕ) [Fact (Nat.Prime p)] (V : Type*)
    [AddCommGroup V] [Module ℚ_[p] V] :=
  LinearPMap (RingHom.id ℚ_[p]) V ℚ_[p]

def BoundedOn (U : Set V) (f : PartialMap p V) : Prop :=
  ∀ w : f.domain, (w : V) ∈ U → ‖f w‖ ≤ 1

lemma exists_extension_value {U : Set V} (hU : Lattice (p := p) U)
    (f : PartialMap p V) (hf : BoundedOn U f) (x : V) :
    ∃ t : ℚ_[p], ∀ (w : f.domain) (a : ℚ_[p]), (w : V) + a • x ∈ U →
      ‖f w + a * t‖ ≤ 1 := by
  classical
  -- Each vector in the lattice with a nonzero new coefficient imposes a compact constraint.
  let I := {i : f.domain × ℚ_[p] // i.2 ≠ 0 ∧ (i.1 : V) + i.2 • x ∈ U}
  let C (i : I) := {t : ℚ_[p] | ‖f i.val.1 + i.val.2 * t‖ ≤ 1}
  -- Cancel the new direction to compare the constraints using the old bound.
  have nested (i j : I) (hij : ‖i.val.2‖ ≤ ‖j.val.2‖) : C j ⊆ C i := by
    intro t ht
    let a := i.val.2
    let b := j.val.2
    let c := a / b
    have hb : b ≠ 0 := j.property.1
    have hc : ‖c‖ ≤ 1 := by
      rw [show c = a / b from rfl, norm_div, div_le_iff₀ (norm_pos_iff.mpr hb), one_mul]
      exact hij
    have hcb : c * b = a := div_mul_cancel₀ _ hb
    let w : f.domain := i.val.1 - c • j.val.1
    have hw : (w : V) ∈ U := by
      have h := hU.sub_mem i.property.2 (hU.smul_mem hc j.property.2)
      convert h using 1
      change (i.val.1 : V) - c • (j.val.1 : V) =
        (i.val.1 : V) + a • x - c • ((j.val.1 : V) + b • x)
      rw [smul_add, smul_smul, hcb, add_sub_add_right_eq_sub]
    have heq : f i.val.1 + a * t = f w + c * (f j.val.1 + b * t) := by
      have hfw : f w = f i.val.1 - c * f j.val.1 := by
        change f (i.val.1 - c • j.val.1) = _
        rw [LinearPMap.map_sub, LinearPMap.map_smul]
        rfl
      rw [hfw, mul_add, ← mul_assoc, hcb]
      ring
    change ‖f i.val.1 + a * t‖ ≤ 1
    rw [heq]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le (hf w hw)
    rw [norm_mul]
    exact mul_le_one₀ hc (norm_nonneg _) ht
  have hn (i : I) : (C i).Nonempty := by
    refine ⟨-(i.val.2)⁻¹ * f i.val.1, ?_⟩
    change ‖f i.val.1 + i.val.2 * (-(i.val.2)⁻¹ * f i.val.1)‖ ≤ 1
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ i.property.1, neg_one_mul, add_neg_cancel,
      norm_zero]
    exact zero_le_one
  have hk (i : I) : IsCompact (C i) := by
    let g (y : ℚ_[p]) := (i.val.2)⁻¹ * (y - f i.val.1)
    have hg : Continuous g := continuous_const.mul (continuous_id.sub continuous_const)
    have hImage : g '' Metric.closedBall (0 : ℚ_[p]) 1 = C i := by
      ext t
      constructor
      · rintro ⟨y, hy, rfl⟩
        change ‖f i.val.1 + i.val.2 * g y‖ ≤ 1
        have h : f i.val.1 + i.val.2 * g y = y := by
          dsimp [g]
          rw [← mul_assoc, mul_inv_cancel₀ i.property.1, one_mul]
          ring
        rw [h]
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      · intro ht
        change ‖f i.val.1 + i.val.2 * t‖ ≤ 1 at ht
        refine ⟨f i.val.1 + i.val.2 * t, ?_, ?_⟩
        · simpa [Metric.mem_closedBall, dist_zero_right] using ht
        · dsimp [g]
          rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ i.property.1, one_mul]
    rw [← hImage]
    exact (isCompact_closedBall _ _).image hg
  have hclosed (i : I) : IsClosed (C i) :=
    isClosed_le (continuous_const.add (continuous_const.mul continuous_id)).norm continuous_const
  have hExists : ∃ t : ℚ_[p], ∀ i : I, t ∈ C i := by
    by_cases h : Nonempty I
    · let _ := h
      obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
        (fun i j => by
          rcases le_total ‖i.val.2‖ ‖j.val.2‖ with hij | hji
          · exact ⟨j, nested i j hij, Subset.rfl⟩
          · exact ⟨i, Subset.rfl, nested j i hji⟩) hn hk hclosed
      exact ⟨t, mem_iInter.mp ht⟩
    · exact ⟨0, fun i => (h ⟨i⟩).elim⟩
  obtain ⟨t, ht⟩ := hExists
  refine ⟨t, fun w a ha => ?_⟩
  by_cases haz : a = 0
  · subst a
    simpa using hf w (by simpa using ha)
  · exact ht ⟨(w, a), haz, ha⟩

lemma bounded_supSpanSingleton {U : Set V} (f : PartialMap p V)
    {x : V} (hx : x ∉ f.domain) {t : ℚ_[p]}
    (h : ∀ (w : f.domain) (a : ℚ_[p]), (w : V) + a • x ∈ U →
      ‖f w + a * t‖ ≤ 1) :
    BoundedOn U (f.supSpanSingleton x t hx) := by
  rintro ⟨v, hv⟩ hvU
  have hv' := hv
  rw [LinearPMap.domain_supSpanSingleton] at hv'
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hv'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [f.supSpanSingleton_apply_mk x t hx w hw a]
  exact h ⟨w, hw⟩ a hvU

lemma exists_bounded_total {U : Set V} (hU : Lattice (p := p) U)
    (f : PartialMap p V) (hf : BoundedOn U f) :
    ∃ F : V →ₗ[ℚ_[p]] ℚ_[p], (∀ x : f.domain, F x = f x) ∧
      ∀ x ∈ U, ‖F x‖ ≤ 1 := by
  classical
  -- The union of a nonempty chain preserves the bound at every point of its domain.
  let S := {g : PartialMap p V | BoundedOn U g}
  have chains (c : Set (PartialMap p V)) (hcS : c ⊆ S)
      (hc : IsChain (· ≤ ·) c) (g : PartialMap p V) (hg : g ∈ c) :
      ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    let ub := LinearPMap.sSup c hc.directedOn
    refine ⟨ub, ?_, fun z hz => LinearPMap.le_sSup hc.directedOn hz⟩
    change BoundedOn U ub
    intro w hw
    obtain ⟨l, hl, hwl⟩ :=
      (LinearPMap.mem_domain_sSup_iff ⟨g, hg⟩ hc.directedOn).mp w.property
    rw [show ub w = l ⟨w.val, hwl⟩ from
      LinearPMap.sSup_apply hc.directedOn hl ⟨w.val, hwl⟩]
    exact hcS hl ⟨w.val, hwl⟩ hw
  obtain ⟨m, hfm, hm⟩ := zorn_le_nonempty₀ S chains f hf
  have hdom : m.domain = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    by_contra hx
    obtain ⟨t, ht⟩ := exists_extension_value hU m hm.prop x
    let g := m.supSpanSingleton x t hx
    have hg : g ∈ S := bounded_supSpanSingleton m hx ht
    have hle : m ≤ g := by
      refine ⟨?_, ?_⟩
      · rw [LinearPMap.domain_supSpanSingleton]
        exact le_sup_left
      · rintro ⟨w, hw⟩ ⟨y, hy⟩ he
        change w = y at he
        subst y
        exact (m.supSpanSingleton_apply_mk_of_mem t hx hw).symm
    apply hx
    apply LinearPMap.domain_mono.monotone (hm.le_of_ge hg hle)
    rw [LinearPMap.domain_supSpanSingleton]
    exact Submodule.mem_sup.mpr ⟨0, m.domain.zero_mem, x,
      Submodule.mem_span_singleton_self x, zero_add x⟩
  let inc : V →ₗ[ℚ_[p]] m.domain :=
    LinearMap.id.codRestrict m.domain (fun x => hdom ▸ Submodule.mem_top)
  let F : V →ₗ[ℚ_[p]] ℚ_[p] := m.toFun.comp inc
  refine ⟨F, ?_, fun x hx => hm.prop (inc x) hx⟩
  intro x
  change m (inc x) = f x
  exact (hfm.2 (x := x) (y := inc x) rfl).symm

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V]

lemma continuous_of_lattice_bound {U : Set V} (hU : Lattice (p := p) U)
    (hOpen : IsOpen U) (F : V →ₗ[ℚ_[p]] ℚ_[p]) (hF : ∀ x ∈ U, ‖F x‖ ≤ 1) :
    Continuous F := by
  apply continuous_of_continuousAt_zero F
  change Filter.Tendsto F (nhds 0) (nhds (F 0))
  rw [map_zero, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨a, ha, haε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  have haz : a ≠ 0 := norm_pos_iff.mp ha
  have hn : {x : V | a⁻¹ • x ∈ U} ∈ nhds (0 : V) := by
    apply (hOpen.preimage (continuous_const_smul a⁻¹)).mem_nhds
    simpa using hU.zero_mem
  filter_upwards [hn] with x hx
  have heq : F x = a * F (a⁻¹ • x) := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ haz, one_mul]
  change dist (F x) 0 < ε
  rw [dist_zero_right, heq, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hF _ hx)).trans_lt haε

lemma separates (hLC : IsPadicLocallyConvex (p := p) V)
    (W : Submodule ℚ_[p] V) (hW : IsClosed (W : Set V)) {v : V} (hv : v ∉ W) :
    ∃ F : StrongDual ℚ_[p] V, (∀ w ∈ W, F w = 0) ∧ F v = 1 := by
  let _ : Module ℤ_[p] V := Module.compHom V (algebraMap ℤ_[p] ℚ_[p])
  -- Choose an open lattice whose translate by the point misses the subspace.
  let N := {u : V | v - u ∉ W}
  have hN : N ∈ nhds (0 : V) := by
    apply (hW.isOpen_compl.preimage (continuous_const.sub continuous_id)).mem_nhds
    simpa [N] using hv
  unfold IsPadicLocallyConvex at hLC
  obtain ⟨U, hUo, hUN⟩ := hLC.mem_iff.mp hN
  have hU : Lattice (p := p) (U : Set V) := by
    refine ⟨U.zero_mem, U.sub_mem, ?_⟩
    intro a x ha hx
    let z : ℤ_[p] := ⟨a, ha⟩
    exact U.smul_mem z hx
  let f : PartialMap p V := ⟨W, 0⟩
  let g := f.supSpanSingleton v (1 : ℚ_[p]) hv
  have hg : BoundedOn (U : Set V) g := by
    apply bounded_supSpanSingleton
    intro w a ha
    change ‖(0 : ℚ_[p]) + a * 1‖ ≤ 1
    simp only [zero_add, mul_one]
    by_contra! h
    have haz : a ≠ 0 := by
      intro he
      exact (not_lt_of_ge zero_le_one) (by simpa [he] using h)
    have hai : ‖a⁻¹‖ ≤ 1 := by
      rw [norm_inv, inv_le_one₀ (lt_trans zero_lt_one h)]
      exact h.le
    have hscaled := hUN (hU.smul_mem hai ha)
    apply hscaled
    rw [smul_add, smul_smul, inv_mul_cancel₀ haz, one_smul, sub_add_eq_sub_sub,
      sub_right_comm, sub_self, zero_sub]
    exact W.neg_mem (W.smul_mem _ w.property)
  obtain ⟨F, hF, hBound⟩ := exists_bounded_total hU g hg
  refine ⟨⟨F, continuous_of_lattice_bound hU hUo F hBound⟩, ?_, ?_⟩
  · intro w hw
    change F w = 0
    rw [hF ⟨w, (by
      rw [show g.domain = _ from LinearPMap.domain_supSpanSingleton f v 1 hv]
      exact Submodule.mem_sup.mpr ⟨w, hw, 0, Submodule.zero_mem _, add_zero w⟩)⟩]
    exact f.supSpanSingleton_apply_mk_of_mem 1 hv hw
  · change F v = 1
    rw [hF ⟨v, (by
      rw [show g.domain = _ from LinearPMap.domain_supSpanSingleton f v 1 hv]
      exact Submodule.mem_sup.mpr ⟨0, W.zero_mem, v,
        Submodule.mem_span_singleton_self v, zero_add v⟩)⟩]
    exact f.supSpanSingleton_apply_self 1 hv

end OMA.Mo290399

theorem OMA.solution : @OMA.S_mo_290399.claim := by
  intro p hp 𝔤 hLieRing hLieAlgebra V hAdd hModule hTop hT2 hAddTop hSMul
    hLieRingModule hLieModule hContinuous hInfinite hLC
  let action : 𝔤 → V →L[ℚ_[p]] V :=
    fun x => ⟨LieModule.toEnd ℚ_[p] 𝔤 V x, hContinuous x⟩
  change TopologicallyIrreducible (dualAction action) → TopologicallyIrreducible action
  intro hDual
  refine ⟨not_subsingleton_iff_nontrivial.mp (fun h => hInfinite (by let _ := h; infer_instance)),
    ?_⟩
  intro W hW hInv
  let A : Submodule ℚ_[p] (StrongDual ℚ_[p] V) :=
    { carrier := {f | ∀ w ∈ W, f w = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro f g hf hg w hw
        change f w + g w = 0
        change ∀ v ∈ W, f v = 0 at hf
        change ∀ v ∈ W, g v = 0 at hg
        rw [hf w hw, hg w hw, add_zero]
      smul_mem' := fun a f hf w hw => by
        change a * f w = 0
        change ∀ v ∈ W, f v = 0 at hf
        rw [hf w hw, mul_zero] }
  have hClosed : IsClosed (A : Set (StrongDual ℚ_[p] V)) := by
    have heq : (A : Set (StrongDual ℚ_[p] V)) =
        ⋂ w : W, {f : StrongDual ℚ_[p] V | f w = 0} := by
      ext f
      constructor
      · intro hf
        exact Set.mem_iInter.mpr (fun w => hf w w.property)
      · intro hf w hw
        exact Set.mem_iInter.mp hf ⟨w, hw⟩
    rw [heq]
    exact isClosed_iInter (fun w => isClosed_eq (continuous_eval_const (w : V)) continuous_const)
  have hDualInv (x : 𝔤) (f : StrongDual ℚ_[p] V) (hf : f ∈ A) :
      dualAction action x f ∈ A := by
    intro w hw
    change -(f (action x w)) = 0
    rw [hf _ (hInv x w hw), neg_zero]
  rcases hDual.2 A hClosed hDualInv with hA | hA
  · right
    apply Submodule.eq_top_iff'.mpr
    intro v
    by_contra hv
    obtain ⟨F, hF, hvF⟩ := OMA.Mo290399.separates hLC W hW hv
    have hm : F ∈ A := hF
    rw [hA, Submodule.mem_bot] at hm
    rw [hm] at hvF
    exact zero_ne_one hvF
  · left
    apply (Submodule.eq_bot_iff W).mpr
    intro v hv
    by_contra hvz
    have hv' : v ∉ (⊥ : Submodule ℚ_[p] V) := by simpa using hvz
    have hBot : IsClosed (((⊥ : Submodule ℚ_[p] V) : Set V)) := by
      convert (isClosed_singleton : IsClosed ({0} : Set V)) using 1
    obtain ⟨F, _, hvF⟩ := OMA.Mo290399.separates hLC ⊥ hBot hv'
    have hm : F ∈ A := hA ▸ Submodule.mem_top
    exact zero_ne_one ((hm v hv).symm.trans hvF)
