import OMAStatements.S_mo_247345

open Set Function
open OMA.S_mo_247345

namespace LocalizationCounterexample

noncomputable section

universe v w u

def ind {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {U : Set S} (h : IsClopen U) : TestFunctions S :=
  ⟨U.indicator (fun _ => 1), Submodule.subset_span ⟨U, h.1.isCompact, h.2, rfl⟩⟩

theorem testLC {S : Type*} [TopologicalSpace S] [T2Space S] (f : TestFunctions S) :
    IsLocallyConstant f.val := by
  refine Submodule.span_induction (p := fun v _ => IsLocallyConstant v) ?_ ?_ ?_ ?_ f.property
  · rintro _ ⟨U, hc, ho, rfl⟩ V
    by_cases h1 : (1 : ℂ) ∈ V <;> by_cases h0 : (0 : ℂ) ∈ V
    · convert isOpen_univ using 1
      ext x
      by_cases hx : x ∈ U <;> simp [hx, h1, h0]
    · convert ho using 1
      ext x
      by_cases hx : x ∈ U <;> simp [hx, h1, h0]
    · convert hc.isClosed.isOpen_compl using 1
      ext x
      by_cases hx : x ∈ U <;> simp [hx, h1, h0]
    · convert isOpen_empty using 1
      ext x
      by_cases hx : x ∈ U <;> simp [hx, h1, h0]
  · exact IsLocallyConstant.const 0
  · intro x y _ _ hx hy
    exact hx.add hy
  · intro a x _ hx
    exact hx.comp (a • ·)

def pull {S T : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace T] [T2Space T]
    (p : S → T) (hp : Continuous p) (f : TestFunctions T) : TestFunctions S :=
  ⟨f.val ∘ p, by
    refine Submodule.span_induction
      (p := fun v _ => v ∘ p ∈ TestFunctions S) ?_ ?_ ?_ ?_ f.property
    · rintro _ ⟨U, hc, ho, rfl⟩
      refine Submodule.subset_span
        ⟨p ⁻¹' U, (hc.isClosed.preimage hp).isCompact, ho.preimage hp, ?_⟩
      funext x
      by_cases hx : p x ∈ U <;> simp [hx]
    · exact (TestFunctions S).zero_mem
    · intro x y _ _ hx hy
      exact (TestFunctions S).add_mem hx hy
    · intro a x _ hx
      exact (TestFunctions S).smul_mem a hx⟩

theorem finiteSupport {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {f : S → ℂ} (hf : IsLocallyConstant f)
    (hi : ∀ x, f x ≠ 0 → IsOpen ({x} : Set S)) : HasFiniteSupport f := by
  have hc : IsClosed (support f) := (hf.isOpen_fiber 0).isClosed_compl
  apply hc.isCompact.finite
  rw [isDiscrete_iff_discreteTopology]
  refine discreteTopology_iff_isOpen_singleton.mpr (fun x => ?_)
  convert (hi x.val x.property).preimage continuous_subtype_val using 1
  ext y
  simp [Subtype.ext_iff]

-- The compact ordered space of integers with a point adjoined at either end.
abbrev Base := WithTop (WithBot ℤ)
scoped instance : TopologicalSpace Base := Preorder.topology Base
scoped instance : OrderTopology Base := ⟨rfl⟩
abbrev E := ULift.{v} Base

theorem open_ray (x : E.{v}) : IsOpen (Ioi x) :=
  (isOpen_Ioi (a := x.down)).preimage Homeomorph.ulift.continuous

theorem closed_upper (x : E.{v}) : IsClosed (Ici x) :=
  (isClosed_Ici (a := x.down)).preimage Homeomorph.ulift.continuous

theorem open_lower (x : E.{v}) : IsOpen (Iio x) :=
  (isOpen_Iio (a := x.down)).preimage Homeomorph.ulift.continuous

def j (n : ℤ) : E.{v} := ⟨((n : WithBot ℤ) : Base)⟩

theorem casesE {P : E.{v} → Prop} (ht : P ⊤) (hb : P ⊥) (hi : ∀ n, P (j n)) :
    ∀ x, P x :=
  fun ⟨x⟩ => WithTop.recTopCoe (C := fun a => P ⟨a⟩) ht (WithBot.recBotCoe hb hi) x

@[local simp] theorem j_inj {m n : ℤ} : j m = j n ↔ m = n := by simp [j]
@[local simp] theorem j_le {m n : ℤ} : j m ≤ j n ↔ m ≤ n := by simp [j]
@[local simp] theorem j_lt {m n : ℤ} : j m < j n ↔ m < n := by simp [j]
@[local simp] theorem bot_lt_j (n : ℤ) : (⊥ : E.{v}) < j n := by
  change ((⊥ : WithBot ℤ) : Base) < ((n : WithBot ℤ) : Base)
  exact WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe n)
@[local simp] theorem j_lt_top (n : ℤ) : j n < (⊤ : E.{v}) := WithTop.coe_lt_top _
theorem j_ne_bot (n : ℤ) : j n ≠ ⊥ := (bot_lt_j n).ne'
theorem j_ne_top (n : ℤ) : j n ≠ ⊤ := (j_lt_top n).ne

theorem rayClopen (k : ℤ) : IsClopen (Ioi (j k)) := by
  refine ⟨?_, open_ray _⟩
  have he : Ioi (j k) = Ici (j (k + 1)) := by
    ext x
    induction x using casesE with
    | ht => simp
    | hb => simp [(bot_lt_j (k+1)).not_ge]
    | hi n =>
      simp only [mem_Ioi, mem_Ici, j_le, j_lt]
      omega
  rw [he]
  exact closed_upper _

theorem open_j (n : ℤ) : IsOpen ({j n} : Set E.{v}) := by
  have he : ({j n} : Set E.{v}) = Ioi (j (n - 1)) ∩ Iio (j (n + 1)) := by
    ext x
    induction x using casesE with
    | ht => simp [(j_lt_top n).ne', not_lt_of_ge le_top]
    | hb => simp [(bot_lt_j n).ne]
    | hi m =>
      simp only [mem_singleton_iff, mem_inter_iff, mem_Ioi, mem_Iio, j_inj, j_lt]
      omega
  rw [he]
  exact (open_ray _).inter (open_lower _)

def ends : Set E.{v} := {⊥, ⊤}

theorem mem_ends (x : E.{v}) : x ∈ ends ↔ x = ⊥ ∨ x = ⊤ := by simp [ends]

@[local simp] theorem bot_ends : (⊥ : E.{v}) ∈ ends := (mem_ends _).mpr (Or.inl rfl)
@[local simp] theorem top_ends : (⊤ : E.{v}) ∈ ends := (mem_ends _).mpr (Or.inr rfl)
@[local simp] theorem j_not_ends (n : ℤ) : j n ∉ ends := by
  simp [mem_ends, j_ne_bot, j_ne_top]

theorem interior_index {x : E.{v}} (hx : x ∉ ends) : ∃ n, x = j n :=
  casesE (P := fun a => a ∉ ends → ∃ n, a = j n)
    (fun h => (h top_ends).elim) (fun h => (h bot_ends).elim)
    (fun n _ => ⟨n, rfl⟩) x hx

theorem open_sub_j {S : Set E.{v}} (x : S) (n : ℤ) (hx : x.val = j n) :
    IsOpen ({x} : Set S) := by
  convert (open_j n).preimage (continuous_subtype_val (p := fun a => a ∈ S)) using 1
  ext a
  simp [Subtype.ext_iff, hx]

theorem closed_of_ends {S : Set E.{v}} (h : ends ⊆ S) : IsClosed S := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr (fun x => ?_)
  induction x using casesE with
  | ht => exact fun hx => (hx (h top_ends)).elim
  | hb => exact fun hx => (hx (h bot_ends)).elim
  | hi n => exact fun hx => ⟨{j n}, singleton_subset_iff.mpr hx, open_j n, rfl⟩

theorem compact_of_ends {S : Set E.{v}} (h : ends ⊆ S) : CompactSpace S :=
  isCompact_iff_compactSpace.mp (closed_of_ends h).isCompact

theorem finite_away {S : Set E.{v}} [CompactSpace S] {f : S → ℂ}
    (hf : IsLocallyConstant f) (hz : ∀ x : S, x.val ∈ ends → f x = 0) :
    HasFiniteSupport f := by
  apply finiteSupport hf
  intro x hn
  obtain ⟨n, h⟩ := interior_index (fun he => hn (hz x he))
  exact open_sub_j x n h

def baseShift (k : ℤ) : Base ≃o Base := ((OrderIso.addRight k).withBotCongr).withTopCongr

def shift (k : ℤ) (x : E.{v}) : E.{v} := ⟨baseShift k x.down⟩

theorem shift_cont (k : ℤ) : Continuous (shift.{v} k) :=
  Homeomorph.ulift.symm.continuous.comp ((baseShift k).continuous.comp Homeomorph.ulift.continuous)

@[local simp] theorem shift_top (k : ℤ) : shift k ⊤ = ⊤ := rfl
@[local simp] theorem shift_bot (k : ℤ) : shift k ⊥ = ⊥ := rfl
@[local simp] theorem shift_j (k n : ℤ) : shift k (j n) = j (n + k) := rfl

abbrev G := ULift.{u} (Multiplicative ℤ)

scoped instance : MulAction G.{u} E.{v} where
  smul g x := shift (2 * g.down.toAdd) x
  one_smul x := by
    change shift (2 * (1 : G.{u}).down.toAdd) x = x
    induction x using casesE <;> simp
  mul_smul g h x := by
    change shift (2 * (g * h).down.toAdd) x = shift (2 * g.down.toAdd) (shift (2 * h.down.toAdd) x)
    induction x using casesE with
    | ht => simp
    | hb => simp
    | hi n =>
      simp only [shift_j, j_inj]
      change n + 2 * (g.down.toAdd + h.down.toAdd) = n + 2 * h.down.toAdd + 2 * g.down.toAdd
      omega

theorem smul_eq (g : G.{u}) (x : E.{v}) : g • x = shift (2 * g.down.toAdd) x := rfl

scoped instance : ContinuousSMul G.{u} E.{v} :=
  ⟨continuous_prod_of_discrete_left.mpr fun g => shift_cont (2 * g.down.toAdd)⟩

theorem invEnds : InvariantSet G.{u} ends := by
  intro g x hx
  rcases (mem_ends x).mp hx with rfl | rfl <;> simp [smul_eq]

def index (x : E.{v}) : ℤ :=
  WithTop.recTopCoe 0 (WithBot.recBotCoe 0 id) x.down

abbrev Y := ULift.{w} ℤ

def q (x : (endsᶜ : Set E.{v})) : Y.{w} := ⟨index x.val % 2⟩

theorem q_cont : Continuous (q.{v,w}) := by
  have : DiscreteTopology (endsᶜ : Set E.{v}) := discreteTopology_iff_isOpen_singleton.mpr (fun x => by
    obtain ⟨n, hn⟩ := interior_index x.property
    exact open_sub_j x n hn)
  exact continuous_of_discreteTopology

abbrev fiber (y : Y.{w}) : Set E.{v} := fiberWithZ ends q y

theorem ends_fiber (y : Y.{w}) : ends ⊆ fiber.{v,w} y := subset_union_right

@[local simp] theorem j_fiber (n : ℤ) (y : Y.{w}) : j n ∈ fiber.{v,w} y ↔ n % 2 = y.down := by
  constructor
  · rintro (⟨⟨x, hx⟩, hq, rfl⟩ | he)
    · exact congrArg ULift.down hq
    · exact (j_not_ends n he).elim
  · intro h
    exact Or.inl ⟨⟨j n, j_not_ends n⟩, ULift.ext _ _ h, rfl⟩

theorem invFiber (y : Y.{w}) : InvariantSet G.{u} (fiber.{v,w} y) := by
  intro g x hx
  revert hx
  induction x using casesE with
  | ht => simp [smul_eq]
  | hb => simp [smul_eq]
  | hi n =>
    simp only [smul_eq, shift_j, j_fiber]
    omega

theorem ends_fixed (g : G.{u}) {x : E.{v}} (hx : x ∈ ends) : g • x = x := by
  rcases (mem_ends x).mp hx with rfl | rfl <;> simp [smul_eq]

def delta {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (x : S) : TestFunctions S := by
  classical
  exact if h : IsOpen ({x} : Set S) then ind ⟨isClosed_singleton, h⟩ else 0

theorem delta_at {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    {x : S} (h : IsOpen ({x} : Set S)) : (delta x).val x = 1 := by
  classical
  simp [delta, h, ind]

theorem delta_other {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    {x a : S} (h : a ≠ x) : (delta x).val a = 0 := by
  classical
  by_cases ho : IsOpen ({x} : Set S) <;> simp [delta, ho, ind, h]

theorem dist_zero_of_finite {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (D : Distribution S) (f : TestFunctions S) (hf : HasFiniteSupport f.val)
    (hi : ∀ x, f.val x ≠ 0 → IsOpen ({x} : Set S))
    (hD : ∀ x, f.val x ≠ 0 → D (delta x) = 0) : D f = 0 := by
  classical
  let s := hf.toFinset
  have hs (x : S) : x ∈ s ↔ f.val x ≠ 0 := hf.mem_toFinset
  have eqsum : (∑ x ∈ s, f.val x • delta x) = f := by
    apply Subtype.ext
    funext a
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a ∈ s
    · rw [Finset.sum_eq_single a]
      · rw [delta_at (hi a ((hs a).mp ha)), mul_one]
      · intro x _ hxa
        rw [delta_other hxa.symm, mul_zero]
      · exact fun h => (h ha).elim
    · rw [Finset.sum_eq_zero, not_ne_iff.mp (mt (hs a).mpr ha)]
      intro x hx
      have hxa : a ≠ x := fun he => ha (by simpa only [he] using hx)
      rw [delta_other hxa, mul_zero]
  rw [← eqsum, map_sum]
  apply Finset.sum_eq_zero
  intro x hx
  rw [map_smul, hD x ((hs x).mp hx), smul_zero]

local instance : CompactSpace (ends : Set E.{v}) := compact_of_ends Subset.rfl
local instance fiberCompact (y : Y.{w}) : CompactSpace (fiber.{v,w} y) :=
  compact_of_ends (ends_fiber y)

def rayTest {S : Set E.{v}} [CompactSpace S] (k : ℤ) : TestFunctions S :=
  ind ((rayClopen k).preimage continuous_subtype_val)

theorem rayTest_apply {S : Set E.{v}} [CompactSpace S] (k : ℤ) (x : S) :
    (rayTest k).val x = if j k < x.val then 1 else 0 := by
  let U : Set S := Subtype.val ⁻¹' Ioi (j k)
  change U.indicator (fun _ => (1 : ℂ)) x = _
  split_ifs with hx
  · exact indicator_of_mem (s := U) (a := x) hx _
  · exact indicator_of_notMem (s := U) (a := x) hx _

def leftTest {S : Set E.{v}} [CompactSpace S] : TestFunctions S :=
  ind ((rayClopen 0).compl.preimage continuous_subtype_val)

theorem leftTest_apply {S : Set E.{v}} [CompactSpace S] (x : S) :
    (leftTest (S := S)).val x = if j 0 < x.val then 0 else 1 := by
  let U : Set S := Subtype.val ⁻¹' (Ioi (j 0))ᶜ
  change U.indicator (fun _ => (1 : ℂ)) x = _
  split_ifs with hx
  · exact indicator_of_notMem (s := U) (a := x) (fun hn => hn hx) _
  · exact indicator_of_mem (s := U) (a := x) hx _

theorem fiber_act_cont (y : Y.{w}) (g : G.{u}) :
    Continuous (restrictedAction (invFiber y : InvariantSet G.{u} (fiber.{v,w} y)) g) :=
  ((shift_cont (2 * g.down.toAdd)).comp continuous_subtype_val).subtype_mk _

-- On a parity fiber, a singleton indicator is the difference of two translated rays.
theorem fiber_delta_zero (y : Y.{w}) (D : Distribution (fiber.{v,w} y))
    (hD : D ∈ InvariantDistributions (restrictedAction (invFiber y : InvariantSet G.{u} _)))
    (x : fiber.{v,w} y) (n : ℤ) (hx : x.val = j n) : D (delta x) = 0 := by
  classical
  let g : G.{u} := ⟨Multiplicative.ofAdd 1⟩
  let f : TestFunctions (fiber.{v,w} y) := rayTest (n+1)
  obtain ⟨t, ht, hDt⟩ := hD g f
  have eqdelta : t - f = delta x := by
    apply Subtype.ext
    funext a
    change t.val a - f.val a = (delta x).val a
    rw [ht]
    change (rayTest (n+1)).val (restrictedAction (invFiber y) g a) -
      (rayTest (n+1)).val a = (delta x).val a
    rw [rayTest_apply, rayTest_apply]
    change ((if j (n + 1) < g • a.val then (1 : ℂ) else 0) -
        (if j (n + 1) < a.val then 1 else 0)) = (delta x).val a
    by_cases hax : a = x
    · subst a
      rw [delta_at (open_sub_j x n hx), hx]
      have h₁ : n + 1 < n + 2 * g.down.toAdd := by change n + 1 < n + 2 * 1; omega
      simp [smul_eq, h₁]
    · rw [delta_other hax]
      suffices (j (n + 1) < g • a.val) = (j (n + 1) < a.val) by simp only [this, sub_self]
      apply propext
      have hne : a.val ≠ j n := fun h => hax (Subtype.ext (h.trans hx.symm))
      have hmem := a.property
      revert hne hmem
      generalize a.val = z
      induction z using casesE with
      | ht => simp [smul_eq]
      | hb => simp [smul_eq]
      | hi m =>
        simp only [ne_eq, j_inj, j_fiber, smul_eq, shift_j, j_lt]
        change m ≠ n → m % 2 = y.down → (n + 1 < m + 2 * 1 ↔ n + 1 < m)
        have hn := (j_fiber n y).mp (hx ▸ x.property)
        omega
  rw [← eqdelta, map_sub, hDt, sub_self]

def bz : (ends : Set E.{v}) := ⟨⊥, bot_ends⟩
def tz : (ends : Set E.{v}) := ⟨⊤, top_ends⟩

theorem fiber_hyp (y : Y.{w}) :
    InvariantDistributions (restrictedAction (invFiber y : InvariantSet G.{u} (fiber.{v,w} y))) =
      pushforwardDistributions (Set.inclusion (ends_fiber y))
        (InvariantDistributions (restrictedAction (invEnds : InvariantSet G.{u} (ends : Set E.{v})))) := by
  ext D
  constructor
  · intro hD
    let l : TestFunctions (fiber.{v,w} y) := leftTest
    let r : TestFunctions (fiber.{v,w} y) := rayTest 0
    let B : Distribution (ends : Set E.{v}) :=
      { toFun := fun f => D l * f.val bz + D r * f.val tz
        map_add' := fun f h => by
          change D l * (f.val bz + h.val bz) + D r * (f.val tz + h.val tz) = _
          ring
        map_smul' := fun c f => by
          change D l * (c * f.val bz) + D r * (c * f.val tz) =
            c * (D l * f.val bz + D r * f.val tz)
          ring }
    refine ⟨B, ?_, ?_⟩
    · intro g f
      refine ⟨f, fun x => ?_, rfl⟩
      exact congrArg f.val (Subtype.ext (ends_fixed g x.property).symm)
    · intro f
      let p : ↥(ends : Set E.{v}) → fiber.{v,w} y := Set.inclusion (ends_fiber y)
      have hp : Continuous p := continuous_subtype_val.subtype_mk _
      let h := pull p hp f
      refine ⟨h, fun _ => rfl, ?_⟩
      let f₀ := f - (h.val bz • l + h.val tz • r)
      have hz (x : fiber.{v,w} y) (hx : x.val ∈ ends) : f₀.val x = 0 := by
        rcases x with ⟨x, hxy⟩
        rcases (mem_ends x).mp hx with rfl | rfl
        · change f.val ⟨⊥, hxy⟩ -
            (f.val ⟨⊥, hxy⟩ * l.val ⟨⊥, hxy⟩ + f.val ⟨⊤, ends_fiber y top_ends⟩ * r.val ⟨⊥, hxy⟩) = 0
          simp [l, r, leftTest_apply, rayTest_apply, (bot_lt_j 0).not_gt]
        · change f.val ⟨⊤, hxy⟩ -
            (f.val ⟨⊥, ends_fiber y bot_ends⟩ * l.val ⟨⊤, hxy⟩ + f.val ⟨⊤, hxy⟩ * r.val ⟨⊤, hxy⟩) = 0
          simp [l, r, leftTest_apply, rayTest_apply]
      have hindex (a : fiber.{v,w} y) (ha : f₀.val a ≠ 0) : ∃ n, a.val = j n :=
        interior_index (fun he => ha (hz a he))
      have hzero : D f₀ = 0 := by
        refine dist_zero_of_finite D f₀ (finite_away (testLC f₀) hz) ?_ ?_
        · intro a ha
          obtain ⟨n, hn⟩ := hindex a ha
          exact open_sub_j a n hn
        · intro a ha
          obtain ⟨n, hn⟩ := hindex a ha
          exact fiber_delta_zero y D hD a n hn
      dsimp [f₀] at hzero
      rw [map_sub, map_add, map_smul, map_smul, sub_eq_zero] at hzero
      change D f = D l * h.val bz + D r * h.val tz
      simpa only [smul_eq_mul, mul_comm] using hzero
  · rintro ⟨B, _, hB⟩ g f
    let t := pull _ (fiber_act_cont.{v,w,u} y g) f
    refine ⟨t, fun _ => rfl, ?_⟩
    obtain ⟨a, ha, hva⟩ := hB t
    obtain ⟨b, hb, hvb⟩ := hB f
    rw [hva, hvb]
    congr 1
    apply Subtype.ext
    funext x
    rw [ha, hb]
    exact congrArg f.val (Subtype.ext (ends_fixed g x.property))

-- Pair the even and odd orbits. Each difference vanishes near the two endpoints.
def pairDiff (f : TestFunctions E.{v}) (n : ℤ) : ℂ :=
  f.val (j (2*n)) - f.val (j (2*n+1))

theorem pairDiff_finite (f : TestFunctions E.{v}) : HasFiniteSupport (pairDiff f) := by
  let t := pull _ (shift_cont.{v} 1) f
  have hc : HasFiniteSupport (f - t).val := by
    refine finiteSupport (testLC (f - t)) (fun x => ?_)
    induction x using casesE with
    | ht => exact fun hx => (hx (sub_self _)).elim
    | hb => exact fun hx => (hx (sub_self _)).elim
    | hi n => exact fun _ => open_j n
  exact HasFiniteSupport.comp_of_injective
    (g := fun n : ℤ => j (2*n)) (fun x y h => by
      have hh := j_inj.mp h
      omega) hc

def globalD : Distribution E.{v} where
  toFun f := ∑ᶠ n : ℤ, pairDiff f n
  map_add' f h := by
    have eq : pairDiff (f+h) = fun n => pairDiff f n + pairDiff h n := by
      funext n
      change (f.val (j (2*n)) + h.val (j (2*n))) -
        (f.val (j (2*n+1)) + h.val (j (2*n+1))) = _
      unfold pairDiff
      ring
    rw [eq, finsum_add_distrib (pairDiff_finite f) (pairDiff_finite h)]
  map_smul' c f := by
    have eq : pairDiff (c • f) = fun n => pairDiff f n • c := by
      funext n
      change c * f.val (j (2*n)) - c * f.val (j (2*n+1)) = _
      unfold pairDiff
      rw [smul_eq_mul]
      ring
    rw [eq, ← finsum_smul]
    exact mul_comm _ _

theorem global_inv :
    globalD.{v} ∈ InvariantDistributions (fun (g : G.{u}) (x : E.{v}) => g • x) := by
  intro g f
  let t := pull _ (shift_cont (2 * g.down.toAdd)) f
  refine ⟨t, fun _ => rfl, ?_⟩
  change (∑ᶠ n : ℤ, pairDiff t n) = ∑ᶠ n : ℤ, pairDiff f n
  convert finsum_comp_equiv (Equiv.addRight g.down.toAdd) (f := pairDiff f) using 1
  congr 1
  funext n
  change f.val (j (2*n + 2*g.down.toAdd)) - f.val (j (2*n+1 + 2*g.down.toAdd)) =
    f.val (j (2*(n+g.down.toAdd))) - f.val (j (2*(n+g.down.toAdd)+1))
  have ha : 2*n + 2*g.down.toAdd = 2*(n+g.down.toAdd) := by ring
  have hb : 2*n+1 + 2*g.down.toAdd = 2*(n+g.down.toAdd)+1 := by ring
  rw [ha, hb]

theorem global_not_pushed :
    globalD.{v} ∉ pushforwardDistributions (Subtype.val : ↥(ends : Set E.{v}) → E.{v})
      (InvariantDistributions (restrictedAction (invEnds : InvariantSet G.{u} _))) := by
  rintro ⟨D, _, hD⟩
  let f : TestFunctions E.{v} := delta (j 0)
  have f1 : globalD f = 1 := by
    change (∑ᶠ n : ℤ, pairDiff f n) = 1
    have odd_ne (n : ℤ) : j (2*n+1) ≠ j 0 := by simp only [ne_eq, j_inj]; omega
    rw [finsum_eq_single _ 0]
    · change (delta (j 0)).val (j 0) - (delta (j 0)).val (j 1) = 1
      have h1 : j 1 ≠ (j 0 : E.{v}) := odd_ne 0
      rw [delta_at (open_j 0), delta_other h1, sub_zero]
    · intro n hn
      have even_ne : j (2*n) ≠ j 0 := by simp only [ne_eq, j_inj]; omega
      unfold pairDiff
      rw [delta_other even_ne, delta_other (odd_ne n), sub_zero]
  obtain ⟨h, hh, hval⟩ := hD f
  have h0 : h = 0 := by
    apply Subtype.ext
    funext x
    rw [hh]
    have hn : x.val ≠ j 0 := fun h => j_not_ends 0 (h ▸ x.property)
    exact delta_other hn
  rw [h0, map_zero, f1] at hval
  exact one_ne_zero hval

end

end LocalizationCounterexample

open LocalizationCounterexample
open scoped LocalizationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247345.main) := by
  intro h
  have hev := h G E Y ends (closed_of_ends Subset.rfl) invEnds q q_cont invFiber
    (fun _ => (closed_of_ends Subset.rfl).preimage continuous_subtype_val) fiber_hyp
  exact global_not_pushed (hev ▸ global_inv)
