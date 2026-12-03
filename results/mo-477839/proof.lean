-- sprint: S78
-- model: gpt-6.2-astra
import OMAStatements.S_mo_477839
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
import Mathlib.Topology.Sheaves.Sheafify




open AlgebraicGeometry CategoryTheory
open OMA.S_mo_477839

namespace OMA.Mo477839

abbrev Plane := Polynomial (Polynomial ℚ)

noncomputable def evaluation (q : ℚ) : Plane →ₐ[ℚ] ℚ :=
  (Polynomial.aeval q).comp
    ((Polynomial.aeval (0 : Polynomial ℚ)).restrictScalars ℚ)

def pinched : Subalgebra ℚ Plane where
  carrier := {p | evaluation 0 p = evaluation 1 p}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change evaluation 0 x = evaluation 1 x at hx
    change evaluation 0 y = evaluation 1 y at hy
    change evaluation 0 (x + y) = evaluation 1 (x + y)
    rw [map_add, map_add, hx, hy]
  mul_mem' := by
    intro x y hx hy
    change evaluation 0 x = evaluation 1 x at hx
    change evaluation 0 y = evaluation 1 y at hy
    change evaluation 0 (x * y) = evaluation 1 (x * y)
    rw [map_mul, map_mul, hx, hy]
  algebraMap_mem' := by
    intro q
    change evaluation 0 (algebraMap ℚ Plane q) =
      evaluation 1 (algebraMap ℚ Plane q)
    rw [AlgHom.commutes, AlgHom.commutes]

abbrev Pinched := ↥pinched

noncomputable def coordinate : Plane := Polynomial.C Polynomial.X

lemma evaluate_coordinate (q : ℚ) : evaluation q coordinate = q := by
  simp [evaluation, coordinate]

lemma balanced (p : Plane) :
    p - algebraMap ℚ Plane (evaluation 1 p - evaluation 0 p) * coordinate ∈ pinched := by
  change evaluation 0 _ = evaluation 1 _
  simp only [map_sub, map_mul, AlgHom.commutes, evaluate_coordinate, Algebra.algebraMap_self_apply,
    mul_zero, mul_one, sub_zero]
  ring

lemma plane_finite : Module.Finite Pinched Plane := by
  apply Module.Finite.of_fg_top
  refine ⟨{1, coordinate}, ?_⟩
  apply top_unique
  intro p _
  let q : ℚ := evaluation 1 p - evaluation 0 p
  let a : Pinched := ⟨p - algebraMap ℚ Plane q * coordinate, balanced p⟩
  have ha : (1 : Plane) ∈ Submodule.span Pinched (↑({1, coordinate} : Finset Plane) : Set Plane) :=
    Submodule.subset_span (by simp)
  have hc : coordinate ∈ Submodule.span Pinched (↑({1, coordinate} : Finset Plane) : Set Plane) :=
    Submodule.subset_span (by simp)
  have hp : a • (1 : Plane) + (algebraMap ℚ Pinched q) • coordinate = p := by
    change (p - algebraMap ℚ Plane q * coordinate) * 1 +
      algebraMap ℚ Plane q * coordinate = p
    rw [mul_one, sub_add_cancel]
  rw [← hp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hc)

def fiber (u : ℚ) : Submodule Pinched Plane where
  carrier := {p | evaluation 1 p = u * evaluation 0 p}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change evaluation 1 x = u * evaluation 0 x at hx
    change evaluation 1 y = u * evaluation 0 y at hy
    change evaluation 1 (x + y) = u * evaluation 0 (x + y)
    rw [map_add, map_add, hx, hy, mul_add]
  smul_mem' := by
    intro a x hx
    change evaluation 1 x = u * evaluation 0 x at hx
    change evaluation 1 ((a : Plane) * x) = u * evaluation 0 ((a : Plane) * x)
    have ha : evaluation 0 (a : Plane) = evaluation 1 (a : Plane) := a.property
    rw [map_mul, map_mul, hx, ha]
    ring

lemma in_fiber {u : ℚ} (p : fiber u) :
    evaluation 1 (p : Plane) = u * evaluation 0 (p : Plane) :=
  p.property

lemma fiber_mul {u v : ℚ} {p q : Plane} (hp : p ∈ fiber u) (hq : q ∈ fiber v) :
    p * q ∈ fiber (u * v) := by
  change evaluation 1 p = u * evaluation 0 p at hp
  change evaluation 1 q = v * evaluation 0 q at hq
  change evaluation 1 (p * q) = (u * v) * evaluation 0 (p * q)
  rw [map_mul, map_mul, hp, hq]
  ring

noncomputable def frame (u : ℚ) : Plane := 1 + algebraMap ℚ Plane (u - 1) * coordinate

lemma frame_zero (u : ℚ) : evaluation 0 (frame u) = 1 := by
  simp [frame, evaluate_coordinate]

lemma frame_one (u : ℚ) : evaluation 1 (frame u) = u := by
  simp only [frame, map_add, map_mul, map_one, AlgHom.commutes,
    Algebra.algebraMap_self_apply, evaluate_coordinate, mul_one]
  ring

lemma frame_mem (u : ℚ) : frame u ∈ fiber u := by
  change evaluation 1 (frame u) = u * evaluation 0 (frame u)
  rw [frame_zero, frame_one, mul_one]

lemma dual_frames (u : ℚ) (hu : u ≠ 0) :
    ∃ (a b : fiber u) (c d : fiber u⁻¹),
      (a : Plane) * c + (b : Plane) * d = 1 := by
  let p := frame u
  let q := frame u⁻¹
  have hp0 : evaluation 0 p = 1 := frame_zero u
  have hp1 : evaluation 1 p = u := frame_one u
  have hq0 : evaluation 0 q = 1 := frame_zero _
  have hq1 : evaluation 1 q = u⁻¹ := frame_one _
  have h0 : evaluation 0 (p * q) = 1 := by rw [map_mul, hp0, hq0, mul_one]
  have h1 : evaluation 1 (p * q) = 1 := by rw [map_mul, hp1, hq1, mul_inv_cancel₀ hu]
  have hb (v : ℚ) : 1 - p * q ∈ fiber v := by
    change evaluation 1 (1 - p * q) = v * evaluation 0 (1 - p * q)
    rw [map_sub, map_sub, map_one, map_one, h1, h0, sub_self, mul_zero]
  have hc : q * (2 - p * q) ∈ fiber u⁻¹ := by
    change evaluation 1 _ = u⁻¹ * evaluation 0 _
    simp only [map_mul, map_sub, map_ofNat, hq0, hq1, h0, h1, one_mul]
  refine ⟨⟨p, frame_mem u⟩, ⟨1 - p * q, hb u⟩,
    ⟨q * (2 - p * q), hc⟩, ⟨1 - p * q, hb u⁻¹⟩, ?_⟩
  change p * (q * (2 - p * q)) + (1 - p * q) * (1 - p * q) = 1
  ring

noncomputable def pairingCoeff (u : ℚ) (hu : u ≠ 0) (p : fiber u) (q : fiber u⁻¹) : Pinched :=
  ⟨(p : Plane) * q, by
    change evaluation 0 ((p : Plane) * q) = evaluation 1 ((p : Plane) * q)
    rw [map_mul, map_mul, in_fiber p, in_fiber q]
    calc
      _ = (u * u⁻¹) * (evaluation 0 (p : Plane) * evaluation 0 (q : Plane)) := by
        rw [mul_inv_cancel₀ hu, one_mul]
      _ = _ := by ring⟩

lemma fiber_linear_scalar (u v : ℚ) (hu : u ≠ 0)
    (f : fiber u →ₗ[Pinched] fiber v) :
    ∃ b : Plane, ∀ p : fiber u, (f p : Plane) = (p : Plane) * b := by
  obtain ⟨a, b, c, d, hab⟩ := dual_frames u hu
  refine ⟨(f a : Plane) * c + (f b : Plane) * d, fun p => ?_⟩
  have h : p = pairingCoeff u hu p c • a + pairingCoeff u hu p d • b := by
    apply Subtype.ext
    change (p : Plane) = ((p : Plane) * c) * a + ((p : Plane) * d) * b
    calc
      _ = (p : Plane) * ((a : Plane) * c + (b : Plane) * d) := by rw [hab, mul_one]
      _ = _ := by ring
  calc
    (f p : Plane) = (f (pairingCoeff u hu p c • a + pairingCoeff u hu p d • b) : Plane) :=
      congrArg (fun x : fiber u => (f x : Plane)) h
    _ = (p : Plane) * ((f a : Plane) * c + (f b : Plane) * d) := by
      rw [map_add, map_smul, map_smul]
      change ((p : Plane) * c) * (f a : Plane) + ((p : Plane) * d) * (f b : Plane) = _
      ring

lemma fiber_iso_unit (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0)
    (e : fiber u ≃ₗ[Pinched] fiber v) :
    ∃ b : Plane, IsUnit b ∧ ∀ p : fiber u, (e p : Plane) = (p : Plane) * b := by
  obtain ⟨b, hb⟩ := fiber_linear_scalar u v hu e.toLinearMap
  obtain ⟨c, hc⟩ := fiber_linear_scalar v u hv e.symm.toLinearMap
  let p : fiber u := ⟨frame u, frame_mem u⟩
  have hp : (p : Plane) ≠ 0 := by
    intro he
    have h := congrArg (evaluation 0) he
    change evaluation 0 (frame u) = evaluation 0 0 at h
    rw [frame_zero, map_zero] at h
    exact one_ne_zero h
  have hbc : (p : Plane) * (b * c) = (p : Plane) * 1 := by
    have hh := hc (e p)
    change (e.symm (e p) : Plane) = (e p : Plane) * c at hh
    have hb' : (e p : Plane) = (p : Plane) * b := hb p
    rw [← mul_assoc, mul_one, ← hb', ← hh, e.symm_apply_apply]
  have hbc' : b * c = 1 := mul_left_cancel₀ hp hbc
  exact ⟨b, ⟨⟨b, c, hbc', (mul_comm c b).trans hbc'⟩, rfl⟩, hb⟩


/- The fiber and tensor-algebra lemmas are credited to the preceding factory attempt. -/
lemma plane_unit_evaluations {b : Plane} (hb : IsUnit b) :
    evaluation 0 b = evaluation 1 b := by
  obtain ⟨q, hq, rfl⟩ := Polynomial.isUnit_iff.mp hb
  obtain ⟨q, _, rfl⟩ := Polynomial.isUnit_iff.mp hq
  simp [evaluation]

lemma fibers_distinct (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0)
    (e : fiber u ≃ₗ[Pinched] fiber v) : u = v := by
  obtain ⟨b, hb, he⟩ := fiber_iso_unit u v hu hv e
  let p : fiber u := ⟨frame u, frame_mem u⟩
  have hh : evaluation 1 ((frame u) * b) = v * evaluation 0 ((frame u) * b) := by
    simpa only [he p] using in_fiber (e p)
  rw [map_mul, map_mul, frame_one, frame_zero, one_mul, ← plane_unit_evaluations hb] at hh
  exact mul_right_cancel₀ (hb.map (evaluation 0).toRingHom).ne_zero hh

open scoped TensorProduct

noncomputable def fiberProduct (u v : ℚ) : fiber u →ₗ[Pinched] fiber v →ₗ[Pinched] fiber (u * v) where
  toFun p :=
    { toFun := fun q => ⟨(p : Plane) * q, fiber_mul p.property q.property⟩
      map_add' := fun a b => Subtype.ext (mul_add _ _ _)
      map_smul' := fun a b => Subtype.ext (by
        change (p : Plane) * ((a : Plane) * (b : Plane)) = (a : Plane) * ((p : Plane) * (b : Plane))
        ring) }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    exact add_mul (a : Plane) (b : Plane) (q : Plane)
  map_smul' := by
    intro a b
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    change ((a : Plane) * (b : Plane)) * (q : Plane) = (a : Plane) * ((b : Plane) * (q : Plane))
    exact mul_assoc _ _ _

noncomputable def fiberTensor (u v : ℚ) :
    fiber u ⊗[Pinched] fiber v →ₗ[Pinched] fiber (u * v) :=
  TensorProduct.lift (fiberProduct u v)

lemma product_bijective (u v : ℚ) (hu : u ≠ 0) :
    Function.Bijective (fiberTensor u v) := by
  obtain ⟨a, b, c, d, h⟩ := dual_frames u hu
  have huv : u⁻¹ * (u * v) = v := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  let mulBack (t : fiber u⁻¹) : fiber (u * v) →ₗ[Pinched] fiber v :=
    { toFun := fun x => ⟨(t : Plane) * x, by simpa only [huv] using fiber_mul t.property x.property⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun k x => Subtype.ext (by
        change (t : Plane) * ((k : Plane) * (x : Plane)) = (k : Plane) * ((t : Plane) * (x : Plane))
        ring) }
  let back : fiber (u * v) →ₗ[Pinched] fiber u ⊗[Pinched] fiber v :=
    ((TensorProduct.mk Pinched (fiber u) (fiber v) a).comp (mulBack c)) +
      ((TensorProduct.mk Pinched (fiber u) (fiber v) b).comp (mulBack d))
  have hback (x : fiber (u * v)) :
      back x = a ⊗ₜ[Pinched] mulBack c x + b ⊗ₜ[Pinched] mulBack d x := rfl
  have hprod (p : fiber u) (q : fiber v) :
      (fiberTensor u v (p ⊗ₜ[Pinched] q) : Plane) = (p : Plane) * q := rfl
  have hinv : Function.LeftInverse back (fiberTensor u v) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul p q =>
      have hmove (t : fiber u⁻¹) :
          mulBack t (fiberTensor u v (p ⊗ₜ[Pinched] q)) = pairingCoeff u hu p t • q := by
        apply Subtype.ext
        change (t : Plane) * ((p : Plane) * q) = ((p : Plane) * t) * q
        ring
      rw [hback, hmove, hmove, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.add_tmul]
      congr 1
      apply Subtype.ext
      change ((p : Plane) * c) * a + ((p : Plane) * d) * b = (p : Plane)
      calc
        _ = (p : Plane) * ((a : Plane) * c + (b : Plane) * d) := by ring
        _ = _ := by rw [h, mul_one]
  have hsurj : Function.RightInverse back (fiberTensor u v) := by
    intro x
    rw [hback, map_add]
    apply Subtype.ext
    change (fiberTensor u v (a ⊗ₜ[Pinched] mulBack c x) : Plane) +
      (fiberTensor u v (b ⊗ₜ[Pinched] mulBack d x) : Plane) = _
    rw [hprod, hprod]
    change (a : Plane) * ((c : Plane) * x) + (b : Plane) * ((d : Plane) * x) = _
    calc
      _ = ((a : Plane) * c + (b : Plane) * d) * (x : Plane) := by ring
      _ = _ := by rw [h, one_mul]
  exact ⟨hinv.injective, hsurj.surjective⟩

noncomputable abbrev X := Scheme.Spec.obj (Opposite.op (CommRingCat.of Pinched))

noncomputable def fiberObj (u : ℚ) : ModuleCat Pinched := by
  let ab : AddCommGroup ↥(fiber u) :=
    @Submodule.addCommGroup Pinched Plane _ _ (inferInstance : Module Pinched Plane) (fiber u)
  exact @ModuleCat.of Pinched _ ↥(fiber u) ab (Submodule.module (fiber u))

/-- The parameter family realized as actual sheaves of modules. -/
noncomputable def twistSheaf (u : ℚˣ) : X.Modules :=
  AlgebraicGeometry.tilde (R := CommRingCat.of Pinched) (fiberObj u)

/-- The abstract module classification persists in the exact sheaf category. -/
theorem twistSheaf_distinct {u v : ℚˣ} (e : twistSheaf u ≅ twistSheaf v) : u = v := by
  let i : fiberObj u ≅ fiberObj v :=
    (AlgebraicGeometry.tilde.fullyFaithfulFunctor (R := CommRingCat.of Pinched)).preimageIso e
  have hi : fiber (u : ℚ) ≃ₗ[Pinched] fiber (v : ℚ) := i.toLinearEquiv
  exact Units.ext (fibers_distinct _ _ u.ne_zero v.ne_zero hi)

/-- No finite family of rationals can generate the units, since its valuations
vanish at all primes larger than the numerators and denominators of the family. -/
theorem ratUnits_not_fg : ¬ Group.FG ℚˣ := by
  classical
  intro hf
  obtain ⟨s, hs⟩ := Group.fg_def.mp hf
  let bound (z : ℚˣ) := (z : ℚ).num.natAbs + (z : ℚ).den
  obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (s.sup bound + 1)
  let : Fact p.Prime := ⟨hpPrime⟩
  let val : ℚˣ →* Multiplicative ℤ :=
    { toFun := fun u => Multiplicative.ofAdd (padicValRat p (u : ℚ))
      map_one' := by simp
      map_mul' := fun u v => congrArg Multiplicative.ofAdd
        (padicValRat.mul (p := p) u.ne_zero v.ne_zero) }
  have hz : (s : Set ℚˣ) ⊆ val.ker := by
    intro u hu
    have huLess : bound u < p := (Nat.lt_succ_of_le (Finset.le_sup (f := bound) hu)).trans_le hp
    have hn : (u : ℚ).num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr u.ne_zero)
    have hd : (u : ℚ).den ≠ 0 := (u : ℚ).pos.ne'
    have hnp : ¬ p ∣ (u : ℚ).num.natAbs :=
      fun h => (not_le_of_gt (lt_of_le_of_lt (Nat.le_add_right _ _) huLess))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
    have hdp : ¬ p ∣ (u : ℚ).den :=
      fun h => (not_le_of_gt (lt_of_le_of_lt (Nat.le_add_left _ _) huLess))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h)
    change Multiplicative.ofAdd (padicValRat p (u : ℚ)) = 1
    simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnp,
      padicValNat.eq_zero_of_not_dvd hdp]
  have htop : (⊤ : Subgroup ℚˣ) ≤ val.ker := hs ▸ (Subgroup.closure_le val.ker).mpr hz
  let q : ℚˣ := Units.mk0 (p : ℚ) (by exact_mod_cast hpPrime.ne_zero)
  have he : val q = 1 := htop (show q ∈ (⊤ : Subgroup ℚˣ) from Subgroup.mem_top q)
  have he' : padicValRat p (p : ℚ) = 0 := congrArg Multiplicative.toAdd he
  rw [padicValRat.of_nat, padicValNat.self hpPrime.one_lt] at he'
  omega

/-- An injective copy of the rational units obstructs finite generation of any
abelian group. -/
theorem not_fg_of_ratUnits {G : Type*} [CommGroup G]
    (f : ℚˣ →* G) (hf : Function.Injective f) : ¬ Group.FG G := by
  intro hfg
  let : Group.FG G := hfg
  let : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hfg)
  have hmod : Module.Finite ℤ (Additive ℚˣ) :=
    Module.Finite.of_injective f.toAdditive.toIntLinearMap hf
  exact ratUnits_not_fg (GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hmod))

end OMA.Mo477839


open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory
open OMA.S_mo_477839

namespace OMA.Mo477839

section

variable (X : Scheme)

private noncomputable abbrev moduleSheafification :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

private noncomputable abbrev moduleForget := SheafOfModules.forget X.ringCatSheaf

noncomputable def tensorCongr {L M P Q : X.Modules} (e : L ≅ M) (f : P ≅ Q) :
    tensorSheaves X L P ≅ tensorSheaves X M Q := by
  letI : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    (inferInstance : MonoidalCategory (PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))
  exact (moduleSheafification X).mapIso (MonoidalCategory.tensorIso
    ((moduleForget X).mapIso e) ((moduleForget X).mapIso f))

noncomputable def tensorComm (L M : X.Modules) :
    tensorSheaves X L M ≅ tensorSheaves X M L := by
  letI : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    (inferInstance : MonoidalCategory (PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))
  letI : SymmetricCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    (inferInstance : SymmetricCategory (PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))
  exact (moduleSheafification X).mapIso (BraidedCategory.braiding
    ((moduleForget X).obj L) ((moduleForget X).obj M))

noncomputable def sheafificationForgetIso (L : X.Modules) :
    (moduleSheafification X).obj ((moduleForget X).obj L) ≅ L := by
  let α := 𝟙 X.ringCatSheaf.obj
  let adj := PresheafOfModules.sheafificationAdjunction α
  have hc : IsIso adj.counit := by
    dsimp [adj, α]
    infer_instance
  have hp : IsIso (adj.counit.app L) := (NatTrans.isIso_iff_isIso_app adj.counit).mp hc L
  exact @asIso _ _ _ _ (adj.counit.app L) hp

noncomputable def tensorUnit (L : X.Modules) :
    tensorSheaves X L (SheafOfModules.unit X.ringCatSheaf) ≅ L := by
  letI : MonoidalCategoryStruct (PresheafOfModules X.ringCatSheaf.obj) :=
    (inferInstance : MonoidalCategoryStruct
      (PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))
  exact (moduleSheafification X).mapIso (ρ_ ((moduleForget X).obj L)) ≪≫
    sheafificationForgetIso X L

/-- Isomorphism classes of the actual module sheaves appearing in the statement. -/
def moduleIsoSetoid : Setoid X.Modules where
  r L M := Nonempty (L ≅ M)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

abbrev ModuleClasses := Quotient (moduleIsoSetoid X)

def moduleClass (L : X.Modules) : ModuleClasses X := Quotient.mk _ L

theorem moduleClass_eq {L M : X.Modules} :
    moduleClass X L = moduleClass X M ↔ Nonempty (L ≅ M) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := moduleIsoSetoid X) h⟩

noncomputable def moduleClassMul : ModuleClasses X → ModuleClasses X → ModuleClasses X :=
  Quotient.map₂ (tensorSheaves X) (fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨tensorCongr X e f⟩)

noncomputable def moduleClassOne : ModuleClasses X := moduleClass X (SheafOfModules.unit X.ringCatSheaf)

/-- The commutative monoid of isomorphism classes depends only on associativity
up to isomorphism. The commutative group of its units is the Picard group. -/
noncomputable abbrev moduleClassCommMonoid
    (assoc : ∀ L M N : X.Modules, Nonempty
      (tensorSheaves X (tensorSheaves X L M) N ≅ tensorSheaves X L (tensorSheaves X M N))) :
    CommMonoid (ModuleClasses X) where
  one := moduleClassOne X
  mul := moduleClassMul X
  mul_comm := fun a b => Quotient.inductionOn₂ a b
    fun L M => (moduleClass_eq X).2 ⟨tensorComm X L M⟩
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c
    fun L M N => (moduleClass_eq X).2 (assoc L M N)
  mul_one := fun a => Quotient.inductionOn a fun L => (moduleClass_eq X).2 ⟨tensorUnit X L⟩
  one_mul := fun a => Quotient.inductionOn a fun L =>
    (moduleClass_eq X).2 ⟨tensorComm X (SheafOfModules.unit X.ringCatSheaf) L ≪≫ tensorUnit X L⟩

variable
    (assoc : ∀ L M N : X.Modules, Nonempty
      (tensorSheaves X (tensorSheaves X L M) N ≅ tensorSheaves X L (tensorSheaves X M N)))

/-- The finite-word generation predicate in the audited statement implies finite
generation of the unit group of the tensor isomorphism-class monoid. -/
theorem group_fg_of_picardFinitelyGenerated (h : picardFinitelyGenerated X) :
    letI := moduleClassCommMonoid X assoc
    Group.FG (ModuleClasses X)ˣ := by
  classical
  let cm : CommMonoid (ModuleClasses X) := moduleClassCommMonoid X assoc
  obtain ⟨n, gen, inv, hInv, hGen⟩ := h
  let g (i : Fin n) : (ModuleClasses X)ˣ :=
    Units.mkOfMulEqOne (moduleClass X (gen i)) (moduleClass X (inv i))
      ((moduleClass_eq X).2 (hInv i))
  let letter : Fin n ⊕ Fin n → (ModuleClasses X)ˣ := Sum.elim g (fun i => (g i)⁻¹)
  let s := (Finset.univ : Finset (Fin n)).image g
  apply Group.fg_def.mpr
  use s
  apply top_unique
  intro u _
  obtain ⟨L, hL⟩ := Quotient.exists_rep (u : ModuleClasses X)
  obtain ⟨M, hM⟩ := Quotient.exists_rep (↑u⁻¹ : ModuleClasses X)
  change moduleClass X L = (u : ModuleClasses X) at hL
  change moduleClass X M = (↑u⁻¹ : ModuleClasses X) at hM
  have hP : moduleClass X (tensorSheaves X L M) =
      moduleClass X (SheafOfModules.unit X.ringCatSheaf) := by
    change moduleClass X L * moduleClass X M = 1
    rw [hL, hM, Units.mul_inv]
  obtain ⟨w, hw⟩ := hGen L ⟨M, (moduleClass_eq X).1 hP⟩
  have hword (w : List (Fin n ⊕ Fin n)) :
      ((w.map letter).prod : ModuleClasses X) =
        moduleClass X (w.foldr (fun i M => tensorSheaves X (Sum.elim gen inv i) M)
          (SheafOfModules.unit X.ringCatSheaf)) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have hi : (letter i : ModuleClasses X) = moduleClass X (Sum.elim gen inv i) := by
        cases i <;> rfl
      simp only [List.map_cons, List.prod_cons, Units.val_mul, ih, hi]
      rfl
  have hprod : (w.map letter).prod = u := Units.ext
    ((hword w).trans (((moduleClass_eq X).2 hw).trans hL))
  rw [← hprod]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  cases i with
  | inl i =>
    apply Subgroup.subset_closure
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  | inr i =>
    apply Subgroup.inv_mem
    apply Subgroup.subset_closure
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

end

end OMA.Mo477839

namespace OMA.Mo477839
/-- The scalar twists force infinite generation once the multiplication and
associativity isomorphisms are available in the audited tensor convention. -/
theorem nonfg_of_twistTensor
    (assoc : ∀ L M N : X.Modules, Nonempty
      (tensorSheaves X (tensorSheaves X L M) N ≅ tensorSheaves X L (tensorSheaves X M N)))
    (eUnit : twistSheaf 1 ≅ SheafOfModules.unit X.ringCatSheaf)
    (eMul : ∀ u v : ℚˣ, tensorSheaves X (twistSheaf u) (twistSheaf v) ≅ twistSheaf (u * v)) :
    ¬ picardFinitelyGenerated X := by
  intro hfg
  let cm : CommMonoid (ModuleClasses X) := moduleClassCommMonoid X assoc
  let f : ℚˣ →* ModuleClasses X :=
    { toFun := fun u => moduleClass X (twistSheaf u)
      map_one' := (moduleClass_eq X).2 ⟨eUnit⟩
      map_mul' := fun u v => ((moduleClass_eq X).2 ⟨eMul u v⟩).symm }
  let h : ℚˣ →* (ModuleClasses X)ˣ := (Units.map f).comp toUnits.toMonoidHom
  have hi : Function.Injective h := by
    intro u v huv
    have hh := congrArg Units.val huv
    change moduleClass X (twistSheaf u) = moduleClass X (twistSheaf v) at hh
    exact twistSheaf_distinct ((moduleClass_eq X).mp hh).some
  exact not_fg_of_ratUnits h hi (group_fg_of_picardFinitelyGenerated X assoc hfg)

end OMA.Mo477839

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

namespace OMA.Mo477839

private noncomputable abbrev affineRing (R : CommRingCat) (U : (Spec R).Opens) : CommRingCat :=
  Γ(Spec R, U)

section

variable {R : CommRingCat.{0}} (U : (Spec R).Opens)


/-- Regard the standard affine section map as a linear map over the base ring. -/
noncomputable def affineSection (M : ModuleCat R) : M →ₗ[R] Γ(tilde M, U) :=
  (tilde.toOpen M U).hom

/-- Apply the sheafification of a linear map on sections of a fixed open. -/
noncomputable def affineSectionMap {M N : ModuleCat R} (f : M ⟶ N) :
    Γ(tilde M, U) →ₗ[(affineRing R U)] Γ(tilde N, U) :=
  ((tilde.map f).val.app (.op U)).hom

theorem affineSection_natural {M N : ModuleCat R} (f : M ⟶ N) (m : M) :
    affineSectionMap U f (affineSection U M m) = affineSection U N (f m) :=
  ConcreteCategory.congr_hom (tilde.toOpen_map_app f U) m

@[simp] theorem affineSectionMap_id {M : ModuleCat R} :
    affineSectionMap U (𝟙 M) = LinearMap.id := by
  rw [affineSectionMap, tilde.map_id]
  rfl

theorem affineSectionMap_comp {M N P : ModuleCat R} (f : M ⟶ N) (g : N ⟶ P) :
    affineSectionMap U (f ≫ g) = (affineSectionMap U g).comp (affineSectionMap U f) := by
  simp only [affineSectionMap, tilde.map_comp]
  rfl

theorem affineSectionMap_add {M N : ModuleCat R} (f g : M ⟶ N) :
    affineSectionMap U (f + g) = affineSectionMap U f + affineSectionMap U g := by
  simp only [affineSectionMap, tilde.map_add]
  rfl

theorem affineSection_self (r : R) :
    affineSection U (ModuleCat.of R R) r = algebraMap R (affineRing R U) r := by
  rfl

private theorem affine_baseChange_pair :
    IsBaseChange (affineRing R U) (affineSection U (ModuleCat.of R (R × R))) := by
  let Free := ModuleCat.of R (R × R)
  let F₁ : Free ⟶ ModuleCat.of R R := ModuleCat.ofHom (LinearMap.fst R R R)
  let F₂ : Free ⟶ ModuleCat.of R R := ModuleCat.ofHom (LinearMap.snd R R R)
  let I₁ : ModuleCat.of R R ⟶ Free := ModuleCat.ofHom (LinearMap.inl R R R)
  let I₂ : ModuleCat.of R R ⟶ Free := ModuleCat.ofHom (LinearMap.inr R R R)
  let P := (affineSectionMap U F₁).prod (affineSectionMap U F₂)
  let Q : (affineRing R U) × (affineRing R U) →ₗ[(affineRing R U)] Γ(tilde Free, U) :=
    (affineSectionMap U I₁).comp (LinearMap.fst (affineRing R U) (affineRing R U) (affineRing R U)) +
      (affineSectionMap U I₂).comp (LinearMap.snd (affineRing R U) (affineRing R U) (affineRing R U))
  have h₁ : F₁ ≫ I₁ + F₂ ≫ I₂ = 𝟙 Free := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1, (0 : R)) + ((0 : R), x.2) = x
    exact Prod.ext (add_zero _) (zero_add _)
  have h₂ : I₁ ≫ F₁ = 𝟙 _ := by apply ModuleCat.hom_ext; exact LinearMap.ext (fun _ => rfl)
  have h₃ : I₂ ≫ F₂ = 𝟙 _ := by apply ModuleCat.hom_ext; exact LinearMap.ext (fun _ => rfl)
  have h₄ : I₁ ≫ F₂ = 0 := by apply ModuleCat.hom_ext; exact LinearMap.ext (fun _ => rfl)
  have h₅ : I₂ ≫ F₁ = 0 := by apply ModuleCat.hom_ext; exact LinearMap.ext (fun _ => rfl)
  have hsum : (affineSectionMap U I₁).comp (affineSectionMap U F₁) +
      (affineSectionMap U I₂).comp (affineSectionMap U F₂) = LinearMap.id := by
    rw [← affineSectionMap_comp, ← affineSectionMap_comp, ← affineSectionMap_add, h₁,
      affineSectionMap_id]
  have hzero {L M : ModuleCat R} : affineSectionMap U (0 : L ⟶ M) = 0 := by
    rw [affineSectionMap, tilde.map_zero]
    rfl
  have hlin : Function.LeftInverse Q P := by
    intro x
    exact LinearMap.congr_fun hsum x
  have hrin : Function.RightInverse Q P := by
    intro x
    have hh₁ := LinearMap.congr_fun ((affineSectionMap_comp U I₁ F₁).symm.trans
      (by rw [h₂, affineSectionMap_id])) x.1
    have hh₂ := LinearMap.congr_fun ((affineSectionMap_comp U I₂ F₂).symm.trans
      (by rw [h₃, affineSectionMap_id])) x.2
    have hh₃ := LinearMap.congr_fun ((affineSectionMap_comp U I₁ F₂).symm.trans
      (by rw [h₄, hzero])) x.1
    have hh₄ := LinearMap.congr_fun ((affineSectionMap_comp U I₂ F₁).symm.trans
      (by rw [h₅, hzero])) x.2
    change affineSectionMap U F₁ (affineSectionMap U I₁ x.1) = x.1 at hh₁
    change affineSectionMap U F₂ (affineSectionMap U I₂ x.2) = x.2 at hh₂
    change affineSectionMap U F₂ (affineSectionMap U I₁ x.1) = 0 at hh₃
    change affineSectionMap U F₁ (affineSectionMap U I₂ x.2) = 0 at hh₄
    apply Prod.ext
    · change affineSectionMap U F₁ (affineSectionMap U I₁ x.1 + affineSectionMap U I₂ x.2) = x.1
      rw [map_add, hh₁, hh₄]
      exact add_zero (show Γ(tilde (ModuleCat.of R R), U) from x.1)
    · change affineSectionMap U F₂ (affineSectionMap U I₁ x.1 + affineSectionMap U I₂ x.2) = x.2
      rw [map_add, hh₃, hh₂]
      exact zero_add (show Γ(tilde (ModuleCat.of R R), U) from x.2)
  let e : Γ(tilde Free, U) ≃ₗ[(affineRing R U)] ((affineRing R U) × (affineRing R U)) :=
    LinearEquiv.ofLinearMap P Q (LinearMap.ext hrin) (LinearMap.ext hlin)
  let a := Algebra.linearMap R (affineRing R U)
  have hh : IsBaseChange (affineRing R U) (a.prodMap a) :=
    IsBaseChange.prodMap a a (IsBaseChange.linearMap R (affineRing R U)) (IsBaseChange.linearMap R (affineRing R U))
  apply IsBaseChange.of_equiv (hh.equiv.trans e.symm)
  intro x
  apply e.injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, IsBaseChange.equiv_tmul, one_smul]
  apply Prod.ext
  · rw [show (e (affineSection U Free x)).1 =
      affineSectionMap U F₁ (affineSection U Free x) from rfl, affineSection_natural, affineSection_self]
    rfl
  · rw [show (e (affineSection U Free x)).2 =
      affineSectionMap U F₂ (affineSection U Free x) from rfl, affineSection_natural, affineSection_self]
    rfl

/-- A direct summand of a rank-two free module gives the expected scalar
extension on the sections of every affine-scheme open. -/
theorem affine_baseChange_of_split {M : ModuleCat R}
    (i : M ⟶ ModuleCat.of R (R × R)) (p : ModuleCat.of R (R × R) ⟶ M) (h : i ≫ p = 𝟙 M) :
    IsBaseChange (affineRing R U) (affineSection U M) := by
  let hF := affine_baseChange_pair U
  have hs : (affineSectionMap U p).comp (affineSectionMap U i) = LinearMap.id := by
    rw [← affineSectionMap_comp, h, affineSectionMap_id]
  apply IsBaseChange.of_lift_unique (affineSection U M)
  intro Q _ _ _ _ g
  let g' := hF.lift (g.comp p.hom)
  refine ⟨g'.comp (affineSectionMap U i), ?_, ?_⟩
  · ext m
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, affineSection_natural,
      g', IsBaseChange.lift_eq]
    change g (p (i m)) = g m
    rw [← CategoryTheory.comp_apply, h]
    rfl
  · intro j hj
    have hcomp : j.comp (affineSectionMap U p) = g' := by
      apply hF.algHom_ext
      intro x
      have hh := IsBaseChange.lift_eq hF (g.comp p.hom) x
      rw [LinearMap.comp_apply, affineSection_natural, hh]
      exact LinearMap.congr_fun hj (p x)
    rw [← hcomp, LinearMap.comp_assoc, hs, LinearMap.comp_id]

end


section

variable {R : CommRingCat.{0}} {M N P : ModuleCat R}
variable (e : M ⊗[R] N ≃ₗ[R] P)

private theorem tensor_ext_baseChange
    {S : Type*} [CommRing S] [Algebra R S]
    {M' N' Q : Type*} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup Q]
    [Module R M'] [Module R N'] [Module S M'] [Module S N'] [Module S Q]
    [IsScalarTower R S M'] [IsScalarTower R S N']
    {f : M →ₗ[R] M'} (hf : IsBaseChange S f) {g : N →ₗ[R] N'} (hg : IsBaseChange S g)
    {A B : M' ⊗[S] N' →ₗ[S] Q}
    (h : ∀ m n, A (f m ⊗ₜ g n) = B (f m ⊗ₜ g n)) : A = B := by
  apply TensorProduct.ext'
  intro m n
  have hh (m₀ : M) : A (f m₀ ⊗ₜ n) = B (f m₀ ⊗ₜ n) :=
    LinearMap.congr_fun (hg.algHom_ext
      (A.comp (TensorProduct.mk S M' N' (f m₀)))
      (B.comp (TensorProduct.mk S M' N' (f m₀))) (h m₀)) n
  exact LinearMap.congr_fun (hf.algHom_ext
    (A.comp ((TensorProduct.mk S M' N').flip n))
    (B.comp ((TensorProduct.mk S M' N').flip n)) hh) m

variable (U : (Spec R).Opens)

/-- The expected tensor base-change isomorphism on a fixed open. -/
noncomputable def affineTensorSection
    (hM : IsBaseChange (affineRing R U) (affineSection U M)) (hN : IsBaseChange (affineRing R U) (affineSection U N))
    (hP : IsBaseChange (affineRing R U) (affineSection U P)) :
    Γ(tilde M, U) ⊗[(affineRing R U)] Γ(tilde N, U) ≃ₗ[(affineRing R U)] Γ(tilde P, U) :=
  TensorProduct.congr hM.equiv.symm hN.equiv.symm ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange R (affineRing R U) M N).symm ≪≫ₗ
    e.baseChange R (affineRing R U) (M ⊗[R] N) P ≪≫ₗ hP.equiv

theorem affineTensorSection_gen
    (hM : IsBaseChange (affineRing R U) (affineSection U M)) (hN : IsBaseChange (affineRing R U) (affineSection U N))
    (hP : IsBaseChange (affineRing R U) (affineSection U P)) (m : M) (n : N) :
    affineTensorSection e U hM hN hP
      (affineSection U M m ⊗ₜ[(affineRing R U)] affineSection U N n) =
      affineSection U P (e (m ⊗ₜ[R] n)) := by
  simp [affineTensorSection]

theorem affineSection_restrict {U V : (Spec R).Opens} (f : U ⟶ V) (m : M) :
    (tilde M).val.map f.op (affineSection V M m) = affineSection U M m :=
  ConcreteCategory.congr_hom (tilde.toOpen_res M V U f) m

noncomputable local instance : MonoidalCategory (PresheafOfModules (Spec R).ringCatSheaf.obj) :=
  (inferInstance : MonoidalCategory (PresheafOfModules ((Spec R).sheaf.obj ⋙ forget₂ CommRingCat RingCat)))

variable
    (hM : ∀ U : (Spec R).Opens, IsBaseChange Γ(Spec R, U) (affineSection U M))
    (hN : ∀ U : (Spec R).Opens, IsBaseChange Γ(Spec R, U) (affineSection U N))
    (hP : ∀ U : (Spec R).Opens, IsBaseChange Γ(Spec R, U) (affineSection U P))

/-- For modules satisfying scalar extension on every open, their tilde
sheaves have the expected tensor product even before sheafification. -/
noncomputable def affineTensorPresheafIso :
    (tilde M).val ⊗ (tilde N).val ≅ (tilde P).val := by
  refine PresheafOfModules.isoMk (fun Z => ?_) ?_
  · exact (affineTensorSection e Z.unop (hM Z.unop) (hN Z.unop) (hP Z.unop)).toModuleIso
  · intro Z W i
    apply ModuleCat.hom_ext
    let Q := (ModuleCat.restrictScalars ((Spec R).ringCatSheaf.obj.map i).hom).obj ((tilde P).val.obj W)
    letI : Module Γ(Spec R, Z.unop) ((tilde M).val.obj Z) := ((tilde M).val.obj Z).isModule
    letI : Module Γ(Spec R, Z.unop) ((tilde N).val.obj Z) := ((tilde N).val.obj Z).isModule
    letI : Module (affineRing R Z.unop) Q := Q.isModule
    apply tensor_ext_baseChange (Q := Q) (hM Z.unop) (hN Z.unop)
    intro m n
    change affineTensorSection e W.unop (hM W.unop) (hN W.unop) (hP W.unop)
      (((tilde M).val ⊗ (tilde N).val).map i
        (affineSection Z.unop M m ⊗ₜ[Γ(Spec R, Z.unop)] affineSection Z.unop N n)) =
      (tilde P).val.map i
        (affineTensorSection e Z.unop (hM Z.unop) (hN Z.unop) (hP Z.unop)
          (affineSection Z.unop M m ⊗ₜ[Γ(Spec R, Z.unop)] affineSection Z.unop N n))
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul i (affineSection Z.unop M m) (affineSection Z.unop N n), affineSection_restrict (M := M) i.unop m, affineSection_restrict (M := N) i.unop n, affineTensorSection_gen, affineTensorSection_gen, affineSection_restrict (M := P) i.unop]

end

end OMA.Mo477839

open scoped AlgebraicGeometry TensorProduct
namespace OMA.Mo477839

/-- Each twisted module is a retract of a free module of rank two. -/
theorem fiber_split (u : ℚˣ) :
    ∃ (i : fiberObj u ⟶ ModuleCat.of Pinched (Pinched × Pinched))
      (p : ModuleCat.of Pinched (Pinched × Pinched) ⟶ fiberObj u),
      i ≫ p = 𝟙 _ := by
  obtain ⟨a, b, c, d, h⟩ := dual_frames (u : ℚ) u.ne_zero
  let coeff (q : fiber (u : ℚ)⁻¹) : fiber (u : ℚ) →ₗ[Pinched] Pinched :=
    { toFun := fun x => pairingCoeff (u : ℚ) u.ne_zero x q
      map_add' := fun x y => Subtype.ext (add_mul (x : Plane) (y : Plane) (q : Plane))
      map_smul' := fun k x => Subtype.ext (mul_assoc (k : Plane) (x : Plane) (q : Plane)) }
  let imap := (coeff c).prod (coeff d)
  let pmap : (Pinched × Pinched) →ₗ[Pinched] fiber (u : ℚ) :=
    (LinearMap.fst Pinched Pinched Pinched).smulRight a +
      (LinearMap.snd Pinched Pinched Pinched).smulRight b
  let i' : fiberObj (u : ℚ) →ₗ[Pinched] Pinched × Pinched := imap
  let p' : (Pinched × Pinched) →ₗ[Pinched] fiberObj (u : ℚ) := pmap
  refine ⟨ConcreteCategory.ofHom (C := ModuleCat Pinched) i', ConcreteCategory.ofHom (C := ModuleCat Pinched) p', ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  let x : fiber (u : ℚ) := t
  apply Subtype.ext
  change ((x : Plane) * c) * a + ((x : Plane) * d) * b = (x : Plane)
  calc
    _ = (x : Plane) * ((a : Plane) * c + (b : Plane) * d) := by ring
    _ = _ := by rw [h, mul_one]

noncomputable def fiberOne : fiber (1 : ℚ) ≃ₗ[Pinched] Pinched where
  toFun p := ⟨p, by change evaluation 0 _ = evaluation 1 _; simpa only [one_mul] using (in_fiber p).symm⟩
  invFun r := ⟨r, by
    change evaluation 1 (r : Plane) = 1 * evaluation 0 (r : Plane)
    simpa only [one_mul] using r.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def twistUnit :
    twistSheaf 1 ≅ SheafOfModules.unit X.ringCatSheaf :=
  (tilde.functor (CommRingCat.of Pinched)).mapIso fiberOne.toModuleIso ≪≫
    AlgebraicGeometry.tildeSelf

noncomputable def twistTensor (u v : ℚˣ) :
    tensorSheaves X (twistSheaf u) (twistSheaf v) ≅ twistSheaf (u * v) := by
  let e : (fiberObj (u : ℚ)) ⊗[Pinched] (fiberObj (v : ℚ)) ≃ₗ[Pinched]
      fiberObj (↑(u * v) : ℚ) :=
    LinearEquiv.ofBijective (fiberTensor u v) (product_bijective u v u.ne_zero)
  let raw := affineTensorPresheafIso (R := CommRingCat.of Pinched) e
    (fun U => by obtain ⟨i,p,h⟩ := fiber_split u; exact affine_baseChange_of_split U i p h)
    (fun U => by obtain ⟨i,p,h⟩ := fiber_split v; exact affine_baseChange_of_split U i p h)
    (fun U => by obtain ⟨i,p,h⟩ := fiber_split (u*v); exact affine_baseChange_of_split U i p h)
  exact (moduleSheafification X).mapIso raw ≪≫ sheafificationForgetIso X (twistSheaf (u * v))


end OMA.Mo477839

namespace OMA.Mo477839

open scoped MonoidalCategory

section

variable (X : Scheme)

noncomputable local instance : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
  (inferInstance : MonoidalCategory (PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))

noncomputable def tensorSheafUnit (P : PresheafOfModules X.ringCatSheaf.obj) :
    P ⟶ (moduleForget X).obj ((moduleSheafification X).obj P) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P

/-- Associativity uses the usual presheaf associator once sheafification of
either tensor factor is invisible after the final sheafification. -/
noncomputable def tensorSheafAssociator
    (left : ∀ P Q, IsIso ((moduleSheafification X).map (tensorSheafUnit X P ▷ Q)))
    (right : ∀ P Q, IsIso ((moduleSheafification X).map (P ◁ tensorSheafUnit X Q)))
    (L M N : X.Modules) :
    tensorSheaves X (tensorSheaves X L M) N ≅ tensorSheaves X L (tensorSheaves X M N) := by
  let l := (moduleForget X).obj L
  let m := (moduleForget X).obj M
  let n := (moduleForget X).obj N
  let S := moduleSheafification X
  have a : IsIso (S.map (tensorSheafUnit X (l ⊗ m) ▷ n)) := left _ _
  have b : IsIso (S.map (l ◁ tensorSheafUnit X (m ⊗ n))) := right _ _
  exact (@asIso _ _ _ _ _ a).symm ≪≫ S.mapIso (α_ l m n) ≪≫ @asIso _ _ _ _ _ b

end

end OMA.Mo477839

namespace OMA.Mo477839
noncomputable def outerEval : Plane →ₐ[ℚ] Polynomial ℚ :=
  (Polynomial.aeval (0 : Polynomial ℚ)).restrictScalars ℚ

noncomputable def middle : Ideal Pinched :=
  RingHom.ker (outerEval.comp pinched.val).toRingHom

noncomputable def singular : Ideal Pinched :=
  RingHom.ker ((evaluation 0).comp pinched.val).toRingHom

lemma middle_prime : middle.IsPrime := RingHom.ker_isPrime _
lemma singular_prime : singular.IsPrime := RingHom.ker_isPrime _

lemma singular_surjective :
    Function.Surjective ((evaluation 0).comp pinched.val) := by
  intro q
  exact ⟨algebraMap ℚ Pinched q, AlgHom.commutes _ q⟩

lemma middle_lt_singular : middle < singular := by
  apply lt_of_le_of_ne
  · intro a ha
    change outerEval (a : Plane) = 0 at ha
    change (Polynomial.aeval (0 : ℚ)) (outerEval (a : Plane)) = 0
    rw [ha, map_zero]
  · intro h
    let a : Pinched := ⟨coordinate * (coordinate - 1), by
      change evaluation 0 (coordinate * (coordinate - 1)) =
        evaluation 1 (coordinate * (coordinate - 1))
      norm_num [evaluate_coordinate]⟩
    have ha : a ∈ singular := by
      change evaluation 0 (coordinate * (coordinate - 1)) = 0
      norm_num [evaluate_coordinate]
    rw [← h] at ha
    change outerEval (a : Plane) = 0 at ha
    have hc := congrArg (Polynomial.aeval (2 : ℚ)) ha
    change evaluation 2 (coordinate * (coordinate - 1)) = (Polynomial.aeval (2 : ℚ)) 0 at hc
    norm_num [evaluate_coordinate] at hc

lemma bot_lt_middle : (⊥ : Ideal Pinched) < middle := by
  apply lt_of_le_of_ne bot_le
  intro h
  let a : Pinched := ⟨Polynomial.X, by
    change evaluation 0 Polynomial.X = evaluation 1 Polynomial.X
    simp [evaluation]⟩
  have ha : a ∈ middle := by
    change outerEval Polynomial.X = 0
    simp [outerEval]
  rw [← h, Ideal.mem_bot] at ha
  have hz : (Polynomial.X : Plane) = 0 := congrArg Subtype.val ha
  exact Polynomial.X_ne_zero hz

lemma conductor_mul (a : Pinched) (ha : a ∈ singular) (p : Plane) :
    (a : Plane) * p ∈ pinched := by
  change evaluation 0 (a : Plane) = 0 at ha
  have ha' : evaluation 0 (a : Plane) = evaluation 1 (a : Plane) := a.property
  change evaluation 0 ((a : Plane) * p) = evaluation 1 ((a : Plane) * p)
  rw [map_mul, map_mul, ← ha', ha, zero_mul, zero_mul]

noncomputable def vertical : Pinched := ⟨Polynomial.X, by
  change evaluation 0 Polynomial.X = evaluation 1 Polynomial.X
  simp [evaluation]⟩

noncomputable def horizontal : Pinched := ⟨coordinate * (coordinate - 1), by
  change evaluation 0 (coordinate * (coordinate - 1)) =
    evaluation 1 (coordinate * (coordinate - 1))
  norm_num [evaluate_coordinate]⟩

noncomputable def coefficientRing : Subalgebra ℚ Pinched :=
  Algebra.adjoin ℚ ({vertical, horizontal} : Set Pinched)

abbrev Coeff := ↥coefficientRing

noncomputable def coeffY : Coeff := ⟨vertical, Algebra.subset_adjoin (by simp)⟩
noncomputable def coeffZ : Coeff := ⟨horizontal, Algebra.subset_adjoin (by simp)⟩

lemma coeff_repr (p : Plane) :
    ∃ a b : Coeff, p = algebraMap Coeff Plane a + algebraMap Coeff Plane b * coordinate := by
  let m : Coeff →+* Plane := algebraMap Coeff Plane
  let T : Set Plane := {p | ∃ a b : Coeff, p = m a + m b * coordinate}
  have hC (a : Coeff) : m a ∈ T := by
    exact ⟨a, 0, by simp⟩
  have hx : coordinate ∈ T := ⟨0, 1, by simp⟩
  have hy : (Polynomial.X : Plane) ∈ T := hC coeffY
  have hadd {a b : Plane} (ha : a ∈ T) (hb : b ∈ T) : a + b ∈ T := by
    obtain ⟨a₀, a₁, rfl⟩ := ha
    obtain ⟨b₀, b₁, rfl⟩ := hb
    refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
    simp only [m.map_add]
    ring
  have hmul {a b : Plane} (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ T := by
    obtain ⟨a₀, a₁, rfl⟩ := ha
    obtain ⟨b₀, b₁, rfl⟩ := hb
    refine ⟨a₀ * b₀ + a₁ * b₁ * coeffZ, a₀ * b₁ + a₁ * b₀ + a₁ * b₁, ?_⟩
    simp only [m.map_add, m.map_mul]
    change _ = _ + _ * (coordinate * (coordinate - 1)) + _ * coordinate
    ring
  have hpow {a : Plane} (ha : a ∈ T) (n : ℕ) : a ^ n ∈ T := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ⟨1, 0, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact hmul ih ha
  have hinner (p : Polynomial ℚ) : Polynomial.C p ∈ T := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add]
      exact hadd hf hg
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact hmul (hC (algebraMap ℚ Coeff a)) (hpow hx n)
  change p ∈ T
  induction p using Polynomial.induction_on' with
  | add f g hf hg => exact hadd hf hg
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact hmul (hinner a) (hpow hy n)

set_option synthInstance.maxHeartbeats 100000 in
lemma pinched_finite_over_coeff : Module.Finite Coeff Pinched := by
  let S : Subring Pinched := coefficientRing.toSubring
  letI : CommRing Coeff := by
    change CommRing ↥S
    exact S.toCommRing
  letI : Algebra.FiniteType ℚ Coeff :=
    Algebra.FiniteType.adjoin_of_finite
      (Set.Finite.insert vertical (Set.finite_singleton horizontal))
  haveI : IsNoetherianRing Coeff :=
    Algebra.FiniteType.isNoetherianRing (R := ℚ) (S := ↥coefficientRing)
  have hf : Module.Finite Coeff Plane := by
    apply Module.Finite.of_fg_top
    refine ⟨{1, coordinate}, ?_⟩
    apply top_unique
    intro p _
    obtain ⟨a, b, hp⟩ := coeff_repr p
    have h₀ : (1 : Plane) ∈ Submodule.span Coeff (↑({1, coordinate} : Finset Plane) : Set Plane) :=
      Submodule.subset_span (by simp)
    have h₁ : coordinate ∈ Submodule.span Coeff (↑({1, coordinate} : Finset Plane) : Set Plane) :=
      Submodule.subset_span (by simp)
    rw [hp]
    have h₀' := Submodule.smul_mem _ a h₀
    change (algebraMap Coeff Plane a) * 1 ∈ _ at h₀'
    rw [mul_one] at h₀' 
    have h₁' := Submodule.smul_mem _ b h₁
    change (algebraMap Coeff Plane b) * coordinate ∈ _ at h₁' 
    exact Submodule.add_mem _ h₀' h₁'
  letI : Module.Finite Coeff Plane := hf
  haveI : _root_.IsNoetherian Coeff (⊤ : Submodule Coeff Plane) :=
    isNoetherian_of_fg_of_noetherian _ Module.Finite.fg_top
  haveI : _root_.IsNoetherian Coeff Plane :=
    isNoetherian_of_injective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.injective
  let inclusion : Pinched →ₗ[Coeff] Plane :=
    (IsScalarTower.toAlgHom Coeff Pinched Plane).toLinearMap
  have hi : Function.Injective inclusion := Subtype.val_injective
  letI : _root_.IsNoetherian Coeff Pinched := isNoetherian_of_injective inclusion hi
  infer_instance

lemma pinched_finite_type : Algebra.FiniteType ℚ Pinched := by
  letI : Algebra.FiniteType ℚ Coeff :=
    Algebra.FiniteType.adjoin_of_finite
      (Set.Finite.insert vertical (Set.finite_singleton horizontal))
  letI : Module.Finite Coeff Pinched := pinched_finite_over_coeff
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℚ Coeff)
    (inferInstance : Algebra.FiniteType Coeff Pinched)

lemma singular_maximal : singular.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ singular_surjective

lemma height_singular : (2 : ℕ∞) ≤ Ideal.height (R := Pinched) singular := by
  letI : singular.IsPrime := singular_prime
  letI : middle.IsPrime := middle_prime
  by_contra! h
  have h₁ : Ideal.height (R := Pinched) singular ≤ (1 : ℕ∞) := by
    cases hh : Ideal.height (R := Pinched) singular with
    | top => simp [hh] at h
    | coe n =>
      have hn : (n : ℕ∞) < 2 := by simpa only [hh] using h
      have hn' : n < 2 := by exact_mod_cast hn
      have hn'' : n ≤ 1 := by omega
      exact_mod_cast hn'' 
  have h₂ : Ideal.height (R := Pinched) middle < (1 : ℕ∞) :=
    Ideal.height_le_iff.mp h₁ middle middle_prime middle_lt_singular
  have h₃ : Ideal.height (R := Pinched) middle ≤ (0 : ℕ∞) := (ENat.lt_one_iff_eq_zero.mp h₂).le
  have h₄ := Ideal.height_le_iff.mp h₃ ⊥ (Ideal.bot_prime) bot_lt_middle
  exact (not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ _)) h₄

lemma local_regular (p : Ideal Pinched) [p.IsPrime] (hp : p ≠ singular)
    (R : Type) [CommRing R] [Algebra Pinched R] [IsLocalRing R]
    [IsLocalization.AtPrime R p] : IsRegularLocalRing R := by
  have hM : p.primeCompl ≤ nonZeroDivisors Pinched := by
    intro x hx
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    exact hx (h ▸ p.zero_mem)
  haveI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hM
  let i : Pinched →+* R := algebraMap Pinched R
  have hi : Function.Injective i :=
    IsLocalization.injective (R := Pinched) (M := p.primeCompl) R hM
  have hn : ¬ singular ≤ p := fun h =>
    hp (singular_maximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h).symm
  obtain ⟨a, ha, hap⟩ := Set.not_subset.mp hn
  let den : p.primeCompl := ⟨a, hap⟩
  let num (b : Plane) : Pinched := ⟨(a : Plane) * b, conductor_mul a ha b⟩
  let G (b : Plane) : R := IsLocalization.mk' R (num b) den
  have hG (b : Plane) : G b * i a = i (num b) := IsLocalization.mk'_spec R (num b) den
  have hden : i a ≠ 0 := by
    intro h
    have hz : a = 0 := hi (h.trans i.map_zero.symm)
    exact hap (hz ▸ p.zero_mem)
  let g : Plane →+* R :=
    { toFun := G
      map_zero' := by
        apply mul_right_cancel₀ hden
        rw [hG, zero_mul, ← i.map_zero]
        congr 1
        exact Subtype.ext (mul_zero _)
      map_one' := by
        apply mul_right_cancel₀ hden
        rw [hG, one_mul]
        congr 1
        exact Subtype.ext (mul_one _)
      map_add' := by
        intro b c
        apply mul_right_cancel₀ hden
        rw [hG, add_mul, hG, hG, ← i.map_add]
        congr 1
        exact Subtype.ext (mul_add _ _ _)
      map_mul' := by
        intro b c
        apply mul_right_cancel₀ hden
        apply mul_right_cancel₀ hden
        calc
          G (b * c) * i a * i a = i (num (b * c) * a) := by rw [hG, map_mul]
          _ = i (num b * num c) := by
            congr 1
            apply Subtype.ext
            change (a : Plane) * (b * c) * a = ((a : Plane) * b) * ((a : Plane) * c)
            ring
          _ = (G b * i a) * (G c * i a) := by rw [hG, hG, map_mul]
          _ = G b * G c * i a * i a := by ring }
  have hg (b : Pinched) : g (b : Plane) = i b := by
    apply mul_right_cancel₀ hden
    change G (b : Plane) * i a = i b * i a
    rw [hG, ← i.map_mul]
    congr 1
    exact Subtype.ext (mul_comm _ _)
  have hg_inj : Function.Injective g := by
    intro b c h
    change G b = G c at h
    have hh : i (num b) = i (num c) := by rw [← hG, ← hG, h]
    have hbc : (a : Plane) * b = (a : Plane) * c :=
      congrArg Subtype.val (hi hh)
    have hne : (a : Plane) ≠ 0 := by
      intro hk
      have hz : a = 0 := Subtype.ext hk
      exact hap (hz ▸ p.zero_mem)
    exact mul_left_cancel₀ hne hbc
  let q : Ideal Plane := (IsLocalRing.maximalIdeal R).comap g
  letI : q.IsPrime := Ideal.IsPrime.comap g
  letI : Algebra Plane R := g.toAlgebra
  letI : IsLocalization.AtPrime R q :=
    { map_units := by
        intro b
        exact not_not.mp (show ¬ ¬ IsUnit (g b.val) from b.property)
      surj := by
        intro z
        obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj p.primeCompl z
        have hs : IsUnit (g (s.val : Plane)) :=
          (hg s.val).symm ▸ IsLocalization.map_units R s
        have hs' : (s.val : Plane) ∈ q.primeCompl := by
          exact fun h => h hs
        refine ⟨⟨(b : Plane), ⟨(s.val : Plane), hs'⟩⟩, ?_⟩
        change z * g (s.val : Plane) = g (b : Plane)
        rw [hg, hg]
        exact h
      exists_of_eq := by
        intro b c h
        have he : b = c := hg_inj h
        exact ⟨1, by rw [he]⟩ }
  letI : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularRing.isRegularLocalRing_localization q
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime (R := Plane) q)
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime (R := Plane) q) R).toRingEquiv



lemma pinched_serreR1 : serreR1 X := by
  intro x hd
  let p : PrimeSpectrum Pinched := x
  let R : Type := (structurePresheafInCommRingCat Pinched).stalk p
  haveI : p.asIdeal.IsPrime := p.2
  letI : Algebra Pinched R :=
    @StructureSheaf.instAlgebraCarrierStalkCommRingCatStructurePresheafInCommRingCat Pinched inferInstance p
  haveI : IsLocalization.AtPrime (R := Pinched) R p.asIdeal :=
    IsLocalization.isLocalization_of_algEquiv (R := Pinched) (P := R)
      p.asIdeal.primeCompl (StructureSheaf.stalkIso Pinched p)
  haveI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p.asIdeal
  have hp : p.asIdeal ≠ singular := by
    intro he
    have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height (R := Pinched) p.asIdeal R
    have hHeight : (Ideal.height (R := Pinched) p.asIdeal : WithBot ℕ∞) ≤ 1 :=
      hdim ▸ hd
    rw [he] at hHeight
    have hs : (2 : WithBot ℕ∞) ≤ (Ideal.height (R := Pinched) singular : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr height_singular
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (hs.trans hHeight)
  exact local_regular p.asIdeal hp R

open scoped Pointwise

lemma no_regular_pair {R F : Type} [CommRing R] [IsLocalRing R] [Field F]
    (j : R →+* F) (hj : Function.Injective j) (b : F)
    (hb : ¬ ∃ x : R, j x = b)
    (hm : ∀ x ∈ IsLocalRing.maximalIdeal R, ∃ y : R, j y = j x * b)
    (r s : R) (hr : r ∈ IsLocalRing.maximalIdeal R) (hs : s ∈ IsLocalRing.maximalIdeal R) :
    ¬ RingTheory.Sequence.IsRegular R [r, s] := by
  intro hreg
  obtain ⟨hrr, hreg⟩ := (RingTheory.Sequence.isRegular_cons_iff R r [s]).mp hreg
  obtain ⟨hss, _⟩ := (RingTheory.Sequence.isRegular_cons_iff (QuotSMulTop r R) s []).mp hreg
  have hrne : r ≠ 0 := by
    intro h
    subst r
    exact one_ne_zero (hrr (show (0 : R) • (1 : R) = (0 : R) • (0 : R) by simp))
  obtain ⟨y, hy⟩ := hm r hr
  obtain ⟨z, hz⟩ := hm s hs
  have hy_not : ¬ ∃ c : R, y = r * c := by
    rintro ⟨c, hc⟩
    rw [hc, map_mul] at hy
    exact hb ⟨c, mul_left_cancel₀ (fun h => hrne (hj (h.trans j.map_zero.symm))) hy⟩
  have hy_mul : s * y = r * z := by
    apply hj
    rw [map_mul, map_mul, hy, hz]
    ring
  let q : R →ₗ[R] QuotSMulTop r R := Submodule.mkQ _
  have hq (x : R) : q x = 0 ↔ ∃ c : R, x = r * c := by
    change (Submodule.Quotient.mk (p := r • (⊤ : Submodule R R)) x = 0) ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp [eq_comm, smul_eq_mul]
  have hsy : s • q y = s • (0 : QuotSMulTop r R) := by
    rw [smul_zero, ← q.map_smul]
    exact (hq (s * y)).mpr ⟨z, hy_mul⟩
  exact hy_not ((hq y).mp (hss hsy))

lemma no_regular_at_singular
    (R : Type) [CommRing R] [Algebra Pinched R] [IsLocalRing R]
    [singular.IsPrime] [IsLocalization.AtPrime R singular]
    (r s : R) (hr : r ∈ IsLocalRing.maximalIdeal R) (hs : s ∈ IsLocalRing.maximalIdeal R) :
    ¬ RingTheory.Sequence.IsRegular R [r, s] := by
  let F := FractionRing Plane
  let i : Pinched →+* R := algebraMap Pinched R
  let j : Plane →+* F := algebraMap Plane F
  have hj : Function.Injective j := IsFractionRing.injective Plane F
  let g : Pinched →+* F := j.comp pinched.val.toRingHom
  have hg : Function.Injective g := hj.comp Subtype.val_injective
  let f : R →+* F := IsLocalization.lift (M := singular.primeCompl) (S := R) (g := g)
    (fun s => isUnit_iff_ne_zero.mpr (fun h => s.property
      (show (s : Pinched) ∈ singular from (hg (h.trans g.map_zero.symm)) ▸ singular.zero_mem)))
  have hf (a : Pinched) : f (i a) = j a := IsLocalization.lift_eq _ a
  haveI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R
    (M := singular.primeCompl) (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun he => hx (he ▸ singular.zero_mem)))
  have hf_injective : Function.Injective f := by
    intro u v huv
    obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj singular.primeCompl (u - v)
    change (u - v) * i d.val = i a at ha
    have hc := congrArg f ha
    rw [map_mul, map_sub, huv, sub_self, zero_mul, hf] at hc
    have ha0 : a = 0 := hg (hc.symm.trans g.map_zero.symm)
    have hdu : IsUnit (i d.val) := IsLocalization.map_units R d
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hdu.ne_zero)
  apply no_regular_pair f hf_injective (j coordinate) ?_ ?_ r s hr hs
  · rintro ⟨u, hu⟩
    obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj singular.primeCompl u
    change u * i d.val = i a at ha
    have hc := congrArg f ha
    rw [map_mul, hu, hf, hf, ← j.map_mul] at hc
    have he := hj hc
    have h0 := congrArg (evaluation 0) he
    have h1 := congrArg (evaluation 1) he
    rw [map_mul, evaluate_coordinate, zero_mul] at h0
    rw [map_mul, evaluate_coordinate, one_mul, ← a.property, ← d.val.property, ← h0] at h1
    exact d.property h1
  · intro u hu
    obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj singular.primeCompl u
    change u * i d.val = i a at ha
    have ham : a ∈ singular :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R singular a).mp
        (ha ▸ Ideal.mul_mem_right _ _ hu)
    let a' : Pinched := ⟨(a : Plane) * coordinate, conductor_mul a ham coordinate⟩
    let t : R := IsLocalization.mk' R a' d
    have ht : t * i d.val = i a' := IsLocalization.mk'_spec R a' d
    refine ⟨t, ?_⟩
    have hden : j (d.val : Plane) ≠ 0 := by
      intro h
      have hd0 : d.val = 0 := Subtype.ext (hj (h.trans j.map_zero.symm))
      exact d.property (hd0 ▸ singular.zero_mem)
    apply mul_right_cancel₀ hden
    calc
      f t * j d.val = j a' := by rw [← hf, ← map_mul, ht, hf]
      _ = j a * j coordinate := j.map_mul _ _
      _ = (f u * j d.val) * j coordinate := by rw [← hf a, ← hf d.val, ← map_mul, ha]
      _ = f u * j coordinate * j d.val := by ring

lemma pinched_not_serreS2 : ¬ serreS2 X := by
  letI : singular.IsPrime := singular_prime
  let x : PrimeSpectrum Pinched := ⟨singular, singular_prime⟩
  let R : Type := (structurePresheafInCommRingCat Pinched).stalk x
  letI : Algebra Pinched R :=
    @StructureSheaf.instAlgebraCarrierStalkCommRingCatStructurePresheafInCommRingCat Pinched inferInstance x
  haveI : IsLocalization.AtPrime (R := Pinched) R singular :=
    IsLocalization.isLocalization_of_algEquiv (R := Pinched) (P := R)
      x.asIdeal.primeCompl (StructureSheaf.stalkIso Pinched x)
  haveI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R singular
  have hd : (2 : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (R := Pinched) singular R]
    exact WithBot.coe_le_coe.mpr height_singular
  intro h
  obtain ⟨l, hl, hlm, hlreg⟩ := h (x : X) 2 ⟨le_rfl, hd⟩
  rcases l with _ | ⟨r, l⟩
  · simp at hl
  rcases l with _ | ⟨s, l⟩
  · simp at hl
  rcases l with _ | ⟨t, l⟩
  · exact no_regular_at_singular R r s (hlm r (by simp)) (hlm s (by simp)) hlreg
  · simp at hl



end OMA.Mo477839

theorem S78_mo477839_from_assoc (ha : ∀ L M N : OMA.Mo477839.X.Modules, Nonempty
    (tensorSheaves OMA.Mo477839.X (tensorSheaves OMA.Mo477839.X L M) N ≅
     tensorSheaves OMA.Mo477839.X L (tensorSheaves OMA.Mo477839.X M N))) : type_of% @OMA.S_mo_477839.main := by
  refine ⟨ℚ, inferInstance, inferInstance, ?_, ?_⟩
  · change (⊤ : IntermediateField ℚ ℚ).FG
    rw [show (⊤ : IntermediateField ℚ ℚ) = ⊥ by
      exact Subsingleton.elim _ _]
    exact IntermediateField.fg_bot
  · let A := OMA.Mo477839.Pinched
    let f : Scheme.Spec.obj (Opposite.op (CommRingCat.of A)) ⟶
        Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)) :=
      Scheme.Spec.map ((CommRingCat.ofHom (algebraMap ℚ A)).op)
    refine ⟨_, f, inferInstance, ?_, ?_, ?_, ?_⟩
    · have hf := (RingHom.finiteType_algebraMap (A := ℚ) (B := OMA.Mo477839.Pinched)).mpr
          OMA.Mo477839.pinched_finite_type
      apply (HasRingHomProperty.Spec_iff
        (P := fun _ _ f => LocallyOfFiniteType f)
        (Q := @RingHom.FiniteType)
        (R := CommRingCat.of ℚ) (S := CommRingCat.of OMA.Mo477839.Pinched)
        (φ := CommRingCat.ofHom (algebraMap ℚ OMA.Mo477839.Pinched))).mpr
      exact hf
    · exact OMA.Mo477839.pinched_serreR1
    · exact OMA.Mo477839.pinched_not_serreS2
    · change ¬ picardFinitelyGenerated OMA.Mo477839.X
      exact OMA.Mo477839.nonfg_of_twistTensor ha OMA.Mo477839.twistUnit OMA.Mo477839.twistTensor


open CategoryTheory CategoryTheory.Limits PresheafOfModules
open scoped MonoidalCategory TensorProduct

universe vsmall
local instance {J : Type*} [Category* J] [IsFiltered J] : IsSifted J := IsFiltered.isSifted
noncomputable local instance {J : Type*} [Category* J] [EssentiallySmall.{vsmall} J] : InitiallySmall.{vsmall} J := initiallySmall_of_essentiallySmall J

universe u

namespace OMA.Mo477839

section


variable {C : Type u} [Category.{u} C] [IsCofiltered C]
variable {R : Cᵒᵖ ⥤ CommRingCat.{u}} {cA : Cocone R}


variable (hcR : IsColimit ((forget₂ CommRingCat RingCat).mapCocone cA))
variable {M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
variable {cM : Cocone (PresheafOfModules.presheaf (C := C) M)} (hcM : IsColimit cM)
variable {cN : Cocone (PresheafOfModules.presheaf (C := C) N)} (hcN : IsColimit cN)
variable {cT : Cocone (PresheafOfModules.presheaf (C := C) (M ⊗ N))} (hcT : IsColimit cT)


noncomputable local instance modu {D : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
    {cD : Cocone (PresheafOfModules.presheaf (C := C) D)} (hD : IsColimit cD) :
    Module cA.pt (ModuleColimit hcR hD) :=
  inferInstanceAs (Module (((forget₂ CommRingCat RingCat).mapCocone cA).pt) (ModuleColimit hcR hD))

private noncomputable abbrev tensorIn (U : Cᵒᵖ) :
    (M.obj U ⊗[R.obj U] N.obj U) →+ ModuleColimit hcR hcT :=
  ModuleColimit.ιM (hcR := hcR) (hcM := hcT)

private noncomputable def tensorPairCocone :
    Cocone ((M.presheaf ⋙ forget AddCommGrpCat) ⊗ (N.presheaf ⋙ forget AddCommGrpCat)) where
  pt := (ModuleColimit hcR hcT)
  ι.app U := ↾fun ⟨m, n⟩ => (tensorIn hcR hcT _) (m ⊗ₜ[R.obj U] n)
  ι.naturality U V i := by
    ext ⟨m,n⟩
    change M.obj U at m
    change N.obj U at n
    change (tensorIn hcR hcT _) (M.map i m ⊗ₜ[R.obj V] N.map i n) = (tensorIn hcR hcT _) (m ⊗ₜ[R.obj U] n)
    exact (by
      erw [← PresheafOfModules.Monoidal.tensorObj_map_tmul i m n]
      exact ConcreteCategory.congr_hom (cT.w i) (m ⊗ₜ[R.obj U] n))

private noncomputable def tensorPair : (ModuleColimit hcR hcM) × (ModuleColimit hcR hcN) → (ModuleColimit hcR hcT) :=
  ((isColimitOfPreserves (forget AddCommGrpCat) hcM).tensor
    (isColimitOfPreserves (forget AddCommGrpCat) hcN)).desc (tensorPairCocone hcR hcT)

private theorem tensorPair_rep {U : Cᵒᵖ} (m : M.obj U) (n : N.obj U) :
    tensorPair hcR hcM hcN hcT ((ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m, (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n) = (tensorIn hcR hcT _) (m ⊗ₜ[R.obj U] n) :=
  ConcreteCategory.congr_hom (C := Type u) (((isColimitOfPreserves (forget AddCommGrpCat) hcM).tensor
    (isColimitOfPreserves (forget AddCommGrpCat) hcN)).fac (tensorPairCocone hcR hcT) U) ⟨m,n⟩

/-- The natural map from the tensor of two colimit modules to the colimit
of their sectionwise tensor products. -/
noncomputable def colimitTensorBack : (ModuleColimit hcR hcM) ⊗[cA.pt] (ModuleColimit hcR hcN) →ₗ[cA.pt] (ModuleColimit hcR hcT) :=
  TensorProduct.lift <| LinearMap.mk₂ (cA.pt : Type u) (fun m n => tensorPair hcR hcM hcN hcT (m,n))
    (by
      intro x y z
      obtain ⟨U, x, y, z, rfl, rfl, rfl⟩ := ModuleColimit.ιM_jointly_surjective₃ x y z
      rw [← map_add, tensorPair_rep, tensorPair_rep, tensorPair_rep,
        TensorProduct.add_tmul]
      exact (tensorIn hcR hcT U).map_add _ _)
    (by
      intro r x y
      obtain ⟨U, r, x, y, rfl, rfl, rfl⟩ := ModuleColimit.jointly_surjective₃' r x y
      erw [ModuleColimit.smul_eq hcR hcM r x, tensorPair_rep, tensorPair_rep,
        ModuleColimit.smul_eq hcR hcT r (x ⊗ₜ[R.obj U] y)]
      rfl)
    (by
      intro x y z
      obtain ⟨U, y, z, x, rfl, rfl, rfl⟩ := ModuleColimit.ιM_jointly_surjective₃ y z x
      rw [← map_add, tensorPair_rep, tensorPair_rep, tensorPair_rep,
        TensorProduct.tmul_add]
      exact (tensorIn hcR hcT U).map_add _ _)
    (by
      intro r x y
      obtain ⟨U, r, x, y, rfl, rfl, rfl⟩ := ModuleColimit.jointly_surjective₃' r x y
      erw [ModuleColimit.smul_eq hcR hcN r y, tensorPair_rep, tensorPair_rep,
        ModuleColimit.smul_eq hcR hcT r (x ⊗ₜ[R.obj U] y)]
      exact congrArg (tensorIn hcR hcT _) (TensorProduct.tmul_smul (R := ↑(R.obj U)) (show R.obj U from r) x y))

theorem colimitTensorBack_rep {U : Cᵒᵖ} (m : M.obj U) (n : N.obj U) :
    colimitTensorBack hcR hcM hcN hcT ((ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n) = (tensorIn hcR hcT _) (m ⊗ₜ[R.obj U] n) :=
  tensorPair_rep hcR hcM hcN hcT m n

private noncomputable def tensorToConst :
    M ⊗ N ⟶ (PresheafOfModules.constFunctor ((forget₂ CommRingCat RingCat).mapCocone cA)).obj
      (ModuleCat.of cA.pt ((ModuleColimit hcR hcM) ⊗[cA.pt] (ModuleColimit hcR hcN))) where
  app U := ModuleCat.MonoidalCategory.tensorLift (fun m n => (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n)
    (by intros; rw [map_add, TensorProduct.add_tmul] <;> rfl)
    (by
      intro r m n
      change (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) (r • m) ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n =
        (show cA.pt from ModuleColimit.ιR ((forget₂ CommRingCat RingCat).mapCocone cA) r) • ((ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n)
      erw [← ModuleColimit.smul_eq hcR hcM r m]
      rfl)
    (by intros; rw [map_add, TensorProduct.tmul_add] <;> rfl)
    (by
      intro r m n
      change (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) (r • n) =
        (show cA.pt from ModuleColimit.ιR ((forget₂ CommRingCat RingCat).mapCocone cA) r) • ((ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n)
      erw [← ModuleColimit.smul_eq hcR hcN r n]
      exact TensorProduct.tmul_smul (R := ↑cA.pt) (show cA.pt from ModuleColimit.ιR ((forget₂ CommRingCat RingCat).mapCocone cA) r) ((ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m) ((ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n))
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) (show M.obj V from M.map i m) ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) (show N.obj V from N.map i n) = (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n
    have hm : (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) (show M.obj V from M.map i m) = (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m := ConcreteCategory.congr_hom (cM.w i) m
    have hn : (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) (show N.obj V from N.map i n) = (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n := ConcreteCategory.congr_hom (cN.w i) n
    rw [hm, hn]

/-- The map in the direction from the colimit of the tensor to the tensor of
the colimits, defined by the universal property of the module colimit. -/
noncomputable def colimitTensorForward : (ModuleColimit hcR hcT) →ₗ[cA.pt] (ModuleColimit hcR hcM) ⊗[cA.pt] (ModuleColimit hcR hcN) :=
  ((ModuleColimit.homEquiv hcR hcT).symm (tensorToConst hcR hcM hcN)).hom

theorem colimitTensorForward_rep {U : Cᵒᵖ} (m : M.obj U) (n : N.obj U) :
    colimitTensorForward hcR hcM hcN hcT ((tensorIn hcR hcT _) (m ⊗ₜ[R.obj U] n)) =
      (ModuleColimit.ιM (hcR := hcR) (hcM := hcM)) m ⊗ₜ[cA.pt] (ModuleColimit.ιM (hcR := hcR) (hcM := hcN)) n := by
  unfold colimitTensorForward
  erw [ModuleColimit.homEquiv_symm_apply]
  exact ModuleCat.MonoidalCategory.tensorLift_tmul _ _ _ _ _ _ _

/-- Filtered colimits over the varying section rings respect tensor products. -/
noncomputable def colimitTensorIso : (ModuleColimit hcR hcT) ≃ₗ[cA.pt] (ModuleColimit hcR hcM) ⊗[cA.pt] (ModuleColimit hcR hcN) :=
  LinearEquiv.ofLinearMap (colimitTensorForward hcR hcM hcN hcT)
    (colimitTensorBack hcR hcM hcN hcT)
    (by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul m n =>
        obtain ⟨U, m, n, rfl, rfl⟩ := ModuleColimit.ιM_jointly_surjective₂ m n
        simp only [LinearMap.comp_apply, LinearMap.id_apply, colimitTensorBack_rep,
          colimitTensorForward_rep]
      | add z w hz hw => simpa only [map_add, LinearMap.id_apply] using congrArg₂ (· + ·) hz hw)
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨U, z, rfl⟩ := ModuleColimit.ιM_jointly_surjective z
      change ((colimitTensorBack hcR hcM hcN hcT).comp (colimitTensorForward hcR hcM hcN hcT)) ((tensorIn hcR hcT U) z) = (tensorIn hcR hcT U) z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul m n =>
        change colimitTensorBack hcR hcM hcN hcT (colimitTensorForward hcR hcM hcN hcT
          ((tensorIn hcR hcT _) (m ⊗ₜ[R.obj U] n))) = (tensorIn hcR hcT _) (m ⊗ₜ[R.obj U] n)
        rw [colimitTensorForward_rep, colimitTensorBack_rep]
      | add z w hz hw => simpa only [map_add, LinearMap.id_apply] using congrArg₂ (· + ·) hz hw)

variable {M' : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
variable {cM' : Cocone (PresheafOfModules.presheaf (C := C) M')} (hcM' : IsColimit cM')
variable {cT' : Cocone (PresheafOfModules.presheaf (C := C) (M' ⊗ N))} (hcT' : IsColimit cT')

/-- Naturality of the colimit tensor comparison in its left factor. -/
theorem colimitTensor_natural_left (f : M ⟶ M') :
    (colimitTensorForward hcR hcM' hcN hcT').comp
      (ModuleColimit.map hcR hcT hcT' (f ▷ N)) =
    (TensorProduct.map (ModuleColimit.map hcR hcM hcM' f) LinearMap.id).comp
      (colimitTensorForward hcR hcM hcN hcT) := by
  apply LinearMap.ext
  intro z
  obtain ⟨U, z, rfl⟩ := ModuleColimit.ιM_jointly_surjective z
  change ((colimitTensorForward hcR hcM' hcN hcT').comp (ModuleColimit.map hcR hcT hcT' (f ▷ N))) ((tensorIn hcR hcT U) z) =
    ((TensorProduct.map (ModuleColimit.map hcR hcM hcM' f) LinearMap.id).comp (colimitTensorForward hcR hcM hcN hcT)) ((tensorIn hcR hcT U) z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero] <;> rfl
  | tmul m n =>
    have happ : (f ▷ N).app U (m ⊗ₜ[R.obj U] n) =
        f.app U m ⊗ₜ[R.obj U] n := rfl
    change colimitTensorForward hcR hcM' hcN hcT' ((ModuleColimit.map hcR hcT hcT' (f ▷ N)) _) =
      TensorProduct.map (ModuleColimit.map hcR hcM hcM' f) LinearMap.id ((colimitTensorForward hcR hcM hcN hcT) _)
    erw [ModuleColimit.map_apply hcR hcT hcT' (f ▷ N), happ, colimitTensorForward_rep,
      colimitTensorForward_rep, TensorProduct.map_tmul, ModuleColimit.map_apply]
    rfl
  | add z w hz hw =>
    simp only [map_add]
    exact congrArg₂ (· + ·) hz hw


/-- Tensor preserves every map inducing an isomorphism on the colimit of the
underlying abelian groups. All colimits are over the same filtered diagram. -/
theorem filtered_tensor_stable
    (J : Type) [SmallCategory J] [IsCofiltered J] (A : Jᵒᵖ ⥤ CommRingCat.{0})
    {P P' : PresheafOfModules.{0} (A ⋙ forget₂ _ RingCat)} (f : P ⟶ P')
    (Q : PresheafOfModules.{0} (A ⋙ forget₂ _ RingCat))
    (hf : IsIso ((PresheafOfModules.toPresheaf _ ⋙ colim).map f)) :
    IsIso ((PresheafOfModules.toPresheaf _ ⋙ colim).map (f ▷ Q)) := by
  let hA := isColimitOfPreserves (forget₂ CommRingCat RingCat) (colimit.isColimit A)
  let hp := colimit.isColimit P.presheaf
  let hp' := colimit.isColimit P'.presheaf
  let hq := colimit.isColimit Q.presheaf
  let ht := colimit.isColimit (P ⊗ Q).presheaf
  let ht' := colimit.isColimit (P' ⊗ Q).presheaf
  letI : Module ↥(colimit A) (ModuleColimit hA hp) := modu (R:=A) (cA:=colimit.cocone A) hA hp
  letI : Module ↥(colimit A) (ModuleColimit hA hp') := modu (R:=A) (cA:=colimit.cocone A) hA hp'
  letI : Module ↥(colimit A) (ModuleColimit hA hq) := modu (R:=A) (cA:=colimit.cocone A) hA hq
  letI : Module ↥(colimit A) (ModuleColimit hA ht) := modu (R:=A) (cA:=colimit.cocone A) hA ht
  letI : Module ↥(colimit A) (ModuleColimit hA ht') := modu (R:=A) (cA:=colimit.cocone A) hA ht'
  let l := ModuleColimit.map hA hp hp' f
  let t := ModuleColimit.map hA ht ht' (f ▷ Q)
  have hl : Function.Bijective l := (ConcreteCategory.isIso_iff_bijective _).mp hf
  have he := colimitTensor_natural_left hA hp hq ht hp' ht' f
  let et := colimitTensorIso hA hp hq ht
  let et' := colimitTensorIso hA hp' hq ht'
  have he' : et'.toLinearMap.comp t =
      (TensorProduct.map l (LinearMap.id (R := ↥(colimit A)) (M := ModuleColimit hA hq))).comp et.toLinearMap := he
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective t
  apply (Function.Bijective.of_comp_iff' et'.bijective (fun z => t z)).mp
  change Function.Bijective (et'.toLinearMap.comp t)
  rw [he']
  exact (TensorProduct.map_bijective (R:=↥(colimit A)) (f:=l) (g:=LinearMap.id (M:=ModuleColimit hA hq)) hl Function.bijective_id).comp et.bijective

end

end OMA.Mo477839


open CategoryTheory CategoryTheory.Limits PresheafOfModules TopologicalSpace AlgebraicGeometry
open scoped MonoidalCategory TensorProduct
namespace OMA.Mo477839
noncomputable section

private abbrev colimAdd {C : Type} [SmallCategory C] (R : Cᵒᵖ ⥤ CommRingCat.{0}) :=
  PresheafOfModules.toPresheaf.{0} (R ⋙ forget₂ _ RingCat) ⋙ colim

/-- Apply stalkwise left tensor stability by restricting to the neighbourhood
category. The monoidal restriction comparison handles the two tensor factors. -/
theorem neighborhood_comparison
    (stable : ∀ (C : Type) [SmallCategory C] [IsCofiltered C]
      (R : Cᵒᵖ ⥤ CommRingCat.{0}) {P P' : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)}
      (f : P ⟶ P') (Q : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)),
      IsIso ((colimAdd R).map f) → IsIso ((colimAdd R).map (f ▷ Q)))
    {X : TopCat.{0}} (R : X.Presheaf CommRingCat.{0}) (x : X)
    {P P' : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)}
    (f : P ⟶ P') (Q : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))
    (hf : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((PresheafOfModules.toPresheaf _).map f))) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((PresheafOfModules.toPresheaf _).map (f ▷ Q))) := by
  let J := OpenNhds.inclusion x
  let F := PresheafOfModules.pushforward₀OfCommRingCat J R
  let T := colimAdd (J.op ⋙ R)
  have h : IsIso (T.map (F.map f)) := hf
  haveI : IsIso (T.map (F.map f ▷ F.obj Q)) := stable _ _ (F.map f) (F.obj Q) h
  change IsIso (T.map (F.map (f ▷ Q)))
  rw [Functor.Monoidal.map_whiskerRight,Functor.map_comp,Functor.map_comp]
  infer_instance

/-- A left-stability result gives right-stability by the braiding. -/
theorem shear_side {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [BraidedCategory C] (F : C ⥤ D) (P : C) {Q Q' : C} (f : Q ⟶ Q')
    (h : IsIso (F.map (f ▷ P))) : IsIso (F.map (P ◁ f)) := by
  have e : P ◁ f = (β_ P Q).hom ≫ (f ▷ P) ≫ (β_ P Q').inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    simp
  rw [e,Functor.map_comp,Functor.map_comp]
  infer_instance
end
end OMA.Mo477839

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped MonoidalCategory
namespace S78
noncomputable section
variable (X : Scheme.{0})
private abbrev η (P : PresheafOfModules.{0} X.ringCatSheaf.obj) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
theorem stalk_unit (P : PresheafOfModules.{0} X.ringCatSheaf.obj) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (η X P))) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P.presheaf

private theorem square_iso {C : Type*} [Category* C] {A B D E : C}
    (i : A ⟶ B) (g : B ⟶ E) (f : A ⟶ D) (j : D ⟶ E)
    (hi : IsIso i) (hf : IsIso f) (hj : IsIso j) (h : i ≫ g = f ≫ j) : IsIso g := by
  haveI : IsIso (i ≫ g) := h.symm ▸ (inferInstance : IsIso (f ≫ j))
  exact IsIso.of_isIso_comp_left i g

theorem isIso_sheafify_of_stalk {P Q : PresheafOfModules.{0} X.ringCatSheaf.obj} (f : P ⟶ Q)
    (h : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f))) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf X.ringCatSheaf)]
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  let st := TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  let g := ((SheafOfModules.toSheaf X.ringCatSheaf).map ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f)).hom
  have hnat : (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (η X P) ≫ g = (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f ≫ (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (η X Q) := by
    exact (congrArg (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.naturality f)).symm
  have e : st.map ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (η X P)) ≫ st.map g = st.map ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f) ≫ st.map ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (η X Q)) := by
    exact (st.map_comp _ _).symm.trans ((congrArg st.map hnat).trans (st.map_comp _ _))
  change IsIso (st.map g)
  exact square_iso _ (st.map g) _ _ (stalk_unit X P x) (h x) (stalk_unit X Q x) e

end
end S78

namespace OMA.Mo477839
open CategoryTheory CategoryTheory.Limits PresheafOfModules AlgebraicGeometry
open scoped MonoidalCategory TensorProduct
noncomputable section
variable (Y : Scheme.{0})
noncomputable local instance : MonoidalCategory (PresheafOfModules Y.ringCatSheaf.obj) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))
noncomputable local instance : BraidedCategory (PresheafOfModules Y.ringCatSheaf.obj) :=
  inferInstanceAs (BraidedCategory (PresheafOfModules (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))
private theorem sheaf_left (P Q : PresheafOfModules.{0} Y.ringCatSheaf.obj) :
    IsIso ((moduleSheafification Y).map (tensorSheafUnit Y P ▷ Q)) := by
  apply S78.isIso_sheafify_of_stalk
  intro x
  exact neighborhood_comparison filtered_tensor_stable Y.sheaf.obj x
    (tensorSheafUnit Y P) Q (S78.stalk_unit Y P x)

theorem all_tensor_associative (L M N : Y.Modules) :
    Nonempty (OMA.S_mo_477839.tensorSheaves Y (OMA.S_mo_477839.tensorSheaves Y L M) N ≅
      OMA.S_mo_477839.tensorSheaves Y L (OMA.S_mo_477839.tensorSheaves Y M N)) := by
  refine ⟨tensorSheafAssociator Y (sheaf_left Y) ?_ L M N⟩
  intro P Q
  exact shear_side (moduleSheafification Y) P (tensorSheafUnit Y Q) (sheaf_left Y Q P)
end
end OMA.Mo477839

theorem OMA.solution : type_of% @OMA.S_mo_477839.main :=
  S78_mo477839_from_assoc (OMA.Mo477839.all_tensor_associative OMA.Mo477839.X)
