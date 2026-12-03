import OMAStatements.S_mo_143277

open CategoryTheory CategoryTheory.Limits

namespace Mo143277

-- The object and morphism universes vary independently.
structure FamilyCore.{u,v} (_ : Type v) : Type u where
  size : ℕ → ℕ
  step : ∀ n, Fin (size n) → Fin (size n)

abbrev Family.{u,v} := FamilyCore.{u,v} (ULift.{v} Unit)

universe u v

abbrev Fiber (X : Family.{u,v}) (n : ℕ) := Fin (X.size n)

structure Hom (X Y : Family.{u,v}) : Type v where
  fn : ∀ n, Fiber X n → Fiber Y n
  comm : ∀ n x, fn n (X.step n x) = Y.step n (fn n x)

instance : Category.{v} Family.{u,v} where
  Hom := Hom
  id X := ⟨fun _ x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun n x => g.fn n (f.fn n x), fun n x => by rw [f.comm, g.comm]⟩

@[simp] theorem comp_fn {X Y Z : Family.{u,v}} (f : X ⟶ Y) (g : Y ⟶ Z) (n) (x : Fiber X n) :
    (f ≫ g).fn n x = g.fn n (f.fn n x) := rfl

theorem hom_ext {X Y : Family.{u,v}} (f g : X ⟶ Y) (h : ∀ n x, f.fn n x = g.fn n x) : f = g := by
  change Hom X Y at f g
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have he : f = g := funext fun n => funext (h n)
  subst g
  rfl

theorem congr_fn {X Y : Family.{u,v}} {f g : X ⟶ Y} (h : f = g) (n) (x : Fiber X n) :
    f.fn n x = g.fn n x := congrArg (fun k : X ⟶ Y => k.fn n x) h

noncomputable def makeFamily (A : ℕ → Type) [∀ n, Finite (A n)] (s : ∀ n, A n → A n) :
    Family.{u,v} :=
  letI : ∀ n, Fintype (A n) := fun n => Fintype.ofFinite (A n)
  ⟨fun n => Fintype.card (A n),
    fun n x => (Fintype.equivFin (A n)) (s n ((Fintype.equivFin (A n)).symm x))⟩

noncomputable def encode (A : ℕ → Type) [∀ n, Finite (A n)] (s : ∀ n, A n → A n) (n) :
    A n ≃ Fiber (makeFamily A s) n :=
  letI : ∀ n, Fintype (A n) := fun n => Fintype.ofFinite (A n)
  Fintype.equivFin (A n)

@[simp] theorem step_encode (A : ℕ → Type) [∀ n, Finite (A n)] (s : ∀ n, A n → A n) (n)
    (x : A n) : (makeFamily A s).step n (encode A s n x) = encode A s n (s n x) := by
  change encode A s n (s n ((encode A s n).symm (encode A s n x))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem decode_step (A : ℕ → Type) [∀ n, Finite (A n)] (s : ∀ n, A n → A n) (n)
    (x : Fiber (makeFamily A s) n) :
    (encode A s n).symm ((makeFamily A s).step n x) = s n ((encode A s n).symm x) := by
  change (encode A s n).symm (encode A s n (s n ((encode A s n).symm x))) = _
  rw [Equiv.symm_apply_apply]

abbrev terminal.{a,b} : Family.{a,b} := ⟨fun _ => 1, fun _ x => x⟩

def toTerminal (X : Family.{u,v}) : X ⟶ terminal.{u,v} := ⟨fun _ _ => 0, fun _ _ => rfl⟩

theorem terminal_hom_eq {X : Family.{u,v}} (f g : X ⟶ terminal.{u,v}) : f = g :=
  hom_ext f g fun _ _ => Subsingleton.elim _ _

abbrev Pair {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) (n : ℕ) :=
  {p : Fiber X n × Fiber Y n // f.fn n p.1 = g.fn n p.2}

def pairStep {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) (n : ℕ) (p : Pair f g n) :
    Pair f g n :=
  ⟨(X.step n p.val.1, Y.step n p.val.2), by rw [f.comm, g.comm, p.property]⟩

noncomputable abbrev pb {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) : Family.{u,v} :=
  makeFamily (Pair f g) (pairStep f g)

noncomputable def pbCode {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) (n) :
    Pair f g n ≃ Fiber (pb f g) n := encode _ _ n

noncomputable def pbFst {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ X :=
  ⟨fun n x => ((pbCode f g n).symm x).val.1, fun n x => by
    change ((encode _ (pairStep f g) n).symm ((makeFamily _ _).step n x)).val.1 = _
    rw [decode_step]
    rfl⟩

noncomputable def pbSnd {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ Y :=
  ⟨fun n x => ((pbCode f g n).symm x).val.2, fun n x => by
    change ((encode _ (pairStep f g) n).symm ((makeFamily _ _).step n x)).val.2 = _
    rw [decode_step]
    rfl⟩

@[simp] theorem pbFst_code {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) (n) (p : Pair f g n) :
    (pbFst f g).fn n (pbCode f g n p) = p.val.1 :=
  congrArg (fun q : Pair f g n => q.val.1) ((pbCode f g n).symm_apply_apply p)

@[simp] theorem pbSnd_code {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) (n) (p : Pair f g n) :
    (pbSnd f g).fn n (pbCode f g n p) = p.val.2 :=
  congrArg (fun q : Pair f g n => q.val.2) ((pbCode f g n).symm_apply_apply p)

theorem pb_condition {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pbFst f g ≫ f = pbSnd f g ≫ g :=
  hom_ext _ _ fun n x => ((pbCode f g n).symm x).property

noncomputable def pbLift {X Y Z T : Family.{u,v}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ f = b ≫ g) : T ⟶ pb f g :=
  ⟨fun n x => pbCode f g n ⟨(a.fn n x, b.fn n x), congr_fn h n x⟩,
    fun n x => by
      change encode _ (pairStep f g) n _ = (makeFamily _ _).step n (encode _ _ n _)
      rw [step_encode]
      congr 1
      apply Subtype.ext
      exact Prod.ext (a.comm n x) (b.comm n x)⟩

noncomputable def pbIsLimit {X Y Z : Family.{u,v}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (PullbackCone.mk (pbFst f g) (pbSnd f g) (pb_condition f g)) :=
  PullbackCone.IsLimit.mk _ (fun s => pbLift s.fst s.snd s.condition)
    (fun s => hom_ext _ _ fun n x => pbFst_code f g n _)
    (fun s => hom_ext _ _ fun n x => pbSnd_code f g n _)
    (fun s m h₁ h₂ => hom_ext _ _ fun n x => by
      apply (pbCode f g n).symm.injective
      change (pbCode f g n).symm (m.fn n x) =
        (pbCode f g n).symm (pbCode f g n _)
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      exact Prod.ext (congr_fn h₁ n x) (congr_fn h₂ n x))


def PointSurjective {X Y : Family.{u,v}} (f : X ⟶ Y) : Prop :=
  ∀ n, Function.Surjective (f.fn n)

noncomputable def factorDesc {X Y T : Family.{u,v}} (f : X ⟶ Y) (g : X ⟶ T)
    (hf : PointSurjective f) (hg : pbFst f f ≫ g = pbSnd f f ≫ g) : Y ⟶ T := by
  let pre := fun n (y : Fiber Y n) => Classical.choose (hf n y)
  have pre_spec : ∀ n y, f.fn n (pre n y) = y := fun n y => Classical.choose_spec (hf n y)
  have eq_value (n) (x x' : Fiber X n) (h : f.fn n x = f.fn n x') : g.fn n x = g.fn n x' := by
    simpa only [comp_fn, pbFst_code, pbSnd_code] using
      congr_fn hg n (pbCode f f n ⟨(x, x'), h⟩)
  refine ⟨fun n y => g.fn n (pre n y), fun n y => ?_⟩
  rw [← g.comm]
  apply eq_value
  rw [pre_spec, f.comm, pre_spec]

theorem factorDesc_fac {X Y T : Family.{u,v}} (f : X ⟶ Y) (g : X ⟶ T)
    (hf : PointSurjective f) (hg : pbFst f f ≫ g = pbSnd f f ≫ g) : f ≫ factorDesc f g hf hg = g := by
  apply hom_ext
  intro n x
  let a := Classical.choose (hf n (f.fn n x))
  change g.fn n a = g.fn n x
  simpa only [comp_fn, pbFst_code, pbSnd_code] using
    congr_fn hg n (pbCode f f n ⟨(a, x), Classical.choose_spec (hf n (f.fn n x))⟩)

theorem surj_cancel {X Y T : Family.{u,v}} {f : X ⟶ Y} (hf : PointSurjective f)
    {g h : Y ⟶ T} (e : f ≫ g = f ≫ h) : g = h := by
  apply hom_ext
  intro n y
  obtain ⟨x, rfl⟩ := hf n y
  exact congr_fn e n x

abbrev ImageFiber {X Y : Family.{u,v}} (f : X ⟶ Y) (n) :=
  {y : Fiber Y n // ∃ x, f.fn n x = y}

def imageStep {X Y : Family.{u,v}} (f : X ⟶ Y) (n) (y : ImageFiber f n) : ImageFiber f n :=
  ⟨Y.step n y.val, by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨X.step n x, (f.comm n x).trans (congrArg (Y.step n) hx)⟩⟩

noncomputable abbrev image {X Y : Family.{u,v}} (f : X ⟶ Y) : Family.{u,v} :=
  makeFamily (ImageFiber f) (imageStep f)

noncomputable def imageCode {X Y : Family.{u,v}} (f : X ⟶ Y) (n) :
    ImageFiber f n ≃ Fiber (image f) n := encode _ _ n

noncomputable def imageInclusion {X Y : Family.{u,v}} (f : X ⟶ Y) : image f ⟶ Y :=
  ⟨fun n y => ((imageCode f n).symm y).val, fun n y => by
    change ((encode _ (imageStep f) n).symm ((makeFamily _ _).step n y)).val = _
    rw [decode_step]
    rfl⟩

noncomputable def toImage {X Y : Family.{u,v}} (f : X ⟶ Y) : X ⟶ image f :=
  ⟨fun n x => imageCode f n ⟨f.fn n x, ⟨x, rfl⟩⟩, fun n x => by
    change encode _ (imageStep f) n _ = (makeFamily _ _).step n (encode _ _ n _)
    rw [step_encode]
    congr 1
    exact Subtype.ext (f.comm n x)⟩

theorem image_fac {X Y : Family.{u,v}} (f : X ⟶ Y) : toImage f ≫ imageInclusion f = f := by
  apply hom_ext
  intro n x
  change ((imageCode f n).symm ((imageCode f n) _)).val = _
  rw [Equiv.symm_apply_apply]

theorem surj_toImage {X Y : Family.{u,v}} (f : X ⟶ Y) : PointSurjective (toImage f) := by
  intro n y
  obtain ⟨x, hx⟩ := ((imageCode f n).symm y).property
  refine ⟨x, ?_⟩
  apply (imageCode f n).symm.injective
  change (imageCode f n).symm (imageCode f n _) = _
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext hx

theorem mono_imageInclusion {X Y : Family.{u,v}} (f : X ⟶ Y) : Mono (imageInclusion f) :=
  ⟨fun g h e => hom_ext g h fun n x =>
    (imageCode f n).symm.injective (Subtype.ext (congr_fn e n x))⟩

abbrev Fixed (X : Family.{u,v}) (n : ℕ) := {x : Fiber X n // X.step n x = x}

def fixedMap {X Y : Family.{u,v}} (f : X ⟶ Y) (n) (x : Fixed X n) : Fixed Y n :=
  ⟨f.fn n x.val, (f.comm n x.val).symm.trans (congrArg (f.fn n) x.property)⟩

-- Denominators preserve fixed points at every index and are bijective on a tail.
def denominators.{a,b} : MorphismProperty Family.{a,b} :=
  fun _ _ f => (∀ n, Function.Injective (f.fn n)) ∧
    (∀ n, Function.Surjective (fixedMap f n)) ∧
    ∃ k : ℕ, ∀ n ≥ k, Function.Surjective (f.fn n)

theorem denominator_id (X : Family.{u,v}) : denominators (𝟙 X) :=
  ⟨fun _ _ _ h => h, fun _ y => ⟨y, rfl⟩, ⟨0, fun _ _ y => ⟨y, rfl⟩⟩⟩

theorem denominator_comp {X Y Z : Family.{u,v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : denominators f) (hg : denominators g) : denominators (f ≫ g) := by
  refine ⟨fun n => (hg.1 n).comp (hf.1 n), ?_, ?_⟩
  · intro n z
    obtain ⟨y, hy⟩ := hg.2.1 n z
    obtain ⟨x, hx⟩ := hf.2.1 n y
    exact ⟨x, show fixedMap g n (fixedMap f n x) = z by rw [hx, hy]⟩
  · obtain ⟨kf, hft⟩ := hf.2.2
    obtain ⟨kg, hgt⟩ := hg.2.2
    exact ⟨max kf kg, fun n hn =>
      (hgt n ((le_max_right kf kg).trans hn)).comp (hft n ((le_max_left kf kg).trans hn))⟩

theorem denominator_pb {X Y Z : Family.{u,v}} {f : X ⟶ Z} (g : Y ⟶ Z)
    (hf : denominators f) : denominators (pbSnd f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a b e
    apply (pbCode f g n).symm.injective
    apply Subtype.ext
    apply Prod.ext _ e
    apply hf.1 n
    exact ((pbCode f g n).symm a).property.trans
      ((congrArg (g.fn n) e).trans ((pbCode f g n).symm b).property.symm)
  · intro n y
    obtain ⟨x, hx⟩ := hf.2.1 n (fixedMap g n y)
    let p : Pair f g n := ⟨(x.val, y.val), congrArg Subtype.val hx⟩
    refine ⟨⟨pbCode f g n p, ?_⟩, Subtype.ext (pbSnd_code f g n p)⟩
    change (makeFamily _ _).step n (encode _ (pairStep f g) n p) = encode _ _ n p
    rw [step_encode]
    exact congrArg (encode _ (pairStep f g) n)
      (Subtype.ext (Prod.ext x.property y.property))
  · obtain ⟨k, hk⟩ := hf.2.2
    refine ⟨k, fun n hn y => ?_⟩
    obtain ⟨x, hx⟩ := hk n hn (g.fn n y)
    exact ⟨pbCode f g n ⟨(x, y), hx⟩, pbSnd_code f g n _⟩

def stepHom (X : Family.{u,v}) : X ⟶ X :=
  ⟨X.step, fun _ _ => rfl⟩

abbrev free.{a,b} : Family.{a,b} := ⟨fun _ => 2, fun _ x => if x = 0 then 1 else 0⟩

theorem free_no_fixed.{a,b} (n : ℕ) (x : Fixed free.{a,b} n) : False := by
  have h := x.property
  change (if x.val = 0 then (1 : Fin 2) else 0) = x.val at h
  split at h
  · rename_i h₀
    rw [h₀] at h
    exact (by decide : (1 : Fin 2) ≠ 0) h
  · rename_i h₀
    exact h₀ h.symm

abbrev Kept (X : Family.{u,v}) (k n : ℕ) := {_x : Fiber X n // n ≠ k}

def keptStep (X : Family.{u,v}) (k n : ℕ) (x : Kept X k n) : Kept X k n :=
  ⟨X.step n x.val, x.property⟩

noncomputable abbrev drop (X : Family.{u,v}) (k : ℕ) : Family.{u,v} :=
  makeFamily (Kept X k) (keptStep X k)

noncomputable def dropCode (X : Family.{u,v}) (k n : ℕ) : Kept X k n ≃ Fiber (drop X k) n :=
  encode _ _ n

noncomputable def dropMap (X : Family.{u,v}) (k : ℕ) : drop X k ⟶ X :=
  ⟨fun n x => ((dropCode X k n).symm x).val, fun n x => by
    change ((encode _ (keptStep X k) n).symm ((makeFamily _ _).step n x)).val = _
    rw [decode_step]
    rfl⟩

theorem drop_empty (X : Family.{u,v}) (k : ℕ) (x : Fiber (drop X k) k) : False :=
  ((dropCode X k k).symm x).property rfl

theorem drop_subterminal (k : ℕ) {X : Family.{u,v}} (f g : X ⟶ drop terminal.{u,v} k) : f = g := by
  apply hom_ext
  intro n x
  apply (dropCode terminal.{u,v} k n).symm.injective
  exact Subtype.ext (Subsingleton.elim _ _)

theorem denominator_drop_free (k : ℕ) : denominators.{u,v} (dropMap free.{u,v} k) := by
  refine ⟨fun n _ _ h => (dropCode free.{u,v} k n).symm.injective (Subtype.ext h), ?_, ?_⟩
  · exact fun n y => (free_no_fixed.{u,v} n y).elim
  · refine ⟨k + 1, fun n hn x => ?_⟩
    refine ⟨dropCode free.{u,v} k n ⟨x, by omega⟩, ?_⟩
    change ((dropCode free.{u,v} k n).symm (dropCode free.{u,v} k n _)).val = _
    rw [Equiv.symm_apply_apply]

noncomputable def freeToDropTerminal (k : ℕ) : drop free.{u,v} k ⟶ drop terminal.{u,v} k :=
  ⟨fun n x => dropCode terminal.{u,v} k n ⟨0, ((dropCode free.{u,v} k n).symm x).property⟩,
    fun n x => by
      apply (dropCode terminal.{u,v} k n).symm.injective
      exact Subtype.ext (Subsingleton.elim _ _)⟩


theorem regularEpi_of_pointSurjective {X Y : Family.{u,v}} (f : X ⟶ Y)
    (hf : PointSurjective f) : IsRegularEpi f := by
  refine ⟨⟨⟨pb f f, pbFst f f, pbSnd f f, pb_condition f f, ?_⟩⟩⟩
  refine Cofork.IsColimit.mk _ (fun s => factorDesc f s.π hf s.condition) ?_ ?_
  · intro s
    exact factorDesc_fac f s.π hf s.condition
  · intro s m hm
    exact surj_cancel hf (hm.trans (factorDesc_fac f s.π hf s.condition).symm)

theorem regularEpi_factor {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Y} (hf : IsRegularEpi f) (g : X ⟶ Z)
    (h : ∀ {T : C} (a b : T ⟶ X), a ≫ f = b ≫ f → a ≫ g = b ≫ g) :
    ∃ k : Y ⟶ Z, f ≫ k = g := by
  obtain ⟨⟨q⟩⟩ := hf
  let s := Cofork.ofπ g (h q.left q.right q.w)
  refine ⟨q.isColimit.desc s, ?_⟩
  exact q.isColimit.fac s WalkingParallelPair.one

theorem pointSurjective_of_regularEpi {X Y : Family.{u,v}} (f : X ⟶ Y)
    (hf : IsRegularEpi f) : PointSurjective f := by
  have : IsRegularEpi f := hf
  obtain ⟨k, hk⟩ := regularEpi_factor hf (toImage f) (fun a b e => by
    have := mono_imageInclusion f
    apply (cancel_mono (imageInclusion f)).mp
    simpa only [Category.assoc, image_fac] using e)
  have he : k ≫ imageInclusion f = 𝟙 Y := by
    apply (cancel_epi f).mp
    rw [← Category.assoc, hk, image_fac, Category.comp_id]
  intro n y
  let z := (imageCode f n).symm (k.fn n y)
  obtain ⟨x, hx⟩ := z.property
  exact ⟨x, hx.trans (congr_fn he n y)⟩

theorem regular : OMA.S_mo_143277.IsRegularCategory Family.{u,v} := by
  have : ∀ X : Family.{u,v}, Nonempty (X ⟶ terminal.{u,v}) := fun X => ⟨toTerminal X⟩
  have : ∀ X : Family.{u,v}, Subsingleton (X ⟶ terminal.{u,v}) :=
    fun _ => ⟨terminal_hom_eq⟩
  have : HasTerminal Family.{u,v} := hasTerminal_of_unique terminal.{u,v}
  have : ∀ {X Y Z : Family.{u,v}} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) :=
    fun {X Y Z f g} => ⟨⟨_, pbIsLimit f g⟩⟩
  have : HasPullbacks Family.{u,v} := hasPullbacks_of_hasLimit_cospan _
  refine ⟨hasFiniteLimits_of_hasTerminal_and_pullbacks, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f
    exact ⟨⟨image f, toImage f, imageInclusion f, image_fac f,
      regularEpi_of_pointSurjective _ (surj_toImage f), mono_imageInclusion f⟩⟩
  · intro X Y P Z f g a b hp hg
    apply regularEpi_of_pointSurjective
    have hg' := pointSurjective_of_regularEpi g hg
    let m := hp.lift (pbFst g f) (pbSnd g f) (pb_condition g f)
    have hm : m ≫ b = pbSnd g f := by simp [m]
    intro n x
    obtain ⟨y, hy⟩ := hg' n (f.fn n x)
    refine ⟨m.fn n (pbCode g f n ⟨(y, x), hy⟩), ?_⟩
    simpa only [comp_fn, pbSnd_code] using congr_fn hm n (pbCode g f n ⟨(y, x), hy⟩)

instance : denominators.{u,v}.HasRightCalculusOfFractions where
  id_mem := denominator_id
  comp_mem _ _ := denominator_comp
  exists_rightFraction := by
    intro X Y φ
    exact ⟨⟨pbSnd φ.s φ.f, denominator_pb φ.f φ.hs, pbFst φ.s φ.f⟩,
      (pb_condition φ.s φ.f).symm⟩
  ext := by
    intro X Y Y' f g s hs e
    have h : f = g := hom_ext f g fun n x => hs.1 n (congr_fn e n x)
    subst g
    exact ⟨_, 𝟙 _, denominator_id _, rfl⟩

abbrev Q : Family.{u,v} ⥤ denominators.{u,v}.Localization := denominators.Q

theorem localized_hom_eq {P : Family.{u,v}}
    (hP : ∀ {T : Family.{u,v}} (a b : T ⟶ P), a = b)
    {X : denominators.{u,v}.Localization} (a b : X ⟶ Q.obj P) : a = b := by
  have : Q.EssSurj := Localization.essSurj Q denominators
  let e := Q.objObjPreimageIso X
  apply (cancel_epi e.hom).mp
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q denominators (e.hom ≫ a)
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q denominators (e.hom ≫ b)
  rw [hφ, hψ]
  apply (MorphismProperty.RightFraction.map_eq_iff Q denominators φ ψ).mpr
  refine ⟨pb φ.s ψ.s, pbFst φ.s ψ.s, pbSnd φ.s ψ.s, pb_condition φ.s ψ.s, hP _ _, ?_⟩
  rw [pb_condition φ.s ψ.s]
  exact denominator_comp (denominator_pb ψ.s φ.hs) ψ.hs

theorem eventually_fixed {B : Family.{u,v}} (h : Q.map (stepHom B) = Q.map (𝟙 B)) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ x : Fiber B n, B.step n x = x := by
  let φ := MorphismProperty.RightFraction.ofHom denominators (stepHom B)
  let ψ := MorphismProperty.RightFraction.ofHom denominators (𝟙 B)
  have he : φ.map Q (Localization.inverts Q denominators) =
      ψ.map Q (Localization.inverts Q denominators) := by
    simpa only [φ, ψ, MorphismProperty.RightFraction.map_ofHom] using h
  obtain ⟨T, a, b, hab, hf, hw⟩ :=
    (MorphismProperty.RightFraction.map_eq_iff Q denominators φ ψ).mp he
  change a = b at hab
  subst b
  change a ≫ stepHom B = a ≫ 𝟙 B at hf
  change denominators a at hw
  obtain ⟨k, hk⟩ := hw.2.2
  refine ⟨k, fun n hn x => ?_⟩
  obtain ⟨y, rfl⟩ := hk n hn x
  exact congr_fn hf n y

theorem localization_not_regular :
    ¬ OMA.S_mo_143277.IsRegularCategory denominators.{u,v}.Localization := by
  intro h
  obtain ⟨F⟩ := h.2.1.nonempty_mapFactorizationData (Q.map (toTerminal free.{u,v}))
  have : Q.EssSurj := Localization.essSurj Q denominators
  let B := Q.objPreimage F.Z
  let isoB : Q.obj B ≅ F.Z := Q.objObjPreimageIso F.Z
  have : Mono F.p := F.hp
  -- A mono into the localized terminal object forces the endomap to agree with the identity.
  have he : Q.map (stepHom B) = Q.map (𝟙 B) := by
    apply (cancel_mono isoB.hom).mp
    apply (cancel_mono F.p).mp
    exact localized_hom_eq (fun a b => terminal_hom_eq a b) _ _
  obtain ⟨k, hk⟩ := eventually_fixed he
  obtain ⟨φ, _⟩ := Localization.exists_rightFraction Q denominators (F.i ≫ isoB.inv)
  obtain ⟨j, hj⟩ := φ.hs.2.2
  let n := max j k
  obtain ⟨x, _⟩ := hj n (le_max_left _ _) (0 : Fiber free.{u,v} n)
  -- The numerator supplies a point beyond both bounds, where every point is fixed.
  let y : Fixed B n := ⟨φ.f.fn n x, hk n (le_max_right _ _) _⟩
  let γ : denominators.RightFraction free.{u,v} (drop terminal.{u,v} n) :=
    ⟨dropMap free.{u,v} n, denominator_drop_free n, freeToDropTerminal n⟩
  let g := γ.map Q (Localization.inverts Q denominators)
  -- The map into the subterminal descends along the regular epimorphism.
  obtain ⟨m, _⟩ := regularEpi_factor F.hi g
    (fun a b _ => localized_hom_eq (fun a b => drop_subterminal n a b) _ _)
  obtain ⟨ψ, _⟩ := Localization.exists_rightFraction Q denominators (isoB.hom ≫ m)
  obtain ⟨z, _⟩ := ψ.hs.2.1 n y
  exact drop_empty terminal.{u,v} n (ψ.f.fn n z.val)

end Mo143277

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143277.main) := by
  intro h
  exact Mo143277.localization_not_regular
    (h Mo143277.Family Mo143277.regular Mo143277.denominators inferInstance)
