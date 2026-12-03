import OMAStatements.S_mo_164484

open OMA.S_mo_164484
open Function

universe u v w

namespace OMA.Mo164484

theorem hom_ext_on_dense_generators {P : ProfiniteGrp.{u}} {R : Type v}
    [Group R] [TopologicalSpace R] [T2Space R] {s : Finset P}
    (hs : (Subgroup.closure (s : Set P)).topologicalClosure = ⊤)
    {f g : P →* R} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ s, f x = g x) : f = g := by
  let L : Subgroup P :=
    { carrier := {x | f x = g x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change f a = g a at ha
        change f b = g b at hb
        simp [ha, hb]
      inv_mem' := by
        intro a ha
        change f a = g a at ha
        simp [ha] }
  have hL : IsClosed (L : Set P) := isClosed_eq hf hg
  have hh : Subgroup.closure (s : Set P) ≤ L := by
    exact (Subgroup.closure_le L).mpr he
  have htop : (⊤ : Subgroup P) ≤ L :=
    hs ▸ Subgroup.topologicalClosure_minimal _ hh hL
  ext x
  exact htop (Subgroup.mem_top x)

theorem finite_continuous_homs {P : ProfiniteGrp.{u}} {R : Type v}
    [Group R] [TopologicalSpace R] [T2Space R] [Finite R]
    (hP : IsTopologicallyFinitelyGenerated P) :
    Finite {f : P →* R // Continuous f} := by
  obtain ⟨s, hs⟩ := hP
  apply Finite.of_injective (fun f (x : s) => f.val x.val)
  intro f g h
  apply Subtype.ext
  exact hom_ext_on_dense_generators hs f.property g.property
    (fun x hx => congrFun h ⟨x, hx⟩)


def continuousAut (P : ProfiniteGrp.{u}) : Subgroup (MulAut P) where
  carrier := {g | Continuous (g : P → P) ∧ Continuous (g.symm : P → P)}
  one_mem' := ⟨continuous_id, continuous_id⟩
  mul_mem' := fun ha hb => ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  inv_mem' := fun ha => ⟨ha.2, ha.1⟩

structure CharOpen (P : ProfiniteGrp.{u}) where
  N : Subgroup P
  normal : N.Normal
  isOpen : IsOpen (N : Set P)
  invariant : ∀ (g : continuousAut P) (x : P), g.val x ∈ N ↔ x ∈ N

instance {P : ProfiniteGrp.{u}} (C : CharOpen P) : C.N.Normal := C.normal

def CharOpen.inf {P : ProfiniteGrp.{u}} (C D : CharOpen P) : CharOpen P where
  N := C.N ⊓ D.N
  normal := inferInstance
  isOpen := C.isOpen.inter D.isOpen
  invariant g x := and_congr (C.invariant g x) (D.invariant g x)

def CharOpen.core {P : ProfiniteGrp.{u}} (hfg : IsTopologicallyFinitelyGenerated P)
    (R : Type v) [Group R] [TopologicalSpace R] [DiscreteTopology R] [Finite R] :
    CharOpen P := by
  let F := {f : P →* R // Continuous f}
  let : Finite F := finite_continuous_homs hfg
  refine ⟨⨅ f : F, f.val.ker, ?_, ?_, ?_⟩
  · constructor
    intro n hn g
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, map_mul, map_inv] at *
    intro f
    simp [hn f]
  · have he : ((⨅ f : F, f.val.ker : Subgroup P) : Set P) =
        ⋂ f : F, f.val ⁻¹' ({1} : Set R) := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [he]
    exact isOpen_iInter_of_finite fun f => (isOpen_discrete _).preimage f.property
  · intro g x
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
    constructor
    · intro hx f
      simpa using hx ⟨f.val.comp g.val.symm.toMonoidHom, f.property.comp g.property.2⟩
    · intro hx f
      exact hx ⟨f.val.comp g.val.toMonoidHom, f.property.comp g.property.1⟩


def CharOpen.proj {P : ProfiniteGrp.{u}} (C : CharOpen P) : P →* P ⧸ C.N :=
  QuotientGroup.mk' C.N

theorem CharOpen.proj_surjective {P : ProfiniteGrp.{u}} (C : CharOpen P) :
    Surjective C.proj :=
  QuotientGroup.mk'_surjective C.N

def CharOpen.reduce {P : ProfiniteGrp.{u}} (C : CharOpen P) :
    continuousAut P →* MulAut (P ⧸ C.N) where
  toFun g := QuotientGroup.congr C.N C.N g.val (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (C.invariant g y).mpr hy
    · intro hx
      exact ⟨g.val.symm x, (C.invariant g _).mp (by simpa using hx), g.val.apply_symm_apply x⟩)
  map_one' := by
    ext q
    obtain ⟨x, rfl⟩ := C.proj_surjective q
    rfl
  map_mul' g h := by
    ext q
    obtain ⟨x, rfl⟩ := C.proj_surjective q
    rfl

theorem CharOpen.reduce_proj {P : ProfiniteGrp.{u}} (C : CharOpen P)
    (g : continuousAut P) (x : P) :
    C.reduce g (C.proj x) = C.proj (g.val x) := rfl

theorem CharOpen.reduce_symm_proj {P : ProfiniteGrp.{u}} (C : CharOpen P)
    (g : continuousAut P) (x : P) :
    (C.reduce g).symm (C.proj x) = C.proj (g.val.symm x) := by
  apply (C.reduce g).injective
  rw [MulEquiv.apply_symm_apply, C.reduce_proj, MulEquiv.apply_symm_apply]

def CharOpen.between {P : ProfiniteGrp.{u}} (C : CharOpen P) {D : CharOpen P} (h : C.N ≤ D.N) :
    P ⧸ C.N →* P ⧸ D.N := QuotientGroup.map C.N D.N (MonoidHom.id P) h

theorem CharOpen.between_proj {P : ProfiniteGrp.{u}} {C D : CharOpen P}
    (h : C.N ≤ D.N) (x : P) : C.between h (C.proj x) = D.proj x := rfl

def CoprimeAction.asAut {p : ℕ} {P : ProfiniteGrp.{u}} (A : CoprimeAction p P) :
    letI := A.group
    Fin A.size →* continuousAut P := by
  letI := A.group
  refine MonoidHom.codRestrict A.action (continuousAut P) ?_
  intro a
  refine ⟨A.continuous a, ?_⟩
  change Continuous (((A.action a)⁻¹ : MulAut P) : P → P)
  simpa only [map_inv] using A.continuous a⁻¹


theorem abelian_conjugacy {A : Type u} [Group A] [Finite A] {G : Type v} [Group G]
    (Z : Subgroup G) [Z.Normal]
    (hcomm : ∀ z w : Z, z * w = w * z)
    (hcop : (Nat.card Z).Coprime (Nat.card A))
    (f g : A →* G) (hfg : ∀ a, f a / g a ∈ Z) :
    ∃ c ∈ Z, ∀ a, f a = c * g a * c⁻¹ := by
  classical
  let gz : Group Z := inferInstance
  let : CommGroup Z := { gz with mul_comm := hcomm }
  let : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card (α := A)] at hcop
  let d : A → Z := fun a => ⟨f a / g a, hfg a⟩
  let γ : A → Z →* Z := fun a =>
    MonoidHom.codRestrict ((MulAut.conj (g a)).toMonoidHom.comp Z.subtype) Z
      (fun z => (inferInstance : Z.Normal).conj_mem z z.property (g a))
  have hd : ∀ a b, d (a * b) = d a * γ a (d b) := by
    intro a b
    apply Subtype.ext
    change f (a * b) / g (a * b) = (f a / g a) * (g a * (f b / g b) * (g a)⁻¹)
    simp only [map_mul, div_eq_mul_inv, mul_inv_rev]
    group
  let D : Z := ∏ b, d b
  obtain ⟨c, hc⟩ := (powCoprime hcop).surjective D
  change c ^ Fintype.card A = D at hc
  refine ⟨c, c.property, ?_⟩
  intro a
  have he : D = d a ^ Fintype.card A * γ a D := calc
    D = ∏ b, d (a * b) := (Equiv.prod_comp (Equiv.mulLeft a) d).symm
    _ = d a ^ Fintype.card A * γ a D := by
      simp only [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, D, map_prod]
  have hpow : d a ^ Fintype.card A = (c / γ a c) ^ Fintype.card A := calc
    _ = (d a ^ Fintype.card A * γ a D) / γ a D := (mul_div_cancel_right _ _).symm
    _ = D / γ a D := congrArg (fun z => z / γ a D) he.symm
    _ = _ := by rw [div_pow, ← map_pow, hc]
  have hdc : d a = c / γ a c := (powCoprime hcop).injective hpow
  have hval := congrArg Subtype.val hdc
  change f a / g a = (c : G) / (g a * (c : G) * (g a)⁻¹) at hval
  calc
    f a = (f a / g a) * g a := (div_mul_cancel _ _).symm
    _ = _ := by rw [hval]; simp only [div_eq_mul_inv, mul_inv_rev]; group

theorem pgroup_conjugacy {p : ℕ} [Fact p.Prime] {A : Type u} [Group A] [Finite A]
    (hA : (Nat.card A).Coprime p) (n : ℕ) :
    ∀ {G : Type v} [Group G] [Finite G] (K : Subgroup G) [K.Normal],
      Nat.card G = n → IsPGroup p K → ∀ (f g : A →* G),
      (∀ a, f a / g a ∈ K) → ∃ c ∈ K, ∀ a, f a = c * g a * c⁻¹ := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ K _ hcard hK f g hfg
    by_cases hbot : K = ⊥
    · refine ⟨1, K.one_mem, fun a => ?_⟩
      simpa [hbot, div_eq_one] using hfg a
    let Z := K ⊓ Subgroup.centralizer (K : Set G)
    let : (Subgroup.centralizer (K : Set G)).Normal := Subgroup.normal_centralizer
    let : Z.Normal := inferInstanceAs ((K ⊓ Subgroup.centralizer (K : Set G)).Normal)
    have hZK : Z ≤ K := inf_le_left
    have hcZ : ∀ z w : Z, z * w = w * z := by
      intro z w
      exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp w.property.2) z (hZK z.property))
    obtain ⟨k, hk, hk1⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hbot)
    let : Nontrivial K := ⟨⟨⟨k, hk⟩, 1, fun h => hk1 (by simpa using congrArg Subtype.val h)⟩⟩
    obtain ⟨z, hz, hz1⟩ := SetLike.exists_of_lt hK.bot_lt_center
    have hzZ : z.val ∈ Z := ⟨z.property, Subgroup.mem_centralizer_iff.mpr (fun k hk =>
      congrArg Subtype.val ((Subgroup.mem_center_iff.mp hz) ⟨k, hk⟩))⟩
    let : Nontrivial Z := ⟨⟨⟨z, hzZ⟩, 1, fun h => hz1
      (by simpa using Subtype.ext (congrArg Subtype.val h) : z ∈ (⊥ : Subgroup K))⟩⟩
    let π : G →* G ⧸ Z := QuotientGroup.mk' Z
    let K' := K.map π
    let : K'.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective Z)
    have hn' : Nat.card (G ⧸ Z) < n := by
      change Z.index < n
      have h := Z.index_mul_card
      have hz : 1 < Nat.card Z := Finite.one_lt_card
      have hi : 0 < Z.index := Nat.card_pos
      rw [← hcard, ← h]
      nlinarith [Nat.mul_pos hi (show 0 < Nat.card Z - 1 by omega)]
    have hfg' : ∀ a, (π.comp f) a / (π.comp g) a ∈ K' := by
      intro a
      exact ⟨f a / g a, hfg a, map_div π _ _⟩
    obtain ⟨c', hc', hconj⟩ :=
      ih _ hn' K' rfl (hK.map π) (π.comp f) (π.comp g) hfg'
    obtain ⟨c, hc, rfl⟩ := hc'
    let g' : A →* G := (MulAut.conj c).toMonoidHom.comp g
    have hd : ∀ a, f a / g' a ∈ Z := by
      intro a
      rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_div, div_eq_one]
      simpa [π, g', map_mul, map_inv, MulAut.conj_apply] using hconj a
    have hZp : IsPGroup p Z := by
      exact hK.of_injective (Subgroup.inclusion hZK)
        (fun a b h => Subtype.ext (congrArg (fun x : K => (x : G)) h))
    obtain ⟨j, hj⟩ := hZp.exists_card_eq
    have hcop : (Nat.card Z).Coprime (Nat.card A) := by rw [hj]; exact hA.symm.pow_left _
    obtain ⟨d, hdZ, hdconj⟩ := abelian_conjugacy Z hcZ hcop f g' hd
    refine ⟨d * c, K.mul_mem (hZK hdZ) hc, fun a => ?_⟩
    rw [hdconj a]
    change d * (c * g a * c⁻¹) * d⁻¹ = (d * c) * g a * (d * c)⁻¹
    group


instance CharOpen.quotDiscrete {P : ProfiniteGrp.{u}} (C : CharOpen P) :
    DiscreteTopology (P ⧸ C.N) :=
  QuotientGroup.discreteTopology_iff.mpr C.isOpen

instance CharOpen.quotFinite {P : ProfiniteGrp.{u}} (C : CharOpen P) :
    Finite (P ⧸ C.N) := by
  let : DiscreteTopology (P ⧸ C.N) := C.quotDiscrete
  exact finite_of_compact_of_discrete

theorem CharOpen.proj_continuous {P : ProfiniteGrp.{u}} (C : CharOpen P) :
    Continuous C.proj :=
  QuotientGroup.continuous_mk

theorem CharOpen.core_le {P : ProfiniteGrp.{u}} (hfg : IsTopologicallyFinitelyGenerated P)
    {R : Type v} [Group R] [TopologicalSpace R] [DiscreteTopology R] [Finite R]
    (f : P →* R) (hf : Continuous f) : (CharOpen.core hfg R).N ≤ f.ker :=
  iInf_le (fun g : {f : P →* R // Continuous f} => g.val.ker) ⟨f, hf⟩

theorem CharOpen.between_reduce {P : ProfiniteGrp.{u}} (C D : CharOpen P) (h : C.N ≤ D.N)
    (g : continuousAut P) (x : P ⧸ C.N) :
    C.between h (C.reduce g x) = D.reduce g (C.between h x) := by
  obtain ⟨x, rfl⟩ := C.proj_surjective x
  rfl

theorem hom_ext_on_generators {Q : Type u} [Group Q] {R : Type v} [Group R]
    {s : Set Q} (hs : Subgroup.closure s = ⊤) {f g : Q →* R}
    (h : ∀ x ∈ s, f x = g x) : f = g := by
  ext x
  have hx : x ∈ Subgroup.closure s := hs.symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [hx]

theorem finite_aut_kernel_is_pgroup {p : ℕ} [Fact p.Prime] {Q : Type u} [Group Q] [Finite Q]
    {R : Type v} [Group R] {J : Type w} [Group J] [Finite J] (hQ : IsPGroup p Q)
    (r : Q →* R) (ρ : J →* MulAut Q) (hρ : Injective ρ)
    (hr : ∀ j x, r (ρ j x) = r x) {ι : Type u} [Finite ι] (s : ι → Q)
    (hgen : ∀ t : ι → Q, (∀ i, r (t i) = r (s i)) → Subgroup.closure (Set.range t) = ⊤) :
    IsPGroup p J := by
  classical
  let V := {t : ι → Q // ∀ i, r (t i) = r (s i)}
  let : MulAction J V :=
    { smul := fun j t => ⟨fun i => ρ j (t.val i), fun i => (hr j (t.val i)).trans (t.property i)⟩
      one_smul := by
        intro t
        apply Subtype.ext
        funext i
        change ρ 1 (t.val i) = t.val i
        rw [map_one]
        rfl
      mul_smul := by
        intro j k t
        apply Subtype.ext
        funext i
        change ρ (j * k) (t.val i) = ρ j (ρ k (t.val i))
        rw [map_mul]
        rfl }
  have hfree (t : V) : Injective (fun j : J => j • t) := by
    intro j k h
    apply hρ
    apply MulEquiv.toMonoidHom_injective
    apply hom_ext_on_generators (hgen t.val t.property)
    rintro x ⟨i, rfl⟩
    exact congrFun (congrArg Subtype.val h) i
  let Ω := MulAction.orbitRel.Quotient J V
  have eOrbit (o : Ω) : J ≃ MulAction.orbit J (Quotient.out o) :=
    Equiv.ofBijective
      (fun j => ⟨j • Quotient.out o, ⟨j, rfl⟩⟩)
      ⟨fun _ _ h => hfree (Quotient.out o) (congrArg Subtype.val h),
        by rintro ⟨x, j, rfl⟩; exact ⟨j, rfl⟩⟩
  let eV : V ≃ Ω × J :=
    (MulAction.selfEquivSigmaOrbits J V).trans
      ((Equiv.sigmaCongrRight fun o => (eOrbit o).symm).trans (Equiv.sigmaEquivProd _ _))
  have hdvd : Nat.card J ∣ Nat.card V := by
    rw [Nat.card_congr eV, Nat.card_prod, mul_comm]
    exact dvd_mul_right _ _
  let eFiber : V ≃ (ι → r.ker) :=
    { toFun := fun t i => ⟨t.val i / s i, by simp [MonoidHom.mem_ker, t.property i]⟩
      invFun := fun k => ⟨fun i => k i * s i, by intro i; simp [MonoidHom.mem_ker.mp (k i).property]⟩
      left_inv := by intro t; apply Subtype.ext; funext i; exact div_mul_cancel _ _
      right_inv := by intro k; funext i; apply Subtype.ext; exact mul_div_cancel_right _ _ }
  obtain ⟨m, hm⟩ := (hQ.of_injective r.ker.subtype Subtype.val_injective).exists_card_eq
  rw [Nat.card_congr eFiber, Nat.card_fun, hm, ← pow_mul] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  exact IsPGroup.of_card hk


theorem coatom_normal_pgroup {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (M : Subgroup G) (hM : IsCoatom M) : M.Normal := by
  let : Group.IsNilpotent G := hG.isNilpotent
  have hn := Group.normalizerCondition_of_isNilpotent (G := G)
  have hlt : M < Subgroup.normalizer (M : Set G) := hn M hM.lt_top
  exact Subgroup.normalizer_eq_top_iff.mp (hM.2 _ hlt)

theorem coatom_index_pgroup {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (M : Subgroup G) (hM : IsCoatom M) :
    M.index = p := by
  let : M.Normal := coatom_normal_pgroup hG M hM
  let π := QuotientGroup.mk' M
  have hp := QuotientGroup.mk'_surjective M
  have hQ := hG.of_surjective π hp
  rcases hQ.card_eq_or_dvd with h1 | hd
  · exact (hM.ne_top (Subgroup.index_eq_one.mp h1)).elim
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let L := Subgroup.zpowers x
  have hML : M ≤ L.comap π := by
    intro y hy
    change π y ∈ L
    rw [show π y = 1 from MonoidHom.mem_ker.mp (by simpa [π, QuotientGroup.ker_mk'] using hy)]
    exact L.one_mem
  rcases hM.le_iff.mp hML with ht | hb
  · have hL : L = ⊤ := by
      rw [← Subgroup.map_comap_eq_self_of_surjective hp L, ht]
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := hp q
      exact ⟨x, Subgroup.mem_top x, rfl⟩
    change Nat.card (G ⧸ M) = p
    rw [← Subgroup.card_top, ← hL, Nat.card_zpowers, hx]
  · have hL : L = ⊥ := by
      rw [← Subgroup.map_comap_eq_self_of_surjective hp L, hb]
      apply (Subgroup.eq_bot_iff_forall _).mpr
      rintro y ⟨z, hz, rfl⟩
      exact MonoidHom.mem_ker.mp (by simpa [π, QuotientGroup.ker_mk'] using hz)
    have hcard : Nat.card L = p := (Nat.card_zpowers x).trans hx
    simp [hL, (Fact.out : p.Prime).ne_one.symm] at hcard

def permRepresentation {Q : Type u} [Group Q] {p : ℕ} (e : Q ≃ Fin p) :
    Q →* Equiv.Perm (Fin p) where
  toFun q := (e.symm.trans (Equiv.mulLeft q)).trans e
  map_one' := Equiv.ext fun x => by simp
  map_mul' x y := by
    apply Equiv.ext
    intro z
    simp [Equiv.Perm.mul_apply]

theorem permRepresentation_injective {Q : Type u} [Group Q] {p : ℕ} (e : Q ≃ Fin p) :
    Injective (permRepresentation e) := by
  intro x y he
  have h := congrArg (fun σ : Equiv.Perm (Fin p) => σ (e 1)) he
  change e (x * e.symm (e 1)) = e (y * e.symm (e 1)) at h
  simpa using e.injective h

def base {P : ProfiniteGrp.{u}} (p : ℕ) (hfg : IsTopologicallyFinitelyGenerated P) : CharOpen P :=
  let : TopologicalSpace (Equiv.Perm (Fin p)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Fin p)) := ⟨rfl⟩
  CharOpen.core hfg (Equiv.Perm (Fin p))

theorem generates_in_fiber {p : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{u}}
    (hP : HasPGroupQuotients p P) (hfg : IsTopologicallyFinitelyGenerated P)
    {s : Finset P} (hs : (Subgroup.closure (s : Set P)).topologicalClosure = ⊤)
    (C : CharOpen P) (hC : C.N ≤ (base p hfg).N) (t : s → P ⧸ C.N)
    (ht : ∀ i : s, C.between hC (t i) = C.between hC (C.proj i.val)) :
    Subgroup.closure (Set.range t) = ⊤ := by
  classical
  by_contra htop
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (Subgroup.closure (Set.range t))).resolve_left htop
  let Q := P ⧸ C.N
  have hQ : IsPGroup p Q := hP C.N C.isOpen
  let : M.Normal := coatom_normal_pgroup hQ M hM
  let π := QuotientGroup.mk' M
  let e := Finite.equivFinOfCardEq (coatom_index_pgroup hQ M hM)
  let φ := (permRepresentation e).comp π
  let : TopologicalSpace (Equiv.Perm (Fin p)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Fin p)) := ⟨rfl⟩
  have hc : Continuous (φ.comp C.proj) := (continuous_of_discreteTopology : Continuous φ).comp C.proj_continuous
  have hb : (base p hfg).N ≤ (φ.comp C.proj).ker := CharOpen.core_le hfg _ hc
  let L := M.comap C.proj
  have hL : IsClosed (L : Set P) :=
    (isClosed_discrete _).preimage C.proj_continuous
  have hgen : (s : Set P) ⊆ (L : Set P) := by
    intro x hx
    obtain ⟨y, hy⟩ := C.proj_surjective (t ⟨x, hx⟩)
    have hv := ht ⟨x, hx⟩
    rw [← hy, C.between_proj, C.between_proj] at hv
    have hz := MonoidHom.mem_ker.mp (hb (QuotientGroup.eq_iff_div_mem.mp hv))
    have hπ : π (C.proj y) = π (C.proj x) := permRepresentation_injective e (by
      change φ (C.proj y) = φ (C.proj x)
      change φ (C.proj (y / x)) = 1 at hz
      simpa only [map_div, div_eq_one] using hz)
    have hym : C.proj y ∈ M := hy.symm ▸ hle (Subgroup.subset_closure ⟨⟨x, hx⟩, rfl⟩)
    change C.proj x ∈ M
    rw [← QuotientGroup.ker_mk' M, MonoidHom.mem_ker, ← hπ]
    exact MonoidHom.mem_ker.mp (by simpa [π, QuotientGroup.ker_mk'] using hym)
  have hall : (⊤ : Subgroup P) ≤ L := hs ▸
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le L).mpr hgen) hL
  apply hM.ne_top
  rw [eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := C.proj_surjective q
  exact hall (Subgroup.mem_top x)


def CharOpen.pair {P : ProfiniteGrp.{u}} (C D : CharOpen P) :
    continuousAut P →* MulAut (P ⧸ D.N) × MulAut (P ⧸ C.N) :=
  D.reduce.prod C.reduce

def CharOpen.first {P : ProfiniteGrp.{u}} (C D : CharOpen P) :
    (C.pair D).range →* MulAut (P ⧸ D.N) :=
  (MonoidHom.fst _ _).comp (C.pair D).range.subtype

def CharOpen.second {P : ProfiniteGrp.{u}} (C D : CharOpen P) :
    (C.pair D).range →* MulAut (P ⧸ C.N) :=
  (MonoidHom.snd _ _).comp (C.pair D).range.subtype

theorem finite_reduction_kernel {p : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{u}}
    (hP : HasPGroupQuotients p P) (hfg : IsTopologicallyFinitelyGenerated P)
    (C : CharOpen P) (h : C.N ≤ (base p hfg).N) :
    IsPGroup p (C.first (base p hfg)).ker := by
  let D := base p hfg
  let J := (C.first D).ker
  let ρ := (C.second D).comp J.subtype
  have hfg' := hfg
  obtain ⟨s, hs⟩ := hfg'
  apply finite_aut_kernel_is_pgroup (hP C.N C.isOpen) (C.between h) ρ
    (s := fun i : s => C.proj i.val)
  · intro j k he
    exact Subtype.ext (Subtype.ext (Prod.ext
      ((MonoidHom.mem_ker.mp j.property).trans (MonoidHom.mem_ker.mp k.property).symm) he))
  · intro j x
    obtain ⟨g, hg⟩ := j.val.property
    have hg₁ : D.reduce g = 1 := (congrArg Prod.fst hg).trans (MonoidHom.mem_ker.mp j.property)
    have hg₂ : C.reduce g = ρ j := congrArg Prod.snd hg
    rw [← hg₂, C.between_reduce D h, hg₁]
    rfl
  · exact generates_in_fiber hP hfg hs C h

theorem reduction_injective {p : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{u}}
    (hP : HasPGroupQuotients p P) (hfg : IsTopologicallyFinitelyGenerated P)
    {A : Type v} [Group A] [Finite A] (hA : (Nat.card A).Coprime p)
    (f : A →* continuousAut P) (hf : Injective f)
    (hsep : ∀ x y : P, (∀ C : CharOpen P, C.proj x = C.proj y) → x = y) :
    Injective ((base p hfg).reduce.comp f) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  apply hf
  rw [map_one]
  apply Subtype.ext
  ext x
  apply hsep
  intro E
  let D := base p hfg
  let C := E.inf D
  have hh : C.N ≤ D.N := inf_le_right
  let J := (C.first D).ker
  let l := (C.pair D).rangeRestrict.comp f
  let j : J := ⟨l a, ha⟩
  obtain ⟨m, hm⟩ := (finite_reduction_kernel hP hfg C hh).exists_card_eq
  have hc : (Nat.card J).Coprime (Nat.card A) := by
    change Nat.card J = p ^ m at hm
    rw [hm]
    exact hA.symm.pow_left _
  have hpow : j ^ Nat.card A = 1 := by
    apply Subtype.ext
    change l a ^ Nat.card A = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  have hj : j = 1 := (powCoprime hc).injective (by simpa only [powCoprime_apply, one_pow] using hpow)
  have he : C.reduce (f a) = 1 := congrArg (fun z : J => z.val.val.2) hj
  change E.proj ((f a).val x) = E.proj x
  have hhE : C.N ≤ E.N := inf_le_left
  rw [← C.between_proj hhE, ← C.between_proj hhE, ← C.reduce_proj, he]
  rfl

theorem finite_level_conjugacy {p : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{u}}
    (hP : HasPGroupQuotients p P) (hfg : IsTopologicallyFinitelyGenerated P)
    {A : Type v} [Group A] [Finite A] (hA : (Nat.card A).Coprime p)
    (f g : A →* continuousAut P)
    (he : ∀ a, (base p hfg).reduce (f a) = (base p hfg).reduce (g a))
    (E : CharOpen P) :
    ∃ c : continuousAut P, ∀ a x, E.proj (c.val ((g a).val x)) = E.proj ((f a).val (c.val x)) := by
  let D := base p hfg
  let C := E.inf D
  have hh : C.N ≤ D.N := inf_le_right
  let l := (C.pair D).rangeRestrict
  have heq : ∀ a, l (f a) / l (g a) ∈ (C.first D).ker := by
    intro a
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    exact he a
  obtain ⟨c, _, hc⟩ := pgroup_conjugacy hA _
    (C.first D).ker rfl (finite_reduction_kernel hP hfg C hh) (l.comp f) (l.comp g) heq
  obtain ⟨d, hd⟩ := c.property
  refine ⟨d, fun a x => ?_⟩
  have hdc : C.reduce d = C.second D c := congrArg Prod.snd hd
  have haa : C.reduce (f a) = C.reduce d * C.reduce (g a) * (C.reduce d)⁻¹ := by
    have H := congrArg (C.second D) (hc a)
    simp only [map_mul, map_inv] at H
    change C.reduce (f a) = C.second D c * C.reduce (g a) * (C.second D c)⁻¹ at H
    simpa only [← hdc] using H
  have hC : C.proj (d.val ((g a).val x)) = C.proj ((f a).val (d.val x)) := by
    simp only [← C.reduce_proj]
    rw [haa]
    change C.reduce d (C.reduce (g a) (C.proj x)) =
      C.reduce d (C.reduce (g a) ((C.reduce d).symm (C.reduce d (C.proj x))))
    rw [MulEquiv.symm_apply_apply]
  have hhE : C.N ≤ E.N := inf_le_left
  simpa only [C.between_proj hhE] using congrArg (C.between hhE) hC


theorem normalCore_open {P : ProfiniteGrp.{u}} (N : Subgroup P) (hN : IsOpen (N : Set P)) :
    IsOpen (N.normalCore : Set P) := by
  let : DiscreteTopology (P ⧸ N) := QuotientGroup.discreteTopology_iff.mpr hN
  let : Finite (P ⧸ N) := finite_of_compact_of_discrete
  rw [Subgroup.normalCore_eq_ker]
  have he : (((MulAction.toPermHom P (P ⧸ N)).ker : Subgroup P) : Set P) =
      ⋂ q : P ⧸ N, {g : P | g • q = q} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hg q
      exact congrArg (fun e : Equiv.Perm (P ⧸ N) => e q) hg
    · intro hg
      exact Equiv.ext hg
  rw [he]
  apply isOpen_iInter_of_finite
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  change IsOpen ((fun g : P => (QuotientGroup.mk (g * x) : P ⧸ N)) ⁻¹'
    ({QuotientGroup.mk x} : Set (P ⧸ N)))
  exact (isOpen_discrete _).preimage
    (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const) :
      Continuous (fun g : P => (QuotientGroup.mk (g * x) : P ⧸ N)))

theorem quotient_separation {P : ProfiniteGrp.{u}} (hfg : IsTopologicallyFinitelyGenerated P)
    (x y : P) (h : ∀ C : CharOpen P, C.proj x = C.proj y) : x = y := by
  let T : ClosedSubgroup P := ⟨⊥, by
    change IsClosed ({1} : Set P)
    exact isClosed_singleton⟩
  have hi : (⊥ : Subgroup P) = sInf {N : Subgroup P | IsOpen (N : Set P)} := by
    simpa [T] using ProfiniteGrp.closedSubgroup_eq_sInf_open T
  apply div_eq_one.mp
  apply Subgroup.mem_bot.mp
  rw [hi]
  apply Subgroup.mem_sInf.mpr
  intro N hN
  let M := N.normalCore
  let : DiscreteTopology (P ⧸ M) := QuotientGroup.discreteTopology_iff.mpr (normalCore_open N hN)
  let : Finite (P ⧸ M) := finite_of_compact_of_discrete
  let C := CharOpen.core hfg (P ⧸ M)
  have hc : C.N ≤ (QuotientGroup.mk' M).ker :=
    CharOpen.core_le hfg (QuotientGroup.mk' M) QuotientGroup.continuous_mk
  rw [QuotientGroup.ker_mk'] at hc
  exact N.normalCore_le (hc (QuotientGroup.eq_iff_div_mem.mp (h C)))

theorem continuous_of_projections {P : ProfiniteGrp.{u}} (hfg : IsTopologicallyFinitelyGenerated P)
    (f : P → P) (hf : ∀ C : CharOpen P, Continuous (fun x => C.proj (f x))) :
    Continuous f := by
  let q : P → (∀ C : CharOpen P, P ⧸ C.N) := fun x C => C.proj x
  have hq : Continuous q := continuous_pi fun C => C.proj_continuous
  have hinj : Injective q := fun x y h => quotient_separation hfg x y (fun C => congrFun h C)
  exact (hq.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr (continuous_pi hf)

theorem compact_conjugacy {P : ProfiniteGrp.{u}} (hfg : IsTopologicallyFinitelyGenerated P)
    (D : CharOpen P) {A : Type v} [Group A] (f g : A →* continuousAut P)
    (h : ∀ C : CharOpen P, ∃ c : continuousAut P,
      ∀ a x, C.proj (c.val ((g a).val x)) = C.proj ((f a).val (c.val x))) :
    ∃ c : continuousAut P, ∀ a x, c.val ((g a).val x) = (f a).val (c.val x) := by
  classical
  let X := (P → P) × (P → P)
  let Good (C : CharOpen P) : Set (MulAut (P ⧸ C.N)) :=
    {e | ∃ c : continuousAut P, C.reduce c = e ∧
      ∀ a x, C.proj (c.val ((g a).val x)) = C.proj ((f a).val (c.val x))}
  let L (C : CharOpen P) : Set X := ⋃ e : Good C,
    (⋂ x : P, {F : X | C.proj (F.1 x) = e.val (C.proj x)}) ∩
    (⋂ x : P, {F : X | C.proj (F.2 x) = e.val.symm (C.proj x)})
  have hclosed C : IsClosed (L C) := by
    apply isClosed_iUnion_of_finite
    intro e
    apply IsClosed.inter
    · exact isClosed_iInter (fun x => isClosed_eq
        (C.proj_continuous.comp ((continuous_apply x).comp continuous_fst)) continuous_const)
    · exact isClosed_iInter (fun x => isClosed_eq
        (C.proj_continuous.comp ((continuous_apply x).comp continuous_snd)) continuous_const)
  have hdir (s : Finset (CharOpen P)) : ∃ C : CharOpen P, ∀ E ∈ s, C.N ≤ E.N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨D, by simp⟩
    | insert E s _ ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨E.inf C, fun F hF => ?_⟩
      rcases Finset.mem_insert.mp hF with rfl | hf
      · exact inf_le_left
      · exact inf_le_right.trans (hC F hf)
  have hfin (s : Finset (CharOpen P)) : (Set.univ ∩ ⋂ C ∈ s, L C).Nonempty := by
    obtain ⟨C, hc⟩ := hdir s
    obtain ⟨c, hconj⟩ := h C
    refine ⟨(c.val, c.val.symm), Set.mem_univ _, Set.mem_iInter.mpr (fun E => ?_)⟩
    apply Set.mem_iInter.mpr
    intro hE
    have hcE := hc E hE
    have he : E.reduce c ∈ Good E := ⟨c, rfl, fun a x => by
      simpa only [C.between_proj hcE] using congrArg (C.between hcE) (hconj a x)⟩
    apply Set.mem_iUnion.mpr
    exact ⟨⟨E.reduce c, he⟩, Set.mem_iInter.mpr (fun x => (E.reduce_proj c x).symm),
      Set.mem_iInter.mpr (fun x => (E.reduce_symm_proj c x).symm)⟩
  have hnonempty : (Set.univ ∩ ⋂ C, L C).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hempty
    obtain ⟨s, hs⟩ :=
      (isCompact_iff_finite_subfamily_closed.mp (isCompact_univ (X := X))) L hclosed hempty
    exact (hfin s).ne_empty hs
  obtain ⟨F, _, hF⟩ := hnonempty
  have hF' (C : CharOpen P) : ∃ c : continuousAut P,
      (∀ x, C.proj (F.1 x) = C.proj (c.val x)) ∧
      (∀ x, C.proj (F.2 x) = C.proj (c.val.symm x)) ∧
      (∀ a x, C.proj (c.val ((g a).val x)) = C.proj ((f a).val (c.val x))) := by
    obtain ⟨e, he₁, he₂⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hF C)
    obtain ⟨c, hc, hconj⟩ := e.property
    refine ⟨c, ?_, ?_, hconj⟩
    · intro x
      exact (Set.mem_iInter.mp he₁ x).trans (by rw [← hc]; exact C.reduce_proj c x)
    · intro x
      exact (Set.mem_iInter.mp he₂ x).trans (by
        rw [← hc]
        exact C.reduce_symm_proj c x)
  have hcont₁ : Continuous F.1 := continuous_of_projections hfg F.1 (fun C => by
    obtain ⟨c, hc, _, _⟩ := hF' C
    exact (C.proj_continuous.comp c.property.1).congr (fun x => (hc x).symm))
  have hcont₂ : Continuous F.2 := continuous_of_projections hfg F.2 (fun C => by
    obtain ⟨c, _, hc, _⟩ := hF' C
    exact (C.proj_continuous.comp c.property.2).congr (fun x => (hc x).symm))
  let c : MulAut P :=
    { toFun := F.1
      invFun := F.2
      map_mul' := by
        intro x y
        apply quotient_separation hfg
        intro C
        obtain ⟨d, hd, _, _⟩ := hF' C
        calc
          C.proj (F.1 (x * y)) = C.proj (d.val (x * y)) := hd _
          _ = C.proj (d.val x) * C.proj (d.val y) := by rw [map_mul, map_mul]
          _ = C.proj (F.1 x * F.1 y) := by rw [map_mul, hd x, hd y]
      left_inv := by
        intro x
        apply quotient_separation hfg
        intro C
        obtain ⟨d, hd, hd', _⟩ := hF' C
        rw [hd']
        rw [← C.reduce_symm_proj, hd, ← C.reduce_proj d x, MulEquiv.symm_apply_apply]
      right_inv := by
        intro x
        apply quotient_separation hfg
        intro C
        obtain ⟨d, hd, hd', _⟩ := hF' C
        rw [hd, ← C.reduce_proj d, hd', C.reduce_proj, MulEquiv.apply_symm_apply] }
  refine ⟨⟨c, hcont₁, hcont₂⟩, fun a x => ?_⟩
  apply quotient_separation hfg
  intro C
  obtain ⟨d, hd, _, hdconj⟩ := hF' C
  change C.proj (F.1 ((g a).val x)) = C.proj ((f a).val (F.1 x))
  calc
    C.proj (F.1 ((g a).val x)) = C.proj (d.val ((g a).val x)) := hd _
    _ = C.proj ((f a).val (d.val x)) := hdconj a x
    _ = C.proj ((f a).val (F.1 x)) := by
      rw [← C.reduce_proj (f a) (d.val x), ← C.reduce_proj (f a) (F.1 x), hd x]


def actionLabel {p : ℕ} {P : ProfiniteGrp.{u}} (D : CharOpen P) (A : CoprimeAction p P) :
    Subgroup (MulAut (P ⧸ D.N)) :=
  letI := A.group
  (D.reduce.comp (CoprimeAction.asAut A)).range

theorem lifts_isomorphic {p : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{u}}
    (hP : HasPGroupQuotients p P) (hfg : IsTopologicallyFinitelyGenerated P)
    {A : Type v} {B : Type w} [Group A] [Group B] [Finite A] [Finite B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
    (f : A →* continuousAut P) (g : B →* continuousAut P)
    (hf : Injective f) (hg : Injective g) (hA : (Nat.card A).Coprime p)
    (hB : (Nat.card B).Coprime p)
    (hl : ((base p hfg).reduce.comp f).range = ((base p hfg).reduce.comp g).range) :
    let φ := (continuousAut P).subtype.comp f
    let ψ := (continuousAut P).subtype.comp g
    letI : TopologicalSpace (SemidirectProduct P A φ) :=
      TopologicalSpace.induced (SemidirectProduct.equivProd (φ := φ)) inferInstance
    letI : TopologicalSpace (SemidirectProduct P B ψ) :=
      TopologicalSpace.induced (SemidirectProduct.equivProd (φ := ψ)) inferInstance
    Nonempty (ContinuousMulEquiv (SemidirectProduct P A φ) (SemidirectProduct P B ψ)) := by
  let D := base p hfg
  let f₀ := D.reduce.comp f
  let g₀ := D.reduce.comp g
  have hf₀ : Injective f₀ := reduction_injective hP hfg hA f hf (quotient_separation hfg)
  have hg₀ : Injective g₀ := reduction_injective hP hfg hB g hg (quotient_separation hfg)
  have hr : f₀.range = g₀.range := hl
  let f₁ := f₀.codRestrict g₀.range (fun a => hr ▸ ⟨a, rfl⟩)
  have hf₁ : Bijective f₁ := by
    refine ⟨fun _ _ h => hf₀ (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ := show y ∈ f₀.range from hr.symm ▸ hy
    exact ⟨a, Subtype.ext ha⟩
  have hg₁ : Bijective g₀.rangeRestrict := by
    refine ⟨fun _ _ h => hg₀ (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, a, rfl⟩
    exact ⟨a, rfl⟩
  let eg := MulEquiv.ofBijective g₀.rangeRestrict hg₁
  let e := (MulEquiv.ofBijective f₁ hf₁).trans eg.symm
  have he (a : A) : D.reduce (g (e a)) = D.reduce (f a) :=
    congrArg Subtype.val (eg.apply_symm_apply (f₁ a))
  let g' := g.comp e.toMonoidHom
  obtain ⟨c, hc⟩ := compact_conjugacy hfg D g' f (finite_level_conjugacy hP hfg hA g' f he)
  let φ := (continuousAut P).subtype.comp f
  let ψ := (continuousAut P).subtype.comp g
  let : TopologicalSpace (SemidirectProduct P A φ) :=
    TopologicalSpace.induced (SemidirectProduct.equivProd (φ := φ)) inferInstance
  let : TopologicalSpace (SemidirectProduct P B ψ) :=
    TopologicalSpace.induced (SemidirectProduct.equivProd (φ := ψ)) inferInstance
  let E := SemidirectProduct.congr (φ₁ := φ) (φ₂ := ψ) c.val e (fun a => MulEquiv.ext (hc a))
  change Nonempty (ContinuousMulEquiv (SemidirectProduct P A φ) (SemidirectProduct P B ψ))
  refine ⟨{ toMulEquiv := E
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · apply continuous_induced_rng.mpr
    have hprod : Continuous (fun z : P × A => (c.val z.1, e z.2)) :=
      (c.property.1.comp continuous_fst).prodMk
        ((continuous_of_discreteTopology : Continuous e).comp continuous_snd)
    have hproj : Continuous (SemidirectProduct.equivProd (φ := φ)) :=
      continuous_induced_dom (f := SemidirectProduct.equivProd (φ := φ))
    exact hprod.comp hproj
  · apply continuous_induced_rng.mpr
    have hprod : Continuous (fun z : P × B => (c.val.symm z.1, e.symm z.2)) :=
      (c.property.2.comp continuous_fst).prodMk
        ((continuous_of_discreteTopology : Continuous e.symm).comp continuous_snd)
    have hproj : Continuous (SemidirectProduct.equivProd (φ := ψ)) :=
      continuous_induced_dom (f := SemidirectProduct.equivProd (φ := ψ))
    exact hprod.comp hproj

theorem isomorphic_of_label_eq {p : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{u}}
    (hP : HasPGroupQuotients p P) (hfg : IsTopologicallyFinitelyGenerated P)
    (A B : CoprimeAction p P) (hl : actionLabel (base p hfg) A = actionLabel (base p hfg) B) :
    SemidirectIsomorphic A B := by
  let : Group (Fin A.size) := A.group
  let : Group (Fin B.size) := B.group
  let f := CoprimeAction.asAut A
  let g := CoprimeAction.asAut B
  have hf : Injective f := fun _ _ h => A.faithful (congrArg Subtype.val h)
  have hg : Injective g := fun _ _ h => B.faithful (congrArg Subtype.val h)
  have hA : (Nat.card (Fin A.size)).Coprime p := by simpa using A.coprime
  have hB : (Nat.card (Fin B.size)).Coprime p := by simpa using B.coprime
  exact lifts_isomorphic hP hfg f g hf hg hA hB hl

end OMA.Mo164484

open OMA.Mo164484

theorem OMA.solution : type_of% @OMA.S_mo_164484.main := by
  intro p hp P hP hfg
  classical
  let : Fact p.Prime := ⟨hp⟩
  let r := SemidirectIsomorphic (p := p) (P := P)
  let rep (x : Quot r) := (Quot.exists_rep x).choose
  have hrep (x : Quot r) : Quot.mk r (rep x) = x := (Quot.exists_rep x).choose_spec
  apply Finite.of_injective (fun x : Quot r => actionLabel (base p hfg) (rep x))
  intro x y he
  rw [← hrep x, ← hrep y]
  exact Quot.sound (isomorphic_of_label_eq hP hfg (rep x) (rep y) he)
