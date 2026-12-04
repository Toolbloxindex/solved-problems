module

public import OriginalClaim

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Polynomial
open OMA.S_mo_101602

universe u

/-- If the diagonal has a strong factorization, the twisted graph lifts through its
closed factor once the coordinate maps detect all global sections. The two test maps
have the same point in the lift, so the open factor forces the twist to agree there
on the dual-number scheme as well. -/
lemma mo101602_obstruction {S X T T₀ : Scheme.{u}} [IsAffine S] [Subsingleton (↥T)]
    [Nonempty (↥T₀)] (a b : S ⟶ X) [Mono b] (s : S ⟶ S)
    (P : ℕ → Scheme.{u}) (p : (n : ℕ) → P n ⟶ S)
    (hd : ∀ x y : Γ(S, ⊤), (∀ n, (p n).appTop.hom x = (p n).appTop.hom y) → x = y)
    (hp : ∀ n, p n ≫ s ≫ b = p n ≫ a)
    (q : T ⟶ S) (r : T₀ ⟶ T) (hr : r ≫ q ≫ s = r ≫ q)
    (hq : q ≫ a = q ≫ b) (hne : q ≫ s ≠ q) :
    ¬ IsStrongImmersion (pullback.diagonal (terminal.from X)) := by
  rintro ⟨Z, i, j, hi, hj, hjd⟩
  let g : S ⟶ pullback (terminal.from X) (terminal.from X) := pullback.lift a (s ≫ b) (terminal.hom_ext _ _)
  have hgf : g ≫ pullback.fst (terminal.from X) (terminal.from X) = a := pullback.lift_fst _ _ _
  have hgs : g ≫ pullback.snd (terminal.from X) (terminal.from X) = s ≫ b := pullback.lift_snd _ _ _
  let c : pullback g j ⟶ S := pullback.fst g j
  have hc : IsClosedImmersion c := by dsimp [c]; infer_instance
  have hpa (n : ℕ) : p n ≫ g = (p n ≫ a) ≫ pullback.diagonal (terminal.from X) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hgf, pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, hgs, pullback.diagonal_snd, Category.comp_id, hp n]
  let l (n : ℕ) : P n ⟶ pullback g j :=
    pullback.lift (p n) (p n ≫ a ≫ i) (by rw [hpa, Category.assoc, hjd]; simp only [Category.assoc])
  have hl (n : ℕ) : l n ≫ c = p n := pullback.lift_fst _ _ _
  have hinj : Function.Injective c.appTop.hom := by
    intro x y heq
    apply hd x y
    intro n
    rw [← hl n, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, heq]
  obtain ⟨haf, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine c
  let e := RingEquiv.ofBijective c.appTop.hom ⟨hinj, hsurj⟩
  have hcΓ : IsIso c.appTop := by
    change IsIso (RingEquiv.toCommRingCatIso e).hom
    infer_instance
  have hci : IsIso c := by
    have hex : IsIso (c ≫ S.isoSpec.hom) := by
      rw [← Scheme.isoSpec_hom_naturality]
      infer_instance
    have hex' : IsIso ((c ≫ S.isoSpec.hom) ≫ S.isoSpec.inv) := inferInstance
    simpa using hex'
  let k : S ⟶ Z := inv c ≫ pullback.snd g j
  have hk : k ≫ j = g := by
    simp only [k, Category.assoc, ← pullback.condition]
    change inv c ≫ c ≫ g = g
    simp
  have hbase : r ≫ q ≫ k = r ≫ q ≫ a ≫ i := by
    apply (cancel_mono j).mp
    simp only [Category.assoc, hk, ← hjd]
    apply pullback.hom_ext
    · simp only [Category.assoc, hgf, pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, hgs, pullback.diagonal_snd, Category.comp_id]
      simpa only [Category.assoc, hq] using congrArg (fun f => f ≫ b) hr
  have hrange : Set.range ⇑(q ≫ k) ⊆ Set.range ⇑i := by
    rintro _ ⟨x, rfl⟩
    let x₀ : T₀ := Classical.choice inferInstance
    refine ⟨(r ≫ q ≫ a) x₀, ?_⟩
    have hh := congrArg (fun f : T₀ ⟶ Z => f x₀) hbase
    simp only [Scheme.Hom.comp_apply] at hh ⊢
    rw [← hh, Subsingleton.elim (r x₀) x]
  let m := IsOpenImmersion.lift i (q ≫ k) hrange
  have hm : m ≫ pullback.diagonal (terminal.from X) = q ≫ g := by
    rw [hjd, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hk]
  have hma := congrArg (fun f => f ≫ pullback.fst (terminal.from X) (terminal.from X)) hm
  have hmb := congrArg (fun f => f ≫ pullback.snd (terminal.from X) (terminal.from X)) hm
  simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, hgf] at hma
  simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, hgs] at hmb
  apply hne
  apply (cancel_mono b).mp
  simpa only [Category.assoc, ← hq, ← hma] using hmb.symm
/-- The two-chart instance of scheme gluing. -/
def mo101602_pair' {W S : Scheme.{u}} (a b : W ⟶ S)
    [IsOpenImmersion a] [IsOpenImmersion b] : CategoryTheory.GlueData' Scheme.{u} where
  J := ULift.{u} Bool
  U := fun _ => S
  V := fun _ _ _ => W
  f := fun i _ _ => if i.down then b else a
  f_mono := by
    intro i j h
    cases i with | up i => cases i <;> dsimp <;> infer_instance
  f_hasPullback := by intros; infer_instance
  t := fun _ _ _ => 𝟙 W
  t' := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hik hjk
    cases i <;> cases j <;> cases k <;> contradiction
  t_fac := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hik hjk
    cases i <;> cases j <;> cases k <;> contradiction
  t_inv := by intros; simp
  cocycle := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hik hjk
    cases i <;> cases j <;> cases k <;> contradiction

noncomputable def mo101602_pair {W S : Scheme.{u}} (a b : W ⟶ S)
    [IsOpenImmersion a] [IsOpenImmersion b] : Scheme.GlueData.{u} where
  toGlueData := GlueData.ofGlueData' (mo101602_pair' a b)
  f_open := by
    rintro ⟨i⟩ ⟨j⟩
    cases i <;> cases j <;>
      simp [GlueData.ofGlueData', GlueData'.f', mo101602_pair'] <;> infer_instance

lemma mo101602_pair_condition {W S : Scheme.{u}} (a b : W ⟶ S)
    [IsOpenImmersion a] [IsOpenImmersion b] :
    a ≫ (mo101602_pair a b).ι ⟨false⟩ = b ≫ (mo101602_pair a b).ι ⟨true⟩ := by
  let G := mo101602_pair a b
  let i : G.J := ⟨false⟩
  let j : G.J := ⟨true⟩
  have hV : G.V (i, j) = W := by
    simp [G, i, j, mo101602_pair, mo101602_pair', GlueData.ofGlueData']
  have hV' : G.V (j, i) = W := by
    simp [G, i, j, mo101602_pair, mo101602_pair', GlueData.ofGlueData']
  have hf : G.f i j = eqToHom hV ≫ a := by
    simp [G, i, j, mo101602_pair, mo101602_pair', GlueData.ofGlueData', GlueData'.f']
  have hf' : G.f j i = eqToHom hV' ≫ b := by
    simp [G, i, j, mo101602_pair, mo101602_pair', GlueData.ofGlueData', GlueData'.f']
  have ht : G.t i j = eqToHom hV ≫ eqToHom hV'.symm := by
    rw [eqToHom_trans]
    simp [G, i, j, mo101602_pair, mo101602_pair', GlueData.ofGlueData']
  let a' : S ⟶ G.glued := G.ι i
  let b' : S ⟶ G.glued := G.ι j
  change a ≫ a' = b ≫ b'
  apply (cancel_epi (eqToHom hV)).mp
  calc
    eqToHom hV ≫ a ≫ a' = G.f i j ≫ a' := by
      rw [hf]
      change eqToHom hV ≫ a ≫ a' = (eqToHom hV ≫ a) ≫ a'
      exact (Category.assoc _ _ _).symm
    _ = G.t i j ≫ (G.f j i ≫ b') := (G.glue_condition i j).symm
    _ = eqToHom hV ≫ b ≫ b' := by
      rw [ht, hf']
      change (eqToHom hV ≫ eqToHom hV'.symm) ≫ ((eqToHom hV' ≫ b) ≫ b') = _
      have hInv : eqToHom hV'.symm ≫ eqToHom hV' = 𝟙 W := by
        rw [eqToHom_trans]
        rfl
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom hV'.symm), hInv, Category.id_comp]

lemma mo101602_empty_hom {X Y : Scheme.{u}} [IsEmpty (↥X)] (f g : X ⟶ Y) : f = g := by
  apply Scheme.Hom.ext
  case h_base =>
    apply TopCat.hom_ext
    ext x
    exact isEmptyElim x
  case h_app =>
    intro U
    have hu : g ⁻¹ᵁ U = ⊥ := by
      ext x
      exact isEmptyElim x
    have : Subsingleton ↑Γ(X, g ⁻¹ᵁ U) := by
      rw [hu]
      infer_instance
    apply CommRingCat.hom_ext
    ext x
    exact Subsingleton.elim _ _

/-- Glue two copies of S using the identity over D and the involution
over the disjoint open E. -/
lemma mo101602_glue {S : Scheme.{u}} (D E : S.Opens) (s : S ⟶ S)
    (hs : s ≫ s = 𝟙 S)
    (hDE : ∀ x : S, x ∈ D → x ∈ E → False)
    (hE : ∀ x : S, x ∈ E → s x ∈ E) :
    ∃ (X : Scheme.{u}) (a b : S ⟶ X), IsOpenImmersion b ∧
      D.ι ≫ a = D.ι ≫ b ∧ E.ι ≫ a = E.ι ≫ s ≫ b := by
  let W := D ⊔ E
  let obj (i : Bool) : Scheme.{u} := if i then ↑E else ↑D
  let f : (i : Bool) → obj i ⟶ ↑W
    | false => S.homOfLE (le_sup_left : D ≤ W)
    | true => S.homOfLE (le_sup_right : E ≤ W)
  have hc : ∀ x : (W : Scheme.{u}), ∃ i y, f i y = x := by
    intro x
    rcases TopologicalSpace.Opens.mem_sup.mp x.property with hD | hE'
    · exact ⟨false, ⟨x.val, hD⟩, Subtype.ext (S.homOfLE_apply le_sup_left _)⟩
    · exact ⟨true, ⟨x.val, hE'⟩, Subtype.ext (S.homOfLE_apply le_sup_right _)⟩
  let C : (W : Scheme.{u}).OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
    Bool obj f hc (by intro i; cases i <;> dsimp [f] <;> infer_instance)
  have hfD : C.f false ≫ W.ι = D.ι := S.homOfLE_ι (le_sup_left : D ≤ W)
  have hfE : C.f true ≫ W.ι = E.ι := S.homOfLE_ι (le_sup_right : E ≤ W)
  have hdisj : Disjoint (Set.range ⇑(C.f false)) (Set.range ⇑(C.f true)) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨y, rfl⟩ ⟨z, hz⟩
    have hy' : W.ι (C.f false y) = D.ι y := congrArg (fun g : (D : Scheme) ⟶ S => g y) hfD
    have hz' : W.ι (C.f true z) = E.ι z := congrArg (fun g : (E : Scheme) ⟶ S => g z) hfE
    apply hDE (W.ι (C.f false y))
    · rw [hy']; exact y.property
    · rw [← hz, hz']; exact z.property
  have hR : Set.range ⇑(E.ι ≫ s) ⊆ Set.range ⇑E.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨s (E.ι x), hE _ x.property⟩, rfl⟩
  let τE := IsOpenImmersion.lift E.ι (E.ι ≫ s) hR
  have hτE : τE ≫ E.ι = E.ι ≫ s := IsOpenImmersion.lift_fac _ _ _
  have hτE₂ : τE ≫ τE = 𝟙 _ := by
    apply (cancel_mono E.ι).mp
    calc
      (τE ≫ τE) ≫ E.ι = (τE ≫ E.ι) ≫ s := by
        rw [Category.assoc, hτE, ← Category.assoc τE, hτE, Category.assoc]
      _ = (𝟙 _) ≫ E.ι := by rw [hτE, Category.assoc, hs, Category.comp_id, Category.id_comp]
  let τi : (i : C.I₀) → C.X i ⟶ C.X i
    | false => 𝟙 _
    | true => τE
  have hmD : Mono (C.f false) := by
    change Mono (S.homOfLE (le_sup_left : D ≤ W))
    infer_instance
  have hmE : Mono (C.f true) := by
    change Mono (S.homOfLE (le_sup_right : E ≤ W))
    infer_instance
  have hcompat (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ (τi i ≫ C.f i) =
      pullback.snd (C.f i) (C.f j) ≫ (τi j ≫ C.f j) := by
    cases i <;> cases j
    · have h := (cancel_mono (C.f false)).mp (pullback.condition (f := C.f false) (g := C.f false))
      rw [h]
    · have := Scheme.isEmpty_pullback_iff.mpr hdisj
      exact mo101602_empty_hom _ _
    · have := Scheme.isEmpty_pullback_iff.mpr hdisj.symm
      exact mo101602_empty_hom _ _
    · have h := (cancel_mono (C.f true)).mp (pullback.condition (f := C.f true) (g := C.f true))
      rw [h]
  let τ := C.glueMorphisms (fun i => τi i ≫ C.f i) hcompat
  have hτ (i : C.I₀) : C.f i ≫ τ = τi i ≫ C.f i := C.ι_glueMorphisms _ _ i
  have hτ₂ : τ ≫ τ = 𝟙 _ := by
    apply C.hom_ext
    intro i
    have hτi : τi i ≫ τi i = 𝟙 _ := by
      cases i
      · exact Category.id_comp _
      · exact hτE₂
    calc
      C.f i ≫ (τ ≫ τ) = τi i ≫ (τi i ≫ C.f i) := by
        rw [← Category.assoc, hτ, Category.assoc, hτ]
      _ = C.f i ≫ 𝟙 _ := by rw [← Category.assoc, hτi, Category.id_comp, Category.comp_id]
  have hτiso : IsIso τ := ⟨⟨τ, hτ₂, hτ₂⟩⟩
  let G := mo101602_pair W.ι (τ ≫ W.ι)
  let a : S ⟶ G.glued := G.ι ⟨false⟩
  let b : S ⟶ G.glued := G.ι ⟨true⟩
  have hG : W.ι ≫ a = (τ ≫ W.ι) ≫ b := mo101602_pair_condition W.ι (τ ≫ W.ι)
  have hlocD : (C.f false ≫ τ) ≫ W.ι = D.ι := by
    rw [hτ false]
    change (𝟙 _ ≫ C.f false) ≫ W.ι = D.ι
    rw [Category.id_comp, hfD]
  have hlocE : (C.f true ≫ τ) ≫ W.ι = E.ι ≫ s := by
    rw [hτ true, Category.assoc, hfE]
    exact hτE
  have hloc (i : C.I₀) : (C.f i ≫ W.ι) ≫ a = ((C.f i ≫ τ) ≫ W.ι) ≫ b := by
    simpa only [Category.assoc] using congrArg (fun g => C.f i ≫ g) hG
  refine ⟨G.glued, a, b, ?_, ?_, ?_⟩
  · exact G.ι_isOpenImmersion ⟨true⟩
  · have hh := hloc false
    rw [hfD, hlocD] at hh
    exact hh
  · have hh := hloc true
    rw [hfE, hlocE] at hh
    exact hh.trans (Category.assoc _ _ _)


-- Each coordinate kills a power of 2. In the product the required powers are unbounded.
abbrev mo101602_Rn (n : ℕ) := ULift.{u} (ZMod (2 ^ (n + 1)))
abbrev mo101602_R := (n : ℕ) → mo101602_Rn.{u} n
abbrev mo101602_A := Polynomial mo101602_R.{u}

noncomputable def mo101602_coord (n : ℕ) : mo101602_A.{u} →+* Polynomial (mo101602_Rn.{u} n) :=
  Polynomial.mapRingHom (Pi.evalRingHom _ n)

lemma mo101602_coord_inj (x y : mo101602_A.{u})
    (h : ∀ n, mo101602_coord n x = mo101602_coord n y) : x = y := by
  ext i n
  have he := congrArg (fun f : Polynomial (mo101602_Rn n) => f.coeff i) (h n)
  simpa [mo101602_coord, Polynomial.coeff_map] using congrArg ULift.down he

def mo101602_e (n : ℕ) : mo101602_R.{u} :=
  fun i => if i = n then 1 else 0

noncomputable def mo101602_neg : mo101602_A.{u} →+* mo101602_A.{u} :=
  Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)

lemma mo101602_neg_invol : mo101602_neg.comp mo101602_neg = RingHom.id mo101602_A.{u} := by
  apply Polynomial.ringHom_ext <;> simp [mo101602_neg]

lemma mo101602_two_non_nilpotent : ¬ IsNilpotent (2 : mo101602_R.{u}) := by
  rintro ⟨n, hn⟩
  have he := congrArg (fun f : mo101602_R.{u} => (f n).down) hn
  change ((2 : ZMod (2 ^ (n + 1))) ^ n) = 0 at he
  have he' : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp he'
  have hpos : 0 < 2 ^ n := by positivity
  have hlt : 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)

lemma mo101602_component_nil (n : ℕ) :
    IsNilpotent ((2 : mo101602_R.{u}) * mo101602_e n) := by
  refine ⟨n + 1, ?_⟩
  funext i
  by_cases hi : i = n
  · subst i
    change ((2 : mo101602_Rn n) * (if n = n then 1 else 0)) ^ (n + 1) = 0
    rw [if_pos rfl, mul_one]
    apply ULift.ext
    change (2 : ZMod (2 ^ (n + 1))) ^ (n + 1) = 0
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (n + 1))
  · change ((2 : mo101602_Rn i) * (if i = n then 1 else 0)) ^ (n + 1) = 0
    simp [hi]

lemma mo101602_exists_field :
    ∃ (K : Type u) (_ : Field K) (f : mo101602_R.{u} →+* K), f 2 ≠ 0 := by
  have hn : PrimeSpectrum.basicOpen (2 : mo101602_R.{u}) ≠ ⊥ :=
    fun h => mo101602_two_non_nilpotent ((PrimeSpectrum.basicOpen_eq_bot_iff _).1 h)
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr (fun he => hn (SetLike.coe_injective he))
  let I := (p : PrimeSpectrum mo101602_R.{u}).asIdeal
  let B := mo101602_R.{u} ⧸ I
  let : I.IsPrime := p.isPrime
  let f : mo101602_R.{u} →+* FractionRing B :=
    (algebraMap B (FractionRing B)).comp (Ideal.Quotient.mk I)
  refine ⟨FractionRing B, inferInstance, f, ?_⟩
  intro h
  have h' : (Ideal.Quotient.mk I) 2 = 0 :=
    (IsFractionRing.injective B (FractionRing B)) (by simpa [f] using h)
  exact hp ((Ideal.Quotient.eq_zero_iff_mem).mp h')

noncomputable abbrev mo101602_S : Scheme.{u} := Spec (CommRingCat.of mo101602_A.{u})

noncomputable def mo101602_p (n : ℕ) :
    Spec (CommRingCat.of (Polynomial (mo101602_Rn.{u} n))) ⟶ mo101602_S.{u} :=
  Spec.map (CommRingCat.ofHom (mo101602_coord n))

lemma mo101602_appTop_inj (x y : Γ(mo101602_S.{u}, ⊤))
    (h : ∀ n, (mo101602_p n).appTop.hom x = (mo101602_p n).appTop.hom y) : x = y := by
  let e := Scheme.ΓSpecIso (CommRingCat.of mo101602_A.{u})
  have he : e.hom.hom x = e.hom.hom y := by
    apply mo101602_coord_inj
    intro n
    have hh := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (mo101602_coord.{u} n))
    have hh' (z : Γ(mo101602_S.{u}, ⊤)) :
        (Scheme.ΓSpecIso _).hom.hom ((mo101602_p n).appTop.hom z) =
          mo101602_coord n (e.hom.hom z) :=
      congrArg (fun f => CommRingCat.Hom.hom f z) hh
    rw [← hh' x, ← hh' y, h n]
  have he' := congrArg e.inv.hom he
  change (e.hom ≫ e.inv).hom x = (e.hom ≫ e.inv).hom y at he'
  rw [Iso.hom_inv_id] at he'
  exact he'

noncomputable def mo101602_s : mo101602_S.{u} ⟶ mo101602_S.{u} :=
  Spec.map (CommRingCat.ofHom mo101602_neg)

lemma mo101602_s_sq : mo101602_s.{u} ≫ mo101602_s.{u} = 𝟙 mo101602_S.{u} := by
  rw [mo101602_s, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact mo101602_neg_invol

-- D inverts 2. The coordinate spectra lie in E, which is disjoint from D.
noncomputable def mo101602_D : mo101602_S.{u}.Opens :=
  PrimeSpectrum.basicOpen (Polynomial.C (2 : mo101602_R.{u}))

noncomputable def mo101602_En (n : ℕ) : mo101602_S.{u}.Opens :=
  PrimeSpectrum.basicOpen (Polynomial.C (mo101602_e n))

noncomputable def mo101602_E : mo101602_S.{u}.Opens := ⨆ n, mo101602_En n

lemma mo101602_DE (x : mo101602_S.{u}) (hD : x ∈ mo101602_D.{u})
    (hE : x ∈ mo101602_E.{u}) : False := by
  obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.mp hE
  have he : x ∈ PrimeSpectrum.basicOpen
      (Polynomial.C (2 : mo101602_R.{u}) * Polynomial.C (mo101602_e n)) := by
    rw [PrimeSpectrum.basicOpen_mul]
    exact ⟨hD, hn⟩
  have hnil := (mo101602_component_nil.{u} n).map Polynomial.C
  rw [← map_mul, (PrimeSpectrum.basicOpen_eq_bot_iff _).mpr hnil] at he
  exact he

lemma mo101602_s_mem {x : mo101602_S.{u}} (hx : x ∈ mo101602_E.{u}) :
    mo101602_s x ∈ mo101602_E.{u} := by
  obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨n, ?_⟩
  change PrimeSpectrum.comap mo101602_neg (x : PrimeSpectrum mo101602_A.{u}) ∈
    PrimeSpectrum.basicOpen (Polynomial.C (mo101602_e n))
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  change mo101602_neg (Polynomial.C (mo101602_e n)) ∉ (x : PrimeSpectrum _).asIdeal
  exact (by simpa [mo101602_neg] using (PrimeSpectrum.mem_basicOpen _ _).mp hn)

lemma mo101602_p_mem (n : ℕ) (x : Spec (CommRingCat.of (Polynomial (mo101602_Rn.{u} n)))) :
    mo101602_p n x ∈ mo101602_E.{u} := by
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨n, ?_⟩
  change PrimeSpectrum.comap (mo101602_coord n)
      (x : PrimeSpectrum (Polynomial (mo101602_Rn.{u} n))) ∈
    PrimeSpectrum.basicOpen (Polynomial.C (mo101602_e n))
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  change mo101602_coord n (Polynomial.C (mo101602_e n)) ∉
    (x : PrimeSpectrum (Polynomial (mo101602_Rn.{u} n))).asIdeal
  have hc : mo101602_coord n (Polynomial.C (mo101602_e n)) = 1 := by
    simp [mo101602_coord, mo101602_e]
  rw [hc]
  exact (Ideal.ne_top_iff_one _).mp x.isPrime.ne_top

lemma mo101602_dual_subsingleton (K : Type u) [Field K] :
    Subsingleton (PrimeSpectrum (DualNumber K)) := by
  have membership (p : PrimeSpectrum (DualNumber K)) (z : DualNumber K) :
      z ∈ p.asIdeal ↔ z.fst = 0 := by
    constructor
    · intro hz
      by_contra hn
      have hu := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
    · intro hz
      have hz' : IsNilpotent z.fst := ⟨1, by rw [pow_one, hz]⟩
      obtain ⟨n, hn⟩ := TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.mpr hz'
      exact p.isPrime.mem_of_pow_mem n (hn ▸ p.asIdeal.zero_mem)
  refine ⟨fun p p' => PrimeSpectrum.ext ?_⟩
  ext z
  exact (membership p z).trans (membership p' z).symm

/-- Evaluation at epsilon and at minus epsilon agree on the reduced point and differ
as maps from the dual-number scheme. -/
lemma mo101602_test :
    ∃ (T T₀ : Scheme.{u}) (_ : Subsingleton (↥T)) (_ : Nonempty (↥T₀))
      (q : T ⟶ mo101602_S.{u}) (r : T₀ ⟶ T),
      (∀ x : T, q x ∈ mo101602_D.{u}) ∧
      r ≫ q ≫ mo101602_s.{u} = r ≫ q ∧ q ≫ mo101602_s.{u} ≠ q := by
  obtain ⟨K, hK, f, hf⟩ := mo101602_exists_field.{u}
  let T := Spec (CommRingCat.of (DualNumber K))
  let T₀ := Spec (CommRingCat.of K)
  let F : mo101602_R.{u} →+* DualNumber K := (TrivSqZeroExt.inlHom K K).comp f
  let Q := Polynomial.eval₂RingHom F (DualNumber.eps : DualNumber K)
  have hQ_C (a : mo101602_R.{u}) : Q (Polynomial.C a) = F a := by
    change Polynomial.eval₂ F DualNumber.eps (Polynomial.C a) = F a
    rw [Polynomial.eval₂_C]
  have hQ_X : Q Polynomial.X = DualNumber.eps := by
    change Polynomial.eval₂ F DualNumber.eps Polynomial.X = DualNumber.eps
    rw [Polynomial.eval₂_X]
  have hN_C (a : mo101602_R.{u}) : mo101602_neg (Polynomial.C a) = Polynomial.C a := by
    change Polynomial.eval₂ Polynomial.C (-Polynomial.X) (Polynomial.C a) = Polynomial.C a
    rw [Polynomial.eval₂_C]
  have hN_X : mo101602_neg (Polynomial.X : mo101602_A.{u}) = -Polynomial.X := by
    change Polynomial.eval₂ Polynomial.C (-Polynomial.X) Polynomial.X = -Polynomial.X
    rw [Polynomial.eval₂_X]
  let R := (TrivSqZeroExt.fstHom K K K).toRingHom
  let q := Spec.map (CommRingCat.ofHom Q)
  let r := Spec.map (CommRingCat.ofHom R)
  have hn : (2 : K) ≠ 0 := by simpa only [map_ofNat] using hf
  refine ⟨T, T₀, mo101602_dual_subsingleton K, PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance,
    q, r, ?_, ?_, ?_⟩
  · intro x
    change PrimeSpectrum.comap Q (x : PrimeSpectrum (DualNumber K)) ∈
      PrimeSpectrum.basicOpen (Polynomial.C (2 : mo101602_R.{u}))
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    change Q (Polynomial.C (2 : mo101602_R.{u})) ∉ (x : PrimeSpectrum (DualNumber K)).asIdeal
    have hunit : IsUnit (Q (Polynomial.C (2 : mo101602_R.{u}))) := by
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by
        rw [hQ_C]
        exact isUnit_iff_ne_zero.mpr hf)
    exact fun h => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)
  · change Spec.map (CommRingCat.ofHom R) ≫ Spec.map (CommRingCat.ofHom Q) ≫
      Spec.map (CommRingCat.ofHom mo101602_neg) =
      Spec.map (CommRingCat.ofHom R) ≫ Spec.map (CommRingCat.ofHom Q)
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change R (Q (mo101602_neg (Polynomial.C a))) = R (Q (Polynomial.C a))
      rw [hN_C]
    · change R (Q (mo101602_neg Polynomial.X)) = R (Q Polynomial.X)
      rw [hN_X, map_neg, map_neg, hQ_X]
      exact neg_zero
  · intro h
    change Spec.map (CommRingCat.ofHom Q) ≫ Spec.map (CommRingCat.ofHom mo101602_neg) =
      Spec.map (CommRingCat.ofHom Q) at h
    rw [← Spec.map_comp] at h
    have hh := Spec.map_injective h
    have hh' := congrArg (fun g => (g.hom (Polynomial.X : mo101602_A.{u})).snd) hh
    have hsign : -(1 : K) = 1 := by
      change (Q (mo101602_neg Polynomial.X)).snd = (Q Polynomial.X).snd at hh'
      rw [hN_X, map_neg, hQ_X] at hh'
      exact hh'
    apply hn
    calc
      (2 : K) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + 1) hsign.symm
      _ = 0 := neg_add_cancel 1

theorem OMA.disproof : ¬ (@OMA.S_mo_101602.claim) := by
  intro h
  obtain ⟨X, a, b, hb, hD, hE⟩ :=
    mo101602_glue mo101602_D mo101602_E mo101602_s
      mo101602_s_sq mo101602_DE (fun _ hx => mo101602_s_mem hx)
  obtain ⟨T, T₀, hT, hT₀, q, r, hqD, hr, hne⟩ := mo101602_test
  have hp (n : ℕ) : mo101602_p n ≫ mo101602_s ≫ b = mo101602_p n ≫ a := by
    have he : Set.range ⇑(mo101602_p n) ⊆ Set.range ⇑mo101602_E.ι := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨mo101602_p n x, mo101602_p_mem n x⟩, rfl⟩
    let pn := IsOpenImmersion.lift mo101602_E.ι (mo101602_p n) he
    rw [← IsOpenImmersion.lift_fac mo101602_E.ι (mo101602_p n) he]
    simpa only [Category.assoc] using congrArg (fun g => pn ≫ g) hE.symm
  have hq : q ≫ a = q ≫ b := by
    have hd : Set.range ⇑q ⊆ Set.range ⇑mo101602_D.ι := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨q x, hqD x⟩, rfl⟩
    let qD := IsOpenImmersion.lift mo101602_D.ι q hd
    rw [← IsOpenImmersion.lift_fac mo101602_D.ι q hd]
    simpa only [Category.assoc] using congrArg (fun g => qD ≫ g) hD
  exact mo101602_obstruction a b mo101602_s (fun n => Spec (CommRingCat.of _)) mo101602_p
    mo101602_appTop_inj hp q r hr hq hne (h X)
