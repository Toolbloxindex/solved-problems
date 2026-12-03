-- sprint: S64
import OMAStatements.S_mo_126588

open OMA.S_mo_126588
open CategoryTheory

namespace S64Presentation

private abbrev K := ZMod 2
private abbrev V := K × K
private abbrev G := Multiplicative V
private abbrev Par := K × K × K

private def coc (c : Par) (x y : V) : K :=
  c.1 * x.1 * y.1 + c.2.1 * x.2 * y.2 + c.2.2 * x.1 * y.2

-- These bilinear cocycles detect the two squares and the commutator.
private structure Ext (c : Par) where
  base : V
  fiber : K

private theorem Ext.ext {c : Par} {x y : Ext c}
    (hb : x.base = y.base) (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  cases hb
  cases hf
  rfl

private instance (c : Par) : Mul (Ext c) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + coc c x.base y.base⟩⟩
private instance (c : Par) : One (Ext c) := ⟨⟨0, 0⟩⟩
private instance (c : Par) : Inv (Ext c) :=
  ⟨fun x => ⟨-x.base, -x.fiber - coc c (-x.base) x.base⟩⟩

private instance (c : Par) : Group (Ext c) := Group.ofLeftAxioms
  (fun x y z => by
    apply Ext.ext
    · exact add_assoc _ _ _
    · change x.fiber + y.fiber + coc c x.base y.base + z.fiber +
          coc c (x.base + y.base) z.base =
        x.fiber + (y.fiber + z.fiber + coc c y.base z.base) +
          coc c x.base (y.base + z.base)
      simp only [coc, Prod.fst_add, Prod.snd_add]
      ring)
  (fun x => by
    apply Ext.ext
    · exact zero_add _
    · change 0 + x.fiber + coc c 0 x.base = x.fiber
      simp [coc])
  (fun x => by
    apply Ext.ext
    · exact neg_add_cancel _
    · change -x.fiber - coc c (-x.base) x.base + x.fiber + coc c (-x.base) x.base = 0
      abel)

private def projection (c : Par) : Ext c →* G where
  toFun x := Multiplicative.ofAdd x.base
  map_one' := rfl
  map_mul' _ _ := rfl

private def extend {m : ℕ} (f : FreeGroup (Fin m) →* G) (c : Par) (a : Fin m → K) :
    FreeGroup (Fin m) →* Ext c :=
  FreeGroup.lift fun i => ⟨(f (FreeGroup.of i)).toAdd, a i⟩

private theorem extend_base {m : ℕ} (f : FreeGroup (Fin m) →* G) (c : Par) (a : Fin m → K)
    (w : FreeGroup (Fin m)) : (extend f c a w).base = (f w).toAdd := by
  have h : (projection c).comp (extend f c a) = f := by
    apply FreeGroup.ext_hom
    intro i
    simp [extend, projection]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

private theorem extend_add {m : ℕ} (f : FreeGroup (Fin m) →* G) (c d : Par) (a b : Fin m → K)
    (w : FreeGroup (Fin m)) :
    (extend f (c + d) (a + b) w).fiber = (extend f c a w).fiber + (extend f d b w).fiber := by
  have hc (x y : V) : coc (c + d) x y = coc c x y + coc d x y := by
    simp only [coc, Prod.fst_add, Prod.snd_add]
    ring
  induction w using FreeGroup.induction_on with
  | C1 =>
    simp only [map_one]
    change (0 : K) = 0 + 0
    simp
  | of i => simp [extend]
  | inv_of j ih =>
    let w := FreeGroup.of j
    change (extend f (c + d) (a + b) w⁻¹).fiber =
      (extend f c a w⁻¹).fiber + (extend f d b w⁻¹).fiber
    change (extend f (c + d) (a + b) w).fiber = _ at ih
    simp only [map_inv]
    change -(extend f (c + d) (a + b) w).fiber -
        coc (c + d) (-(extend f (c + d) (a + b) w).base) (extend f (c + d) (a + b) w).base = _
    have invFiber (q : Par) (t : Fin m → K) :
        ((extend f q t w)⁻¹).fiber =
          -(extend f q t w).fiber - coc q (-(extend f q t w).base) (extend f q t w).base := rfl
    simp only [invFiber, extend_base, ih, hc]
    abel
  | mul w v hw hv =>
    simp only [map_mul]
    have mulFiber (q : Par) (t : Fin m → K) (x y : FreeGroup (Fin m)) :
        (extend f q t x * extend f q t y).fiber =
          (extend f q t x).fiber + (extend f q t y).fiber +
            coc q (extend f q t x).base (extend f q t y).base := rfl
    simp only [mulFiber, extend_base, hw, hv, hc]
    abel

private def e₁ : G := Multiplicative.ofAdd (1, 0)
private def e₂ : G := Multiplicative.ofAdd (0, 1)

private lemma twoZero (x : K) : x + x = 0 := by
  revert x
  decide

private lemma split_zero {c : Par} (s : G →* Ext c)
    (hs : ∀ g, (s g).base = g.toAdd) (h₁ : (s e₁).fiber = 0) (h₂ : (s e₂).fiber = 0) :
    c = 0 ∧ ∀ g, (s g).fiber = 0 := by
  have one₁ : e₁ * e₁ = 1 := by decide
  have one₂ : e₂ * e₂ = 1 := by decide
  have hsq₁ := congrArg Ext.fiber (map_mul s e₁ e₁)
  have hsq₂ := congrArg Ext.fiber (map_mul s e₂ e₂)
  rw [one₁, map_one] at hsq₁
  rw [one₂, map_one] at hsq₂
  change 0 = (s e₁).fiber + (s e₁).fiber + coc c (s e₁).base (s e₁).base at hsq₁
  change 0 = (s e₂).fiber + (s e₂).fiber + coc c (s e₂).base (s e₂).base at hsq₂
  rw [h₁] at hsq₁
  rw [h₂] at hsq₂
  have hc₁ : c.1 = 0 := by simpa [hs, coc, e₁] using hsq₁.symm
  have hc₂ : c.2.1 = 0 := by simpa [hs, coc, e₂] using hsq₂.symm
  have hcomm : s e₁ * s e₂ = s e₂ * s e₁ := by rw [← map_mul, ← map_mul, mul_comm e₁ e₂]
  have hfiber := congrArg Ext.fiber hcomm
  change (s e₁).fiber + (s e₂).fiber + coc c (s e₁).base (s e₂).base =
     (s e₂).fiber + (s e₁).fiber + coc c (s e₂).base (s e₁).base at hfiber
  rw [h₁, h₂] at hfiber
  have hc₃ : c.2.2 = 0 := by simpa [hs, coc, e₁, e₂] using hfiber
  have hc : c = 0 := Prod.ext hc₁ (Prod.ext hc₂ hc₃)
  refine ⟨hc, fun g => ?_⟩
  have hg : g = 1 ∨ g = e₁ ∨ g = e₂ ∨ g = e₁ * e₂ := by
    revert g
    decide
  rcases hg with rfl | rfl | rfl | rfl
  · rw [map_one]; rfl
  · exact h₁
  · exact h₂
  · rw [map_mul]
    change (s e₁).fiber + (s e₂).fiber + coc c (s e₁).base (s e₂).base = 0
    simp [h₁, h₂, coc, hc]

private theorem relators_gt {m n : ℕ} (r : Fin n → FreeGroup (Fin m))
    (i : PresentedGroup (Set.range r) ≃* G) : m < n := by
  classical
  let f := i.toMonoidHom.comp (PresentedGroup.mk (Set.range r))
  have hf : Function.Surjective f := i.surjective.comp (PresentedGroup.mk_surjective _)
  obtain ⟨w₁, hw₁⟩ := hf e₁
  obtain ⟨w₂, hw₂⟩ := hf e₂
  let spec (t : Par × (Fin m → K)) : (Fin n → K) × (K × K) :=
    (fun j => (extend f t.1 t.2 (r j)).fiber,
     (extend f t.1 t.2 w₁).fiber, (extend f t.1 t.2 w₂).fiber)
  have injection : Function.Injective spec := by
    intro t u htu
    let c := t.1 + u.1
    let a := t.2 + u.2
    have same (w : FreeGroup (Fin m)) (h : (extend f t.1 t.2 w).fiber =
        (extend f u.1 u.2 w).fiber) : (extend f c a w).fiber = 0 := by
      rw [extend_add, h, twoZero]
    have hr : ∀ w ∈ Set.range r, extend f c a w = 1 := by
      rintro _ ⟨j, rfl⟩
      apply Ext.ext
      · rw [extend_base]
        have hj : PresentedGroup.mk (Set.range r) (r j) = 1 :=
          PresentedGroup.one_of_mem (Set.mem_range_self j)
        change (i (PresentedGroup.mk (Set.range r) (r j))).toAdd = 0
        rw [hj, map_one]
        rfl
      · exact same _ (congrArg (fun v => v.1 j) htu)
    let s : G →* Ext c :=
      (PresentedGroup.toGroup hr).comp i.symm.toMonoidHom
    have hs (w : FreeGroup (Fin m)) : s (f w) = extend f c a w := by
      change PresentedGroup.toGroup hr
        (i.symm (i (PresentedGroup.mk (Set.range r) w))) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    have hbase (g : G) : (s g).base = g.toAdd := by
      obtain ⟨w, rfl⟩ := hf g
      rw [hs, extend_base]
    have hf₁ : (s e₁).fiber = 0 := by
      rw [← hw₁, hs]
      exact same _ (congrArg (fun v => v.2.1) htu)
    have hf₂ : (s e₂).fiber = 0 := by
      rw [← hw₂, hs]
      exact same _ (congrArg (fun v => v.2.2) htu)
    obtain ⟨hc, hz⟩ := split_zero s hbase hf₁ hf₂
    have ha (j : Fin m) : a j = 0 := by
      simpa [hs, extend] using hz (f (FreeGroup.of j))
    have eq (x y : K) (h : x + y = 0) : x = y := by
      calc
        x = (x + y) + y := by rw [add_assoc, twoZero, add_zero]
        _ = y := by rw [h, zero_add]
    exact Prod.ext (Prod.ext (eq _ _ (congrArg Prod.fst hc))
      (Prod.ext (eq _ _ (congrArg (fun v => v.2.1) hc))
        (eq _ _ (congrArg (fun v => v.2.2) hc)))) (funext fun j => eq _ _ (ha j))
  have h := Fintype.card_le_of_injective spec injection
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  have hpow : 2 ^ (m + 1) ≤ 2 ^ n := by
    rw [pow_succ]
    omega
  exact Nat.lt_of_succ_le ((pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp hpow)

universe u

private theorem homology_zero :
    Subsingleton ↥(groupHomology (Rep.trivial (ULift.{u} (ZMod 3))
      (ULift.{u} G) (ULift.{u} (ZMod 3))) 2) := by
  classical
  let k := ULift.{u} (ZMod 3)
  let H := ULift.{u} G
  let T := Rep.trivial k H k
  let _ : Fintype H := inferInstanceAs (Fintype (ULift.{u} G))
  have hcard : (Fintype.card H : k) = 1 := by
    change ((Fintype.card (ULift.{u} G) : ℕ) : ULift.{u} (ZMod 3)) = 1
    have h : Fintype.card (ULift.{u} G) = 4 := by
      rw [Fintype.card_ulift]
      change Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4
      simp
    rw [h]
    decide
  have _ : Projective T := by
    constructor
    intro E X f e he
    obtain ⟨x, hx⟩ := (Rep.epi_iff_surjective e).mp he (f.hom (1 : k))
    let y : E := E.ρ.norm x
    have hy (g : H) : E.ρ g y = y := Representation.self_norm_apply E.ρ g x
    have hey : e.hom y = f.hom (1 : k) := by
      change e.hom (E.ρ.norm x) = _
      simp only [Representation.norm, LinearMap.sum_apply, map_sum]
      have he_rw (g : H) : e.hom (E.ρ g x) = f.hom (1 : k) := by
        rw [Rep.hom_comm_apply e, hx]
        exact (Rep.hom_comm_apply f g (1 : k)).symm
      simp only [he_rw, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, hcard, one_smul]
    let lift : T ⟶ E := Rep.ofHom
      { toLinearMap := (LinearMap.toSpanSingleton k E y)
        isIntertwining' := fun g => by
          apply LinearMap.ext
          intro z
          change z • y = E.ρ g (z • y)
          rw [LinearMap.map_smul, hy] }
    refine ⟨lift, ?_⟩
    apply Rep.hom_ext
    apply DFunLike.ext
    intro z
    change e.hom (z • y) = f.hom z
    rw [map_smul, hey, ← map_smul]
    congr 1
    exact mul_one z
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((Rep.isZero_Tor_succ_of_projective T T 1).of_iso (groupHomologyIsoTor T 2))

end S64Presentation

open S64Presentation in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126588.main) := by
  intro h
  obtain ⟨m, n, r, ⟨e⟩, hz⟩ := h (ULift G) 3 ⟨by decide, homology_zero⟩
  have hgt := relators_gt r (e.trans MulEquiv.ulift)
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f := Matrix.toLin' (presentationBoundary 3 r)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact congrArg Subtype.val (hz.elim ⟨x, hx⟩ 0)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_pi, Fintype.card_fin] at hle
  omega
