import OMAStatements.S_mo_220406

open CategoryTheory CategoryTheory.Limits OMA.S_mo_220406
open scoped Manifold ContDiff

namespace OMA

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev modelMan (n : ℕ) : Man where
  dim := n
  carrier := E n

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def family : SmoothFamily (modelMan 2) (modelMan 1) := by
  refine ⟨fun p : E 2 × E 1 => p.1 1 * bump (p.1 0 - p.2 0), ?_⟩
  have left (i : Fin 2) :
      ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : E 2 × E 1 => p.1 i) :=
    (contMDiff_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contMDiff_fst
  have right :
      ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : E 2 × E 1 => p.2 0) :=
    (contMDiff_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contMDiff_snd
  exact (left 1).mul ((contMDiff_iff_contDiff.mpr bump.contDiff).comp ((left 0).sub right))

private noncomputable def curve (s t : ℝ) : E 2 :=
  s • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1

private theorem curve_apply_zero (s t : ℝ) : curve s t 0 = s := by
  simp [curve]

private theorem curve_apply_one (s t : ℝ) : curve s t 1 = t := by
  simp [curve]

private theorem smooth_curve (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (curve s) := by
  apply contMDiff_iff_contDiff.mpr
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private noncomputable def axis : modelMan 1 ⟶ modelMan 2 := by
  refine ⟨fun x : E 1 => curve (x 0) 0, ?_⟩
  apply contMDiff_iff_contDiff.mpr
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.smul contDiff_const).add contDiff_const

private noncomputable def origin : modelMan 1 ⟶ modelMan 2 :=
  ⟨fun _ => curve 0 0, contMDiff_const⟩

private theorem same_pullback :
    pullback (modelMan 1) axis family = pullback (modelMan 1) origin family := by
  apply ContMDiffMap.ext
  intro p
  change curve (p.1 0) 0 1 * _ = curve 0 0 1 * _
  simp [curve_apply_one]

private theorem bump_nat_sub (i j : ℕ) :
    bump ((i : ℝ) - (j : ℝ)) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    apply bump.one_of_mem_closedBall
    simp [bump, Metric.mem_closedBall]
  · apply bump.zero_of_le_dist
    change 1 / 2 ≤ dist ((i : ℝ) - (j : ℝ)) 0
    rw [Real.dist_eq, sub_zero]
    rcases lt_or_gt_of_ne h with hij | hij
    · have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have hh := neg_le_abs ((i : ℝ) - (j : ℝ))
      linarith
    · have hcast : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hij
      have hh := le_abs_self ((i : ℝ) - (j : ℝ))
      linarith

-- Filteredness coequalizes parallel maps with the same pullback.
private theorem factor_parallel {X Y M : Man} {f₀ f₁ : X ⟶ Y} {q : SmoothFamily Y M}
    (h : IsIndObject (smoothPresheaf M)) (he : pullback M f₀ q = pullback M f₁ q) :
    ∃ (Z : Man) (g : Y ⟶ Z) (r : SmoothFamily Z M),
      f₀ ≫ g = f₁ ≫ g ∧ pullback M g r = q := by
  let F := smoothPresheaf M
  let _ : IsFiltered (CostructuredArrow yoneda F) := h.isFiltered
  let α : yoneda.obj X ⟶ F := yonedaEquiv.symm (pullback M f₀ q)
  let β : yoneda.obj Y ⟶ F := yonedaEquiv.symm q
  let a : CostructuredArrow yoneda F := CostructuredArrow.mk α
  let b : CostructuredArrow yoneda F := CostructuredArrow.mk β
  have w (f : X ⟶ Y) (hf : pullback M f q = pullback M f₀ q) :
      yoneda.map f ≫ b.hom = a.hom := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality]
    change (F.map f.op) (yonedaEquiv β) = yonedaEquiv α
    have hβ : yonedaEquiv β = (q : F.obj (Opposite.op Y)) :=
      (yonedaEquiv (X := Y) (F := F)).apply_symm_apply q
    have hα : yonedaEquiv α = (pullback M f₀ q : F.obj (Opposite.op X)) :=
      (yonedaEquiv (X := X) (F := F)).apply_symm_apply (pullback M f₀ q)
    rw [hβ, hα]
    exact hf
  let u : a ⟶ b := CostructuredArrow.homMk f₀ (w f₀ rfl)
  let v : a ⟶ b := CostructuredArrow.homMk f₁ (w f₁ he.symm)
  let c := IsFiltered.coeq u v
  let k : b ⟶ c := IsFiltered.coeqHom u v
  refine ⟨c.left, k.left, yonedaEquiv c.hom, ?_, ?_⟩
  · exact congrArg CostructuredArrow.Hom.left (IsFiltered.coeq_condition u v)
  · change (F.map k.left.op) (yonedaEquiv c.hom) = q
    rw [yonedaEquiv_naturality, CostructuredArrow.w]
    exact (yonedaEquiv (X := Y) (F := F)).apply_symm_apply q

private theorem factor_impossible (Z : Man) (g : modelMan 2 ⟶ Z)
    (r : SmoothFamily Z (modelMan 1)) (haxis : axis ≫ g = origin ≫ g)
    (hfac : pullback (modelMan 1) g r = family) : False := by
  classical
  let n := Z.dim + 1
  let z : Z.carrier := g.val (curve 0 0)
  let m (j : Fin n) : E 1 := EuclideanSpace.single 0 (j.val : ℝ)
  let c (i : Fin n) : ℝ → Z.carrier := fun t => g.val (curve (i.val : ℝ) t)
  let e (j : Fin n) : Z.carrier → ℝ := fun x => r.val (x, m j)
  have hc (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 Z.dim) ∞ (c i) :=
    g.property.comp (smooth_curve (i.val : ℝ))
  have he (j : Fin n) : ContMDiff (𝓡 Z.dim) 𝓘(ℝ, ℝ) ∞ (e j) :=
    r.property.comp (contMDiff_id.prodMk contMDiff_const)
  have hz (i : Fin n) : c i 0 = z := by
    have hh := congrArg (fun f : modelMan 1 ⟶ Z => f.val (m i)) haxis
    change g.val (curve (m i 0) 0) = g.val (curve 0 0) at hh
    simpa [m, c, z] using hh
  have hcomp (i j : Fin n) :
      e j ∘ c i = fun t => t * (if i = j then 1 else 0) := by
    funext t
    have hh := congrArg (fun f : SmoothFamily (modelMan 2) (modelMan 1) =>
      f.val (curve (i.val : ℝ) t, m j)) hfac
    change e j (c i t) = curve (i.val : ℝ) t 1 *
      bump (curve (i.val : ℝ) t 0 - m j 0) at hh
    change e j (c i t) = _
    rw [hh, curve_apply_one, curve_apply_zero]
    simp [m, bump_nat_sub, Fin.val_inj]
  -- The derivatives of the evaluations send the curve velocities to the standard basis.
  let L : E Z.dim →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun j => (mfderiv (𝓡 Z.dim) 𝓘(ℝ, ℝ) (e j) z).toLinearMap)
  have hrange (i : Fin n) : (Pi.basisFun ℝ (Fin n)) i ∈ LinearMap.range L := by
    let v : E Z.dim := mfderiv 𝓘(ℝ, ℝ) (𝓡 Z.dim) (c i) 0 1
    refine ⟨v, ?_⟩
    ext j
    have chain := mfderiv_comp (0 : ℝ)
      ((he j).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 Z.dim) 𝓘(ℝ, ℝ) (e j) (c i 0))
      ((hc i).mdifferentiableAt (by simp))
    rw [hcomp i j, mfderiv_eq_fderiv] at chain
    have hderiv : deriv (fun t : ℝ => t * (if i = j then 1 else 0)) 0 =
        (if i = j then 1 else 0) := by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).deriv
    have hh := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) chain
    change deriv (fun t : ℝ => t * (if i = j then 1 else 0)) 0 =
      (mfderiv (𝓡 Z.dim) 𝓘(ℝ, ℝ) (e j) (c i 0)) v at hh
    rw [hderiv] at hh
    let D (x : Z.carrier) : ℝ := (mfderiv (𝓡 Z.dim) 𝓘(ℝ, ℝ) (e j) x) v
    have hDz : D (c i 0) = D z := congrArg D (hz i)
    change D z = _
    change (if i = j then 1 else 0) = D (c i 0) at hh
    calc
      D z = D (c i 0) := hDz.symm
      _ = (if i = j then 1 else 0) := hh.symm
      _ = _ := by
        rw [Pi.basisFun_apply, Pi.single_apply]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij]
  have htop : LinearMap.range L = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin n)).span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hrange)
  have hdim := LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp htop)
  have hedim : Module.finrank ℝ (E Z.dim) = Z.dim := by
    simp [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin Z.dim) ℝ).toBasis]
  rw [Module.finrank_pi, Fintype.card_fin, hedim] at hdim
  omega

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220406.main) := by
  intro h
  obtain ⟨Z, g, r, haxis, hfac⟩ := OMA.factor_parallel (h (OMA.modelMan 1)) OMA.same_pullback
  exact OMA.factor_impossible Z g r haxis hfac
