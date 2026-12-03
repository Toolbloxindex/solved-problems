-- sprint: S120
-- model: gpt-6.2-sol
-- The Brouwer proof is from mo-60426 and attributed below.
-- The endpoint diagonal path algebra and the evaluation lemmas come from the prior Sol attempt.
import OMAStatements.S_mo_222417

namespace OMA.Mo222417

abbrev S := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem connected_evaluation (A : Type*) [CStarAlgebra A]
    (h : IsConnected {f : ContinuousMap S A | IsUnit f}) :
    IsConnected {a : A | IsUnit a} := by
  let north : S := ⟨EuclideanSpace.single 0 1, by simp⟩
  let eval : ContinuousMap S A →* A :=
    { toFun := fun f => f north
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let hom : A →* ContinuousMap S A :=
    { toFun := ContinuousMap.const S
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he : Continuous eval := continuous_eval_const north
  have himage : eval '' {f | IsUnit f} = {a | IsUnit a} := by
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact IsUnit.map eval hf
    · intro ha
      exact ⟨hom a, IsUnit.map hom ha, rfl⟩
  rw [← himage]
  exact h.image eval he.continuousOn

theorem unit_pointwise {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    (f : ContinuousMap X A) (hf : IsUnit f) (x : X) : IsUnit (f x) := by
  let ev : ContinuousMap X A →* A :=
    { toFun := fun g => g x
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact IsUnit.map ev hf

theorem unit_iff_pointwise {X B : Type*} [TopologicalSpace X] [CStarAlgebra B]
    (f : ContinuousMap X B) : IsUnit f ↔ ∀ x, IsUnit (f x) := by
  refine ⟨unit_pointwise f, ?_⟩
  intro h
  let u (x : X) : Bˣ := (h x).unit
  have hu : Continuous u := by
    apply (Units.isOpenEmbedding_val (R := B)).isEmbedding.continuous_iff.mpr
    simpa only [Function.comp_def, u, IsUnit.unit_spec] using f.continuous
  let g : ContinuousMap X B := ⟨fun x => ↑((u x)⁻¹), Units.continuous_val.comp hu.inv⟩
  refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
  · ext x
    change f x * ↑((u x)⁻¹) = 1
    have huval : (u x : B) = f x := (h x).unit_spec
    rw [← huval]
    exact (u x).val_inv
  · ext x
    change ↑((u x)⁻¹) * f x = 1
    have huval : (u x : B) = f x := (h x).unit_spec
    rw [← huval]
    exact (u x).inv_val

theorem units_path_connected (B : Type*) [CStarAlgebra B]
    (h : IsConnected {b : B | IsUnit b}) :
    IsPathConnected {b : B | IsUnit b} := by
  let U : Set B := {b | IsUnit b}
  have hu : U = Set.range (Units.val : Bˣ → B) := rfl
  have ho : IsOpen U := hu ▸ (Units.isOpenEmbedding_val (R := B)).isOpen_range
  have hc : ConnectedSpace U := isConnected_iff_connectedSpace.mp h
  have hl : LocallyPathConnectedSpace U := ho.locallyPathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr (pathConnectedSpace_iff_connectedSpace.mpr hc)

end OMA.Mo222417

namespace OMA.Mo222417
open scoped Matrix.Norms.L2Operator
open unitInterval

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev MatPaths := ContinuousMap I Mat

noncomputable def endpointAlgebra : StarSubalgebra ℂ MatPaths where
  carrier := {f | ∀ t : I, (t = 0 ∨ t = 1) → ∀ i j : Fin 2, i ≠ j → f t i j = 0}
  add_mem' {f g} hf hg := by
    intro t ht i j hij
    change f t i j + g t i j = 0
    rw [hf t ht i j hij, hg t ht i j hij, add_zero]
  mul_mem' {f g} hf hg := by
    intro t ht i j hij
    change ∑ k : Fin 2, f t i k * g t k j = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i = k
    · subst k
      rw [hg t ht i j hij, mul_zero]
    · rw [hf t ht i k hik, zero_mul]
  algebraMap_mem' c := by
    intro t ht i j hij
    change (algebraMap ℂ Mat c) i j = 0
    simp [Algebra.algebraMap_eq_smul_one, hij]
  zero_mem' := by
    intro t ht i j hij
    rfl
  one_mem' := by
    intro t ht i j hij
    change (1 : Mat) i j = 0
    simp [hij]
  star_mem' {f} hf := by
    intro t ht i j hij
    change star (f t j i) = 0
    rw [hf t ht j i (Ne.symm hij), star_zero]

theorem endpointAlgebra_closed : IsClosed (endpointAlgebra : Set MatPaths) := by
  change IsClosed {f : MatPaths | ∀ t : I, (t = 0 ∨ t = 1) → ∀ i j : Fin 2,
    i ≠ j → f t i j = 0}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply j).comp
    ((continuous_apply i).comp (continuous_eval_const t))) continuous_const

noncomputable instance : CStarAlgebra endpointAlgebra where
  toCompleteSpace := endpointAlgebra_closed.completeSpace_coe

end OMA.Mo222417

namespace OMA.Mo222417
open scoped Matrix.Norms.L2Operator
open unitInterval

noncomputable section

abbrev AEnd := ↥endpointAlgebra

def isDiag (m : Mat) : Prop := ∀ i j : Fin 2, i ≠ j → m i j = 0

def eEval (t : I) : AEnd →* Mat where
  toFun f := f.val t
  map_mul' _ _ := rfl
  map_one' := rfl

theorem end_unit_iff (f : AEnd) : IsUnit f ↔ ∀ t : I, IsUnit (f.val t) := by
  refine ⟨fun h t => IsUnit.map (eEval t) h, ?_⟩
  intro h
  let u (t : I) : Matˣ := (h t).unit
  have hu : Continuous u := by
    apply (Units.isOpenEmbedding_val (R := Mat)).isEmbedding.continuous_iff.mpr
    simpa only [Function.comp_def, u, IsUnit.unit_spec] using f.val.continuous
  let g : MatPaths := ⟨fun t => ↑((u t)⁻¹), Units.continuous_val.comp hu.inv⟩
  have gdiag : g ∈ endpointAlgebra := by
    intro t ht i j hij
    change (↑((u t)⁻¹) : Mat) i j = 0
    have he : (↑((u t)⁻¹) : Mat) = (f.val t)⁻¹ := by
      have hm := Matrix.mul_nonsing_inv (f.val t) ((Matrix.isUnit_iff_isUnit_det _).mp (h t))
      have hp := (u t).inv_val
      change (↑((u t)⁻¹) : Mat) * (↑(u t) : Mat) = 1 at hp
      rw [IsUnit.unit_spec (h t)] at hp
      exact left_inv_eq_right_inv hp hm
    rw [he, Matrix.nonsing_inv_apply _ ((Matrix.isUnit_iff_isUnit_det _).mp (h t)), Matrix.adjugate_fin_two]
    have h01 := f.property t ht 0 1 (by decide)
    have h10 := f.property t ht 1 0 (by decide)
    fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;> simp [h01, h10]
  let g' : AEnd := ⟨g,gdiag⟩
  refine ⟨⟨f,g',?_,?_⟩,rfl⟩
  · apply Subtype.ext
    ext t : 1
    change f.val t * ↑((u t)⁻¹) = 1
    rw [← IsUnit.unit_spec (h t)]
    exact (u t).val_inv
  · apply Subtype.ext
    ext t : 1
    change ↑((u t)⁻¹) * f.val t = 1
    rw [← IsUnit.unit_spec (h t)]
    exact (u t).inv_val

def endCurry {X : Type*} [TopologicalSpace X] (g : X → I → Mat)
    (hc : Continuous (Function.uncurry g))
    (hd : ∀ x t, (t = 0 ∨ t = 1) → isDiag (g x t)) (x : X) : AEnd :=
  ⟨⟨g x, hc.comp (continuous_const.prodMk continuous_id)⟩, hd x⟩

theorem endCurry_continuous {X : Type*} [TopologicalSpace X] (g : X → I → Mat)
    (hc : Continuous (Function.uncurry g))
    (hd : ∀ x t, (t = 0 ∨ t = 1) → isDiag (g x t)) :
    Continuous (endCurry g hc hd) :=
  (ContinuousMap.continuous_of_continuous_uncurry _ hc).subtype_mk _

theorem end_path {f g : AEnd} (h : I → AEnd) (hc : Continuous h)
    (h0 : h 0 = f) (h1 : h 1 = g) (hu : ∀ t : I, IsUnit (h t)) :
    JoinedIn {a : AEnd | IsUnit a} f g := by
  exact ⟨⟨⟨h,hc⟩,h0,h1⟩, hu⟩

def luShape (m : Mat) (s : I) : Mat :=
  let a := m 0 0
  let b := m 0 1
  let c := m 1 0
  let d := m 1 1
  let l := (1 : ℂ) - (s.val : ℂ)
  !![a,l*b;l*c,d+(l^2-1)*b*c/a]

theorem luShape_continuous {X : Type*} [TopologicalSpace X] (m : X → Mat)
    (hm : Continuous m) (ha : ∀ x, m x 0 0 ≠ 0) :
    Continuous (fun p : I × X => luShape (m p.2) p.1) := by
  unfold luShape
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have entry (i j : Fin 2) : Continuous (fun p : I × X => m p.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hm.comp continuous_snd))
  have hl : Continuous (fun p : I × X => (1 : ℂ) - (p.1.val : ℂ)) :=
    continuous_const.sub (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons] <;>
    first | exact entry _ _ | exact hl.mul (entry _ _) |
      exact (entry _ _).add (((((hl.pow 2).sub continuous_const).mul (entry _ _)).mul
          (entry _ _)).div (entry _ _) (fun p => ha p.2))

theorem luShape_det (m : Mat) (ha : m 0 0 ≠ 0) (s : I) :
    (luShape m s).det = m.det := by
  simp [luShape, Matrix.det_fin_two]
  field_simp
  ring

theorem luShape_at_zero (m : Mat) : luShape m 0 = m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [luShape]

theorem luShape_diag (m : Mat) (s : I) (h : isDiag m ∨ s = 1) : isDiag (luShape m s) := by
  intro i j hij
  rcases h with hm | rfl
  · have h01 := hm 0 1 (by decide)
    have h10 := hm 1 0 (by decide)
    fin_cases i <;> fin_cases j <;> simp_all [luShape]
  · fin_cases i <;> fin_cases j <;> simp_all [luShape]

theorem lu_path_diag (f : AEnd) (hf : IsUnit f) (ha : ∀ t : I, f.val t 0 0 ≠ 0) :
    ∃ g : AEnd, (∀ t : I, isDiag (g.val t)) ∧ JoinedIn {a : AEnd | IsUnit a} f g := by
  let h := endCurry (fun s t => luShape (f.val t) s)
    (luShape_continuous f.val f.val.continuous ha)
    (fun s t ht => luShape_diag _ _ (Or.inl (f.property t ht)))
  refine ⟨h 1, fun t => luShape_diag _ _ (Or.inr rfl),
    end_path h (endCurry_continuous _ _ _) ?_ rfl ?_⟩
  · apply Subtype.ext
    ext t : 1
    exact luShape_at_zero _
  · intro s
    apply (end_unit_iff _).mpr
    intro t
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (luShape (f.val t) s).det
    rw [luShape_det _ (ha t)]
    exact (Matrix.isUnit_iff_isUnit_det _).mp ((end_unit_iff f).mp hf t)

end
end OMA.Mo222417

namespace OMA.Mo222417
open scoped Matrix.Norms.L2Operator
open unitInterval

noncomputable section

theorem scalar_adjustment (f : C(I, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ delta : C(I, ℂ), ‖delta‖ < ε ∧ ∀ t, f t + delta t ≠ 0 := by
  let realF : C(I, ℝ) := ⟨fun t => (f t).re, Complex.continuous_re.comp f.continuous⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 realF (ε/4) (by linarith)
  have hreal (t : I) : |p.eval t.val - (f t).re| < ε/4 := by
    have h := (p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) - realF).norm_coe_le_norm t
    change ‖p.eval t.val - (f t).re‖ ≤ _ at h
    simpa only [Real.norm_eq_abs] using h.trans_lt hp
  let q := if p = 0 then Polynomial.C (ε/4) else p
  have hq : q ≠ 0 := by
    by_cases h : p = 0 <;> simp [q, h, hε.ne']
  have hqnear (t : I) : |q.eval t.val - (f t).re| < ε/2 := by
    by_cases h : p = 0
    · have hp' := hreal t
      simp only [h, Polynomial.eval_zero, zero_sub, abs_neg] at hp'
      simp only [q, h, if_true, Polynomial.eval_C]
      calc
        _ ≤ |ε/4| + |(f t).re| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (ε/4) (-(f t).re)
        _ < _ := by rw [abs_of_nonneg (by positivity)]; linarith
    · simpa [q, h] using (hreal t).trans (by linarith : ε/4 < ε/2)
  let bad : Set ℝ := (fun t : I => -(f t).im) '' {t : I | q.eval t.val = 0}
  have hb : bad.Finite := by
    apply Set.Finite.image
    exact (Polynomial.finite_setOfPred_isRoot hq).preimage (Subtype.val_injective : Function.Injective (Subtype.val : I → ℝ)).injOn
  obtain ⟨v,hv,hvb⟩ := (Set.Ioo_infinite (show -ε/2 < ε/2 by linarith)).exists_notMem_finite hb
  let delta : C(I, ℂ) :=
    ⟨fun t => ((q.eval t.val - (f t).re : ℝ) : ℂ) + (v : ℂ) * Complex.I,
      (Complex.continuous_ofReal.comp
        ((q.continuous.comp continuous_subtype_val).sub realF.continuous)).add continuous_const⟩
  refine ⟨delta, (delta.norm_lt_iff hε).mpr ?_, ?_⟩
  · intro t
    change ‖((q.eval t.val - (f t).re : ℝ) : ℂ) + (v : ℂ) * Complex.I‖ < ε
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have hv' : |v| < ε/2 := abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
    linarith [hqnear t]
  · intro t hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    have hqr : q.eval t.val = 0 := by
      change (f t + (((q.eval t.val - (f t).re : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re = _ at hr
      simp at hr
      linarith
    have hvim : -(f t).im = v := by
      change (f t + (((q.eval t.val - (f t).re : ℝ) : ℂ) + (v : ℂ) * Complex.I)).im = _ at hi
      simp at hi
      linarith
    exact hvb ⟨t,hqr,hvim⟩

def diagMat (a b : ℂ) : Mat := !![a,0;0,b]

theorem diagMat_diag (a b : ℂ) : isDiag (diagMat a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [diagMat]

theorem diagMat_cont {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => diagMat (f x) (g x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [diagMat] <;> (first | assumption | exact continuous_const)

theorem diagMat_det (a b : ℂ) : (diagMat a b).det = a*b := by
  simp [diagMat, Matrix.det_fin_two]

def bumpEntry (g : C(I, ℂ)) : AEnd :=
  ⟨⟨fun t => g t • diagMat 1 0, g.continuous.smul continuous_const⟩, by
    intro t _ i j hij
    change g t * diagMat 1 0 i j = 0
    rw [diagMat_diag _ _ i j hij, mul_zero]⟩

theorem bumpEntry_norm (g : C(I, ℂ)) : ‖bumpEntry g‖ ≤ ‖g‖ * ‖diagMat 1 0‖ := by
  change ‖(bumpEntry g).val‖ ≤ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖g t • diagMat 1 0‖ ≤ _
  rw [norm_smul]
  gcongr
  exact g.norm_coe_le_norm t

theorem near_unit_lu (f : AEnd) (hf : IsUnit f) :
    ∃ g : AEnd, (∀ t : I, g.val t 0 0 ≠ 0) ∧ JoinedIn {a : AEnd | IsUnit a} f g := by
  let U := {a : AEnd | IsUnit a}
  have hU : IsOpen U := (Units.isOpenEmbedding_val (R := AEnd)).isOpen_range
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU f hf
  let size := ‖diagMat 1 0‖ + 1
  have hs : 0 < size := by dsimp [size]; positivity
  let scalar : C(I,ℂ) := ⟨fun t => f.val t 0 0,
    (continuous_apply 0).comp ((continuous_apply 0).comp f.val.continuous)⟩
  obtain ⟨δ,hn,hdet⟩ := scalar_adjustment scalar (r/size) (div_pos hr hs)
  let D := bumpEntry δ
  have hd : ‖D‖ < r := by
    have hh := bumpEntry_norm δ
    have hh' : ‖δ‖ * ‖diagMat 1 0‖ ≤ ‖δ‖ * size := by
      dsimp [size]; gcongr; linarith
    exact hh.trans_lt (hh'.trans_lt ((lt_div_iff₀ hs).mp hn))
  let path (s : I) := f + ((s.val : ℂ) • D)
  refine ⟨path 1, ?_, end_path path ?_ ?_ rfl ?_⟩
  · intro t
    simpa [path, D, bumpEntry, diagMat, scalar] using hdet t
  · exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
  · simp [path]
  · intro t
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hv : ‖(t.val : ℂ)‖ ≤ 1 := by
      simp [abs_of_nonneg t.property.1, t.property.2]
    have hnorm : ‖path t - f‖ = ‖(t.val : ℂ)‖ * ‖D‖ := by
      simp [path, norm_smul]
    rw [hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans_lt hd

def compressTime (s t : I) : I :=
  ⟨(1-s.val)*t.val, ⟨mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1, by
    nlinarith [mul_nonneg s.property.1 t.property.1, t.property.2]⟩⟩

theorem diag_unit_to_one (f : AEnd) (hf : IsUnit f) (hd : ∀ t, isDiag (f.val t)) :
    JoinedIn {a : AEnd | IsUnit a} f 1 := by
  let g := endCurry (fun s t => f.val (compressTime s t))
    (f.val.continuous.comp (by unfold compressTime; fun_prop))
    (fun s t _ => hd (compressTime s t))
  have hg (s : I) : IsUnit (g s) := (end_unit_iff _).mpr fun t =>
    (end_unit_iff _).mp hf (compressTime s t)
  have fg : JoinedIn {a : AEnd | IsUnit a} f (g 1) := by
    refine end_path g (endCurry_continuous _ _ _) ?_ rfl hg
    apply Subtype.ext
    ext t : 1
    change f.val (compressTime 0 t) = f.val t
    congr 1
    apply Subtype.ext
    simp [compressTime]
  let a := f.val 0 0 0
  let b := f.val 0 1 1
  have he (t : I) : f.val t = diagMat (f.val t 0 0) (f.val t 1 1) := by
    ext i j
    have h01 := hd t 0 1 (by decide)
    have h10 := hd t 1 0 (by decide)
    fin_cases i <;> fin_cases j <;> simp_all [diagMat]
  have hprod : a*b ≠ 0 := by
    have hh := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ((end_unit_iff _).mp hf 0))
    rw [he 0, diagMat_det] at hh
    exact hh
  let pa := PathConnectedSpace.somePath ((isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hprod)).unit) (1 : ℂˣ)
  let pb := PathConnectedSpace.somePath ((isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hprod)).unit) (1 : ℂˣ)
  let h := endCurry (fun s _ => diagMat (↑(pa s)) (↑(pb s)))
    ((diagMat_cont (Units.continuous_val.comp pa.continuous)
      (Units.continuous_val.comp pb.continuous)).comp continuous_fst)
    (fun _ _ _ => diagMat_diag _ _)
  apply fg.trans
  refine end_path h (endCurry_continuous _ _ _) ?_ ?_ ?_
  · apply Subtype.ext
    ext t : 1
    change diagMat (pa 0 : ℂ) (pb 0 : ℂ) = f.val (compressTime 1 t)
    rw [pa.source, pb.source, IsUnit.unit_spec, IsUnit.unit_spec]
    have hzero : compressTime 1 t = 0 := by ext; simp [compressTime]
    rw [hzero, he 0]
  · apply Subtype.ext
    ext t i j
    change diagMat (pa 1 : ℂ) (pb 1 : ℂ) i j = (1 : Mat) i j
    rw [pa.target, pb.target]
    fin_cases i <;> fin_cases j <;> simp [diagMat]
  · intro s
    apply (end_unit_iff _).mpr
    intro t
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (diagMat (pa s : ℂ) (pb s : ℂ)).det
    rw [diagMat_det]
    exact (pa s).isUnit.mul (pb s).isUnit

theorem endpoint_connected : IsConnected {a : AEnd | IsUnit a} := by
  apply IsPathConnected.isConnected
  refine ⟨1, isUnit_one, ?_⟩
  intro x hx
  obtain ⟨g, hg, path⟩ := near_unit_lu x hx
  obtain ⟨z, hz, lastPath⟩ := lu_path_diag g path.target_mem hg
  exact (path.trans (lastPath.trans (diag_unit_to_one z lastPath.target_mem hz))).symm

end
end OMA.Mo222417

namespace S120Brouwer

noncomputable section

/-
Cubical Sperner and Brouwer fixed-point lemmas adapted from
https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the 'Software'), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
section
/-
Copyright (c) 2026 harfe. Distributed under the MIT license; see LICENSE.
Adapted from upstream commit 770940ddf9878cf61952ed53d910b92bca841838.
-/


open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 'Some Combinatorial Lemmas in Topology'
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section
/-
Copyright (c) 2026 harfe. Distributed under the MIT license; see LICENSE.
Adapted from upstream commit 770940ddf9878cf61952ed53d910b92bca841838.
-/



open Classical



section completeness

lemma complete_simplex_iff {SC} m I (hs : simplex SC m I) :
    complete_simplex SC m I ↔ (∀ (label : ℕ), label ≤ m → ∃ i, SC.RL (I i) = label) := by {
  classical
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  classical
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          change (I (Fin.ofNat (k + 1) i) j).val ≤ (I (Fin.ofNat (k + 1) (i + 1)) j).val ∧
            (I (Fin.last k) j).val ≤ (I 0 j).val + 1
          rw [← h6, ← h6, ←h6, ← h6]
          exact h4 (Fin.ofNat _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    have hmem (I : Fin (SC2.n + 1) → SC2.G) :
        I ∈ (({J | complete_simplex SC2 SC2.n J} : Finset _) : Set _) ↔
          complete_simplex SC2 SC2.n I := by
      simp
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (hmem I).mp hI
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact (hmem I).mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section
/-
Copyright (c) 2026 harfe. Distributed under the MIT license; see LICENSE.
Adapted from upstream commit 770940ddf9878cf61952ed53d910b92bca841838.
-/



open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end

section
/-
Copyright (c) 2026 harfe. Distributed under the MIT license; see LICENSE.
Adapted from upstream commit 770940ddf9878cf61952ed53d910b92bca841838.
-/



/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section
/-
Copyright (c) 2026 harfe. Distributed under the MIT license; see LICENSE.
Adapted from upstream commit 770940ddf9878cf61952ed53d910b92bca841838.
-/





/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

end


end
end S120Brouwer

namespace OMA.Mo222417
open Topology unitInterval
open scoped Matrix.Norms.L2Operator

noncomputable section

abbrev UnitSphere (Y : Type*) [NormedAddCommGroup Y] := ↥(Metric.sphere (0 : Y) 1)
abbrev UnitBall (Y : Type*) [NormedAddCommGroup Y] := ↥(Metric.closedBall (0 : Y) 1)

theorem sphere_norm {Y : Type*} [NormedAddCommGroup Y] (y : UnitSphere Y) : ‖y.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using y.property

theorem ball_norm {Y : Type*} [NormedAddCommGroup Y] (y : UnitBall Y) : ‖y.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using y.property

def unitDirection {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y)
    (hy : y ≠ 0) : UnitSphere Y :=
  ⟨‖y‖⁻¹ • y, by simpa [Metric.mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hy⟩

theorem direction_cont {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (hc : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => unitDirection (f x) (hn x)) :=
  ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hc).subtype_mk _

theorem direction_sphere {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (x : UnitSphere Y) (hx : x.val ≠ 0) : unitDirection x.val hx = x := by
  apply Subtype.ext
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [sphere_norm, inv_one, one_smul]

theorem descend_compact {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y]
    {q : X → Y} (hq : Continuous q) (hs : Function.Surjective q)
    {h : X → Z} (hc : Continuous h) (hf : ∀ a b, q a = q b → h a = h b) :
    ∃ g : C(Y, Z), ∀ x, g (q x) = h x := by
  let g (y : Y) := h ((hs y).choose)
  have he (x : X) : g (q x) = h x := hf _ _ ((hs (q x)).choose_spec)
  have hg : Continuous g := (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr (by
    change Continuous (g ∘ q)
    rw [show g ∘ q = h from funext he]
    exact hc)
  exact ⟨⟨g,hg⟩,he⟩

def coneBall {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : I × UnitSphere Y) :
    UnitBall Y := ⟨p.1.val • p.2.val, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg p.1.property.1, sphere_norm, mul_one]
      exact p.1.property.2⟩

theorem coneBall_cont {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Continuous (coneBall (Y := Y)) :=
  ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem coneBall_radius {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : I × UnitSphere Y) :
    ‖(coneBall p).val‖ = p.1.val := by
  change ‖p.1.val • p.2.val‖ = p.1.val
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1, sphere_norm, mul_one]

theorem coneBall_surj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (base : UnitSphere Y) :
    Function.Surjective (coneBall (Y := Y)) := by
  intro b
  by_cases hn : b.val = 0
  · exact ⟨(0,base), Subtype.ext (by change (0 : ℝ) • base.val = b.val; simp [hn])⟩
  · let r : I := ⟨‖b.val‖,norm_nonneg _, ball_norm b⟩
    refine ⟨(r,unitDirection b.val hn), Subtype.ext ?_⟩
    change ‖b.val‖ • (‖b.val‖⁻¹ • b.val) = b.val
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]

theorem coneBall_fibre {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p q : I × UnitSphere Y) (he : coneBall p = coneBall q) :
    (p.1 = 0 ∧ q.1 = 0) ∨ p = q := by
  have hr : p.1 = q.1 := by
    apply Subtype.ext
    rw [← coneBall_radius p, ← coneBall_radius q, he]
  by_cases h0 : p.1 = 0
  · exact Or.inl ⟨h0,hr.symm.trans h0⟩
  · apply Or.inr
    apply Prod.ext hr
    apply Subtype.ext
    have hc := congrArg Subtype.val he
    change p.1.val • p.2.val = q.1.val • q.2.val at hc
    rw [← hr] at hc
    exact (smul_right_injective Y (show p.1.val ≠ 0 from fun e => h0 (Subtype.ext e))) hc

theorem sphere_cannot_contract {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (H : I × UnitSphere Y → UnitSphere Y)
    (hc : Continuous H) (base : UnitSphere Y)
    (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = base) : False := by
  have cond : Continuous (fun p : I × UnitSphere Y => H (unitInterval.symm p.1,p.2)) :=
    hc.comp ((unitInterval.symmHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨g,hg⟩ :=
    descend_compact coneBall_cont (coneBall_surj base) cond (by
      intro p q eq
      rcases coneBall_fibre p q eq with ⟨hp,hq⟩ | he
      · rw [hp,hq,unitInterval.symm_zero,h1,h1]
      · rw [he])
  have in_ball (b : UnitBall Y) : -(g b).val ∈ Metric.closedBall (0 : Y) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_neg, sphere_norm, le_refl]
  let flip : C(UnitBall Y, UnitBall Y) :=
    ⟨fun b => ⟨-(g b).val,in_ball b⟩,(g.continuous.subtype_val.neg).subtype_mk in_ball⟩
  obtain ⟨b,hb⟩ := S120Brouwer.brouwer_fixed_point (Metric.closedBall (0 : Y) 1)
    (convex_closedBall _ _) (isCompact_closedBall _ _) ⟨0,Metric.mem_closedBall_self zero_le_one⟩ flip
  have he : -(g b).val = b.val := congrArg Subtype.val hb
  have hn : ‖b.val‖ = 1 := by rw [← he,norm_neg,sphere_norm]
  let x : UnitSphere Y := ⟨b.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  have hx : coneBall ((1 : I),x) = b := by apply Subtype.ext; simp [x,coneBall]
  have hb' := hg ((1 : I),x)
  rw [hx,unitInterval.symm_one,h0] at hb'
  rw [hb'] at he
  have h2 : (2 : ℝ) • b.val = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr he.symm
  have hb0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  simp [hb0] at hn

end
end OMA.Mo222417

namespace OMA.Mo222417
open Topology unitInterval
open scoped Matrix.Norms.L2Operator

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := UnitSphere E4

def pack (r : ℝ) (v : E3) : E4 := WithLp.toLp 2 (Fin.cons r (fun i => v i))
def tail3 (w : E4) : E3 := WithLp.toLp 2 (fun (i : Fin 3) => w i.succ)

@[simp] theorem pack_zero (r : ℝ) (v : E3) : pack r v 0 = r := rfl
@[simp] theorem pack_succ (r : ℝ) (v : E3) (i : Fin 3) : pack r v i.succ = v i := rfl

theorem pack_split (w : E4) : pack (w 0) (tail3 w) = w := by
  ext i
  cases i using Fin.cases <;> rfl

theorem pack_norm (r : ℝ) (v : E3) : ‖pack r v‖ ^ 2 = r^2 + ‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ (n := 3), pack_zero, pack_succ, Real.norm_eq_abs, sq_abs]

theorem pack_cont {X : Type*} [TopologicalSpace X] {r : X → ℝ} {w : X → E3}
    (hr : Continuous r) (hw : Continuous w) : Continuous (fun x => pack (r x) (w x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact hr
  | succ i => exact (PiLp.continuous_apply 2 _ i).comp hw

def lat (t : I) := 2*t.val-1
def rad (t : I) := Real.sqrt (1 - lat t ^ 2)

theorem lat_cont : Continuous lat := by unfold lat; fun_prop

theorem rad_cont : Continuous rad := Real.continuous_sqrt.comp (continuous_const.sub (lat_cont.pow 2))

theorem lat_lower (t : I) : -1 ≤ lat t := by unfold lat; linarith [t.property.1]
theorem lat_upper (t : I) : lat t ≤ 1 := by unfold lat; linarith [t.property.2]

theorem rad_sq (t : I) : rad t ^ 2 = 1 - lat t ^ 2 := by
  have hh := mul_nonneg (show 0 ≤ 1 - lat t by linarith [lat_upper t])
    (show 0 ≤ 1 + lat t by linarith [lat_lower t])
  exact Real.sq_sqrt (by nlinarith)

theorem rad_end (t : I) : rad t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have hc := rad_sq t
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
    have he : (lat t - 1) * (lat t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h' | h'
    · right
      apply Subtype.ext
      change t.val = 1
      unfold lat at h'
      linarith
    · left
      apply Subtype.ext
      change t.val = 0
      unfold lat at h'
      linarith
  · rintro (rfl | rfl) <;> norm_num [rad, lat]

def suspend (p : I × S) : S3 :=
  ⟨pack (lat p.1) (rad p.1 • p.2.val), by
    rw [Metric.mem_sphere, dist_zero_right]
    have h := pack_norm (lat p.1) (rad p.1 • p.2.val)
    rw [norm_smul, sphere_norm p.2, mul_one, Real.norm_eq_abs, sq_abs, rad_sq] at h
    nlinarith [norm_nonneg (pack (lat p.1) (rad p.1 • p.2.val))]⟩

theorem suspend_cont : Continuous suspend :=
  (pack_cont (lat_cont.comp continuous_fst)
    ((rad_cont.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def s2base : S := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem suspend_surj : Function.Surjective suspend := by
  intro w
  let r := w.val 0
  let v := tail3 w.val
  have hnorm := pack_norm r v
  rw [show pack r v = w.val from pack_split _ , sphere_norm w] at hnorm
  have hlo : -1 ≤ r := by nlinarith [sq_nonneg ‖v‖]
  have hhi : r ≤ 1 := by nlinarith [sq_nonneg ‖v‖]
  let t : I := ⟨(r+1)/2,by constructor <;> linarith⟩
  have ht : lat t = r := by change 2*((r+1)/2)-1 = r; ring
  have hvr : ‖v‖ = rad t := by
    have e := rad_sq t
    rw [ht] at e
    have hr : 0 ≤ rad t := Real.sqrt_nonneg _
    nlinarith [norm_nonneg v]
  by_cases hv : v = 0
  · have hrt : rad t = 0 := by rw [← hvr,hv,norm_zero]
    refine ⟨(t,s2base),Subtype.ext ?_⟩
    change pack (lat t) (rad t • s2base.val) = w.val
    rw [ht,hrt,zero_smul,← hv]
    exact pack_split _
  · refine ⟨(t, unitDirection v hv), Subtype.ext ?_⟩
    change pack (lat t) (rad t • (‖v‖⁻¹ • v)) = w.val
    rw [ht,← hvr,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
    exact pack_split _

theorem suspend_fibre (p q : I × S) (h : suspend p = suspend q) :
    p = q ∨ (p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1)) := by
  have he := congrArg Subtype.val h
  have hr := congrArg (fun w : E4 => w 0) he
  change lat p.1 = lat q.1 at hr
  have ht : p.1 = q.1 := by
    apply Subtype.ext
    unfold lat at hr
    linarith
  by_cases h0 : rad p.1 = 0
  · exact Or.inr ⟨ht,(rad_end _).mp h0⟩
  · have hv := congrArg tail3 he
    change tail3 (pack (lat p.1) (rad p.1 • p.2.val)) =
      tail3 (pack (lat q.1) (rad q.1 • q.2.val)) at hv
    have hs (r : ℝ) (x : E3) : tail3 (pack r x) = x := rfl
    simp only [hs, ← ht] at hv
    exact Or.inl (Prod.ext ht (Subtype.ext ((smul_right_injective E3 h0) hv)))

def vector4 (a b c d : ℝ) : E4 := WithLp.toLp 2 ![a,b,c,d]

theorem vector4_cont {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => vector4 (a x) (b x) (c x) (d x)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> (first | exact ha | exact hb | exact hc | exact hd))

def firstFour (m : Mat) : E4 :=
  vector4 (m 0 0).re (m 0 0).im (m 1 0).re (m 1 0).im

theorem firstFour_cont : Continuous firstFour := by
  have c (i : Fin 2) : Continuous (fun m : Mat => m i 0) :=
    (continuous_apply 0).comp (continuous_apply i)
  exact vector4_cont (Complex.continuous_re.comp (c 0)) (Complex.continuous_im.comp (c 0))
    (Complex.continuous_re.comp (c 1)) (Complex.continuous_im.comp (c 1))

theorem firstFour_ne (m : Mat) (h : IsUnit m) : firstFour m ≠ 0 := by
  intro h0
  have at0 := congrArg (fun w : E4 => w 0) h0
  have at1 := congrArg (fun w : E4 => w 1) h0
  have at2 := congrArg (fun w : E4 => w 2) h0
  have at3 := congrArg (fun w : E4 => w 3) h0
  have h00 : m 0 0 = 0 := Complex.ext at0 at1
  have h10 : m 1 0 = 0 := Complex.ext at2 at3
  have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)
  exact hdet (by simp [Matrix.det_fin_two,h00,h10])

def makeMatrix (w : E4) : Mat :=
  let a : ℂ := ⟨w 0,w 1⟩
  let b : ℂ := ⟨w 2,w 3⟩
  !![a,-star b;b,star a]

theorem makeMatrix_cont : Continuous makeMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have coord (i : Fin 4) : Continuous (fun w : E4 => w i) := PiLp.continuous_apply 2 _ i
  have ca : Continuous (fun w : E4 => (⟨w 0,w 1⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((coord 0).prodMk (coord 1))
  have cb : Continuous (fun w : E4 => (⟨w 2,w 3⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((coord 2).prodMk (coord 3))
  fin_cases i <;> fin_cases j <;> (first | exact ca | exact cb | exact ca.star | exact cb.star.neg)

theorem first_make (w : E4) : firstFour (makeMatrix w) = w := by
  ext i
  fin_cases i <;> rfl

theorem makeMatrix_det_sphere (w : S3) : (makeMatrix w.val).det = 1 := by
  have h := sphere_norm w
  have hsum : (w.val 0)^2 + (w.val 1)^2 + (w.val 2)^2 + (w.val 3)^2 = 1 := by
    have hs := EuclideanSpace.norm_sq_eq w.val
    simp only [h, one_pow, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hs
    linarith
  apply Complex.ext <;> simp [makeMatrix, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im,
    Complex.star_def] <;> nlinarith

theorem makeMatrix_pole (p : I × S) (ht : p.1 = 0 ∨ p.1 = 1) :
    isDiag (makeMatrix (suspend p).val) := by
  have hr := (rad_end _).mpr ht
  change isDiag (makeMatrix (pack _ (rad p.1 • p.2.val)))
  rw [hr,zero_smul]
  have h2 : pack (lat p.1) 0 2 = 0 := rfl
  have h3 : pack (lat p.1) 0 3 = 0 := rfl
  intro i j hij
  fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
    simp [makeMatrix, h2, h3, Complex.ext_iff]

def suspensionFamily : C(S, AEnd) :=
  let g (x : S) (t : I) := makeMatrix (suspend (t,x)).val
  have hc : Continuous (Function.uncurry g) :=
    makeMatrix_cont.comp ((suspend_cont.comp continuous_swap).subtype_val)
  have he (x : S) (t : I) (ht : t=0 ∨ t=1) : isDiag (g x t) := makeMatrix_pole (t,x) ht
  ⟨endCurry g hc he,endCurry_continuous g hc he⟩

theorem suspensionUnit : IsUnit suspensionFamily := by
  apply (unit_iff_pointwise _).mpr
  intro x
  apply (end_unit_iff _).mpr
  intro t
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  change IsUnit (makeMatrix (suspend (t,x)).val).det
  rw [makeMatrix_det_sphere]
  exact isUnit_one

end
end OMA.Mo222417

namespace OMA.Mo222417
open Topology unitInterval
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

def pole : E4 := EuclideanSpace.single 3 1

@[simp] theorem pole_norm : ‖pole‖ = 1 := by simp [pole]
@[simp] theorem pole_last : pole 3 = 1 := by simp [pole]

def pinched (w : S3) : E4 := (2 * max (w.val 3) 0) • w.val - pole

theorem pinched_norm (w : S3) : ‖pinched w‖ = 1 := by
  by_cases hw : w.val 3 ≤ 0
  · simp [pinched,max_eq_right hw]
  · have hpos : 0 ≤ w.val 3 := (lt_of_not_ge hw).le
    have hc := norm_sub_sq_real ((2*w.val 3) • w.val) pole
    have hinner : @inner ℝ E4 _ w.val pole = w.val 3 := by
      simp [pole,EuclideanSpace.inner_single_right]
    rw [real_inner_smul_left, hinner, norm_smul, sphere_norm, pole_norm,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one] at hc
    simp only [pinched,max_eq_left hpos]
    nlinarith [norm_nonneg ((2*w.val 3) • w.val - pole)]

def pinch (w : S3) : S3 :=
  ⟨pinched w, by rw [Metric.mem_sphere,dist_zero_right,pinched_norm]⟩

theorem pinch_cont : Continuous pinch := by
  have hh : Continuous (fun w : S3 => w.val 3) :=
    (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val
  have h : Continuous pinched :=
    ((continuous_const.mul (hh.max continuous_const)).smul continuous_subtype_val).sub continuous_const
  exact h.subtype_mk _

def south : S3 := ⟨-pole, by simp [Metric.mem_sphere,dist_zero_right]⟩

theorem pinch_at_equator (w : S3) (hz : w.val 3 = 0) : pinch w = south := by
  apply Subtype.ext
  change pinched w = -pole
  simp [pinched,hz]

theorem pinch_not_antipode (w : S3) : w.val ≠ -pinched w := by
  intro h
  let a := max (w.val 3) 0
  have ha₀ : 0 ≤ a := le_max_right _ _
  have hn : pinched w = -w.val := by rw [h, neg_neg]
  have hline : (2*a+1) • w.val = pole := by
    calc
      _ = (2*a) • w.val + w.val := by rw [add_smul,one_smul]
      _ = pinched w + w.val + pole := by unfold pinched; dsimp [a]; abel
      _ = _ := by rw [hn,neg_add_cancel,zero_add]
  have he := congrArg norm hline
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), sphere_norm, mul_one, pole_norm] at he
  rw [he,one_smul] at hline
  have h3 := congrArg (fun x : E4 => x 3) hline
  simp only [pole_last] at h3
  simp [a,h3] at he

theorem interp_nonzero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : UnitSphere Y) (hab : a.val ≠ -b.val) (s : I) :
    (1-s.val) • a.val + s.val • b.val ≠ 0 := by
  intro h
  have he : (1-s.val) • a.val = -(s.val • b.val) := eq_neg_iff_add_eq_zero.mpr h
  have hn := congrArg norm he
  rw [norm_smul,norm_neg,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr s.property.2),abs_of_nonneg s.property.1,
    sphere_norm a,sphere_norm b,mul_one,mul_one] at hn
  rw [hn,← smul_neg] at he
  exact hab ((smul_right_injective Y (show s.val ≠ 0 by linarith)) he)

def pinchHom : (ContinuousMap.id S3).Homotopy (⟨pinch,pinch_cont⟩ : C(S3,S3)) := by
  let linear (p : I × S3) := (1-p.1.val) • p.2.val + p.1.val • (pinch p.2).val
  have hh : Continuous linear := by
    have hs : Continuous (fun p : I × S3 => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).smul (continuous_subtype_val.comp continuous_snd)).add
      (hs.smul ((pinch_cont.comp continuous_snd).subtype_val))
  have hz (p : I × S3) : linear p ≠ 0 :=
    interp_nonzero p.2 (pinch p.2) (pinch_not_antipode p.2) p.1
  refine ⟨⟨fun p => unitDirection (linear p) (hz p),direction_cont hh hz⟩, ?_, ?_⟩
  · intro w
    have h0 : linear (0,w) = w.val := by simp [linear]
    apply Subtype.ext
    change ‖linear (0,w)‖⁻¹ • linear (0,w) = w.val
    rw [h0,sphere_norm,inv_one,one_smul]
  · intro w
    have h1 : linear (1,w) = (pinch w).val := by simp [linear]
    apply Subtype.ext
    change ‖linear (1,w)‖⁻¹ • linear (1,w) = (pinch w).val
    rw [h1,sphere_norm,inv_one,one_smul]

theorem dir_diag_equator (m : Mat) (hm : IsUnit m) (hd : isDiag m) :
    (unitDirection (firstFour m) (firstFour_ne m hm)).val 3 = 0 := by
  have h10 := hd 1 0 (by decide)
  change (‖firstFour m‖⁻¹ • firstFour m : E4) 3 = 0
  rw [PiLp.smul_apply]
  change ‖firstFour m‖⁻¹ * (m 1 0).im = 0
  simp [h10]

theorem sphere_units_disconnected : ¬ IsConnected {f : C(S,AEnd) | IsUnit f} := by
  intro hc
  obtain ⟨path,hpath⟩ := (units_path_connected (C(S,AEnd)) hc).joinedIn suspensionFamily suspensionUnit 1 isUnit_one
  let M (p : I × (I × S)) : Mat := ((path p.1) p.2.2).val p.2.1
  have hM : Continuous M := by
    have ev : Continuous (fun p : I × (I × S) => (path p.1) p.2.2) :=
      continuous_eval.comp
        ((path.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    exact continuous_eval.comp ((continuous_subtype_val.comp ev).prodMk (continuous_fst.comp continuous_snd))
  have hu (p : I × (I × S)) : IsUnit (M p) :=
    (end_unit_iff _).mp (unit_pointwise _ (hpath p.1) p.2.2) p.2.1
  let H (p : I × (I × S)) := pinch (unitDirection (firstFour (M p)) (firstFour_ne _ (hu p)))
  have hH : Continuous H :=
    pinch_cont.comp (direction_cont (firstFour_cont.comp hM) (fun p => firstFour_ne _ (hu p)))
  let q (p : I × (I × S)) := (p.1,suspend p.2)
  have cq : Continuous q := continuous_fst.prodMk (suspend_cont.comp continuous_snd)
  have sq : Function.Surjective q := by
    rintro ⟨s,w⟩
    obtain ⟨p,hp⟩ := suspend_surj w
    exact ⟨(s,p),Prod.ext rfl hp⟩
  have cap (s t : I) (x : S) (ht : t=0 ∨ t=1) : H (s,t,x) = south := by
    apply pinch_at_equator
    exact dir_diag_equator (M (s,t,x)) (hu (s,t,x)) (((path s) x).property t ht)
  obtain ⟨F,hF⟩ := descend_compact cq sq hH (by
    rintro ⟨s,p⟩ ⟨s',p'⟩ he
    have hs : s=s' := congrArg Prod.fst he
    have hp : suspend p = suspend p' := congrArg Prod.snd he
    subst s'
    rcases suspend_fibre p p' hp with rfl | ⟨hr,ht⟩
    · rfl
    · calc
        H (s,p) = south := cap s p.1 p.2 ht
        _ = H (s,p') := (cap s p'.1 p'.2 (hr ▸ ht)).symm)
  let base : S3 := pinch (unitDirection (firstFour 1) (firstFour_ne 1 isUnit_one))
  have at0 (w : S3) : F (0,w) = pinch w := by
    obtain ⟨p,rfl⟩ := suspend_surj w
    have e := hF ((0 : I),p)
    change F (0,suspend p) = H (0,p) at e
    rw [e]
    have hm : firstFour (M (0,p)) = (suspend p).val := by
      dsimp only [M]
      rw [path.source]
      exact first_make _
    apply congrArg pinch
    apply Subtype.ext
    change ‖firstFour (M (0,p))‖⁻¹ • firstFour (M (0,p)) = (suspend p).val
    rw [hm,sphere_norm,inv_one,one_smul]
  have at1 (w : S3) : F (1,w) = base := by
    obtain ⟨p,rfl⟩ := suspend_surj w
    have e := hF ((1 : I),p)
    change F (1,suspend p) = H (1,p) at e
    rw [e]
    have hm : M (1,p) = 1 := by dsimp only [M]; rw [path.target]; rfl
    apply congrArg pinch
    apply Subtype.ext
    change ‖firstFour (M (1,p))‖⁻¹ • firstFour (M (1,p)) = ‖firstFour 1‖⁻¹ • firstFour 1
    rw [hm]
  let K : (⟨pinch,pinch_cont⟩ : C(S3,S3)).Homotopy (ContinuousMap.const S3 base) :=
    ⟨F,at0,at1⟩
  let c := pinchHom.trans K
  exact sphere_cannot_contract c c.continuous base c.apply_zero c.apply_one

end
end OMA.Mo222417

namespace OMA.Mo222417
open Topology
open scoped Matrix.Norms.L2Operator

universe v

noncomputable instance liftedStar (B : Type*) [CStarAlgebra B] : StarRing (ULift.{v} B) where
  star a := ⟨star a.down⟩
  star_involutive a := ULift.ext _ _ (star_star a.down)
  star_mul a b := ULift.ext _ _ (star_mul a.down b.down)
  star_add a b := ULift.ext _ _ (star_add a.down b.down)

noncomputable instance liftedCStarRing (B : Type*) [CStarAlgebra B] : CStarRing (ULift.{v} B) where
  norm_mul_self_le a := by
    change ‖a.down‖ * ‖a.down‖ ≤ ‖star a.down * a.down‖
    exact CStarRing.norm_mul_self_le a.down

noncomputable instance liftedStarModule (B : Type*) [CStarAlgebra B] : StarModule ℂ (ULift.{v} B) where
  star_smul c a := ULift.ext _ _ (star_smul c a.down)

noncomputable instance endpointLiftCStar (B : Type*) [CStarAlgebra B] : CStarAlgebra (ULift.{v} B) where
  toNormedRing := ULift.normedRing
  toStarRing := liftedStar B
  toCompleteSpace := inferInstance
  toCStarRing := liftedCStarRing B
  toNormedAlgebra := inferInstance
  toStarModule := liftedStarModule B

theorem lifted_endpoint_connected : IsConnected {a : ULift.{v} AEnd | IsUnit a} := by
  let e : ULift.{v} AEnd ≃+* AEnd := ULift.ringEquiv
  have he : e.symm '' {a : AEnd | IsUnit a} = {a : ULift.{v} AEnd | IsUnit a} := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact IsUnit.map e.symm.toMonoidHom hb
    · intro ha
      exact ⟨e a,IsUnit.map e.toMonoidHom ha,e.symm_apply_apply a⟩
  rw [← he]
  exact endpoint_connected.image e.symm continuous_uliftUp.continuousOn

theorem lifted_sphere_units_disconnected :
    ¬ IsConnected {f : C(S, ULift.{v} AEnd) | IsUnit f} := by
  intro hc
  let down : C(ULift.{v} AEnd,AEnd) := ⟨ULift.down,continuous_uliftDown⟩
  let up : C(AEnd,ULift.{v} AEnd) := ⟨ULift.up,continuous_uliftUp⟩
  let downHom : C(S,ULift.{v} AEnd) →* C(S,AEnd) :=
    { toFun := down.comp, map_mul' := fun _ _ => rfl, map_one' := rfl }
  let upHom : C(S,AEnd) →* C(S,ULift.{v} AEnd) :=
    { toFun := up.comp, map_mul' := fun _ _ => rfl, map_one' := rfl }
  have he : down.comp '' {f : C(S,ULift.{v} AEnd) | IsUnit f} = {f : C(S,AEnd) | IsUnit f} := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact IsUnit.map downHom hg
    · intro hf
      exact ⟨up.comp f,IsUnit.map upHom hf,by ext x : 1; rfl⟩
  apply sphere_units_disconnected
  rw [← he]
  exact hc.image down.comp (ContinuousMap.continuous_postcomp down).continuousOn

end OMA.Mo222417

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222417.main) := by
  intro h
  have hh := h (ULift OMA.Mo222417.AEnd)
  exact OMA.Mo222417.lifted_sphere_units_disconnected
    (hh.mpr OMA.Mo222417.lifted_endpoint_connected)
