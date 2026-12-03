import OMAStatements.S_mo_263439

noncomputable section

open scoped NNReal Matrix
open Filter Set Topology
open UniformSpace.Completion
open MvPolynomial (coeff X C)
open OMA.S_mo_263439

namespace Mo263439

abbrev K := Padic 2
def P (s : Type) := MvPolynomial s K

def gauss {s : Type} (f : MvPolynomial s K) : ℝ≥0 :=
  f.support.sup fun e => ‖coeff e f‖₊

lemma coeff_le {s : Type} (f : MvPolynomial s K) (e : s →₀ ℕ) : ‖coeff e f‖₊ ≤ gauss f := by
  classical
  by_cases h : coeff e f = 0
  · simp [h]
  · exact Finset.le_sup (s := f.support) (f := fun e => ‖coeff e f‖₊)
      (MvPolynomial.mem_support_iff.mpr h)

lemma gauss_le {s : Type} (f : MvPolynomial s K) {r : ℝ≥0}
    (h : ∀ e, ‖coeff e f‖₊ ≤ r) : gauss f ≤ r :=
  Finset.sup_le fun e _ => h e

lemma strong_triangle (a b : K) : ‖a + b‖₊ ≤ max ‖a‖₊ ‖b‖₊ :=
  IsUltrametricDist.norm_add_le_max a b

lemma sum_norm_le {ι : Type} (s : Finset ι) (f : ι → K) (r : ℝ≥0)
    (h : ∀ i ∈ s, ‖f i‖₊ ≤ r) : ‖∑ i ∈ s, f i‖₊ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (strong_triangle _ _).trans (max_le
      (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def gaussRingNorm (s : Type) : RingNorm (MvPolynomial s K) where
  toFun f := gauss f
  map_zero' := by simp [gauss]
  add_le' f g := by
    change ((gauss (f + g) : ℝ≥0) : ℝ) ≤ ((gauss f : ℝ≥0) : ℝ) + gauss g
    exact_mod_cast (gauss_le _ fun e => by
      rw [MvPolynomial.coeff_add]
      exact (nnnorm_add_le _ _).trans (add_le_add (coeff_le _ _) (coeff_le _ _)))
  neg' f := by
    have h (g : MvPolynomial s K) : gauss (-g) ≤ gauss g :=
      gauss_le _ fun e => by rw [MvPolynomial.coeff_neg, nnnorm_neg]; exact coeff_le _ _
    exact congrArg NNReal.toReal (le_antisymm (h f) (by simpa only [neg_neg] using h (-f)))
  mul_le' f g := by
    classical
    change ((gauss (f * g) : ℝ≥0) : ℝ) ≤ ((gauss f : ℝ≥0) : ℝ) * gauss g
    exact_mod_cast (gauss_le _ fun e => by
      rw [MvPolynomial.coeff_mul]
      exact sum_norm_le _ _ _ fun i _ => by
        rw [nnnorm_mul]
        exact mul_le_mul' (coeff_le _ _) (coeff_le _ _))
  eq_zero_of_map_eq_zero' f hf := by
    have hz : gauss f = 0 := by exact_mod_cast hf
    ext e
    simpa [hz] using coeff_le f e

abbrev normedPolynomial (s : Type) : NormedCommRing (MvPolynomial s K) where
  __ := (gaussRingNorm s).toNormedRing
  mul_comm := mul_comm

instance (s : Type) : NormedCommRing (P s) := normedPolynomial s

instance (s : Type) : Algebra K (P s) :=
  (inferInstance : Algebra K (MvPolynomial s K))

lemma nnnorm_poly {s : Type} (f : P s) : ‖f‖₊ = gauss f := rfl

instance (s : Type) : NormedAlgebra K (P s) where
  toAlgebra := (inferInstance : Algebra K (P s))
  norm_smul_le r f := by
    change (↑(gauss (r • f)) : ℝ) ≤ ‖r‖ * ↑(gauss f)
    have h : gauss (r • (show MvPolynomial s K from f)) ≤ ‖r‖₊ * gauss f :=
      gauss_le _ fun e => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul, nnnorm_mul]
        exact mul_le_mul' le_rfl (coeff_le _ _)
    exact_mod_cast h

abbrev Tate (s : Type) := UniformSpace.Completion (P s)

def incl (s : Type) : P s →ₐ[K] Tate s :=
  { UniformSpace.Completion.coeRingHom with
    commutes' := fun _ => rfl }

lemma incl_dense (s : Type) : DenseRange (incl s) :=
  UniformSpace.Completion.denseRange_coe

lemma incl_norm {s : Type} (f : P s) : ‖incl s f‖₊ = gauss f :=
  Subtype.ext (UniformSpace.Completion.norm_coe f)


lemma continuous_incl (s : Type) : Continuous (incl s) :=
  UniformSpace.Completion.continuous_coe _

lemma gauss_ultra {s : Type} (f g : MvPolynomial s K) :
    gauss (f + g) ≤ max (gauss f) (gauss g) :=
  gauss_le _ fun e => by
    rw [MvPolynomial.coeff_add]
    exact (strong_triangle _ _).trans (max_le_max (coeff_le _ _) (coeff_le _ _))

lemma tate_ultra {s : Type} (a b : Tate s) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  induction a, b using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (continuous_norm.comp (continuous_fst.add continuous_snd))
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  | ih f g =>
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    have h := gauss_ultra (show MvPolynomial s K from f) (show MvPolynomial s K from g)
    exact_mod_cast h

lemma contractive_continuous {s : Type} {B : Type} [SeminormedCommRing B]
    [Algebra K B] (f : P s →ₐ[K] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) : Continuous f := by
  suffices h : LipschitzWith 1 f from h.continuous
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro a b
  simpa only [NNReal.coe_one, one_mul, map_sub] using hf (a - b)

def extensionAlg {s : Type} {B : Type} [NormedCommRing B] [CompleteSpace B]
    [Algebra K B] (f : P s →ₐ[K] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) :
    Tate s →ₐ[K] B :=
  { UniformSpace.Completion.extensionHom f.toRingHom (contractive_continuous f hf) with
    commutes' := fun r => by
      rw [UniformSpace.Completion.algebraMap_def]
      exact (UniformSpace.Completion.extensionHom_coe f.toRingHom
        (contractive_continuous f hf) _).trans (f.commutes r) }

@[simp] lemma extensionAlg_incl {s : Type} {B : Type} [NormedCommRing B] [CompleteSpace B]
    [Algebra K B] (f : P s →ₐ[K] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) (a : P s) :
    extensionAlg f hf (incl s a) = f a :=
  UniformSpace.Completion.extensionHom_coe f.toRingHom (contractive_continuous f hf) a

lemma extensionAlg_continuous {s : Type} {B : Type} [NormedCommRing B] [CompleteSpace B]
    [Algebra K B] (f : P s →ₐ[K] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) :
    Continuous (extensionAlg f hf) :=
  UniformSpace.Completion.continuous_extension

def polyConst (s : Type) : P s →ₐ[K] K :=
  { MvPolynomial.constantCoeff with
    commutes' := MvPolynomial.constantCoeff_C s }

def origin (s : Type) : Tate s →ₐ[K] K :=
  extensionAlg (polyConst s) fun f =>
    NNReal.coe_le_coe.mpr (coeff_le f 0)

lemma origin_continuous (s : Type) : Continuous (origin s) :=
  extensionAlg_continuous _ _

@[simp] lemma origin_incl {s : Type} (f : P s) :
    origin s (incl s f) = coeff 0 f :=
  extensionAlg_incl _ _ _

def coeffT {s : Type} (e : s →₀ ℕ) (a : Tate s) : K :=
  UniformSpace.Completion.extension (fun f : P s => coeff e f) a

lemma coeffT_continuous {s : Type} (e : s →₀ ℕ) : Continuous (coeffT e) :=
  UniformSpace.Completion.continuous_extension

@[simp] lemma coeffT_incl {s : Type} (e : s →₀ ℕ) (f : P s) :
    coeffT e (incl s f) = coeff e f := by
  change UniformSpace.Completion.extension (fun f : P s => coeff e f) (↑f : Tate s) = coeff e f
  apply UniformSpace.Completion.extension_coe
  suffices h : LipschitzWith 1 (fun f : P s => coeff e f) from h.uniformContinuous
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro a b
  let a' : MvPolynomial s K := a
  let b' : MvPolynomial s K := b
  have h := NNReal.coe_le_coe.mpr (coeff_le (a' - b') e)
  rw [MvPolynomial.coeff_sub] at h
  simp only [NNReal.coe_one, one_mul]
  exact h

lemma coeffT_le {s : Type} (e : s →₀ ℕ) (a : Tate s) : ‖coeffT e a‖ ≤ ‖a‖ := by
  refine (incl_dense s).induction_on a
    (isClosed_le (continuous_norm.comp (coeffT_continuous e)) continuous_norm) ?_
  intro f
  have hf := congrArg NNReal.toReal (incl_norm f)
  change ‖incl s f‖ = (gauss f : ℝ) at hf
  rw [coeffT_incl, hf]
  exact NNReal.coe_le_coe.mpr (coeff_le f e)

def normedX {s : Type} (i : s) : P s := X i

def coord {s : Type} (i : s) : Tate s := incl s (normedX i)

lemma coeffT_shift {s : Type} (i : s) (n : ℕ) (a : Tate s) :
    coeffT (Finsupp.single i n) (coord i ^ n * a) = origin s a := by
  refine (incl_dense s).induction_on a
    (isClosed_eq ((coeffT_continuous _).comp (continuous_const.mul continuous_id))
      (origin_continuous s)) ?_
  intro f
  let x : P s := X i
  change coeffT (Finsupp.single i n) (incl s x ^ n * incl s f) = origin s (incl s f)
  rw [← map_pow, ← map_mul, coeffT_incl, origin_incl]
  change coeff (Finsupp.single i n) ((X i : MvPolynomial s K) ^ n * (show MvPolynomial s K from f)) = coeff 0 f
  rw [MvPolynomial.X_pow_eq_monomial]
  simpa only [add_zero, one_mul] using
    (MvPolynomial.coeff_monomial_mul 0 (Finsupp.single i n) (1 : K) f)

abbrev V := Fin 2
abbrev T := Tate V

lemma rename_gauss_le {s t : Type} (f : s → t) (hf : Function.Injective f)
    (a : MvPolynomial s K) : gauss (MvPolynomial.rename f a) ≤ gauss a := by
  classical
  apply Finset.sup_le
  intro e he
  rw [MvPolynomial.support_rename_of_injective hf] at he
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact coeff_le _ _

def axis (i : V) : Unit → V := fun _ => i

lemma axis_injective (i : V) : Function.Injective (axis i) := by
  intro a b _
  exact Subsingleton.elim a b

def polyBranch (i : V) : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
  (MvPolynomial.rename (axis i)).comp (MvPolynomial.killCompl (axis_injective i))

lemma polyBranch_gauss_le (i : V) (f : MvPolynomial V K) :
    gauss (polyBranch i f) ≤ gauss f := by
  apply (rename_gauss_le _ (axis_injective i) _).trans
  apply gauss_le
  intro e
  change ‖coeff e (MvPolynomial.killCompl (axis_injective i) f)‖₊ ≤ gauss f
  rw [MvPolynomial.coeff_killCompl (axis_injective i)]
  exact coeff_le _ _

lemma polyBranch_X_same (i : V) : polyBranch i (X i) = X i := by
  have h := MvPolynomial.killCompl_rename_app (axis_injective i) (X () : MvPolynomial Unit K)
  rw [MvPolynomial.rename_X] at h
  change MvPolynomial.rename (axis i) (MvPolynomial.killCompl (axis_injective i) (X i)) = X i
  change MvPolynomial.rename (axis i) (MvPolynomial.killCompl (axis_injective i) (X (axis i ()))) = X (axis i ())
  rw [h, MvPolynomial.rename_X]

lemma polyBranch_X_ne {i j : V} (h : j ≠ i) : polyBranch i (X j) = 0 := by
  have hn : j ∉ Set.range (axis i) := by simpa [axis] using Ne.symm h
  unfold polyBranch
  rw [AlgHom.comp_apply, MvPolynomial.killCompl, MvPolynomial.aeval_X, dif_neg hn, map_zero]

def polyBranchNormed (i : V) : P V →ₐ[K] P V := polyBranch i

def inclBranch (i : V) : P V →ₐ[K] T :=
  (incl V).comp (polyBranchNormed i)

def branch (i : V) : T →ₐ[K] T :=
  extensionAlg (inclBranch i) fun f => by
    change ‖incl V (polyBranchNormed i f)‖ ≤ ‖f‖
    exact_mod_cast (show ‖incl V (polyBranchNormed i f)‖₊ ≤ ‖f‖₊ by
      rw [incl_norm, nnnorm_poly]
      exact polyBranch_gauss_le i f)

lemma branch_continuous (i : V) : Continuous (branch i) :=
  extensionAlg_continuous _ _

@[simp] lemma branch_incl (i : V) (f : P V) :
    branch i (incl V f) = incl V (polyBranchNormed i f) :=
  extensionAlg_incl _ _ _

@[simp] lemma branch_coord_same (i : V) : branch i (coord i) = coord i := by
  rw [coord, branch_incl]
  exact congrArg (incl V) (polyBranch_X_same i)

lemma branch_coord_ne {i j : V} (h : j ≠ i) : branch i (coord j) = 0 := by
  rw [coord, branch_incl]
  exact (congrArg (incl V) (polyBranch_X_ne h)).trans (map_zero _)

lemma branch_branch_same (i : V) (a : T) : branch i (branch i a) = branch i a := by
  refine (incl_dense V).induction_on a (isClosed_eq
    ((branch_continuous i).comp (branch_continuous i)) (branch_continuous i)) ?_
  intro f
  simp only [branch_incl]
  have h : (polyBranch i).comp (polyBranch i) = polyBranch i := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst j
      simp only [AlgHom.comp_apply, polyBranch_X_same]
    · simp [hj, polyBranch_X_ne]
  exact congrArg (incl V) (DFunLike.congr_fun h f)

lemma branch_branch_ne {i j : V} (h : j ≠ i) (a : T) :
    branch i (branch j a) = algebraMap K T (origin V a) := by
  have hc : Continuous (algebraMap K T) := by fun_prop
  refine (incl_dense V).induction_on a (isClosed_eq
    ((branch_continuous i).comp (branch_continuous j)) (hc.comp (origin_continuous V))) ?_
  intro f
  let c : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
    (Algebra.ofId K (MvPolynomial V K)).comp (show MvPolynomial V K →ₐ[K] K from polyConst V)
  have he : (polyBranch i).comp (polyBranch j) = c := by
    apply MvPolynomial.algHom_ext
    intro l
    have hc' : c (X l) = 0 := by
      change C (MvPolynomial.constantCoeff (X l)) = 0
      rw [MvPolynomial.constantCoeff_X, map_zero]
    rw [hc', AlgHom.comp_apply]
    by_cases hl : l = j
    · subst l
      rw [polyBranch_X_same, polyBranch_X_ne h]
    · rw [polyBranch_X_ne hl, map_zero]
  simp only [branch_incl, origin_incl]
  exact (congrArg (incl V) (DFunLike.congr_fun he f)).trans ((incl V).commutes (coeff 0 f))

lemma branch_commute (a : T) : branch 0 (branch 1 a) = branch 1 (branch 0 a) := by
  rw [branch_branch_ne (by decide : (1 : V) ≠ 0), branch_branch_ne (by decide : (0 : V) ≠ 1)]

lemma origin_branch (i : V) (a : T) : origin V (branch i a) = origin V a := by
  refine (incl_dense V).induction_on a (isClosed_eq
    ((origin_continuous V).comp (branch_continuous i)) (origin_continuous V)) ?_
  intro f
  have h : (show MvPolynomial V K →ₐ[K] K from polyConst V).comp (polyBranch i) = polyConst V := by
    apply MvPolynomial.algHom_ext
    intro j
    change MvPolynomial.constantCoeff (polyBranch i (X j)) = MvPolynomial.constantCoeff (X j)
    by_cases hj : j = i
    · subst j
      rw [polyBranch_X_same]
    · rw [polyBranch_X_ne hj, map_zero, MvPolynomial.constantCoeff_X]
  simp only [branch_incl, origin_incl]
  exact DFunLike.congr_fun h f

def paired : T →ₐ[K] T × T := (branch 0).prod (branch 1)

abbrev A := ↥paired.range

def quotient : T →ₐ[K] A := paired.rangeRestrict

def first : A →ₐ[K] T := (AlgHom.fst K T T).comp paired.range.val
def second : A →ₐ[K] T := (AlgHom.snd K T T).comp paired.range.val

lemma first_continuous : Continuous first := continuous_fst.comp continuous_subtype_val
lemma second_continuous : Continuous second := continuous_snd.comp continuous_subtype_val

@[simp] lemma first_quotient (a : T) : first (quotient a) = branch 0 a := rfl
@[simp] lemma second_quotient (a : T) : second (quotient a) = branch 1 a := rfl

lemma quotient_continuous : Continuous quotient :=
  ((branch_continuous 0).prodMk (branch_continuous 1)).subtype_mk _

lemma quotient_surj : Function.Surjective quotient := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

def sectionMap (a : A) : T := first a + second a - branch 0 (second a)

lemma section_continuous : Continuous sectionMap :=
  (first_continuous.add second_continuous).sub ((branch_continuous 0).comp second_continuous)

lemma section_right : Function.RightInverse sectionMap quotient := by
  intro a
  obtain ⟨a, rfl⟩ := quotient_surj a
  apply Subtype.ext
  apply Prod.ext
  · change first (quotient (sectionMap (quotient a))) = first (quotient a)
    simp [sectionMap, branch_branch_same]
  · change second (quotient (sectionMap (quotient a))) = second (quotient a)
    simp only [sectionMap, first_quotient, second_quotient, map_sub, map_add,
      branch_branch_same, ← branch_commute a]
    rw [show branch 1 (branch 0 (branch 1 a)) = branch 0 (branch 1 a) by
      rw [← branch_commute (branch 1 a), branch_branch_same]]
    abel

lemma quotient_topological : IsQuotientMap quotient := by
  refine ⟨⟨le_antisymm ?_ (continuous_iff_coinduced_le.mp quotient_continuous)⟩, quotient_surj⟩
  intro U hU
  change IsOpen (quotient ⁻¹' U) at hU
  have h := hU.preimage section_continuous
  have hs : sectionMap ⁻¹' (quotient ⁻¹' U) = U := by
    ext x
    change quotient (sectionMap x) ∈ U ↔ x ∈ U
    rw [section_right x]
  rwa [hs] at h

lemma presentation : HasAffinoidPresentation K A :=
  ⟨2, T, inferInstance, inferInstance, inferInstance, incl V, quotient,
    incl_dense V, incl_norm, quotient_topological⟩

lemma origins_agree (a : A) : origin V (first a) = origin V (second a) := by
  obtain ⟨a, rfl⟩ := quotient_surj a
  simp [origin_branch]

lemma tate_ultra_nn (a b : T) : ‖a + b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := by
  exact_mod_cast tate_ultra a b

lemma tate_sum_norm_le {ι : Type} (s : Finset ι) (f : ι → T) (r : ℝ≥0)
    (h : ∀ i ∈ s, ‖f i‖₊ ≤ r) : ‖∑ i ∈ s, f i‖₊ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (tate_ultra_nn _ _).trans (max_le
      (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma tate_nnnorm_one_le : ‖(1 : T)‖₊ ≤ 1 := by
  rw [← map_one (incl V), incl_norm]
  apply gauss_le
  intro e
  change ‖coeff e (C (1 : K))‖₊ ≤ 1
  rw [MvPolynomial.coeff_C]
  split <;> simp

lemma tate_nat_norm (n : ℕ) : ‖(n : T)‖₊ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (tate_ultra_nn _ _).trans (max_le ih tate_nnnorm_one_le)

lemma bounded_image_powers (f : A →ₐ[K] T) (hf : Continuous f) {a : A}
    (ha : a ∈ powerBounded K A) : ∃ c : ℝ≥0, ∀ n : ℕ, ‖(f a)^n‖₊ ≤ c := by
  let L : A →L[K] T := ⟨f.toLinearMap, hf⟩
  have ha' : Bornology.IsVonNBounded K (Set.range fun n : ℕ => a^n) := ha
  have hb := (NormedSpace.isVonNBounded_iff K).mp (ha'.image L)
  obtain ⟨c, hc⟩ := hb.exists_norm_le
  use ⟨max c 0, le_max_right _ _⟩
  intro n
  apply NNReal.coe_le_coe.mp
  change ‖(f a)^n‖ ≤ max c 0
  apply le_trans _ (le_max_left _ _)
  rw [← map_pow f]
  exact hc _ ⟨a^n, ⟨n, rfl⟩, rfl⟩

lemma shift_origin_norm (i : V) {a c : T} (d : T) (hd : ‖d‖₊ ≤ 1)
    (h : a = d + coord i * c) (hb : ∃ C : ℝ≥0, ∀ n : ℕ, ‖a^n‖₊ ≤ C) :
    ‖origin V c‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hb
  have hd' : ∀ n : ℕ, ‖(-d)^n‖₊ ≤ 1 := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using tate_nnnorm_one_le
    | succ n ih =>
      rw [pow_succ]
      exact (nnnorm_mul_le _ _).trans
        ((mul_le_mul' ih (show ‖-d‖₊ ≤ 1 by simpa using hd)).trans (le_of_eq (one_mul 1)))
  have he : a + -d = coord i * c := by rw [h]; abel
  have hc : ∀ n : ℕ, ‖(coord i * c)^n‖₊ ≤ C := by
    intro n
    rw [← he, add_pow]
    apply tate_sum_norm_le
    intro j _
    apply (nnnorm_mul_le _ _).trans
    apply (mul_le_mul' ((nnnorm_mul_le _ _).trans (mul_le_mul' (hC j) (hd' (n-j))))
      (tate_nat_norm (n.choose j))).trans
    simp
  by_contra hn
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C : ℝ) (lt_of_not_ge hn)
  apply (not_lt_of_ge _ hn)
  rw [← norm_pow, ← map_pow, ← coeffT_shift i n (c^n)]
  apply (coeffT_le _ _).trans
  rw [← mul_pow]
  exact NNReal.coe_le_coe.mpr (hc n)

def aCoord (i : V) : A := quotient (coord i)

lemma coords_zero : aCoord 0 * aCoord 1 = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · change first (aCoord 0 * aCoord 1) = first 0
    simp [aCoord, branch_coord_ne (by decide : (1 : V) ≠ 0)]
  · change second (aCoord 0 * aCoord 1) = second 0
    simp [aCoord, branch_coord_ne (by decide : (0 : V) ≠ 1)]

def half : K := (2 : K)⁻¹

def upper (r : K) : A := algebraMap K A (r * half) * aCoord 0
def lower (r : K) : A := algebraMap K A (r * half) * aCoord 1

lemma upper_add (r s : K) : upper (r + s) = upper r + upper s := by
  simp [upper, add_mul]

lemma lower_add (r s : K) : lower (r + s) = lower r + lower s := by
  simp [lower, add_mul]

lemma upper_mul_lower (r s : K) : upper r * lower s = 0 := by
  unfold upper lower
  rw [mul_mul_mul_comm, coords_zero, mul_zero]

lemma lower_mul_upper (r s : K) : lower r * upper s = 0 := by
  rw [mul_comm, upper_mul_lower]

def groupMatrix (r s : K) : Matrix V V A := !![1, upper r; lower s, 1]

lemma groupMatrix_mul (r s t w : K) :
    groupMatrix r s * groupMatrix t w = groupMatrix (r + t) (s + w) := by
  unfold groupMatrix
  rw [Matrix.mul_fin_two, upper_add, lower_add]
  simp [upper_mul_lower, lower_mul_upper, add_comm]

lemma groupMatrix_zero : groupMatrix 0 0 = 1 := by
  simp [groupMatrix, upper, lower, Matrix.one_fin_two]

def unitAt (z : PadicInt 2 × PadicInt 2) : GL V A where
  val := groupMatrix z.1 z.2
  inv := groupMatrix (-(z.1 : K)) (-(z.2 : K))
  val_inv := by rw [groupMatrix_mul, add_neg_cancel, add_neg_cancel, groupMatrix_zero]
  inv_val := by rw [groupMatrix_mul, neg_add_cancel, neg_add_cancel, groupMatrix_zero]

lemma unitAt_zero : unitAt 0 = 1 := by
  apply Units.ext
  change groupMatrix ((0 : PadicInt 2) : K) ((0 : PadicInt 2) : K) = 1
  simp [groupMatrix_zero]

lemma unitAt_add (z w : PadicInt 2 × PadicInt 2) : unitAt (z + w) = unitAt z * unitAt w := by
  apply Units.ext
  change groupMatrix (↑(z.1 + w.1)) (↑(z.2 + w.2)) = groupMatrix z.1 z.2 * groupMatrix w.1 w.2
  rw [groupMatrix_mul, PadicInt.coe_add, PadicInt.coe_add]

lemma unitAt_neg (z : PadicInt 2 × PadicInt 2) : unitAt (-z) = (unitAt z)⁻¹ := by
  apply Units.ext
  change groupMatrix (↑(-z.1)) (↑(-z.2)) = groupMatrix (-(z.1 : K)) (-(z.2 : K))
  rw [PadicInt.coe_neg, PadicInt.coe_neg]

def L : Subgroup (GL V A) where
  carrier := Set.range unitAt
  one_mem' := ⟨0, unitAt_zero⟩
  mul_mem' := by rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩; exact ⟨z + w, unitAt_add z w⟩
  inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨-z, unitAt_neg z⟩

lemma algebraMap_A_continuous : Continuous (algebraMap K A) := by
  have he : (algebraMap K A : K → A) = quotient ∘ algebraMap K T :=
    funext fun r => (quotient.commutes r).symm
  rw [he]
  exact quotient_continuous.comp (by fun_prop)

lemma groupMatrix_continuous : Continuous (fun z : K × K => groupMatrix z.1 z.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hu : Continuous (fun r : K => upper r) :=
    (algebraMap_A_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
  have hl : Continuous (fun r : K => lower r) :=
    (algebraMap_A_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact hu.comp continuous_fst
  · exact hl.comp continuous_snd
  · exact continuous_const

lemma compact_L : IsCompact (L : Set (GL V A)) := by
  change IsCompact (Set.range unitAt)
  refine isCompact_range (f := unitAt) ((Units.continuous_iff (f := unitAt)).mpr ?_)
  let castPair : PadicInt 2 × PadicInt 2 → K × K := fun z => ((z.1 : K), (z.2 : K))
  let negPair : PadicInt 2 × PadicInt 2 → K × K := fun z => (-(z.1 : K), -(z.2 : K))
  let mat : K × K → Matrix V V A := fun z => groupMatrix z.1 z.2
  have hc : Continuous (fun z : PadicInt 2 => (z : K)) := continuous_subtype_val
  have h : Continuous castPair := (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  have hn : Continuous negPair := (hc.comp continuous_fst).neg.prodMk (hc.comp continuous_snd).neg
  have hm : Continuous mat := groupMatrix_continuous
  constructor
  · have he : (Units.val ∘ unitAt) = mat ∘ castPair := rfl
    rw [he]
    exact hm.comp h
  · have he : (fun z => ((unitAt z)⁻¹).val) = mat ∘ negPair := rfl
    rw [he]
    exact hm.comp hn

def component : V → A →ₐ[K] T := Fin.cases first (fun _ => second)

lemma component_continuous (i : V) : Continuous (component i) := by
  fin_cases i
  · exact first_continuous
  · exact second_continuous

lemma component_coord (i : V) : component i (aCoord i) = coord i := by
  fin_cases i
  · exact branch_coord_same 0
  · exact branch_coord_same 1

def commonOrigin : A →ₐ[K] K := (origin V).comp first

lemma component_origin (i : V) (a : A) : origin V (component i a) = commonOrigin a := by
  fin_cases i
  · rfl
  · exact (origins_agree a).symm

lemma map_matrix_smul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (M : Matrix V V R) : (a • M).map f = f a • M.map f := by
  ext i j
  change f (a * M i j) = f a * f (M i j)
  exact map_mul f _ _

lemma matrix_map_algebra {B : Type} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (E : Matrix V V K) :
    (E.map (algebraMap K A)).map f = E.map (algebraMap K B) := by
  ext i j
  exact f.commutes (E i j)

lemma conjugate_origin_bounds (i : V) (g l : GL V A) (E : Matrix V V K)
    (hl : l.val = 1 + aCoord i • E.map (algebraMap K A))
    (hb : ∀ a b, (g * l * g⁻¹).val a b ∈ powerBounded K A) (a b : V) :
    ‖((g.val.map commonOrigin) * E * (g.inv.map commonOrigin)) a b‖ ≤ 1 := by
  let f := component i
  let G := g.val.map f
  let H := g.inv.map f
  let D := G * E.map (algebraMap K T) * H
  have hh : G * H = 1 := by
    change g.val.map f * g.inv.map f = 1
    rw [← Matrix.map_mul, g.val_inv, Matrix.map_one _ (map_zero f) (map_one f)]
  have hl' : ((g * l * g⁻¹).val).map f = 1 + coord i • D := by
    change ((g.val * l.val) * g.inv).map f = _
    rw [hl, Matrix.map_mul, Matrix.map_mul, Matrix.map_add _ (map_add f),
      Matrix.map_one _ (map_zero f) (map_one f)]
    rw [show (aCoord i • E.map (algebraMap K A)).map f =
      f (aCoord i) • (E.map (algebraMap K A)).map f from map_matrix_smul f.toRingHom _ _]
    rw [matrix_map_algebra, show f (aCoord i) = coord i from component_coord i]
    rw [mul_add, mul_one, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    change G * H + coord i • D = 1 + coord i • D
    rw [hh]
  have he : f ((g * l * g⁻¹).val a b) = (1 : Matrix V V T) a b + coord i * D a b :=
    congrArg (fun M : Matrix V V T => M a b) hl'
  have hn : ‖(1 : Matrix V V T) a b‖₊ ≤ 1 := by
    rw [Matrix.one_apply]
    split
    · exact tate_nnnorm_one_le
    · simp
  have hp := shift_origin_norm i _ hn he
    (bounded_image_powers f (component_continuous i) (hb a b))
  have hm : D.map (origin V) = (g.val.map commonOrigin) * E * (g.inv.map commonOrigin) := by
    have hg : G.map (origin V) = g.val.map commonOrigin := by
      ext j k
      exact component_origin i _
    have hi : H.map (origin V) = g.inv.map commonOrigin := by
      ext j k
      exact component_origin i _
    have hE : (E.map (algebraMap K T)).map (origin V) = E := by
      ext j k
      exact (origin V).commutes (E j k)
    unfold D
    rw [Matrix.map_mul, Matrix.map_mul, hg, hi, hE]
  rw [← hm]
  exact hp

def Eupper : Matrix V V K := !![0, half; 0, 0]
def Elower : Matrix V V K := !![0, 0; half, 0]

lemma upper_val : (unitAt (1, 0)).val = 1 + aCoord 0 • Eupper.map (algebraMap K A) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [unitAt, groupMatrix, Eupper, upper, lower, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma lower_val : (unitAt (0, 1)).val = 1 + aCoord 1 • Elower.map (algebraMap K A) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [unitAt, groupMatrix, Elower, upper, lower, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma trace_norm_le (M N : Matrix V V K) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hN : ∀ i j, ‖N i j‖ ≤ 1) : ‖Matrix.trace (M * N)‖ ≤ 1 := by
  have h (i j : V) : ‖(M * N) i j‖ ≤ 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le <;> rw [norm_mul] <;>
      exact mul_le_one₀ (hM _ _) (norm_nonneg _) (hN _ _)
  rw [Matrix.trace_fin_two]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h _ _) (h _ _))

lemma half_norm : ‖half‖ = 2 := by
  unfold half
  rw [norm_inv, ← Nat.cast_ofNat (R := K), Padic.norm_p]
  norm_num

lemma obstruction (g : GL V A)
    (h : ∀ l ∈ L, ∀ a b, (g*l*g⁻¹).val a b ∈ powerBounded K A) : False := by
  let G := g.val.map commonOrigin
  let H := g.inv.map commonOrigin
  have hHG : H * G = 1 := by
    change g.inv.map commonOrigin * g.val.map commonOrigin = 1
    rw [← Matrix.map_mul, g.inv_val, Matrix.map_one _ (map_zero commonOrigin) (map_one commonOrigin)]
  have hu := conjugate_origin_bounds 0 g _ Eupper upper_val (h _ ⟨(1, 0), rfl⟩)
  have hl := conjugate_origin_bounds 1 g _ Elower lower_val (h _ ⟨(0, 1), rfl⟩)
  have hb := trace_norm_le _ _ hu hl
  change ‖Matrix.trace ((G * Eupper * H) * (G * Elower * H))‖ ≤ 1 at hb
  have ht : Matrix.trace ((G * Eupper * H) * (G * Elower * H)) =
      Matrix.trace (Eupper * Elower) := by
    have he : (G * Eupper * H) * (G * Elower * H) = G * (Eupper * (H * G) * Elower) * H := by
      simp only [mul_assoc]
    rw [he, hHG, mul_one, Matrix.trace_mul_comm _ H, ← mul_assoc, hHG, one_mul]
  rw [ht] at hb
  have he : Matrix.trace (Eupper * Elower) = half * half := by
    rw [Eupper, Elower, Matrix.mul_fin_two, Matrix.trace_fin_two]
    simp
  rw [he, norm_mul, half_norm] at hb
  norm_num at hb

universe u v

abbrev LiftK := ULift.{u} K
abbrev LiftT := ULift.{u} T
abbrev LiftA := ULift.{v} A

def downK : LiftK.{u} →+* K := ULift.ringEquiv.toRingHom
def upK : K →+* LiftK.{u} := ULift.ringEquiv.symm.toRingHom
def downT : LiftT.{u} →+* T := ULift.ringEquiv.toRingHom
def upT : T →+* LiftT.{u} := ULift.ringEquiv.symm.toRingHom
def downA : LiftA.{v} →+* A := ULift.ringEquiv.toRingHom
def upA : A →+* LiftA.{v} := ULift.ringEquiv.symm.toRingHom

instance : NormedField LiftK.{u} :=
  NormedField.mk (fun a b => NormedField.dist_eq a.down b.down)
    (fun a b => norm_mul a.down b.down)

abbrev liftRingAlgebra (R : Type) [CommRing R] [Algebra K R] :
    Algebra LiftK.{u} (ULift.{v} R) where
  smul r a := ULift.up (r.down • a.down)
  algebraMap := ULift.ringEquiv.symm.toRingHom.comp ((algebraMap K R).comp downK)
  commutes' r a := by
    apply ULift.down_injective
    exact Algebra.commutes r.down a.down
  smul_def' r a := by
    apply ULift.down_injective
    exact Algebra.smul_def r.down a.down


instance : Algebra LiftK.{u} LiftA.{v} := liftRingAlgebra A

instance : Algebra LiftK.{u} LiftT.{u} :=
  (upT.comp ((algebraMap K T).comp downK)).toAlgebra

def liftIncl : MvPolynomial V LiftK.{u} →ₐ[LiftK.{u}] LiftT.{u} :=
  { upT.comp ((incl V).toRingHom.comp (MvPolynomial.map downK)) with
    commutes' := fun r => by
      change upT (incl V (MvPolynomial.map downK (C r))) =
        upT (algebraMap K T (downK r))
      rw [MvPolynomial.map_C]
      exact congrArg upT ((incl V).commutes (downK r)) }

lemma liftIncl_dense : DenseRange liftIncl.{u} := by
  let F : MvPolynomial V LiftK.{u} → P V := MvPolynomial.map downK
  have hm : Function.Surjective F := by
    intro f
    let f' : MvPolynomial V K := f
    use MvPolynomial.map upK f'
    change MvPolynomial.map downK (MvPolynomial.map upK f') = f'
    apply MvPolynomial.ext
    intro e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hu : DenseRange (Homeomorph.ulift.symm : T ≃ₜ LiftT.{u}) :=
    Homeomorph.ulift.symm.surjective.denseRange
  exact hu.comp ((incl_dense V).comp hm.denseRange (continuous_incl V))
    Homeomorph.ulift.symm.continuous

lemma liftIncl_norm (f : MvPolynomial V LiftK.{u}) :
    ‖liftIncl f‖₊ = f.support.sup (fun e => ‖coeff e f‖₊) := by
  let f' : P V := MvPolynomial.map downK f
  change ‖incl V f'‖₊ = _
  rw [incl_norm]
  change ((MvPolynomial.map downK f).support.sup
    (fun e => ‖coeff e (MvPolynomial.map downK f)‖₊)) = _
  rw [MvPolynomial.support_map_of_injective f
    (show Function.Injective downK from ULift.down_injective)]
  apply Finset.sup_congr rfl
  intro e _
  rw [MvPolynomial.coeff_map]
  rfl

def liftQuotient : LiftT.{u} →ₐ[LiftK.{u}] LiftA.{v} :=
  { upA.comp (quotient.toRingHom.comp downT) with
    commutes' := fun r => by
      change upA (quotient (algebraMap K T (downK r))) =
        upA (algebraMap K A (downK r))
      exact congrArg upA (quotient.commutes (downK r)) }

lemma liftPresentation : HasAffinoidPresentation LiftK.{u} LiftA.{v} :=
  ⟨2, LiftT.{u}, inferInstance, inferInstance, inferInstance, liftIncl, liftQuotient,
    liftIncl_dense, liftIncl_norm,
    Homeomorph.ulift.symm.isQuotientMap.comp
      (quotient_topological.comp Homeomorph.ulift.isQuotientMap)⟩

instance : RingHomIsometric downK.{u} := ⟨rfl⟩
instance : RingHomSurjective downK.{u} := ⟨fun x => ⟨ULift.up x, rfl⟩⟩

def downLinearGeneric (R : Type) [CommRing R] [TopologicalSpace R] [Algebra K R] :
    letI := liftRingAlgebra.{u, v} R
    ULift.{v} R →SL[downK.{u}] R := by
  letI := liftRingAlgebra.{u, v} R
  exact {
    toFun := ULift.down
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := Homeomorph.ulift.continuous }

set_option maxHeartbeats 800000 in
lemma powerBounded_down_generic (R : Type) [CommRing R] [TopologicalSpace R] [Algebra K R]
    (a : ULift.{v} R) :
    letI := liftRingAlgebra.{u, v} R
    a ∈ powerBounded LiftK.{u} (ULift.{v} R) → a.down ∈ powerBounded K R := by
  letI := liftRingAlgebra.{u, v} R
  intro ha
  simp only [powerBounded, Set.mem_ofPred_eq] at ha ⊢
  let F : ULift.{v} R →SL[downK.{u}] R := downLinearGeneric R
  have h := Bornology.IsVonNBounded.image (σ := downK.{u}) ha F
  apply h.subset
  rintro _ ⟨n, rfl⟩
  exact ⟨a ^ n, ⟨n, rfl⟩, map_pow (ULift.ringEquiv : ULift.{v} R ≃+* R) a n⟩

lemma powerBounded_down {a : LiftA.{v}}
    (ha : a ∈ powerBounded LiftK.{u} LiftA.{v}) : downA a ∈ powerBounded K A :=
  powerBounded_down_generic A a ha

def upGL : GL V A →* GL V LiftA.{v} := Matrix.GeneralLinearGroup.map upA
def downGL : GL V LiftA.{v} →* GL V A := Matrix.GeneralLinearGroup.map downA

lemma down_up_GL (g : GL V A) : downGL (upGL.{v} g) = g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

lemma upGL_continuous : Continuous upGL.{v} := by
  have hv : Continuous (Units.val : GL V A → Matrix V V A) := Units.continuous_val
  have hVal : Continuous (Units.val ∘ upGL.{v}) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have he : Continuous (fun M : Matrix V V A => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact Homeomorph.ulift.symm.continuous.comp (he.comp hv)
  apply Units.continuous_iff.mpr
  refine ⟨hVal, ?_⟩
  have h := hVal.comp (continuous_inv : Continuous (fun x : GL V A => x⁻¹))
  simpa only [Function.comp_def, map_inv] using h

def liftL : Subgroup (GL V LiftA.{v}) := L.map upGL

lemma liftL_compact : IsCompact (liftL.{v} : Set (GL V LiftA.{v})) :=
  compact_L.image upGL_continuous

lemma liftObstruction (g : GL V LiftA.{v})
    (h : ∀ l ∈ liftL, ∀ i j, (g*l*g⁻¹).val i j ∈ powerBounded LiftK.{u} LiftA.{v}) :
    False := by
  apply obstruction (downGL g)
  intro l hl i j
  have hmem : upGL.{v} l ∈ liftL := ⟨l, hl, rfl⟩
  have hb := powerBounded_down (h (upGL l) hmem i j)
  change (downGL (g * upGL l * g⁻¹)).val i j ∈ powerBounded K A at hb
  simpa only [map_mul, map_inv, down_up_GL] using hb

end Mo263439

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263439.main) := by
  intro H
  obtain ⟨g, hg⟩ := H 2 Mo263439.LiftK Mo263439.LiftA Mo263439.liftPresentation
    2 Mo263439.liftL Mo263439.liftL_compact
  exact Mo263439.liftObstruction g (fun l hl i j => (hg l hl i j).1)
