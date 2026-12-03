-- sprint: S142
-- model: gpt-6.2-sol
-- The pairing, disjoint-support extraction, and quartic assembly build on
-- factory attempt cd20f8183b67443faea83b11d8577c58.
-- The finite-word and outer pair colorings follow Saharon Shelah,
-- Colouring and non-productivity of aleph_2-C.C., Lemma 2.2 and Claim 4.1.
import OMAStatements.S_mo_163210

open scoped ENNReal InnerProductSpace

namespace OMA.Mo163210

universe u

abbrev Hilbert (Γ : Type u) := lp (fun _ : Γ => ℝ) (2 : ENNReal)

abbrev Coeff {Γ : Type u} (S : Set (Hilbert Γ)) := lp (fun _ : S => ℝ) (1 : ENNReal)

abbrev Ambient {Γ : Type u} (S : Set (Hilbert Γ)) := Hilbert Γ × Coeff S

lemma coeffNorm {Γ : Type u} {S : Set (Hilbert Γ)} (b : Coeff S) :
    ‖b‖ = ∑' s : S, ‖b s‖ := by
  have h := lp.norm_rpow_eq_tsum (p := (1 : ENNReal)) (by norm_num) b
  simpa using h

lemma coeffSummable {Γ : Type u} {S : Set (Hilbert Γ)} (b : Coeff S) :
    Summable (fun s : S => ‖b s‖) := by
  have h := Memℓp.summable (p := (1 : ENNReal)) (by norm_num) (lp.memℓp b)
  simpa using h

variable {Γ : Type u} (S : Set (Hilbert Γ))

abbrev BoundedAtoms := ∀ s ∈ S, ∀ i : Γ, ‖s i‖ ≤ 1

variable (hS : BoundedAtoms S)

include hS in
lemma summableAtomic (b : Coeff S) (i : Γ) : Summable (fun s : S => b s * s.val i) := by
  apply Summable.of_norm_bounded (g := fun s : S => ‖b s‖) (coeffSummable b)
  intro s
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hS s s.prop i)

noncomputable def atomicCoordinate (i : Γ) : Coeff S →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun b => ∑' s : S, b s * s.val i
      map_add' := by
        intro b c
        change ∑' s : S, (b s + c s) * s.val i = _
        simp_rw [add_mul]
        exact (summableAtomic S hS b i).tsum_add (summableAtomic S hS c i)
      map_smul' := by
        intro r b
        change ∑' s : S, (r * b s) * s.val i = r * (∑' s : S, b s * s.val i)
        simp_rw [mul_assoc]
        exact tsum_mul_left }
    1
    (by
      intro b
      rw [one_mul, coeffNorm]
      have hdom (s : S) : ‖b s * s.val i‖ ≤ ‖b s‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hS s s.prop i)
      have hn : Summable (fun s : S => ‖b s * s.val i‖) :=
        (coeffSummable b).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
      exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_mono (coeffSummable b) hdom))

noncomputable def ambientCoordinate (i : Γ) : Ambient S →L[ℝ] ℝ :=
  ((lp.evalCLM ℝ (fun _ : Γ => ℝ) (2 : ENNReal) i).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (atomicCoordinate S hS i).comp (ContinuousLinearMap.snd ℝ _ _)

noncomputable def atomicKernel : Submodule ℝ (Ambient S) :=
  ⨅ i : Γ, (ambientCoordinate S hS i).ker

instance atomicKernel_closed : IsClosed ((atomicKernel S hS : Submodule ℝ (Ambient S)) : Set (Ambient S)) := by
  simp only [atomicKernel, Submodule.coe_iInf]
  exact isClosed_iInter (fun i => (ambientCoordinate S hS i).isClosed_ker)

noncomputable abbrev AtomicSpace := Ambient S ⧸ atomicKernel S hS

noncomputable def atomicMap : Hilbert Γ →L[ℝ] AtomicSpace S hS :=
  (atomicKernel S hS).mkQL.comp (ContinuousLinearMap.inl ℝ _ _)

end OMA.Mo163210
namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace

variable {Γ : Type u} (S : Set (Hilbert Γ)) (hS : BoundedAtoms S)

lemma atomicKernel_le (i : Γ) : atomicKernel S hS ≤ (ambientCoordinate S hS i).ker :=
  iInf_le _ i

noncomputable def atomicEval (i : Γ) : AtomicSpace S hS →L[ℝ] ℝ :=
  (atomicKernel S hS).liftQL (ambientCoordinate S hS i) (atomicKernel_le S hS i)

@[simp] lemma atomicEval_mk (i : Γ) (y : Ambient S) :
    atomicEval S hS i (Submodule.Quotient.mk y) = y.1 i + ∑' s : S, y.2 s * s.val i := rfl

lemma atomicEval_separates (x : AtomicSpace S hS) (hx : ∀ i, atomicEval S hS i x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (atomicKernel S hS).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact (Submodule.mem_iInf _).mpr hx

lemma atomicEval_map (i : Γ) (x : Hilbert Γ) : atomicEval S hS i (atomicMap S hS x) = x i := by
  change (x i + ∑' s : S, (0 : Coeff S) s * s.val i) = _
  simp

lemma hilbert_support_countable (x : Hilbert Γ) : (Function.support (fun i => x i)).Countable := by
  have h := (Memℓp.summable (p := (2 : ENNReal)) (by norm_num) (lp.memℓp x)).countable_support
  refine h.mono ?_
  intro i hi
  simpa only [Function.mem_support, ne_eq, ne_iff_lt_or_gt] using
    (show ‖x i‖ ^ (2 : ENNReal).toReal ≠ 0 from (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).ne')

include hS in
lemma atomicEval_countable (hfinite : ∀ s ∈ S, (Function.support (fun i => s i)).Countable)
    (x : AtomicSpace S hS) : (Function.support (fun i => atomicEval S hS i x)).Countable := by
  obtain ⟨y, rfl⟩ := (atomicKernel S hS).mkQ_surjective x
  let B := Function.support (fun s : S => y.2 s)
  have hB : B.Countable := (Memℓp.summable_of_one (lp.memℓp y.2)).countable_support
  let U := ⋃ s : B, Function.support (fun i => s.val.val i)
  have hU : U.Countable := by
    letI : Countable B := hB
    exact Set.countable_iUnion (fun s : B => hfinite s.val.val s.val.prop)
  refine ((hilbert_support_countable y.1).union hU).mono ?_
  intro i hi
  by_contra hn
  have hz : y.1 i = 0 := by
    by_contra h
    exact hn (Or.inl h)
  have hs (s : S) : y.2 s * s.val i = 0 := by
    by_cases h : y.2 s = 0
    · rw [h, zero_mul]
    · suffices s.val i = 0 by rw [this, mul_zero]
      by_contra h'
      exact hn (Or.inr (Set.mem_iUnion_of_mem (⟨s,h⟩ : B) h'))
  apply hi
  change atomicEval S hS i ((atomicKernel S hS).mkQ y) = 0
  rw [Submodule.mkQ_apply, atomicEval_mk, hz]
  simp only [hs, tsum_zero, add_zero]

end OMA.Mo163210
namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace

variable {Γ : Type u}

noncomputable def hilbertRestrict (T : Set Γ) (x : Hilbert Γ) : Hilbert Γ := by
  classical
  refine ⟨T.indicator (fun i => x i), (lp.memℓp x).mono' (fun i => ?_)⟩
  by_cases hi : i ∈ T <;> simp [hi]

@[simp] lemma hilbertRestrict_apply (T : Set Γ) (x : Hilbert Γ) (i : Γ) :
    hilbertRestrict T x i = T.indicator (fun j => x j) i := rfl

lemma hilbertRestrict_norm (T : Set Γ) (x : Hilbert Γ) : ‖hilbertRestrict T x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro i
  by_cases hi : i ∈ T <;> simp [hi]

abbrev Restricts (S : Set (Hilbert Γ)) := ∀ T : Set Γ, ∀ s ∈ S, hilbertRestrict T s ∈ S

noncomputable def hilbertProject (T : Set Γ) : Hilbert Γ →L[ℝ] Hilbert Γ :=
  LinearMap.mkContinuous
    { toFun := hilbertRestrict T
      map_add' := by
        intro x y
        ext i
        by_cases hi : i ∈ T <;> simp [hi]
      map_smul' := by
        intro r x
        ext i
        by_cases hi : i ∈ T <;> simp [hi] }
    1 (fun x => by simpa using hilbertRestrict_norm T x)

variable (S : Set (Hilbert Γ))

lemma summablePush [DecidableEq S] (q : S → S) (b : Coeff S) :
    Summable (fun s : S => (lp.single 1 (q s) (b s) : Coeff S)) := by
  classical
  apply Summable.of_norm
  simpa only [lp.norm_single (by norm_num : (0 : ENNReal) < 1)] using coeffSummable b

set_option maxHeartbeats 600000 in
noncomputable def coeffPush (q : S → S) : Coeff S →L[ℝ] Coeff S := by
  classical
  refine LinearMap.mkContinuous
    { toFun := fun b => ∑' s : S, lp.single 1 (q s) (b s)
      map_add' := ?_, map_smul' := ?_ } 1 ?_
  · intro a b
    change ∑' s : S, (lp.single 1 (q s) (a s + b s) : Coeff S) = _
    simp_rw [lp.single_add]
    exact (summablePush S q a).tsum_add (summablePush S q b)
  · intro r b
    change ∑' s : S, (lp.single 1 (q s) (r • b s) : Coeff S) = _
    simp_rw [lp.single_smul]
    exact tsum_const_smul'' r
  · intro b
    change ‖∑' s : S, (lp.single 1 (q s) (b s) : Coeff S)‖ ≤ 1 * ‖b‖
    rw [one_mul, coeffNorm b]
    simpa only [lp.norm_single (by norm_num : (0 : ENNReal) < 1)] using
      (norm_tsum_le_tsum_norm (f := fun s : S => (lp.single 1 (q s) (b s) : Coeff S))
        (by simpa only [lp.norm_single (by norm_num : (0 : ENNReal) < 1)] using coeffSummable b))

lemma atomicCoordinate_push (hS : BoundedAtoms S) (q : S → S) (b : Coeff S) (i : Γ) :
    atomicCoordinate S hS i (coeffPush S q b) = ∑' s : S, b s * (q s).val i := by
  classical
  change atomicCoordinate S hS i (∑' s : S, (lp.single 1 (q s) (b s) : Coeff S)) = _
  rw [ContinuousLinearMap.map_tsum _ (summablePush S q b)]
  congr 1
  funext s
  change ∑' t : S, (lp.single 1 (q s) (b s) : Coeff S) t * t.val i = _
  rw [tsum_eq_single (q s)]
  · simp [lp.single_apply]
  · intro t hts
    simp [lp.single_apply,Pi.single_eq_of_ne hts]

variable (hS : BoundedAtoms S) (closedAtoms : Restricts S) (T : Set Γ)

noncomputable def ambientProject : Ambient S →L[ℝ] Ambient S :=
  ((hilbertProject T).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((coeffPush S (fun s => ⟨hilbertRestrict T s.val, closedAtoms T s.val s.prop⟩)).comp
      (ContinuousLinearMap.snd ℝ _ _))

lemma ambientCoordinate_proj (y : Ambient S) (i : Γ) :
    ambientCoordinate S hS i (ambientProject S closedAtoms T y) =
      T.indicator (fun j => ambientCoordinate S hS j y) i := by
  let q (s : S) : S := ⟨hilbertRestrict T s.val, closedAtoms T s.val s.prop⟩
  change hilbertRestrict T y.1 i + atomicCoordinate S hS i (coeffPush S q y.2) = _
  rw [hilbertRestrict_apply, atomicCoordinate_push]
  by_cases hi : i ∈ T
  · simp [q, hi]
    rfl
  · simp [q, hi]

lemma projectKernel : atomicKernel S hS ≤
    ((atomicKernel S hS).mkQL.comp (ambientProject S closedAtoms T)).ker := by
  intro y hy
  have hy' (i : Γ) : ambientCoordinate S hS i y = 0 := ((Submodule.mem_iInf _).mp hy) i
  change Submodule.Quotient.mk (ambientProject S closedAtoms T y) = 0
  apply (Submodule.Quotient.mk_eq_zero _).2
  apply (Submodule.mem_iInf _).mpr
  intro i
  change ambientCoordinate S hS i (ambientProject S closedAtoms T y) = 0
  rw [ambientCoordinate_proj]
  simp [hy']

noncomputable def atomicProject : AtomicSpace S hS →L[ℝ] AtomicSpace S hS :=
  (atomicKernel S hS).liftQL ((atomicKernel S hS).mkQL.comp (ambientProject S closedAtoms T))
    (projectKernel S hS closedAtoms T)

lemma atomicEval_project (y : AtomicSpace S hS) (i : Γ) :
    atomicEval S hS i (atomicProject S hS closedAtoms T y) = T.indicator (fun j => atomicEval S hS j y) i := by
  obtain ⟨v, rfl⟩ := (atomicKernel S hS).mkQ_surjective y
  exact ambientCoordinate_proj S hS closedAtoms T v i

lemma project_eq_of_support (y : AtomicSpace S hS)
    (hy : Function.support (fun i => atomicEval S hS i y) ⊆ T) :
    atomicProject S hS closedAtoms T y = y := by
  apply sub_eq_zero.mp
  apply atomicEval_separates S hS
  intro i
  rw [map_sub, atomicEval_project]
  by_cases hi : i ∈ T
  · simp [hi]
  · have hzero : atomicEval S hS i y = 0 := by
      by_contra hn
      exact hi (hy hn)
    simp [hi,hzero]

end OMA.Mo163210

open scoped BigOperators

lemma incidence_one_row_or_column {I J : Type*} (P : I → J → Prop)
    (h : ∀ i i' j j', P i j → P i' j' → i = i' ∨ j = j') :
    (∀ i j, ¬ P i j) ∨
      (∃ i, ∀ i' j', P i' j' → i' = i) ∨
      (∃ j, ∀ i' j', P i' j' → j' = j) := by
  classical
  by_cases hnone : ∀ i j, ¬ P i j
  · exact Or.inl hnone
  · push Not at hnone
    obtain ⟨i₀, j₀, h₀⟩ := hnone
    by_cases hrow : ∀ i j, P i j → i = i₀
    · exact Or.inr (Or.inl ⟨i₀, hrow⟩)
    · push Not at hrow
      obtain ⟨i₁, j₁, h₁, hi⟩ := hrow
      have hj₁ : j₁ = j₀ := (h i₁ i₀ j₁ j₀ h₁ h₀).resolve_left hi
      refine Or.inr (Or.inr ⟨j₀, fun i' j' h' => ?_⟩)
      by_contra hj'
      have hi₀ : i' = i₀ := (h i' i₀ j' j₀ h' h₀).resolve_right hj'
      have hi₁ : i' = i₁ :=
        (h i' i₁ j' j₁ h' h₁).resolve_right (by rwa [hj₁])
      exact hi (hi₁.symm.trans hi₀)

lemma crossColor_leaf_concentration {Γ I J : Type*} (color : Γ → Γ → Bool)
    (A : I → Set Γ) (B : J → Set Γ)
    (hA : ∀ i i', i ≠ i' → ∀ a ∈ A i, ∀ b ∈ A i', color a b = false)
    (hB : ∀ j j', j ≠ j' → ∀ a ∈ B j, ∀ b ∈ B j', color a b = true) :
    (∀ i j, Disjoint (A i) (B j)) ∨
      (∃ i, ∀ a, (∃ i', a ∈ A i') → (∃ j, a ∈ B j) → a ∈ A i) ∨
      (∃ j, ∀ a, (∃ i, a ∈ A i) → (∃ j', a ∈ B j') → a ∈ B j) := by
  classical
  let P (i : I) (j : J) := ∃ a, a ∈ A i ∧ a ∈ B j
  have hP (i i' j j') (h₁ : P i j) (h₂ : P i' j') : i = i' ∨ j = j' := by
    obtain ⟨a, haA, haB⟩ := h₁
    obtain ⟨b, hbA, hbB⟩ := h₂
    by_cases hi : i = i'
    · exact Or.inl hi
    · refine Or.inr ?_
      by_contra hj
      have hf := hA i i' hi a haA b hbA
      rw [hB j j' hj a haB b hbB] at hf
      contradiction
  rcases incidence_one_row_or_column P hP with hz | ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl (fun i j => Set.disjoint_left.mpr (fun a ha hb => hz i j ⟨a, ha, hb⟩))
  · refine Or.inr (Or.inl ⟨i, ?_⟩)
    rintro a ⟨i', ha⟩ ⟨j, hb⟩
    rwa [hi i' j ⟨a, ha, hb⟩] at ha
  · refine Or.inr (Or.inr ⟨j, ?_⟩)
    rintro a ⟨i, ha⟩ ⟨j', hb⟩
    rwa [hj i j' ⟨a, ha, hb⟩] at hb

lemma crossColor_pairing_le_one {Γ I J : Type*} [DecidableEq Γ] (T : Finset Γ) (color : Γ → Γ → Bool)
    (A : I → Finset Γ) (B : J → Finset Γ)
    (hA : ∀ i i', i ≠ i' → ∀ a ∈ A i, ∀ b ∈ A i', color a b = false)
    (hB : ∀ j j', j ≠ j' → ∀ a ∈ B j, ∀ b ∈ B j', color a b = true)
    (x y : Γ → ℝ)
    (hx : ∀ a, x a ≠ 0 → ∃ i, a ∈ A i)
    (hy : ∀ a, y a ≠ 0 → ∃ j, a ∈ B j)
    (hx₁ : ∀ i, (∑ a ∈ T.filter (· ∈ A i), |x a|) ≤ 1)
    (hy₁ : ∀ j, (∑ a ∈ T.filter (· ∈ B j), |y a|) ≤ 1)
    (hxi : ∀ a, |x a| ≤ 1) (hyi : ∀ a, |y a| ≤ 1) :
    |∑ a ∈ T, x a * y a| ≤ 1 := by
  classical
  have hbound {f g : Γ → ℝ} {S : Finset Γ}
      (hS : ∀ a, f a ≠ 0 → g a ≠ 0 → a ∈ S)
      (hf : (∑ a ∈ T.filter (· ∈ S), |f a|) ≤ 1)
      (hg : ∀ a, |g a| ≤ 1) :
      |∑ a ∈ T, f a * g a| ≤ 1 := by
    have heq : (∑ a ∈ T.filter (· ∈ S), f a * g a) = ∑ a ∈ T, f a * g a := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hnot
      by_contra hne
      rcases mul_ne_zero_iff.mp hne with ⟨hf', hg'⟩
      exact hnot (Finset.mem_filter.mpr ⟨ha, hS a hf' hg'⟩)
    rw [← heq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ hf
    apply Finset.sum_le_sum
    intro a _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg a)
  rcases crossColor_leaf_concentration color (fun i => (A i : Set Γ)) (fun j => (B j : Set Γ)) hA hB with hnone | ⟨i, hi⟩ | ⟨j, hj⟩
  · have hzero : (∑ a ∈ T, x a * y a) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_contra hne
      rcases mul_ne_zero_iff.mp hne with ⟨hx', hy'⟩
      obtain ⟨i, ha⟩ := hx a hx'
      obtain ⟨j, hb⟩ := hy a hy'
      exact (Set.disjoint_left.mp (hnone i j)) ha hb
    rw [hzero, abs_zero]
    exact zero_le_one
  · exact hbound (fun a hx' hy' => hi a (hx a hx') (hy a hy')) (hx₁ i) hyi
  · simpa only [mul_comm] using
      hbound (fun a hy' hx' => hj a (hx a hx') (hy a hy')) (hy₁ j) hxi
namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators

variable {Γ : Type u}

abbrev Cross (color : Γ → Γ → Bool) (d : Bool) (A B : Finset Γ) :=
  ∀ a ∈ A, ∀ b ∈ B, color a b = d

noncomputable def ColorAtoms (color : Γ → Γ → Bool) (d : Bool) : Set (Hilbert Γ) :=
  {x | ∃ (I : Type u) (fI : Fintype I) (A : I → Finset Γ) (w : I → ℝ),
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    Pairwise (fun i j => Cross color d (A i) (A j)) ∧
    (∀ a, x a ≠ 0 → ∃ i, a ∈ A i) ∧
    (∀ i, (∑ a ∈ A i, |x a|) ≤ |w i|) ∧
    (∑ i, w i ^ 4) ≤ 1}

lemma colorAtoms_bound (color : Γ → Γ → Bool) (d : Bool) : BoundedAtoms (ColorAtoms color d) := by
  intro x hx a
  rcases hx with ⟨I, fI, A, w, _, _, cover, leaves, total⟩
  by_cases ha : x a = 0
  · simp [ha]
  obtain ⟨i, hi⟩ := cover a ha
  have hw : w i ^ 4 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => w j ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)).trans total
  have hp : |w i| ≤ 1 := by
    by_contra! h
    have hl := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1) (by decide : (4 : ℕ) ≠ 0)
    rw [one_pow, pow_abs, abs_of_nonneg (by positivity)] at hl
    exact (not_lt_of_ge hw) hl
  rw [Real.norm_eq_abs]
  refine (Finset.single_le_sum (f := fun b => |x b|) (fun _ _ => abs_nonneg _) hi).trans ?_
  exact (leaves i).trans hp

lemma colorAtoms_finite {color : Γ → Γ → Bool} {d : Bool} {x : Hilbert Γ}
    (hx : x ∈ ColorAtoms color d) : (Function.support (fun i => x i)).Finite := by
  classical
  rcases hx with ⟨I, fI, A, w, _, _, cover, _, _⟩
  apply (Finset.univ.biUnion A).finite_toSet.subset
  intro a ha
  obtain ⟨i, hi⟩ := cover a ha
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩

lemma colorAtoms_restrict (color : Γ → Γ → Bool) (d : Bool) : Restricts (ColorAtoms color d) := by
  intro T x hx
  rcases hx with ⟨I, fI, A, w, disjoint, cross, cover, leaves, total⟩
  refine ⟨I,fI,A,w,disjoint,cross,?_,?_,total⟩
  · intro a ha
    by_cases h : a ∈ T
    · exact cover a (by simpa [h] using ha)
    · simp [h] at ha
  · intro i
    refine le_trans (Finset.sum_le_sum (fun a ha => ?_)) (leaves i)
    by_cases h : a ∈ T <;> simp [h]

lemma colorAtoms_pairing (color : Γ → Γ → Bool) {x y : Hilbert Γ}
    (hx : x ∈ ColorAtoms color false) (hy : y ∈ ColorAtoms color true) (T : Finset Γ) :
    |∑ a ∈ T, x a * y a| ≤ 1 := by
  classical
  have hboundX : ∀ a, |x a| ≤ 1 := fun a => colorAtoms_bound color false x hx a
  have hboundY : ∀ a, |y a| ≤ 1 := fun a => colorAtoms_bound color true y hy a
  rcases hx with ⟨I, fI, A, w, _, crossA, coverA, leavesA, totalA⟩
  rcases hy with ⟨J, fJ, B, v, _, crossB, coverB, leavesB, totalB⟩
  have weight (U : Type u) [Fintype U] (z : U → ℝ) (hz : ∑ i, z i ^ 4 ≤ 1) (i : U) : |z i| ≤ 1 := by
    have hw : z i ^ 4 ≤ 1 :=
      (Finset.single_le_sum (f := fun j => z j ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)).trans hz
    by_contra! h
    have he := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1) (by decide : (4 : ℕ) ≠ 0)
    rw [one_pow, pow_abs, abs_of_nonneg (by positivity)] at he
    exact (not_lt_of_ge hw) he
  refine crossColor_pairing_le_one T color A B crossA crossB _ _ coverA coverB ?_ ?_ hboundX hboundY
  · intro i
    have hh : T.filter (· ∈ A i) ⊆ A i := fun a ha => (Finset.mem_filter.mp ha).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hh (fun a _ _ => abs_nonneg _)).trans
      ((leavesA i).trans (weight I w totalA i))
  · intro i
    have hh : T.filter (· ∈ B i) ⊆ B i := fun a ha => (Finset.mem_filter.mp ha).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hh (fun a _ _ => abs_nonneg _)).trans
      ((leavesB i).trans (weight J v totalB i))

end OMA.Mo163210


open scoped InnerProductSpace

lemma lower_from_cross_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x h₀ h₁ s₀ s₁ : H} {M : ℝ} (hM : 0 ≤ M)
    (hx₀ : x = h₀ + s₀) (hx₁ : x = h₁ + s₁)
    (hh₀ : ‖h₀‖ ≤ M) (hh₁ : ‖h₁‖ ≤ M)
    (hs : |⟪s₀, s₁⟫_ℝ| ≤ M ^ 2) :
    ‖x‖ ≤ 4 * M := by
  have heq : ⟪x, x⟫_ℝ = ⟪h₀, x⟫_ℝ + ⟪x, h₁⟫_ℝ - ⟪h₀, h₁⟫_ℝ + ⟪s₀, s₁⟫_ℝ := by
    have h : ⟪x, x⟫_ℝ = ⟪h₀ + s₀, h₁ + s₁⟫_ℝ :=
      congrArg₂ (fun a b : H => ⟪a, b⟫_ℝ) hx₀ hx₁
    simp only [inner_add_left, inner_add_right] at h
    have ha : ⟪h₀, x⟫_ℝ = ⟪h₀, h₁⟫_ℝ + ⟪h₀, s₁⟫_ℝ := by
      rw [hx₁, inner_add_right]
    have hb : ⟪x, h₁⟫_ℝ = ⟪h₀, h₁⟫_ℝ + ⟪s₀, h₁⟫_ℝ := by
      rw [hx₀, inner_add_left]
    linarith only [h, ha, hb]
  have hx₀' : ⟪h₀, x⟫_ℝ ≤ M * ‖x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh₀ (norm_nonneg _))
  have hx₁' : ⟪x, h₁⟫_ℝ ≤ ‖x‖ * M :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hh₁ (norm_nonneg _))
  have hh : -⟪h₀, h₁⟫_ℝ ≤ M ^ 2 := by
    calc
      _ ≤ |⟪h₀, h₁⟫_ℝ| := neg_le_abs _
      _ ≤ ‖h₀‖ * ‖h₁‖ := abs_real_inner_le_norm _ _
      _ ≤ M ^ 2 := by rw [pow_two]; gcongr
  rw [real_inner_self_eq_norm_sq] at heq
  have hs' := (le_abs_self _).trans hs
  have hsq : ‖x‖ ^ 2 ≤ 2 * M * ‖x‖ + 2 * M ^ 2 := by nlinarith
  by_contra! h
  have hprod := mul_pos (sub_pos.mpr h) (by linarith : 0 < ‖x‖ + 2 * M)
  nlinarith
namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators

variable {Γ : Type u}

lemma restrict_sum_single (T : Finset Γ) (x : Hilbert Γ) :
    hilbertRestrict (T : Set Γ) x = ∑ i ∈ T, (by classical exact lp.single 2 i (x i) : Hilbert Γ) := by
  classical
  ext a
  rw [hilbertRestrict_apply]
  change Set.indicator (↑T : Set Γ) (fun j => x j) a =
    (lp.evalCLM ℝ _ 2 a) (∑ i ∈ T, (lp.single 2 i (x i) : Hilbert Γ))
  rw [map_sum]
  by_cases ha : a ∈ T
  · rw [Set.indicator_of_mem ha, Finset.sum_eq_single a]
    · change x a = ((lp.single 2 a (x a) : Hilbert Γ) a)
      simp [lp.single_apply]
    · intro i _ hia
      change ((lp.single 2 i (x i) : Hilbert Γ) a) = 0
      simp [lp.single_apply, Pi.single_eq_of_ne hia.symm]
    · exact fun h => (h ha).elim
  · rw [Set.indicator_of_notMem ha]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    change ((lp.single 2 i (x i) : Hilbert Γ) a) = 0
    simp [lp.single_apply, Pi.single_eq_of_ne (show a ≠ i by rintro rfl; exact ha hi)]

variable (S : Set (Hilbert Γ)) (hS : BoundedAtoms S)

include hS in
lemma atomFiniteNorm (T : Finset Γ) (s : S) : ‖hilbertRestrict (T : Set Γ) s.val‖ ≤ T.card := by
  classical
  rw [restrict_sum_single]
  refine (norm_sum_le _ _).trans ?_
  simp only [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  calc
    _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hS s s.prop i)
    _ = _ := by simp

include hS in
lemma summableFinitePart (T : Finset Γ) (b : Coeff S) :
    Summable (fun s : S => b s • hilbertRestrict (T : Set Γ) s.val) := by
  apply Summable.of_norm_bounded (g := fun s : S => ‖b s‖ * (T.card : ℝ)) ((coeffSummable b).mul_right _)
  intro s
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (atomFiniteNorm S hS T s) (norm_nonneg _)

noncomputable def atomicFinitePart (T : Finset Γ) (b : Coeff S) : Hilbert Γ :=
  ∑' s : S, b s • hilbertRestrict (T : Set Γ) s.val

lemma atomicFinitePart_coord (T : Finset Γ) (b : Coeff S) (i : Γ) :
    atomicFinitePart S T b i = (T : Set Γ).indicator (fun j => atomicCoordinate S hS j b) i := by
  change (lp.evalCLM ℝ _ 2 i) (∑' s : S, b s • hilbertRestrict (T : Set Γ) s.val) = _
  rw [ContinuousLinearMap.map_tsum _ (summableFinitePart S hS T b)]
  by_cases hi : i ∈ T
  · rw [Set.indicator_of_mem hi]
    change (∑' s : S, (b s) * hilbertRestrict (T : Set Γ) s.val i) = ∑' s : S, b s * s.val i
    simp [hi]
  · rw [Set.indicator_of_notMem hi]
    change (∑' s : S, (b s) * hilbertRestrict (T : Set Γ) s.val i) = 0
    simp [hi]

lemma truncated_pairing (T : Finset Γ) (x y : Hilbert Γ) :
    ⟪hilbertRestrict (T : Set Γ) x, hilbertRestrict (T : Set Γ) y⟫_ℝ = ∑ a ∈ T, x a * y a := by
  classical
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_sum (s := T)]
  · apply Finset.sum_congr rfl
    intro a ha
    simp [ha, RCLike.inner_apply, mul_comm]
  · intro a ha
    simp [ha]

lemma crossFinitePart (color : Γ → Γ → Bool) (T : Finset Γ)
    (b : Coeff (ColorAtoms color false)) (c : Coeff (ColorAtoms color true)) :
    |⟪atomicFinitePart _ T b, atomicFinitePart _ T c⟫_ℝ| ≤ ‖b‖ * ‖c‖ := by
  let S := ColorAtoms color false
  let R := ColorAtoms color true
  let f (s : S) := b s • hilbertRestrict (T : Set Γ) s.val
  let g (t : R) := c t • hilbertRestrict (T : Set Γ) t.val
  have hf : Summable f := summableFinitePart S (colorAtoms_bound color false) T b
  have hg : Summable g := summableFinitePart R (colorAtoms_bound color true) T c
  have innerBound (s : S) (t : R) : ‖⟪f s, g t⟫_ℝ‖ ≤ ‖b s‖ * ‖c t‖ := by
    change |⟪b s • hilbertRestrict (T : Set Γ) s.val, c t • hilbertRestrict (T : Set Γ) t.val⟫_ℝ| ≤ _
    rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, truncated_pairing]
    change |b s| * (|c t| * |∑ a ∈ T, s.val a * t.val a|) ≤ |b s| * |c t|
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg (c t)) (colorAtoms_pairing color s.prop t.prop T))
      (abs_nonneg (b s))
  have hb (s : S) : ‖⟪f s, ∑' t, g t⟫_ℝ‖ ≤ ‖b s‖ * ‖c‖ := by
    change ‖(innerSL ℝ (f s)) (∑' t, g t)‖ ≤ _
    rw [ContinuousLinearMap.map_tsum _ hg, coeffNorm]
    have hsum : Summable (fun t => ‖b s‖ * ‖c t‖) := (coeffSummable c).mul_left _
    have hs : Summable (fun t => ‖(innerSL ℝ (f s)) (g t)‖) :=
      hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (innerBound s)
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_mono hsum (innerBound s))
  change ‖((innerSL ℝ).flip (∑' t, g t)) (∑' s, f s)‖ ≤ _
  rw [ContinuousLinearMap.map_tsum _ hf, coeffNorm b, ← tsum_mul_right]
  have hsum : Summable (fun s => ‖b s‖ * ‖c‖) := (coeffSummable b).mul_right _
  have hs : Summable (fun s => ‖((innerSL ℝ).flip (∑' t, g t)) (f s)‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_mono hsum hb)

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators

variable {Γ : Type u} (color : Γ → Γ → Bool)

noncomputable abbrev ColorSpace (d : Bool) := AtomicSpace (ColorAtoms color d) (colorAtoms_bound color d)

noncomputable def colorMap (d : Bool) : Hilbert Γ →L[ℝ] ColorSpace color d :=
  atomicMap (ColorAtoms color d) (colorAtoms_bound color d)

lemma colorMap_lower (x : Hilbert Γ) :
    ‖x‖ ≤ 4 * max ‖colorMap color false x‖ ‖colorMap color true x‖ := by
  let M := max ‖colorMap color false x‖ ‖colorMap color true x‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  suffices hh : ∀ ε > 0, ‖x‖ ≤ 4 * (M + ε) by
    by_contra! h
    have e : 0 < (‖x‖ - 4*M)/8 := by linarith
    linarith [hh _ e]
  intro ε hε
  let R := M+ε
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have lift (d : Bool) : ∃ y : Ambient (ColorAtoms color d),
      Submodule.Quotient.mk y = colorMap color d x ∧ ‖y‖ ≤ R := by
    obtain ⟨y, hy, hn⟩ := Submodule.Quotient.norm_mk_lt (colorMap color d x) hε
    refine ⟨y,hy, hn.le.trans (add_le_add_left ?_ _)⟩
    cases d
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨y₀, e₀, n₀⟩ := lift false
  obtain ⟨y₁, e₁, n₁⟩ := lift true
  have hn {d : Bool} (y : Ambient (ColorAtoms color d)) (h : ‖y‖ ≤ R) :
      ‖y.1‖ ≤ R ∧ ‖y.2‖ ≤ R := ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩
  have truncateEq {d : Bool} {y : Ambient (ColorAtoms color d)}
      (h : Submodule.Quotient.mk y = colorMap color d x) (T : Finset Γ) :
      hilbertRestrict (T : Set Γ) x = hilbertRestrict (T : Set Γ) y.1 + atomicFinitePart _ T y.2 := by
    ext i
    let S := ColorAtoms color d
    let hS := colorAtoms_bound color d
    have he := congrArg (atomicEval S hS i) h
    rw [atomicEval_mk, show atomicEval S hS i (colorMap color d x) = x i from atomicEval_map S hS i x] at he
    change hilbertRestrict (T : Set Γ) x i = hilbertRestrict (T : Set Γ) y.1 i + atomicFinitePart S T y.2 i
    rw [atomicFinitePart_coord S hS]
    by_cases hi : i ∈ T
    · rw [hilbertRestrict_apply, hilbertRestrict_apply, Set.indicator_of_mem hi, Set.indicator_of_mem hi,
        Set.indicator_of_mem hi]
      exact he.symm
    · simp [hi]
  have hT (T : Finset Γ) : ‖hilbertRestrict (T : Set Γ) x‖ ≤ 4 * R := by
    apply lower_from_cross_pairing hR (truncateEq e₀ T) (truncateEq e₁ T)
      ((hilbertRestrict_norm _ _).trans (hn y₀ n₀).1) ((hilbertRestrict_norm _ _).trans (hn y₁ n₁).1)
    exact (crossFinitePart color T y₀.2 y₁.2).trans (by
      rw [pow_two]
      exact mul_le_mul ((hn y₀ n₀).2) ((hn y₁ n₁).2) (norm_nonneg _) hR)
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal) (by positivity)
  intro T
  have eq : ∑ i ∈ T, ‖x i‖ ^ (2 : ENNReal).toReal = ‖hilbertRestrict (T : Set Γ) x‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)]
    rw [tsum_eq_sum (s := T)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    · intro i hi
      simp [hi]
  rw [eq]
  exact Real.rpow_le_rpow (norm_nonneg _) (hT T) (by norm_num)

end OMA.Mo163210


open scoped BigOperators

lemma assemble_quartic_coefficients {k : ℕ} (hk : k ≠ 0)
    {I : Fin (k ^ 4) → Type*} [∀ i, Fintype (I i)]
    (a : (i : Fin (k ^ 4)) → I i → ℝ)
    (ha : ∀ i, ∑ j, (a i j) ^ 4 ≤ 1) :
    (∑ z : Sigma I, ((k : ℝ)⁻¹ * a z.1 z.2) ^ 4) ≤ 1 := by
  classical
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [Fintype.sum_sigma' (fun i j => ((k : ℝ)⁻¹ * a i j) ^ 4)]
  calc
    (∑ i, ∑ j, ((k : ℝ)⁻¹ * a i j) ^ 4)
      = ((k : ℝ)⁻¹) ^ 4 * (∑ i, ∑ j, (a i j) ^ 4) := by
          simp only [mul_pow, Finset.mul_sum]
    _ ≤ ((k : ℝ)⁻¹) ^ 4 * (∑ _i : Fin (k ^ 4), (1 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ha i))
        (by positivity)
    _ = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hk')
namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators

variable {Γ : Type u} (color : Γ → Γ → Bool) (d : Bool)

abbrev AtomsOn (P : Finset Γ) := {x ∈ ColorAtoms color d | Function.support (fun i => x i) ⊆ (P : Set Γ)}

lemma colorAtom_sign {x : Hilbert Γ} (hx : x ∈ ColorAtoms color d) (r : ℝ) (hr : |r| ≤ 1) :
    r • x ∈ ColorAtoms color d := by
  rcases hx with ⟨I, fI, A, w, hd, hc, cover, leaves, total⟩
  refine ⟨I,fI,A,w,hd,hc,?_,?_,total⟩
  · intro a ha
    apply cover a
    intro h
    apply ha
    change r * x a = 0
    rw [h,mul_zero]
  · intro i
    refine le_trans (Finset.sum_le_sum (fun a ha => ?_)) (leaves i)
    change |r * x a| ≤ |x a|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hr

lemma zeroColorAtom : (0 : Hilbert Γ) ∈ ColorAtoms color d := by
  refine ⟨ULift.{u} Unit,inferInstance,fun _ => ∅,fun _ => 0,?_,?_,?_,?_,?_⟩
  · simp [Pairwise]
  · simp [Pairwise,Cross]
  · simp
  · simp
  · simp

lemma colorAtom_singleLeaf (A : Finset Γ) (x : Hilbert Γ)
    (support : Function.support (fun i => x i) ⊆ (A : Set Γ))
    (bound : ∑ a ∈ A, |x a| ≤ 1) : x ∈ ColorAtoms color d := by
  refine ⟨ULift.{u} Unit,inferInstance,fun _ => A,fun _ => 1,?_,?_,?_,?_,?_⟩
  · simp [Pairwise,Subsingleton.elim]
  · simp [Pairwise,Subsingleton.elim]
  · exact fun a h => ⟨default,support h⟩
  · simpa using bound
  · simp

lemma colorAtoms_assembly {k : ℕ} (hk : k ≠ 0)
    (P : Fin (k^4) → Finset Γ) (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hc : Pairwise (fun i j => Cross color d (P i) (P j)))
    (x : Fin (k^4) → Hilbert Γ) (hx : ∀ i, x i ∈ AtomsOn color d (P i)) :
    (k : ℝ)⁻¹ • (∑ i, x i) ∈ ColorAtoms color d := by
  classical
  have hw (i : Fin (k^4)) : ∃ (I : Type u) (fI : Fintype I) (A : I → Finset Γ) (w : I → ℝ),
      (∀ j, A j ⊆ P i) ∧ Pairwise (fun j j' => Disjoint (A j) (A j')) ∧
      Pairwise (fun j j' => Cross color d (A j) (A j')) ∧
      (∀ a, x i a ≠ 0 → ∃ j, a ∈ A j) ∧
      (∀ j, (∑ a ∈ A j, |x i a|) ≤ |w j|) ∧ (∑ j, w j ^ 4) ≤ 1 := by
    obtain ⟨⟨I,fI,A,w,hDA,hCA,hcover,hbound,hweight⟩, hsupp⟩ := hx i
    refine ⟨I,fI,fun j => A j ∩ P i,w,fun _ => Finset.inter_subset_right,?_,?_,?_,?_,hweight⟩
    · exact fun j j' h => Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (hDA h))
    · exact fun j j' h a ha b hb => hCA h a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
    · intro a ha
      obtain ⟨j,hj⟩ := hcover a ha
      exact ⟨j,Finset.mem_inter.mpr ⟨hj,hsupp ha⟩⟩
    · intro j
      exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => abs_nonneg _)).trans (hbound j)
  choose I fI A w sub disj cross cover leaves weights using hw
  letI (i : Fin (k^4)) : Fintype (I i) := fI i
  let E (p : Sigma I) := A p.1 p.2
  let W (p : Sigma I) := (k : ℝ)⁻¹ * w p.1 p.2
  have hdis : Pairwise (fun i j : Sigma I => Disjoint (E i) (E j)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases h' : i = j
    · subst j
      exact disj i (fun hab => h (by cases hab; rfl))
    · exact Finset.disjoint_of_subset_left (sub i a) (Finset.disjoint_of_subset_right (sub j b) (hd h'))
  have hcross : Pairwise (fun i j : Sigma I => Cross color d (E i) (E j)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases h' : i = j
    · subst j
      exact cross i (fun hab => h (by cases hab; rfl))
    · exact fun s hs t ht => hc h' s (sub i a hs) t (sub j b ht)
  have eqAt (a : Γ) : ((k : ℝ)⁻¹ • (∑ i, x i) : Hilbert Γ) a = (k : ℝ)⁻¹ * (∑ i, x i a) := by
    let ev : Hilbert Γ →ₗ[ℝ] ℝ := lp.evalₗ (fun _ : Γ => ℝ) 2 a
    change (k : ℝ)⁻¹ * ev (∑ i, x i) = _
    rw [map_sum]
    rfl
  refine ⟨Sigma I,inferInstance,E,W,hdis,hcross,?_,?_,assemble_quartic_coefficients hk w weights⟩
  · intro a ha
    by_contra hn
    have hz (i : Fin (k^4)) : x i a = 0 := by
      by_contra hi
      obtain ⟨j,hj⟩ := cover i a hi
      exact hn ⟨⟨i,j⟩,hj⟩
    exact ha (by rw [eqAt]; simp [hz])
  · rintro ⟨i,j⟩
    have he (a : Γ) (ha : a ∈ E ⟨i,j⟩) : (∑ a' : Fin (k^4), x a' a) = x i a := by
      apply Finset.sum_eq_single i
      · intro t _ ht
        by_contra hz
        have ha' := (hx t).2 hz
        exact (Finset.disjoint_left.mp (hd ht) ha' (sub i j ha))
      · simp
    calc
      _ = |(k : ℝ)⁻¹| * ∑ a ∈ E ⟨i,j⟩, |x i a| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a ha => by rw [eqAt,he a ha,abs_mul])
      _ ≤ |W ⟨i,j⟩| := by
        rw [show |W ⟨i,j⟩| = |(k : ℝ)⁻¹| * |w i j| from abs_mul _ _]
        exact mul_le_mul_of_nonneg_left (leaves i j) (abs_nonneg _)

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators

variable {Γ : Type u} (color : Γ → Γ → Bool) (d : Bool)

lemma colorMap_nonexpanding (x : Hilbert Γ) : ‖colorMap color d x‖ ≤ ‖x‖ := by
  change ‖Submodule.Quotient.mk (x,(0 : Coeff (ColorAtoms color d)))‖ ≤ _
  refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
  simp [Prod.norm_def]

lemma colorAtom_quotient_norm {x : Hilbert Γ} (hx : x ∈ ColorAtoms color d) :
    ‖colorMap color d x‖ ≤ 1 := by
  classical
  let S := ColorAtoms color d
  let hS := colorAtoms_bound color d
  let v : Ambient S := (0, lp.single 1 (⟨x,hx⟩ : S) 1)
  have he : colorMap color d x = Submodule.Quotient.mk v := by
    apply sub_eq_zero.mp
    apply atomicEval_separates S hS
    intro i
    rw [map_sub, show atomicEval S hS i (colorMap color d x) = x i from atomicEval_map S hS i x, atomicEval_mk]
    change x i - (0 + ∑' s : S, (lp.single 1 (⟨x,hx⟩ : S) 1 : Coeff S) s * s.val i) = 0
    rw [tsum_eq_single (⟨x,hx⟩ : S)]
    · simp [lp.single_apply]
    · intro s hs
      simp [lp.single_apply,Pi.single_eq_of_ne hs]
  rw [he]
  refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
  change max ‖(0 : Hilbert Γ)‖ ‖(lp.single 1 (⟨x,hx⟩ : S) 1 : Coeff S)‖ ≤ 1
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  simp

lemma colorConvexAssembly {k : ℕ} (hk : k ≠ 0)
    (P : Fin (k^4) → Finset Γ) (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hc : Pairwise (fun i j => Cross color d (P i) (P j)))
    (x : Fin (k^4) → Hilbert Γ) (hx : ∀ i, x i ∈ convexHull ℝ (AtomsOn color d (P i))) :
    ‖colorMap color d ((k : ℝ)⁻¹ • (∑ i, x i))‖ ≤ 1 := by
  let f : (Fin (k^4) → Hilbert Γ) →ₗ[ℝ] ColorSpace color d :=
    { toFun := fun g => colorMap color d ((k : ℝ)⁻¹ • (∑ i, g i))
      map_add' := by intro a b; simp [Finset.sum_add_distrib,smul_add]
      map_smul' := by intro r a; simp [Finset.smul_sum, smul_comm r ((k : ℝ)⁻¹)] }
  let A := Set.univ.pi (AtomsOn color d ∘ P)
  let Q : Set (Fin (k^4) → Hilbert Γ) := f ⁻¹' Metric.closedBall 0 1
  have hAQ : A ⊆ Q := by
    intro y hy
    change f y ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖colorMap color d ((k : ℝ)⁻¹ • (∑ i, y i))‖ ≤ 1
    exact colorAtom_quotient_norm color d (colorAtoms_assembly color d hk P hd hc y
      (fun i => (Set.mem_pi.mp hy) i (Set.mem_univ _)))
  have hQ : Convex ℝ Q := (convex_closedBall (0 : ColorSpace color d) 1).linear_preimage f
  have hx' : x ∈ convexHull ℝ A := mem_convexHull_pi (fun i _ => hx i)
  have := convexHull_min hAQ hQ hx'
  simpa only [Metric.mem_closedBall, dist_zero_right, Set.mem_preimage, Q, f, LinearMap.coe_mk, AddHom.coe_mk] using this

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators Topology

variable {Γ : Type u} (color : Γ → Γ → Bool) (d : Bool)

noncomputable abbrev colorEval : Γ → ColorSpace color d →L[ℝ] ℝ :=
  atomicEval (ColorAtoms color d) (colorAtoms_bound color d)

abbrev colorSupport (x : ColorSpace color d) : Set Γ := Function.support (fun i => colorEval color d i x)

lemma colorSupport_countable (x : ColorSpace color d) : (colorSupport color d x).Countable :=
  atomicEval_countable _ _ (fun s hs => (colorAtoms_finite hs).countable) x

include d in
lemma colorSpace_lift (x : ColorSpace color d) (hn : ‖x‖ < 2) :
    ∃ (h : Hilbert Γ) (b : Coeff (ColorAtoms color d)) (a : ColorAtoms color d → Hilbert Γ),
      ‖h‖ ≤ 2 ∧ ‖b‖ ≤ 2 ∧ Function.support (fun i => h i) ⊆ colorSupport color d x ∧
      (∀ s, a s ∈ ColorAtoms color d ∧ Function.support (fun i => a s i) ⊆ colorSupport color d x) ∧
      x = colorMap color d h + ∑' s, b s • colorMap color d (a s) := by
  let S := ColorAtoms color d
  let hS := colorAtoms_bound color d
  let T := colorSupport color d x
  obtain ⟨y,hy,hy'⟩ := Submodule.Quotient.norm_mk_lt x (show 0 < 2 - ‖x‖ by linarith)
  have hnorm : ‖y‖ ≤ 2 := by linarith
  let h := hilbertRestrict T y.1
  let a (s : S) := hilbertRestrict T s.val
  have asupp (z : Hilbert Γ) : Function.support (fun i => hilbertRestrict T z i) ⊆ T := by
    intro j hj
    by_contra ht
    exact hj (by simp [ht])
  have ha (s : S) : a s ∈ S := colorAtoms_restrict color d T s.val s.prop
  have hs : Summable (fun s : S => y.2 s • colorMap color d (a s)) := by
    apply Summable.of_norm_bounded (g := fun s : S => ‖y.2 s‖) (coeffSummable y.2)
    intro s
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (colorAtom_quotient_norm color d (ha s))
  refine ⟨h,y.2,a,(hilbertRestrict_norm T y.1).trans ((le_max_left _ _).trans hnorm),
    (le_max_right _ _).trans hnorm,asupp _,fun s => ⟨ha s,asupp _⟩,?_⟩
  apply sub_eq_zero.mp
  apply atomicEval_separates S hS
  intro i
  let e := atomicEval S hS i
  change e (x - (colorMap color d h + ∑' s : S, y.2 s • colorMap color d (a s))) = 0
  rw [map_sub,map_add,ContinuousLinearMap.map_tsum _ hs]
  have eh (z : Hilbert Γ) : e (colorMap color d z) = z i := atomicEval_map S hS i z
  simp only [map_smul, eh, smul_eq_mul]
  change e x - (h i + ∑' s : S, y.2 s * a s i) = 0
  have he : e x = y.1 i + ∑' s : S, y.2 s * s.val i := by
    rw [← hy]
    exact atomicEval_mk S hS i y
  by_cases hi : i ∈ T
  · simp [h,a,hi,he]
  · have ez : e x = 0 := by
      by_contra hp
      exact hi hp
    simp [h,a,hi,ez]

lemma approximateAtoms {S : Set (Hilbert Γ)} (b : Coeff S) (a : S → Hilbert Γ)
    (ha : ∀ s, a s ∈ ColorAtoms color d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset S,
      ‖(∑' s, b s • colorMap color d (a s)) - colorMap color d (∑ s ∈ F, b s • a s)‖ < δ := by
  have hs : Summable (fun s : S => b s • colorMap color d (a s)) := by
    apply Summable.of_norm_bounded (g := fun s : S => ‖b s‖) (coeffSummable b)
    intro s
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (colorAtom_quotient_norm color d (ha s))
  have hmem := Metric.tendsto_nhds.1 hs.hasSum δ hδ
  obtain ⟨F,hF⟩ := Filter.eventually_atTop.1 hmem
  have e := hF F le_rfl
  rw [dist_eq_norm, norm_sub_rev] at e
  refine ⟨F,?_⟩
  simpa only [map_sum,map_smul] using e

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators Topology

variable {Γ : Type u}

lemma convex_mass {I E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) (h0 : (0 : E) ∈ S) (F : Finset I) (w : I → ℝ) (x : I → E)
    (hw : ∀ i ∈ F, 0 ≤ w i) (hweight : ∑ i ∈ F, w i ≤ 1) (hx : ∀ i ∈ F, x i ∈ S) :
    ∑ i ∈ F, w i • x i ∈ S := by
  let r := ∑ i ∈ F, w i
  have hr : 0 ≤ r := Finset.sum_nonneg hw
  by_cases hn : r = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hw).1 hn
    have he : ∑ i ∈ F, w i • x i = 0 := Finset.sum_eq_zero (fun i hi => by rw [hz i hi,zero_smul])
    rwa [he]
  · have he : ∑ i ∈ F, r⁻¹ * w i = 1 := by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hn
    have hm := hS.sum_mem (w := fun i => r⁻¹ * w i) (fun i hi => mul_nonneg (inv_nonneg.mpr hr) (hw i hi)) he hx
    have heq : r • (∑ i ∈ F, (r⁻¹ * w i) • x i) = ∑ i ∈ F, w i • x i := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [← heq]
    exact hS.smul_mem_of_zero_mem h0 hm ⟨hr,hweight⟩

variable (color : Γ → Γ → Bool) (d : Bool)

lemma finiteAtoms_convex {S : Set (Hilbert Γ)} (b : Coeff S) (a : S → Hilbert Γ)
    (F : Finset S) (P : Finset Γ) (ha : ∀ s ∈ F, a s ∈ AtomsOn color d P) (hb : ‖b‖ ≤ 2) :
    (2⁻¹ : ℝ) • (∑ s ∈ F, b s • a s) ∈ convexHull ℝ (AtomsOn color d P) := by
  let sigma (s : S) : ℝ := if b s < 0 then -1 else 1
  let x (s : S) := sigma s • a s
  let w (s : S) := (2⁻¹ : ℝ) * |b s|
  have hw (s : S) (_ : s ∈ F) : 0 ≤ w s := by dsimp [w]; positivity
  have hh : ∑ s ∈ F, w s ≤ 1 := by
    change ∑ s ∈ F, (2⁻¹ : ℝ) * |b s| ≤ 1
    rw [← Finset.mul_sum]
    have hp : ∑ s ∈ F, |b s| ≤ 2 := by
      have he := (coeffSummable b).sum_le_tsum F (fun s _ => norm_nonneg (b s))
      rw [← coeffNorm b] at he
      exact he.trans hb
    linarith
  have hs : ∀ s ∈ F, x s ∈ AtomsOn color d P := by
    intro s h
    have habs : |sigma s| ≤ 1 := by dsimp [sigma]; split <;> norm_num
    refine ⟨colorAtom_sign color d (ha s h).1 _ habs,?_⟩
    intro i hi
    apply (ha s h).2
    intro contra
    apply hi
    change sigma s * a s i = 0
    change a s i = 0 at contra
    rw [contra,mul_zero]
  have h0 : (0 : Hilbert Γ) ∈ convexHull ℝ (AtomsOn color d P) :=
    subset_convexHull ℝ _ ⟨zeroColorAtom color d,by simp⟩
  have heq : (2⁻¹ : ℝ) • (∑ s ∈ F, b s • a s) = ∑ s ∈ F, w s • x s := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [w,x,sigma]
    rw [smul_smul,smul_smul,mul_assoc]
    congr 2
    split_ifs with h
    · rw [abs_of_neg h, mul_neg_one,neg_neg]
    · rw [abs_of_nonneg (le_of_not_gt h),mul_one]
  rw [heq]
  exact convex_mass (convex_convexHull ℝ _) h0 F w x hw hh
    (fun s h => subset_convexHull ℝ _ (hs s h))

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators Topology

variable {Γ : Type u}

lemma hilbert_approx_finite (x : Hilbert Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset Γ, (T : Set Γ) ⊆ Function.support (fun i => x i) ∧ ‖x - hilbertRestrict (T : Set Γ) x‖ < ε := by
  classical
  have h := Metric.tendsto_nhds.1 (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ∞) x) ε hε
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 h
  have he := hT T le_rfl
  rw [dist_eq_norm, norm_sub_rev] at he
  let S := T.filter (fun i => x i ≠ 0)
  have heq : hilbertRestrict (S : Set Γ) x = hilbertRestrict (T : Set Γ) x := by
    ext i
    by_cases hi : i ∈ T
    · by_cases hz : x i = 0 <;> simp [S,hi,hz]
    · simp [S,hi]
  refine ⟨S, ?_, ?_⟩
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · rwa [heq, restrict_sum_single]

lemma hilbert_pair_disjoint {x y : Hilbert Γ}
    (h : Disjoint (Function.support (fun i => x i)) (Function.support (fun i => y i))) :
    ⟪x,y⟫_ℝ = 0 := by
  rw [lp.inner_eq_tsum]
  have he (i : Γ) : ⟪x i,y i⟫_ℝ = 0 := by
    by_cases hx : x i = 0
    · rw [hx,inner_zero_left]
    · have hy : y i = 0 := by
        by_contra hy
        exact (Set.disjoint_left.mp h) hx hy
      rw [hy,inner_zero_right]
  simp only [he,tsum_zero]

lemma hilbert_sum_sq {I : Type*} (F : Finset I) (x : I → Hilbert Γ)
    (h : Pairwise (fun i j => Disjoint
      (Function.support (fun a => x i a)) (Function.support (fun a => x j a)))) :
    ‖∑ i ∈ F, x i‖ ^ 2 = ∑ i ∈ F, ‖x i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
  · exact fun j _ hj => hilbert_pair_disjoint (h hj.symm)
  · exact fun hn => (hn hi).elim

lemma hilbert_normalized_sum_bound {k : ℕ} (hk : k ≠ 0) (x : Fin (k^4) → Hilbert Γ)
    (h : Pairwise (fun i j => Disjoint
      (Function.support (fun a => x i a)) (Function.support (fun a => x j a))))
    {ε : ℝ} (hε : 0 ≤ ε) (hx : ∀ i, ‖x i‖ ≤ ε) :
    ‖((k : ℝ)^2)⁻¹ • (∑ i, x i)‖ ≤ ε := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have e : ‖((k : ℝ)^2)⁻¹ • (∑ i, x i)‖ ^ 2 ≤ ε ^ 2 := by
    rw [norm_smul, mul_pow, hilbert_sum_sq _ x h]
    have hb : ∑ i, ‖x i‖ ^ 2 ≤ (k : ℝ)^4 * ε^2 := by
      calc
        _ ≤ ∑ _i : Fin (k^4), ε^2 := Finset.sum_le_sum (fun i _ => by gcongr; exact hx i)
        _ = _ := by simp
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, ← pow_mul]
    have hpow : (k : ℝ) ^ (2*2) = (k : ℝ)^4 := rfl
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hk'), one_mul]
  exact le_of_sq_le_sq e hε

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators

variable {Γ : Type u} [Infinite Γ]

abbrev StrongPairColor (color : Γ → Γ → Bool) :=
  ∀ (P : Γ → Finset Γ), (∀ i, (P i).Nonempty) → Pairwise (fun i j => Disjoint (P i) (P j)) →
    ∀ d, ∃ i j, i ≠ j ∧ Cross color d (P i) (P j) ∧ Cross color d (P j) (P i)

abbrev HomogeneousIndices (color : Γ → Γ → Bool) (P : Γ → Finset Γ) (d : Bool) (S : Finset Γ) :=
  (S : Set Γ).Pairwise (fun i j => Cross color d (P i) (P j))

lemma packHomogeneous (hΓ : Cardinal.aleph0 < Cardinal.mk Γ) (color : Γ → Γ → Bool) (P : Γ → Finset Γ) (d : Bool) (n : ℕ)
    (h : ∀ f : Γ ↪ Γ, ∃ S : Finset Γ, S.card = n ∧ HomogeneousIndices color (P ∘ f) d S) :
    ∃ B : Γ → Finset Γ, Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, (B i).card = n ∧ HomogeneousIndices color P d (B i) := by
  classical
  let κ := Cardinal.mk Γ
  let I := κ.ord.ToType
  have chooseBlock (a : I) (p : {i : I // i < a} → Finset Γ) :
      ∃ s : Finset Γ, (∀ b, Disjoint s (p b)) ∧ s.card = n ∧ HomogeneousIndices color P d s := by
    have ha : Cardinal.mk {b : I // b < a} < κ := by
      change Cardinal.mk {b : κ.ord.ToType // b < a} < κ
      rw [← Ordinal.card_typein (α := κ.ord.ToType) (r := (· < ·)) a]
      exact Cardinal.lt_ord.mp (Ordinal.typein_lt_self (o := κ.ord) a)
    let U : Set Γ := ⋃ b, (p b : Set Γ)
    have hsup : (⨆ b : {i : I // i < a}, Cardinal.mk (↥(p b : Set Γ))) ≤ Cardinal.aleph0 :=
      ciSup_le' (fun b => Cardinal.mk_le_aleph0_iff.mpr (p b).finite_toSet.countable)
    have hU : Cardinal.mk U < κ :=
      (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt hΓ.le ha (hsup.trans_lt hΓ))
    obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_compl_of_infinite _ hU).symm
    let f : Γ ↪ Γ := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ Uᶜ))
    obtain ⟨s,hs,hcol⟩ := h f
    refine ⟨s.map f, fun b => Finset.disjoint_left.mpr ?_, by simpa using hs, ?_⟩
    · intro t ht hb
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ht
      exact (e j).prop (Set.mem_iUnion_of_mem b hb)
    · intro i hi j hj hij
      obtain ⟨i',hi',rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j',hj',rfl⟩ := Finset.mem_map.mp hj
      exact hcol hi' hj' (fun he => hij (congrArg f he))
  let step (a : I) (p : (b : I) → b < a → Finset Γ) :=
    Classical.choose (chooseBlock a (fun b => p b b.prop))
  let B : I → Finset Γ := wellFounded_lt.fix step
  have hB (a : I) : (∀ b : {i : I // i < a}, Disjoint (B a) (B b.val)) ∧
      (B a).card = n ∧ HomogeneousIndices color P d (B a) := by
    have e : B a = step a (fun b _ => B b) := wellFounded_lt.fix_eq step a
    rw [e]
    exact Classical.choose_spec (chooseBlock a (fun b => B b))
  have he : Cardinal.mk I = Cardinal.mk Γ := by
    change Cardinal.mk κ.ord.ToType = κ
    rw [Cardinal.mk_toType,Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp he.symm
  refine ⟨B ∘ e, ?_, fun i => (hB (e i)).2⟩
  intro i j hij
  rcases lt_or_gt_of_ne (e.injective.ne hij) with hl | hr
  · exact ((hB (e j)).1 ⟨e i,hl⟩).symm
  · exact (hB (e i)).1 ⟨e j,hr⟩

end OMA.Mo163210

namespace OMA.Mo163210

variable {Γ : Type u} [Infinite Γ]

lemma amplifyPairColor (hΓ : Cardinal.aleph0 < Cardinal.mk Γ) {color : Γ → Γ → Bool}
    (hc : StrongPairColor color) (P : Γ → Finset Γ) (hne : ∀ i, (P i).Nonempty)
    (hp : Pairwise (fun i j => Disjoint (P i) (P j))) (d : Bool) (m : ℕ) :
    ∃ S : Finset Γ, S.card = 2^m ∧ HomogeneousIndices color P d S := by
  classical
  induction m generalizing P with
  | zero =>
    let i : Γ := Classical.choice inferInstance
    exact ⟨{i},by simp, by simp [HomogeneousIndices,Set.Pairwise]⟩
  | succ m ih =>
    have h (f : Γ ↪ Γ) : ∃ S : Finset Γ, S.card = 2^m ∧ HomogeneousIndices color (P ∘ f) d S :=
      ih (P ∘ f) (fun i => hne (f i)) (fun _ _ hn => hp (f.injective.ne hn))
    obtain ⟨B,hB,HB⟩ := packHomogeneous hΓ color P d (2^m) h
    let U (i : Γ) := (B i).biUnion P
    have hu (i : Γ) : (U i).Nonempty := by
      have hb : (B i).Nonempty := Finset.card_pos.mp (by rw [(HB i).1]; positivity)
      obtain ⟨j,hj⟩ := hb
      obtain ⟨a,ha⟩ := hne j
      exact ⟨a, Finset.mem_biUnion.mpr ⟨j,hj,ha⟩⟩
    have hDis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro a hi hj
      obtain ⟨b,hb,hb'⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨b',hc',hc''⟩ := Finset.mem_biUnion.mp hj
      have hbb : b ≠ b' := fun h => (Finset.disjoint_left.mp (hB hij)) hb (h.symm ▸ hc')
      exact (Finset.disjoint_left.mp (hp hbb)) hb' hc''
    obtain ⟨i,j,hij,hf,hb⟩ := hc U hu hDis d
    refine ⟨B i ∪ B j, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (hB hij), (HB i).1, (HB j).1, pow_succ]
      omega
    · intro a ha b ha' hab
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp ha' with ha' | ha'
      · exact (HB i).2 ha ha' hab
      · exact fun s hs t ht => hf s (Finset.mem_biUnion.mpr ⟨a,ha,hs⟩) t (Finset.mem_biUnion.mpr ⟨b,ha',ht⟩)
      · exact fun s hs t ht => hb s (Finset.mem_biUnion.mpr ⟨a,ha,hs⟩) t (Finset.mem_biUnion.mpr ⟨b,ha',ht⟩)
      · exact (HB j).2 ha ha' hab

lemma monochromaticQuarticBlocks (hΓ : Cardinal.aleph0 < Cardinal.mk Γ) {color : Γ → Γ → Bool}
    (hc : StrongPairColor color) (P : Γ → Finset Γ) (hne : ∀ i, (P i).Nonempty)
    (hp : Pairwise (fun i j => Disjoint (P i) (P j))) (d : Bool) (k : ℕ) :
    ∃ e : Fin (k^4) ↪ Γ, Pairwise (fun i j => Cross color d (P (e i)) (P (e j))) := by
  classical
  obtain ⟨S,hS,hcol⟩ := amplifyPairColor hΓ hc P hne hp d (k^4)
  have hcard : Fintype.card (Fin (k^4)) ≤ Fintype.card (↥S) := by
    simp only [Fintype.card_fin,Fintype.card_coe,hS]
    have hn (n : ℕ) : n < 2^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    exact (hn _).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e' := e.trans (Function.Embedding.subtype (· ∈ S))
  exact ⟨e', fun i j h => hcol (e i).prop (e j).prop (e'.injective.ne h)⟩

end OMA.Mo163210

namespace OMA.Mo163210

variable {Γ : Type u}

lemma uniformNatBound (hΓ : Cardinal.aleph0 < Cardinal.mk Γ) (hreg : (Cardinal.mk Γ).IsRegular)
    (f : Γ → ℕ) : ∃ n : ℕ, ∃ e : Γ ↪ Γ, ∀ i, f (e i) ≤ n := by
  classical
  let S (n : ℕ) := {i : Γ | f i ≤ n}
  have he (n : ℕ) : Cardinal.mk (S n) ≤ Cardinal.mk Γ := Cardinal.mk_subtype_le _
  by_contra! h
  have small (n : ℕ) : Cardinal.mk (S n) < Cardinal.mk Γ := by
    refine lt_of_le_of_ne (he n) (fun eq => ?_)
    obtain ⟨e⟩ := Cardinal.eq.mp eq.symm
    obtain ⟨i,hi⟩ := h n (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S n)))
    exact hi.not_ge (e i).prop
  have hsup : (⨆ n, Cardinal.mk (S n)) < Cardinal.mk Γ := by
    apply Cardinal.iSup_lt_lift_of_isRegular hreg _ small
    simpa using hΓ
  have huniv : (⋃ n, S n) = Set.univ := by
    exact Set.eq_univ_of_forall (fun i => Set.mem_iUnion_of_mem (f i) (show f i ≤ f i from le_rfl))
  have hu₀ := Cardinal.mk_iUnion_le_lift S
  have hu₁ : Cardinal.mk (↥(⋃ n, S n)) ≤ Cardinal.aleph0 * (⨆ n, Cardinal.mk (S n)) := by
    simpa [Cardinal.mk_nat] using hu₀
  have hu : Cardinal.mk (↥(⋃ n, S n)) < Cardinal.mk Γ :=
    hu₁.trans_lt (Cardinal.mul_lt_of_lt hΓ.le hΓ hsup)
  rw [huniv,Cardinal.mk_univ] at hu
  exact lt_irrefl _ hu

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators Topology

variable {Γ : Type u} (color : Γ → Γ → Bool) (d : Bool)

lemma normalized_atom_mean {k : ℕ} (hk : k ≠ 0)
    (P : Fin (k^4) → Finset Γ) (hP : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hc : Pairwise (fun i j => Cross color d (P i) (P j)))
    (x : Fin (k^4) → Hilbert Γ) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i, ∃ t ∈ convexHull ℝ (AtomsOn color d (P i)), x i = C • t) :
    ‖((k : ℝ)^2)⁻¹ • (∑ i, colorMap color d (x i))‖ ≤ C / k := by
  choose t ht he using hx
  have hn := colorConvexAssembly color d hk P hP hc t ht
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp_rw [he,map_smul,← Finset.smul_sum,smul_smul]
  have heq : (((k : ℝ)^2)⁻¹ * C) • (∑ i, colorMap color d (t i)) =
      (C / k) • colorMap color d ((k : ℝ)⁻¹ • (∑ i, t i)) := by
    rw [map_smul,map_sum,smul_smul]
    congr 1
    field_simp [hk']
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hn

lemma hilbertAtom_scale {m : ℕ} (P T : Finset Γ) (hTP : T ⊆ P) (hT : T.card ≤ m)
    (h : Hilbert Γ) (hh : ‖h‖ ≤ 2) :
    let C : ℝ := 2*m+1
    ∃ t ∈ AtomsOn color d P, hilbertRestrict (T : Set Γ) h = C • t := by
  classical
  dsimp only
  let C : ℝ := 2*m+1
  have hC : 0 < C := by dsimp [C]; positivity
  let t := C⁻¹ • hilbertRestrict (T : Set Γ) h
  have support : Function.support (fun i => t i) ⊆ (T : Set Γ) := by
    intro i hi
    by_contra ht
    apply hi
    change C⁻¹ * hilbertRestrict (T : Set Γ) h i = 0
    simp [ht]
  have tAtom : t ∈ ColorAtoms color d := by
    apply colorAtom_singleLeaf color d T t support
    have hb (a : Γ) (ha : a ∈ T) : |t a| ≤ C⁻¹ * 2 := by
      change |C⁻¹ * hilbertRestrict (T : Set Γ) h a| ≤ _
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hC.le),hilbertRestrict_apply,Set.indicator_of_mem ha]
      exact mul_le_mul_of_nonneg_left ((lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) h a).trans hh)
        (inv_nonneg.mpr hC.le)
    calc
      _ ≤ ∑ _a ∈ T, C⁻¹ * 2 := Finset.sum_le_sum hb
      _ = T.card * (C⁻¹ * 2) := by simp
      _ ≤ (m : ℝ) * (C⁻¹ * 2) := by gcongr
      _ ≤ 1 := by
        rw [show (m : ℝ) * (C⁻¹ * 2) = (2*m)/C by ring, div_le_iff₀ hC]
        dsimp [C]
        linarith
  refine ⟨t, ⟨tAtom,fun i hi => hTP (support hi)⟩, ?_⟩
  dsimp only [t]
  rw [smul_smul,mul_inv_cancel₀ hC.ne',one_smul]

lemma norm_mean_banach {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} (hk : k ≠ 0) (e : Fin (k^4) → Y) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i, ‖e i‖ ≤ ε / (k : ℝ)^2) : ‖((k : ℝ)^2)⁻¹ • (∑ i, e i)‖ ≤ ε := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
  have hsum : ∑ i, ‖e i‖ ≤ (k : ℝ)^4 * (ε / (k : ℝ)^2) := by
    calc
      _ ≤ ∑ _i : Fin (k^4), ε / (k : ℝ)^2 := Finset.sum_le_sum (fun i _ => he i)
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  field_simp [hk']
  rfl

end OMA.Mo163210

open scoped ENNReal InnerProductSpace
namespace OMA.Mo163210
universe u v w

lemma basisFunctionalSupport_countable {Γ : Type u} {𝕜 : Type v} [RCLike 𝕜]
    [DecidableEq Γ] (f : lp (fun _ : Γ => 𝕜) (2 : ENNReal) →L[𝕜] 𝕜) :
    (Function.support (fun i => f (lp.single 2 i 1))).Countable := by
  let y := (InnerProductSpace.toDual 𝕜 _).symm f
  have hf : InnerProductSpace.toDual 𝕜 _ y = f :=
    (InnerProductSpace.toDual 𝕜 _).apply_symm_apply f
  have hs : (Function.support (fun i => y i)).Countable := by
    have h := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ∞) y).summable.countable_support
    refine h.mono ?_
    intro i hi hn
    have he := congrArg (fun z : lp (fun _ : Γ => 𝕜) (2 : ENNReal) => z i) hn
    exact hi (by simpa [lp.single_apply] using he)
  refine hs.mono ?_
  intro i hi hn
  apply hi
  rw [← hf]
  change ⟪y, lp.single 2 i (1 : 𝕜)⟫_𝕜 = 0
  rw [lp.inner_eq_tsum]
  have hz (j : Γ) : ⟪y j, (lp.single 2 i (1 : 𝕜) : lp (fun _ : Γ => 𝕜) 2) j⟫_𝕜 = 0 := by
    by_cases hj : j = i
    · subst j
      rw [show y i = 0 from hn, inner_zero_left]
    · have hzero : (lp.single 2 i (1 : 𝕜) : lp (fun _ : Γ => 𝕜) 2) j = 0 := by
        exact Pi.single_eq_of_ne hj _
      rw [hzero, inner_zero_right]
  simp only [hz, tsum_zero]

lemma disjoint_subfamily {Γ : Type u} [Infinite Γ]
    (hΓ : Cardinal.aleph0 < Cardinal.mk Γ)
    (F : Γ → Set Γ) (hF : ∀ i, (F i).Countable)
    (hself : ∀ i, i ∈ F i) :
    ∃ g : Γ ↪ Γ, ∀ i j, i ≠ j → g i ∉ F (g j) ∨ g j ∉ F (g i) := by
  let κ := Cardinal.mk Γ
  let I := κ.ord.ToType
  have hchoose (a : I) (p : {b : I // b < a} → Γ) :
      ∃ j : Γ, j ∉ ⋃ b, F (p b) := by
    have ha : Cardinal.mk {b : I // b < a} < κ := by
      change Cardinal.mk {b : κ.ord.ToType // b < a} < κ
      rw [← Ordinal.card_typein (α := κ.ord.ToType) (r := (· < ·)) a]
      exact Cardinal.lt_ord.mp (Ordinal.typein_lt_self (o := κ.ord) a)
    have hsup : (⨆ b, Cardinal.mk (F (p b))) ≤ Cardinal.aleph0 := by
      apply ciSup_le'
      intro b
      exact Cardinal.mk_le_aleph0_iff.mpr (hF (p b))
    have hsmall : Cardinal.mk (↥(⋃ b, F (p b))) < κ :=
      (Cardinal.mk_iUnion_le _).trans_lt
        (Cardinal.mul_lt_of_lt hΓ.le ha (hsup.trans_lt hΓ))
    obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_compl_of_infinite _ hsmall).symm
    obtain ⟨i⟩ := (inferInstance : Nonempty Γ)
    exact ⟨e i, (e i).property⟩
  let step (a : I) (p : (b : I) → b < a → Γ) :=
    Classical.choose (hchoose a (fun b => p b b.property))
  let p : I → Γ := wellFounded_lt.fix step
  have hp (a b : I) (hb : b < a) : p a ∉ F (p b) := by
    have hrec : p a = step a (fun b _ => p b) := wellFounded_lt.fix_eq step a
    have hspec : p a ∉ ⋃ b : {b : I // b < a}, F (p b) := by
      rw [hrec]
      exact Classical.choose_spec (hchoose a (fun b => p b))
    exact fun h => hspec (Set.mem_iUnion_of_mem ⟨b, hb⟩ h)
  have hc : Cardinal.mk I = Cardinal.mk Γ := by
    change Cardinal.mk κ.ord.ToType = κ
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp hc.symm
  have ht (i j : Γ) (hij : i ≠ j) :
      p (e i) ∉ F (p (e j)) ∨ p (e j) ∉ F (p (e i)) :=
    (lt_or_gt_of_ne (fun h => hij (e.injective h))).elim
      (fun h => Or.inr (hp _ _ h)) (fun h => Or.inl (hp _ _ h))
  refine ⟨⟨fun i => p (e i), ?_⟩, ht⟩
  intro i j h
  change p (e i) = p (e j) at h
  by_contra hn
  rcases ht i j hn with hz | hz
  · exact hz (by rw [h]; exact hself _)
  · exact hz (by rw [← h]; exact hself _)


lemma disjoint_supports_of_copy {Γ : Type u} [Infinite Γ] {𝕜 : Type v} [RCLike 𝕜]
    [DecidableEq Γ] (hΓ : Cardinal.aleph0 < Cardinal.mk Γ)
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : lp (fun _ : Γ => 𝕜) (2 : ENNReal) →L[𝕜] Y)
    (ev : Γ → Y →L[𝕜] 𝕜)
    (hc : ∀ y, (Function.support (fun a => ev a y)).Countable) :
    ∃ g : Γ ↪ Γ, Pairwise (fun i j => Disjoint
      (Function.support fun a => ev a (T (lp.single 2 (g i) 1)))
      (Function.support fun a => ev a (T (lp.single 2 (g j) 1)))) := by
  let v (i a : Γ) := ev a (T (lp.single 2 i 1))
  let S (i : Γ) := Function.support (v i)
  let R (a : Γ) := Function.support (fun i => v i a)
  have hR (a : Γ) : (R a).Countable := basisFunctionalSupport_countable ((ev a).comp T)
  let F (i : Γ) := (⋃ a : S i, R a) ∪ {i}
  have hF (i : Γ) : (F i).Countable := by
    let : Countable (S i) := hc _
    exact (Set.countable_iUnion (fun a : S i => hR a)).union (Set.countable_singleton i)
  obtain ⟨g, hg⟩ := disjoint_subfamily hΓ F hF (fun _ => Or.inr rfl)
  refine ⟨g, fun i j hij => Set.disjoint_left.mpr ?_⟩
  intro a hi hj
  exact (hg i j hij).elim
    (fun h => h (Or.inl (Set.mem_iUnion_of_mem (⟨a, hj⟩ : S (g j)) hi)))
    (fun h => h (Or.inl (Set.mem_iUnion_of_mem (⟨a, hi⟩ : S (g i)) hj)))

end OMA.Mo163210
namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators Topology

variable {Γ : Type u} [Infinite Γ]

lemma colorOperatorSmall (hΓ : Cardinal.aleph0 < Cardinal.mk Γ) (hreg : (Cardinal.mk Γ).IsRegular)
    {color : Γ → Γ → Bool} (hc : StrongPairColor color) (d : Bool)
    (T : Hilbert Γ →L[ℝ] ColorSpace color d) (hinj : Function.Injective T) (hT : ∀ z, ‖T z‖ ≤ ‖z‖)
    {ε : ℝ} (hε : 0 < ε) : ∃ z, ‖z‖ = 1 ∧ ‖T z‖ ≤ 3*ε := by
  classical
  obtain ⟨g, hg⟩ := disjoint_supports_of_copy hΓ T (colorEval color d) (colorSupport_countable color d)
  let x (i : Γ) := T (lp.single 2 (g i) 1)
  let W (i : Γ) := colorSupport color d (x i)
  have Wx : Pairwise (fun i j => Disjoint (W i) (W j)) := hg
  have Wne (i : Γ) : (W i).Nonempty := by
    by_contra hn
    have h0 : x i = 0 := by
      apply atomicEval_separates (ColorAtoms color d) (colorAtoms_bound color d)
      intro a
      by_contra hi
      exact hn ⟨a,hi⟩
    have hb : (lp.single 2 (g i) 1 : Hilbert Γ) = 0 := hinj (by simpa [x] using h0)
    have hv := congrArg (fun z : Hilbert Γ => z (g i)) hb
    simp [lp.single_apply] at hv
  have hnorm (i : Γ) : ‖x i‖ < 2 := by
    calc
      _ ≤ ‖(lp.single 2 (g i) (1 : ℝ) : Hilbert Γ)‖ := hT _
      _ < 2 := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  choose h b a hnormH hnormB hsupport hatoms hdec using fun i => colorSpace_lift color d (x i) (hnorm i)
  choose U hU hclose using fun i : Γ => hilbert_approx_finite (h i) hε
  obtain ⟨m,j,hm⟩ := uniformNatBound hΓ hreg (fun i => (U i).card)
  let M : ℝ := 2*m+1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((M+2)/ε)
  have hkpos : 0 < (k : ℝ) := lt_trans (div_pos (by positivity) hε) hk
  have hk0 : k ≠ 0 := by exact_mod_cast hkpos.ne'
  have hmk : (M+2)/(k : ℝ) ≤ ε := by
    have h := (div_lt_iff₀ hε).mp hk
    exact (div_lt_iff₀ hkpos).mpr (by linarith) |>.le
  let δ : ℝ := ε/(k : ℝ)^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose F hf using fun i : Γ => approximateAtoms color d (b (j i)) (a (j i))
    (fun s => (hatoms (j i) s).1) hδ
  let Q (i : Γ) (s : ColorAtoms color d) := (colorAtoms_finite ((hatoms (j i) s).1)).toFinset
  let w (i : Γ) := ∑ s ∈ F i, b (j i) s • a (j i) s
  choose v hv using fun i : Γ => Wne (j i)
  let P (i : Γ) := insert (v i) (U (j i) ∪ (F i).biUnion (Q i))
  have hPU (i : Γ) : U (j i) ⊆ P i := by
    intro p hp
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
  have hPQ (i : Γ) (s : ColorAtoms color d) (hs : s ∈ F i) :
      Function.support (fun p => a (j i) s p) ⊆ (P i : Set Γ) := by
    intro p hp
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s,hs,(Set.Finite.mem_toFinset _).2 hp⟩))
  have hPW (i : Γ) : (P i : Set Γ) ⊆ W (j i) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with he | hp
    · rw [he]
      exact hv i
    rcases Finset.mem_union.mp hp with hU' | hQ'
    · exact hsupport (j i) (hU (j i) hU')
    · obtain ⟨q,hq,hp⟩ := Finset.mem_biUnion.mp hQ'
      exact (hatoms (j i) q).2 ((Set.Finite.mem_toFinset _).1 hp)
  have hP (i : Γ) : (P i).Nonempty := ⟨v i, Finset.mem_insert_self _ _⟩
  have hdis : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i i' he
    exact Finset.disjoint_left.mpr (fun z hz hz' =>
      (Set.disjoint_left.mp (Wx (j.injective.ne he))) (hPW i hz) (hPW i' hz'))
  obtain ⟨e,he⟩ := monochromaticQuarticBlocks hΓ hc P hP hdis d k
  let f := e.trans j
  let hh (i : Fin (k^4)) := hilbertRestrict (U (f i) : Set Γ) (h (f i))
  let errorH (i : Fin (k^4)) := h (f i) - hh i
  let errorA (i : Fin (k^4)) := (∑' s, b (f i) s • colorMap color d (a (f i) s)) - colorMap color d (w (e i))
  let H := colorMap color d
  let scalar : ℝ := ((k : ℝ)^2)⁻¹
  have hcH : ‖scalar • (∑ i, H (hh i))‖ ≤ M/k := by
    apply normalized_atom_mean color d hk0 (P ∘ e) (fun i j hij => hdis (e.injective.ne hij)) he _ hM.le
    intro i
    obtain ⟨r, hr, hR⟩ := hilbertAtom_scale color d (P (e i)) (U (f i)) (hPU _) (hm (e i)) _ (hnormH (f i))
    exact ⟨r,subset_convexHull ℝ _ hr,hR⟩
  have hcA : ‖scalar • (∑ i, H (w (e i)))‖ ≤ 2/k := by
    apply normalized_atom_mean color d hk0 (P ∘ e) (fun i j hij => hdis (e.injective.ne hij)) he _ (by norm_num)
    intro i
    refine ⟨(2⁻¹ : ℝ) • w (e i), ?_, ?_⟩
    · exact finiteAtoms_convex color d (b (f i)) (a (f i)) (F (e i)) (P (e i))
        (fun s hs => ⟨(hatoms (f i) s).1,hPQ (e i) s hs⟩) (hnormB (f i))
    · rw [smul_smul,show (2 : ℝ)*2⁻¹ = 1 by norm_num,one_smul]
  have herrorA : ‖scalar • (∑ i, errorA i)‖ ≤ ε :=
    norm_mean_banach hk0 errorA hε.le (fun i => (hf (e i)).le)
  have herrorH : ‖scalar • (∑ i, H (errorH i))‖ ≤ ε := by
    rw [← map_sum,← map_smul]
    apply le_trans (colorMap_nonexpanding color d _)
    apply hilbert_normalized_sum_bound hk0 errorH ?_ hε.le (fun i => (hclose (f i)).le)
    have hsub (i : Fin (k^4)) : Function.support (fun p => errorH i p) ⊆ W (f i) := by
      intro p hp
      by_contra hp'
      have hz : h (f i) p = 0 := by
        by_contra hz
        exact hp' (hsupport (f i) hz)
      apply hp
      change h (f i) p - hilbertRestrict (U (f i) : Set Γ) (h (f i)) p = 0
      simp [hz]
    exact fun i j hij => Set.disjoint_of_subset_left (hsub i)
      (Set.disjoint_of_subset_right (hsub j) (Wx (f.injective.ne hij)))
  let z := scalar • (∑ i : Fin (k^4), (lp.single 2 (g (f i)) 1 : Hilbert Γ))
  have hz : ‖z‖ = 1 := by
    have hpair : Pairwise (fun i j : Fin (k^4) => Disjoint
        (Function.support (fun p => (lp.single 2 (g (f i)) 1 : Hilbert Γ) p))
        (Function.support (fun p => (lp.single 2 (g (f j)) 1 : Hilbert Γ) p))) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro p hp hq
      have hp' : p = g (f i) := by by_contra h; exact hp (by simp [lp.single_apply,Pi.single_eq_of_ne h])
      have hq' : p = g (f j) := by by_contra h; exact hq (by simp [lp.single_apply,Pi.single_eq_of_ne h])
      exact hij (f.injective (g.injective (hp'.symm.trans hq')))
    have heq : ‖z‖^2 = 1 := by
      dsimp only [z,scalar]
      rw [norm_smul,mul_pow,hilbert_sum_sq _ _ hpair]
      simp only [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one, one_pow, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), inv_pow, ← pow_mul]
      exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hkpos))
    nlinarith only [heq,norm_nonneg z]
  have hsplit (i : Fin (k^4)) : x (f i) = H (hh i) + H (w (e i)) + H (errorH i) + errorA i := by
    dsimp only [H,errorH,errorA]
    rw [hdec (f i),map_sub]
    abel
  refine ⟨z,hz,?_⟩
  change ‖T (scalar • (∑ i : Fin (k^4), (lp.single 2 (g (f i)) 1 : Hilbert Γ)))‖ ≤ _
  rw [map_smul,map_sum]
  change ‖scalar • (∑ i, x (f i))‖ ≤ _
  simp_rw [hsplit,Finset.sum_add_distrib,smul_add]
  calc
    _ ≤ (‖scalar • (∑ i, H (hh i))‖ + ‖scalar • (∑ i, H (w (e i)))‖) +
          ‖scalar • (∑ i, H (errorH i))‖ + ‖scalar • (∑ i, errorA i)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 3*ε := by
      linarith [show M/(k : ℝ) + 2/(k : ℝ) ≤ ε by rwa [← add_div]]

end OMA.Mo163210

namespace OMA.Mo163210

open scoped ENNReal InnerProductSpace BigOperators Topology
open OMA.S_mo_163210

variable {Γ : Type u} [Infinite Γ]

lemma colorSpace_no_copy (hΓ : Cardinal.aleph0 < Cardinal.mk Γ) (hreg : (Cardinal.mk Γ).IsRegular)
    {color : Γ → Γ → Bool} (hc : StrongPairColor color) (d : Bool) :
    ¬ ContainsL2Copy ℝ Γ (ColorSpace color d) := by
  rintro ⟨S,⟨e⟩⟩
  let C := ‖e.toContinuousLinearMap‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  let E := S.subtypeL.comp e.toContinuousLinearMap
  let T := C⁻¹ • E
  have hinj : Function.Injective T := by
    change Function.Injective (fun x => C⁻¹ • E x)
    intro x y he
    apply e.injective
    apply Subtype.ext
    exact (smul_right_injective _ (inv_ne_zero hC.ne')) he
  have hT (z : Hilbert Γ) : ‖T z‖ ≤ ‖z‖ := by
    change ‖C⁻¹ • E z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hC.le), ← div_eq_inv_mul,div_le_iff₀ hC]
    calc
      _ = ‖e z‖ := rfl
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖z‖ := e.toContinuousLinearMap.le_opNorm z
      _ ≤ ‖z‖ * C := by dsimp [C]; nlinarith [norm_nonneg z]
  let K := ‖e.symm.toContinuousLinearMap‖ * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlower (z : Hilbert Γ) : ‖z‖ ≤ K * ‖T z‖ := by
    have he := e.symm.toContinuousLinearMap.le_opNorm (e z)
    change ‖e.symm (e z)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e z‖ at he
    rw [e.symm_apply_apply] at he
    change ‖z‖ ≤ K * ‖C⁻¹ • E z‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hC.le)]
    dsimp only [K]
    rw [← mul_assoc, mul_assoc ‖e.symm.toContinuousLinearMap‖ C (C⁻¹),mul_inv_cancel₀ hC.ne',mul_one]
    exact he
  let δ : ℝ := 1/(6*(K+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z,hz,hz'⟩ := colorOperatorSmall hΓ hreg hc d T hinj hT hδ
  have he := (hlower z).trans (mul_le_mul_of_nonneg_left hz' hK)
  rw [hz] at he
  have hk : K * (3*δ) < 1 := by
    dsimp [δ]
    rw [show K * (3 * (1/(6*(K+1)))) = (3*K)/(6*(K+1)) by ring]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact (not_lt_of_ge he) hk

lemma colorProduct_copy (color : Γ → Γ → Bool) :
    ContainsL2Copy ℝ Γ ((i : Fin 2) → ColorSpace color (decide (i = 1))) := by
  let E (i : Fin 2) := ColorSpace color (decide (i=1))
  let J : Hilbert Γ →L[ℝ] ((i : Fin 2) → E i) := ContinuousLinearMap.pi (fun i => colorMap color (decide (i=1)))
  have hJ (z : Hilbert Γ) : ‖z‖ ≤ 4 * ‖J z‖ := by
    apply (colorMap_lower color z).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le (norm_le_pi_norm (J z) 0) (norm_le_pi_norm (J z) 1)
  have hAnti : AntilipschitzWith 4 J := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hJ (x-y)
  exact ⟨J.range,⟨J.equivRange hAnti.injective (hAnti.isClosed_range J.uniformContinuous)⟩⟩

lemma disproof_ofStrongPairColor (hΓ : Cardinal.aleph0 < Cardinal.mk Γ) (hreg : (Cardinal.mk Γ).IsRegular)
    {color : Γ → Γ → Bool} (hc : StrongPairColor color) : ¬ (type_of% @OMA.S_mo_163210.main.{u,0,u}) := by
  intro h
  let X (i : Fin 2) := ColorSpace color (decide (i=1))
  have hn (i : Fin 2) : ¬ ContainsL2Copy ℝ Γ (X i) := colorSpace_no_copy hΓ hreg hc _
  exact h Γ ℝ 2 X hn (colorProduct_copy color)

end OMA.Mo163210

namespace OMA.Mo163210.Walks

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A]

structure LadderSystem (A : Type u) [LinearOrder A] where
  C : A → Set A
  below : ∀ {b x}, x ∈ C b → x < b
  cofinal : ∀ {a b}, a < b → ∃ x ∈ C b, a ≤ x

variable (L : LadderSystem A)

local instance (priority := high) : WellFoundedRelation A := ⟨(· < ·),wellFounded_lt⟩

def stepSet (a b : A) : Set A := {x | x ∈ L.C b ∧ a ≤ x}

lemma stepSet_nonempty {a b : A} (h : a < b) : (stepSet L a b).Nonempty := by
  obtain ⟨x,hx,he⟩ := L.cofinal h
  exact ⟨x,hx,he⟩

noncomputable def step {a b : A} (h : a < b) : A := wellFounded_lt.min _ (stepSet_nonempty L h)

lemma step_mem {a b : A} (h : a < b) : step L h ∈ stepSet L a b :=
  wellFounded_lt.min_mem _ _

lemma step_lower {a b : A} (h : a < b) : a ≤ step L h := (step_mem L h).2

lemma step_lt {a b : A} (h : a < b) : step L h < b := L.below (step_mem L h).1

lemma step_le {a b x : A} (h : a < b) (hx : x ∈ stepSet L a b) : step L h ≤ x :=
  le_of_not_gt (wellFounded_lt.not_lt_min _ hx)

noncomputable def trace (a b : A) : List A :=
  if h : a < b then b :: trace a (step L h) else []
termination_by b
decreasing_by exact step_lt L h

lemma trace_of_lt {a b : A} (h : a < b) : trace L a b = b :: trace L a (step L h) := by
  rw [trace,dif_pos h]

lemma trace_of_not_lt {a b : A} (h : ¬ a < b) : trace L a b = [] := by
  rw [trace,dif_neg h]

theorem trace_mem_gt {a b x : A} (hx : x ∈ trace L a b) : a < x := by
  by_cases hb : a < b
  · rw [trace_of_lt L hb] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact trace_mem_gt hx
  · rw [trace_of_not_lt L hb] at hx
    exact (List.not_mem_nil hx).elim
termination_by b
decreasing_by exact step_lt L hb

lemma step_agrees {a d b : A} (had : a < d) (hdb : d < b)
    (hg : ∀ x ∈ L.C b, x < d → x < a) : step L (had.trans hdb) = step L hdb := by
  have hC : step L hdb ∈ stepSet L a b := ⟨(step_mem L hdb).1,had.le.trans (step_lower L hdb)⟩
  refine le_antisymm (step_le L _ hC) (step_le L _ ⟨(step_mem L _).1, ?_⟩)
  by_contra! h
  exact (not_lt_of_ge (step_lower L (had.trans hdb))) (hg _ (step_mem L _).1 h)

lemma trace_append {a d b : A} (had : a < d) (hdb : d ≤ b)
    (hg : ∀ y ∈ trace L d b, ∀ x ∈ L.C y, x < d → x < a) :
    trace L a b = trace L d b ++ trace L a d := by
  rcases hdb.lt_or_eq with h | he
  · have hb : b ∈ trace L d b := by rw [trace_of_lt L h]; simp
    have hs := step_agrees L had h (hg b hb)
    rw [trace_of_lt L (had.trans h),trace_of_lt L h,hs,List.cons_append]
    congr 1
    apply trace_append had (step_lower L h)
    intro y hy
    apply hg y
    rw [trace_of_lt L h]
    exact List.mem_cons_of_mem _ hy
  · subst b
    rw [trace_of_not_lt L (lt_irrefl d),List.nil_append]
termination_by b
decreasing_by exact step_lt L h

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

variable {A R C : Type*} [LinearOrder A] [LinearOrder R]

noncomputable def markedPairs (mark : A → Prop) (xs : List A) : Finset (A × A) := by
  classical
  exact (xs.toFinset ×ˢ xs.toFinset).filter (fun xy => xy.1 < xy.2 ∧ mark xy.2)

lemma markedPairs_iff (mark : A → Prop) (xs : List A) (xy : A × A) :
    xy ∈ markedPairs mark xs ↔ xy.1 ∈ xs ∧ xy.2 ∈ xs ∧ xy.1 < xy.2 ∧ mark xy.2 := by
  classical
  simp [markedPairs,and_assoc]

lemma existsMarkedBest (mark : A → Prop) (rank : A → A → R) (xs : List A)
    (hne : (markedPairs mark xs).Nonempty) : ∃ xy ∈ markedPairs mark xs,
      ∀ zw ∈ markedPairs mark xs, rank zw.1 zw.2 ≤ rank xy.1 xy.2 :=
  Finset.exists_max_image _ (fun xy => rank xy.1 xy.2) hne

noncomputable def wordDecode (mark : A → Prop) (rank : A → A → R) (tag : A → C)
    (defaultValue : C) (xs : List A) : C := by
  classical
  exact if h : (markedPairs mark xs).Nonempty then tag ((existsMarkedBest mark rank xs h).choose.2)
    else defaultValue

lemma wordDecode_of_unique_high (mark : A → Prop) (rank : A → A → R) (tag : A → C)
    (defaultValue : C) (xs : List A) {pivot p : A} {r : R}
    (hm : (p,pivot) ∈ markedPairs mark xs) (hh : r < rank p pivot)
    (hunique : ∀ xy ∈ markedPairs mark xs, r < rank xy.1 xy.2 → xy.2 = pivot) :
    wordDecode mark rank tag defaultValue xs = tag pivot := by
  classical
  have hn : (markedPairs mark xs).Nonempty := ⟨_,hm⟩
  rw [wordDecode,dif_pos hn]
  let xy := (existsMarkedBest mark rank xs hn).choose
  have he := (existsMarkedBest mark rank xs hn).choose_spec
  exact congrArg tag (hunique xy he.1 (hh.trans_le (he.2 (p,pivot) hm)))

lemma separated_word_decode (mark : A → Prop) (rank : A → A → R) (tag : A → C)
    (defaultValue : C) {α β : A} {r : R} {xs ys : List A} {U V root : Finset A}
    (αx : α ∈ xs) (βy : β ∈ ys) (marked : mark β) (hαβ : α < β)
    (hlarge : r < rank α β) (hx : ∀ a ∈ xs, a ∈ U) (hy : ∀ a ∈ ys, a ∈ V)
    (hU : ∀ a ∈ U, a < β) (hV : ∀ a ∈ V, a < β → a ∈ root)
    (hrootU : root ⊆ U) (hrootV : root ⊆ V)
    (rU : ∀ x ∈ U, ∀ y ∈ U, x < y → mark y → rank x y ≤ r)
    (rV : ∀ x ∈ V, ∀ y ∈ V, x < y → mark y → rank x y ≤ r)
    (mono : ∀ {x y z}, x ≤ y → y < z → rank x z ≤ rank y z) :
    wordDecode mark rank tag defaultValue (xs ++ ys) = tag β := by
  classical
  apply wordDecode_of_unique_high _ _ _ _ _ (p := α) (r := r)
  · exact (markedPairs_iff _ _ _).mpr ⟨List.mem_append_left ys αx,List.mem_append_right xs βy,hαβ,marked⟩
  · exact hlarge
  · rintro ⟨a,b⟩ hp hhigh
    change r < rank a b at hhigh
    obtain ⟨ha,hb,hab,hm⟩ := (markedPairs_iff _ _ _).mp hp
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact (not_lt_of_ge (rU a (hx a ha) b (hx b hb) hab hm) hhigh).elim
    · by_cases eq : b = β
      · exact eq
      · have hbV := hy b hb
        by_cases hlt : b < β
        · exact (not_lt_of_ge (rU a (hx a ha) b (hrootU (hV b hbV hlt)) hab hm) hhigh).elim
        · have hb' : β < b := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm eq)
          have hRank := (mono (hU a (hx a ha)).le hb').trans (rV β (hy β βy) b hbV hb' hm)
          exact (not_lt_of_ge hRank hhigh).elim
    · have ha' := hV a (hy a ha) (hab.trans (hU b (hx b hb)))
      exact (not_lt_of_ge (rU a (hrootU ha') b (hx b hb) hab hm) hhigh).elim
    · exact (not_lt_of_ge (rV a (hy a ha) b (hy b hb) hab hm) hhigh).elim

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

variable {A K C : Type*}

abbrev FiniteMarker (K : Type*) := Finset (K × Bool)

def Consistent (f : A → K → Bool) (a : A) (p : FiniteMarker K) : Prop :=
  ∀ x ∈ p, f a x.1 = x.2

lemma exclusiveMarker (f : A → K → Bool) (hf : Function.Injective f) (a : A) (U : Finset A)
    (ha : a ∉ U) : ∃ p : FiniteMarker K, Consistent f a p ∧ ∀ u ∈ U, ¬ Consistent f u p := by
  classical
  have hpoint (u : U) : ∃ k, f a k ≠ f u.val k := by
    by_contra! h
    exact ha ((hf (funext h)) ▸ u.prop)
  choose pick hp using hpoint
  let p := U.attach.image (fun u => (pick u,f a (pick u)))
  refine ⟨p,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    rfl
  · intro u hu hU
    have hmem : (pick ⟨u,hu⟩,f a (pick ⟨u,hu⟩)) ∈ p := Finset.mem_image.mpr ⟨⟨u,hu⟩,Finset.mem_attach _ _,rfl⟩
    exact hp ⟨u,hu⟩ (hU _ hmem).symm

noncomputable def markerSelect (f : A → K → Bool) (p : FiniteMarker K) (xs : List A) : Option A := by
  classical
  exact xs.find? (fun a => decide (Consistent f a p))

lemma markerSelect_prefix (f : A → K → Bool) (p : FiniteMarker K) (a : A)
    (initial tail : List A) (ha : Consistent f a p) (hpre : ∀ b ∈ initial, ¬ Consistent f b p) :
    markerSelect f p (initial ++ a :: tail) = some a := by
  classical
  induction initial with
  | nil => simp [markerSelect,ha,List.find?]
  | cons b bs ih =>
    have hb := hpre b (List.mem_cons_self)
    change (b :: (bs ++ a :: tail)).find? (fun v => decide (Consistent f v p)) = _
    simp only [List.find?_cons,decide_eq_false hb,Bool.false_eq_true,if_false]
    exact ih (fun c hc => hpre c (List.mem_cons_of_mem _ hc))

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Order

universe u

lemma largeFiber {A K : Type u} (hreg : (Cardinal.mk A).IsRegular)
    (hsmall : Cardinal.mk K < Cardinal.mk A) (f : A → K) :
    ∃ k, Cardinal.mk {a : A // f a = k} = Cardinal.mk A := by
  let S (k : K) := {a : A | f a = k}
  by_contra! h
  have hlt (k : K) : Cardinal.mk (S k) < Cardinal.mk A :=
    lt_of_le_of_ne (Cardinal.mk_subtype_le _) (h k)
  have hs : (⨆ k, Cardinal.mk (S k)) < Cardinal.mk A := Cardinal.iSup_lt_of_isRegular hreg hsmall hlt
  have hall : (⋃ k, S k) = Set.univ := Set.eq_univ_of_forall (fun a => Set.mem_iUnion_of_mem (f a) rfl)
  have hu := (Cardinal.mk_iUnion_le S).trans_lt (Cardinal.mul_lt_of_lt hreg.1 hsmall hs)
  rw [hall,Cardinal.mk_univ] at hu
  exact lt_irrefl _ hu

lemma stationary_tail {A : Type u} [LinearOrder A] [WellFoundedLT A] [NoMaxOrder A]
    (hcof : cof A ≠ ℵ₀) {S : Set A} (hS : IsStationary S) (a : A) :
    IsStationary (S ∩ Set.Ioi a) := by
  have hclub : IsClub (Set.Ioi a) := by
    constructor
    · intro T hT hne _ b hb
      obtain ⟨x,hx⟩ := hne
      exact (hT hx).trans_le (hb.1 hx)
    · intro b
      obtain ⟨x,hx⟩ := exists_gt (max a b)
      exact ⟨x, (le_max_left _ _).trans_lt hx,(le_max_right _ _).trans hx.le⟩
  intro R hR
  obtain ⟨b,hb,hb'⟩ := hS (hclub.inter hcof hR)
  exact ⟨b,⟨hb,hb'.1⟩,hb'.2⟩

lemma ulamStationary {A K : Type u} [LinearOrder A] [WellFoundedLT A] [NoMaxOrder A]
    (hreg : (Cardinal.mk A).IsRegular) (hwide : ℵ₀ < Cardinal.mk A) (hcof : cof A = Cardinal.mk A)
    (hsmall : Cardinal.mk K < Cardinal.mk A) (inj : ∀ a : A, (Set.Iio a) ↪ K)
    {S : Set A} (hS : IsStationary S) :
    ∃ T : A → Set A, Pairwise (fun i j => Disjoint (T i) (T j)) ∧ ∀ i, T i ⊆ S ∧ IsStationary (T i) := by
  classical
  let R (a : A) (k : K) := {b : A | b ∈ S ∧ ∃ h : a < b, inj b ⟨a,h⟩ = k}
  have hcof' : cof A ≠ ℵ₀ := hcof ▸ hwide.ne'
  have hR (a : A) : ∃ k, IsStationary (R a k) := by
    have he : (⋃ k, R a k) = S ∩ Set.Ioi a := by
      ext b
      constructor
      · intro h
        obtain ⟨k,hb,hab,he⟩ := Set.mem_iUnion.mp h
        exact ⟨hb,hab⟩
      · intro h
        exact Set.mem_iUnion_of_mem (inj b ⟨a,h.2⟩) ⟨h.1,h.2,rfl⟩
    apply (isStationary_iUnion_iff hcof' (by simpa [hcof] using hsmall)).mp
    rw [he]
    exact stationary_tail hcof' hS a
  choose k hk using hR
  obtain ⟨k₀,hk₀⟩ := largeFiber hreg hsmall k
  obtain ⟨e⟩ := Cardinal.eq.mp hk₀.symm
  let T (a : A) := R (e a).val k₀
  refine ⟨T,?_,?_⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro z ⟨_,ha,hea⟩ ⟨_,hb,heb⟩
    have he := (inj z).injective (hea.trans heb.symm)
    have hval : (e a).val = (e b).val := congrArg (fun t : Set.Iio z => t.val) he
    exact hab (e.injective (Subtype.ext hval))
  · intro a
    refine ⟨fun _ h => h.1,?_⟩
    have he : k (e a).val = k₀ := (e a).prop
    change IsStationary (R (e a).val k₀)
    exact (congrArg (fun q => IsStationary (R (e a).val q)) he) ▸ hk (e a).val

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u v

-- The ordinal cofinality helpers below are reused from the S142 mo-491586 proof.
abbrev Z (μ : Cardinal.{u}) := μ.ord.ToType

theorem point_lt {μ : Cardinal.{u}} {x y : Z μ} : x.toOrd.val < y.toOrd.val ↔ x < y :=
  Ordinal.ToType.mk.symm.lt_iff_lt

theorem point_le {μ : Cardinal.{u}} {x y : Z μ} : x.toOrd.val ≤ y.toOrd.val ↔ x ≤ y :=
  Ordinal.ToType.mk.symm.le_iff_le

theorem cof_nonmax {μ : Cardinal.{u}} (h : ℵ₀ < μ.ord.cof) : NoMaxOrder (Z μ) := by
  constructor
  intro x
  by_contra! hmax
  have hc : IsCofinal ({x} : Set (Z μ)) := fun y => ⟨x, rfl, hmax y⟩
  have hh := Order.cof_le hc
  rw [cof_toType, mk_singleton] at hh
  exact (h.trans_le hh).not_ge one_le_aleph0

theorem ord_lub {μ : Cardinal.{u}} {ι : Type v} [Small.{u} ι] (f : ι → Z μ)
    (h : (⨆ i, (f i).toOrd.val) < μ.ord) :
    IsLUB (Set.range f) (Ordinal.ToType.mk ⟨⨆ i, (f i).toOrd.val, h⟩) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change (f i).toOrd ≤ Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)
    rw [OrderIso.symm_apply_apply]
    exact Ordinal.le_iSup (fun i => (f i).toOrd.val) i
  · intro b hb
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change Ordinal.ToType.mk.symm (Ordinal.ToType.mk _) ≤ b.toOrd
    rw [OrderIso.symm_apply_apply]
    apply Ordinal.iSup_le
    intro i
    exact Ordinal.ToType.mk.symm.monotone (hb ⟨i, rfl⟩)

theorem initial_small {ρ : Cardinal.{u}} (b : Z ρ) : #(Set.Iio b) < ρ := by
  simpa only [mk_ord_toType] using (mk_Iio_lt b (by simp [mk_ord_toType]))

/-- An ordinal below the initial ordinal of rho with a cofinal subset
of cardinality at most delta. -/
def Reaches {ρ : Cardinal.{u}} (δ : Cardinal.{u}) (b : Z ρ) (D : Set (Z ρ)) :=
  #D ≤ δ ∧ D ⊆ Set.Iio b ∧ ∀ a < b, ∃ x ∈ D, a < x


theorem diagonalClub {μ : Cardinal.{u}} (reg : μ.IsRegular) (hwide : ℵ₀ < μ)
    (C : Z μ → Set (Z μ)) (hC : ∀ i, IsClub (C i)) :
    IsClub {b | ∀ a < b, b ∈ C a} := by
  classical
  have hcof : ℵ₀ < μ.ord.cof := by rwa [reg.cof_ord]
  letI : NoMaxOrder (Z μ) := cof_nonmax hcof
  have hcof' : Order.cof (Z μ) ≠ ℵ₀ := by
    rw [cof_toType,reg.cof_ord]
    exact hwide.ne'
  constructor
  · intro s hs hne _ b hb a ha
    let r := s ∩ Set.Ioi a
    have ex : r.Nonempty := by
      by_contra h
      have he : a ∈ upperBounds s := by
        intro z hz
        by_contra! he
        exact h ⟨z,hz,he⟩
      exact ha.not_ge (hb.2 he)
    have hl : IsLUB r b := by
      refine ⟨fun z hz => hb.1 hz.1,fun k hk => hb.2 (fun z hz => ?_)⟩
      by_cases hz' : a < z
      · exact hk ⟨hz,hz'⟩
      · obtain ⟨x,hx⟩ := ex
        exact (le_of_not_gt hz').trans (hx.2.le.trans (hk hx))
    exact (hC a).isLUB_mem (fun z hz => hs hz.1 a hz.2) ex hl
  · intro b
    have iclub (x : Z μ) : IsClub (⋂ a : Set.Iic x, C a.val) := by
      refine IsClub.iInter (f := fun a : Set.Iic x => C a.val) hcof' ?_ (fun a => hC a.val)
      rw [Cardinal.lift_id,Cardinal.lift_id,cof_toType,reg.cof_ord]
      have hm : #(Set.Iic x) ≤ #(Set.Iio (Order.succ x)) := by
        apply Cardinal.mk_le_of_injective (f := fun a => (⟨a.val,a.prop.trans_lt (Order.lt_succ x)⟩ : Set.Iio (Order.succ x)))
        exact fun _ _ he => Subtype.ext (congrArg (fun w : Set.Iio (Order.succ x) => w.val) he)
      exact hm.trans_lt (initial_small _)
    have ex (x : Z μ) : ∃ y > x, y ∈ ⋂ a : Set.Iic x, C a.val := by
      obtain ⟨y,hy⟩ := exists_gt x
      obtain ⟨z,hz,hzy⟩ := (iclub x).isCofinal y
      exact ⟨z,hy.trans_le hzy,hz⟩
    choose step hstep using ex
    let f (n : ℕ) : Z μ := Nat.rec b (fun _ x => step x) n
    have hf (n : ℕ) : f n < f (n+1) := (hstep (f n)).1
    have hmono : Monotone f := monotone_nat_of_le_succ (fun i => (hf i).le)
    let g (n : ULift.{u} ℕ) := f n.down
    have hlt : (⨆ i, (g i).toOrd.val) < μ.ord :=
      Ordinal.iSup_lt_of_lt_cof (a := μ.ord) (α := ULift.{u} ℕ) (by simpa using hcof) (fun i => (g i).toOrd.prop)
    let x := Ordinal.ToType.mk ⟨⨆ i, (g i).toOrd.val, hlt⟩
    have hx : IsLUB (Set.range g) x := ord_lub g hlt
    refine ⟨x,?_,hx.1 (show b ∈ Set.range g from ⟨⟨0⟩,rfl⟩)⟩
    intro a ha
    obtain ⟨n,hn⟩ : ∃ n : ℕ, a < f n := by
      by_contra! h
      exact ha.not_ge (hx.2 (by rintro _ ⟨i,rfl⟩; exact h i.down))
    let r : Set (Z μ) := Set.range fun m : ℕ => f (n+m+1)
    have hr : IsLUB r x := by
      refine ⟨?_,?_⟩
      · rintro w ⟨i,rfl⟩
        exact hx.1 ⟨⟨n+i+1⟩,rfl⟩
      · intro w hw
        apply hx.2
        rintro _ ⟨i,rfl⟩
        exact (hmono (show i.down ≤ n+i.down+1 by omega)).trans (hw ⟨i.down,rfl⟩)
    apply (hC a).isLUB_mem _ (show r.Nonempty from ⟨f (n+0+1),0,rfl⟩) hr
    rintro z ⟨m,rfl⟩
    have hm : a ≤ f (n+m) := hn.le.trans (hmono (by omega))
    exact Set.mem_iInter.mp (hstep (f (n+m))).2 ⟨a,hm⟩

theorem stationaryFodor {μ : Cardinal.{u}} (reg : μ.IsRegular) (hwide : ℵ₀ < μ)
    {S : Set (Z μ)} (hS : IsStationary S) (f : S → Z μ) (hr : ∀ x, f x < x.val) :
    ∃ b, IsStationary {x | ∃ hx : x ∈ S, f ⟨x,hx⟩ = b} := by
  classical
  by_contra! h
  choose C hC hd using fun i => not_isStationary_iff.mp (h i)
  obtain ⟨x,hx,he⟩ := hS (diagonalClub reg hwide C hC)
  have hm : x ∈ {y | ∃ hy : y ∈ S, f ⟨y,hy⟩ = f ⟨x,hx⟩} := ⟨hx,rfl⟩
  exact (Set.disjoint_left.mp (hd (f ⟨x,hx⟩))) hm (he _ (hr ⟨x,hx⟩))

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

-- Reused from the S142 mo-491586 proof.
theorem club_closure {μ : Cardinal.{u}} (h : ℵ₀ < μ.ord.cof)
    (F : Z μ → Z μ) (hF : Monotone F) : IsClub {x | ∀ y < x, F y ≤ x} := by
  classical
  let := cof_nonmax h
  constructor
  · intro d hd hn _ x hx y hy
    obtain ⟨z, hz, hyz⟩ : ∃ z ∈ d, y < z := by
      by_contra! hh
      exact hy.not_ge (hx.2 hh)
    exact (hd hz y hyz).trans (hx.1 hz)
  · intro x
    let step (y : Z μ) := Classical.choose (exists_gt (max y (F y)))
    have hstep (y : Z μ) : max y (F y) < step y := Classical.choose_spec (exists_gt _)
    let f (n : ULift.{u} ℕ) : Z μ := Nat.rec x (fun _ y => step y) n.down
    have hlt : (⨆ i, (f i).toOrd.val) < μ.ord :=
      Ordinal.iSup_lt_of_lt_cof (a := μ.ord) (α := ULift.{u} ℕ) (by simpa using h) (fun i => (f i).toOrd.prop)
    let b := Ordinal.ToType.mk ⟨⨆ i, (f i).toOrd.val, hlt⟩
    have hb : IsLUB (Set.range f) b := ord_lub f hlt
    refine ⟨b, ?_, hb.1 (show f ⟨0⟩ ∈ Set.range f from ⟨⟨0⟩, rfl⟩)⟩
    intro y hy
    obtain ⟨n, hn⟩ : ∃ n, y < f n := by
      by_contra! hh
      exact hy.not_ge (hb.2 (by rintro _ ⟨n, rfl⟩; exact hh n))
    exact (hF hn.le).trans ((le_max_right _ _ |>.trans (hstep (f n)).le).trans
      (hb.1 (show f ⟨n.down+1⟩ ∈ Set.range f from ⟨⟨n.down+1⟩, rfl⟩)))

theorem club_accumulation {Λ : Cardinal.{u}} (hΛ : Λ.IsRegular) (hω : ℵ₀ < Λ)
    (s : Set (Z Λ)) (hs : ∀ a, ∃ t ∈ s, a < t) :
    IsClub {b | ∀ a < b, ∃ t ∈ s, a < t ∧ t < b} := by
  classical
  constructor
  · intro d hd hn _ b hb a ha
    obtain ⟨z, hz, haz⟩ : ∃ z ∈ d, a < z := by
      by_contra! hall
      exact ha.not_ge (hb.2 hall)
    obtain ⟨t, ht, hat, htz⟩ := hd hz a haz
    exact ⟨t, ht, hat, htz.trans_le (hb.1 hz)⟩
  · intro a
    choose g hg hstrict using hs
    let x : ℕ → Z Λ := fun n => g^[n] (g a)
    have hstep (n : ℕ) : x n < x (n + 1) := by
      simpa only [x, Function.iterate_succ_apply'] using hstrict (x n)
    have hxS (n : ℕ) : x n ∈ s := by
      cases n with
      | zero => exact hg a
      | succ n => simpa only [x, Function.iterate_succ_apply'] using hg (x n)
    have hsup : (⨆ n, (x n).toOrd.val) < Λ.ord := by
      exact Ordinal.lift_iSup_lt_of_lt_cof (by simpa [hΛ.cof_ord] using hω)
        (fun n => (x n).toOrd.prop)
    let b : Z Λ := Ordinal.ToType.mk ⟨_, hsup⟩
    have hL : IsLUB (Set.range x) b := ord_lub x hsup
    refine ⟨b, ?_, (hstrict a).le.trans (hL.1 ⟨0, rfl⟩)⟩
    intro u hu
    obtain ⟨n, hn⟩ : ∃ n, u < x n := by
      by_contra! hh
      exact hu.not_ge (hL.2 (by rintro _ ⟨n, rfl⟩; exact hh n))
    exact ⟨x n, hxS n, hn, (hstep n).trans_le (hL.1 ⟨n+1, rfl⟩)⟩

theorem closureOfFiniteSets {μ : Cardinal.{u}} (reg : μ.IsRegular) (hwide : ℵ₀ < μ)
    (F : Z μ → Finset (Z μ)) : IsClub {b | ∀ a < b, ∀ x ∈ F a, x < b} := by
  classical
  have hcof : ℵ₀ < μ.ord.cof := by rwa [reg.cof_ord]
  letI : NoMaxOrder (Z μ) := cof_nonmax hcof
  let maxAt (a : Z μ) := (insert a (F a)).max' (Finset.insert_nonempty _ _)
  let g (a : Z μ) := Order.succ (maxAt a)
  have below (a : Z μ) : Cardinal.mk (Set.Iic a) < μ := by
    have he : Cardinal.mk (Set.Iic a) ≤ Cardinal.mk (Set.Iio (Order.succ a)) :=
      Cardinal.mk_le_of_injective (f := fun b => (⟨b.val,b.prop.trans_lt (Order.lt_succ a)⟩ : Set.Iio (Order.succ a)))
        (fun _ _ h => Subtype.ext (congrArg (fun w : Set.Iio (Order.succ a) => w.val) h))
    exact he.trans_lt (initial_small _)
  have hsup (a : Z μ) : (⨆ i : Set.Iic a, (g i.val).toOrd.val) < μ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by simpa [reg.cof_ord] using below a) (fun i => (g i.val).toOrd.prop)
  let G (a : Z μ) := Ordinal.ToType.mk ⟨_,hsup a⟩
  have hG (a : Z μ) : IsLUB (Set.range fun i : Set.Iic a => g i.val) (G a) := ord_lub _ (hsup a)
  have hm : Monotone G := by
    intro a b hab
    apply (hG a).2
    rintro x ⟨t,rfl⟩
    exact (hG b).1 ⟨⟨t.val,t.prop.trans hab⟩,rfl⟩
  have club := club_closure hcof G hm
  have sub : {b : Z μ | ∀ a < b, G a ≤ b} ⊆ {b | ∀ a < b, ∀ x ∈ F a, x < b} := by
    intro b hb a ha x hx
    exact ((Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)).trans_lt (Order.lt_succ (maxAt a))).trans_le
      (((hG a).1 ⟨⟨a,Set.mem_Iic.mpr le_rfl⟩,rfl⟩).trans (hb a ha))
  constructor
  · intro T hT hn _ b hb a ha x hx
    obtain ⟨c,hc,hac⟩ : ∃ c ∈ T, a < c := by
      by_contra! h
      exact ha.not_ge (hb.2 h)
    exact (hT hc a hac x hx).trans_le (hb.1 hc)
  · exact club.isCofinal.mono sub

theorem finiteWordColoring {μ : Cardinal.{u}} (reg : μ.IsRegular) (hwide : ℵ₀ < μ)
    {R C : Type u} [LinearOrder R] [Nonempty R]
    (smallR : Cardinal.mk R < μ) (mark : Z μ → Prop) (rank : Z μ → Z μ → R) (tag : Z μ → C)
    (defaultValue : C) (hTag : ∀ c, IsStationary {b | mark b ∧ tag b = c})
    (rMono : ∀ {a b d}, a ≤ b → b < d → rank a d ≤ rank b d)
    (rCof : ∀ b, mark b → ∀ r : R, ∃ a < b, r < rank a b)
    (U V : Z μ → Finset (List (Z μ)))
    (hU : ∀ a xs, xs ∈ U a → a ∈ xs) (hV : ∀ b ys, ys ∈ V b → b ∈ ys)
    (E : Set (Z μ)) (hE : IsClub E) (c : C) :
    ∃ a ∈ E, ∃ b ∈ E, a < b ∧ ∀ xs ∈ U a, ∀ ys ∈ V b,
      wordDecode mark rank tag defaultValue (xs ++ ys) = c := by
  classical
  have hcof : ℵ₀ < μ.ord.cof := by rwa [reg.cof_ord]
  letI : NoMaxOrder (Z μ) := cof_nonmax hcof
  have hc : Order.cof (Z μ) ≠ ℵ₀ := by rw [cof_toType,reg.cof_ord]; exact hwide.ne'
  let F (d : Z μ) := insert d ((U d ∪ V d).biUnion List.toFinset)
  let S := {b | mark b ∧ tag b = c}
  have low (b : S) : ∃ a < b.val, ∀ x ∈ F b.val, x < b.val → x ≤ a := by
    let L := (F b.val).filter (· < b.val)
    by_cases hL : L.Nonempty
    · refine ⟨L.max' hL, (Finset.mem_filter.mp (Finset.max'_mem L hL)).2,?_⟩
      exact fun x hx hx' => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hx,hx'⟩)
    · obtain ⟨a,ha,_⟩ := rCof b.val b.prop.1 (Classical.choice ‹Nonempty R›)
      exact ⟨a,ha,fun x hx hx' => (hL ⟨x,Finset.mem_filter.mpr ⟨hx,hx'⟩⟩).elim⟩
  choose l hl hlBound using low
  obtain ⟨rootBound,hreg⟩ := stationaryFodor reg hwide (hTag c) l hl
  let D := {b | ∃ h : b ∈ S, l ⟨b,h⟩ = rootBound}
  let rootSmall (b : D) : Finset (Set.Iic rootBound) := by
    let L := (F b.val).filter (· < b.val)
    let emb : {x // x ∈ L} ↪ Set.Iic rootBound :=
      ⟨fun x => ⟨x.val,by
        obtain ⟨h,hh⟩ := b.prop
        exact Set.mem_Iic.mpr ((hlBound ⟨b.val,h⟩ _ (Finset.mem_filter.mp x.prop).1
          (Finset.mem_filter.mp x.prop).2).trans_eq hh)⟩,
        fun x y he => Subtype.ext (congrArg (fun w : Set.Iic rootBound => w.val) he)⟩
    exact L.attach.map emb
  have hsmall : Cardinal.mk (Finset (Set.Iic rootBound)) < μ := by
    cases finite_or_infinite (Set.Iic rootBound) with
    | inl hf =>
      letI : Finite (Set.Iic rootBound) := hf
      exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans hwide
    | inr hi =>
      letI : Infinite (Set.Iic rootBound) := hi
      rw [Cardinal.mk_finset_of_infinite]
      apply lt_of_le_of_lt _ (initial_small (Order.succ rootBound))
      exact Cardinal.mk_le_of_injective (f := fun x => (⟨x.val,x.prop.trans_lt (Order.lt_succ rootBound)⟩ : Set.Iio (Order.succ rootBound)))
        (fun _ _ he => Subtype.ext (congrArg (fun w : Set.Iio (Order.succ rootBound) => w.val) he))
  let D' (R : Finset (Set.Iic rootBound)) := {b : Z μ | ∃ h : b ∈ D, rootSmall ⟨b,h⟩ = R}
  have hD' : (⋃ R, D' R) = D := by
    ext b
    constructor
    · intro h
      obtain ⟨R,h,he⟩ := Set.mem_iUnion.mp h
      exact h
    · intro h
      exact Set.mem_iUnion_of_mem (rootSmall ⟨b,h⟩) ⟨h,rfl⟩
  obtain ⟨P₀,hr⟩ := (isStationary_iUnion_iff hc (by simpa [cof_toType,reg.cof_ord] using hsmall)).mp
    (show IsStationary (⋃ R,D' R) from hD'.symm ▸ hreg)
  let root : Finset (Z μ) := P₀.map (Function.Embedding.subtype (· ∈ Set.Iic rootBound))
  have hroot {b : Z μ} (hb : b ∈ D' P₀) : (F b).filter (· < b) = root := by
    obtain ⟨h,he⟩ := hb
    unfold root
    rw [← he]
    ext x
    constructor
    · intro hx
      have hx' : x ≤ rootBound := by
        obtain ⟨h',hh⟩ := h
        exact (hlBound ⟨b,h'⟩ _ (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2).trans_eq hh
      refine Finset.mem_map.mpr ⟨⟨x,hx'⟩,?_ ,rfl⟩
      exact Finset.mem_map.mpr ⟨⟨x,hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z,_,he⟩ := Finset.mem_map.mp hy
      change y.val ∈ (F b).filter (· < b)
      have he' : z.val = y.val := congrArg (fun w : Set.Iic rootBound => w.val) he
      rw [← he']
      exact z.prop
  let rankBound (b : Z μ) := (insert (Classical.choice ‹Nonempty R›) (((F b).product (F b)).image (fun xy : Z μ × Z μ => rank xy.1 xy.2))).max' (Finset.insert_nonempty _ _)
  let G (r : R) := D' P₀ ∩ {b | rankBound b = r}
  have hG : (⋃ r, G r) = D' P₀ := by
    ext b
    constructor
    · intro h
      obtain ⟨r,hb,_⟩ := Set.mem_iUnion.mp h
      exact hb
    · intro h
      exact Set.mem_iUnion_of_mem (rankBound b) ⟨h,rfl⟩
  obtain ⟨r,hr'⟩ := (isStationary_iUnion_iff hc (by simpa [cof_toType,reg.cof_ord] using smallR)).mp
    (show IsStationary (⋃ r,G r) from hG.symm ▸ hr)
  let C₁ := {b | ∀ a < b, ∀ x ∈ F a, x < b}
  have hC₁ : IsClub C₁ := closureOfFiniteSets reg hwide F
  have hE' : IsClub (E ∩ C₁) := hE.inter hc hC₁
  have hStat : IsStationary (G r ∩ (E ∩ C₁)) := by
    intro T hT
    obtain ⟨b,hb,hb'⟩ := hr' (hE'.inter hc hT)
    exact ⟨b,⟨hb,hb'.1⟩,hb'.2⟩
  have hunbd (b : Z μ) : ∃ a ∈ G r ∩ (E ∩ C₁), b < a :=
    (stationary_tail hc hStat b).nonempty
  have hacc := club_accumulation reg hwide _ hunbd
  obtain ⟨b,hb,haccb⟩ := hStat hacc
  obtain ⟨hbD,_⟩ := hb.1.1
  obtain ⟨hb',_⟩ := hbD
  obtain ⟨k,hkb,hkr⟩ := rCof b hb'.1 r
  obtain ⟨a,ha,hka,hab⟩ := haccb k hkb
  refine ⟨a,ha.2.1,b,hb.2.1,hab,?_⟩
  intro xs hxs ys hys
  have memF {d t : Z μ} {w : List (Z μ)} (hw : w ∈ U d ∪ V d) (ht : t ∈ w) : t ∈ F d :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w,hw,List.mem_toFinset.mpr ht⟩)
  have bound {d x y : Z μ} (hd : d ∈ G r) (hx : x ∈ F d) (hy : y ∈ F d) : rank x y ≤ r := by
    rw [← hd.2]
    have hxy : (x,y) ∈ (F d).product (F d) := Finset.mem_product.mpr ⟨hx,hy⟩
    let T := insert (Classical.choice ‹Nonempty R›) (((F d).product (F d)).image (fun xy : Z μ × Z μ => rank xy.1 xy.2))
    have ht : rank x y ∈ T := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun xy : Z μ × Z μ => rank xy.1 xy.2) hxy)
    exact Finset.le_max' T _ ht
  rw [← hb'.2]
  exact separated_word_decode mark rank tag defaultValue (hU a xs hxs) (hV b ys hys) hb'.1 hab
    (hkr.trans_le (rMono hka.le hab))
    (fun t ht => memF (Finset.mem_union_left _ hxs) ht) (fun t ht => memF (Finset.mem_union_right _ hys) ht)
    (hb.2.2 a hab) (fun x hx hx' => hroot hb.1.1 ▸ Finset.mem_filter.mpr ⟨hx,hx'⟩)
    (hroot ha.1.1 ▸ Finset.filter_subset _ _) (hroot hb.1.1 ▸ Finset.filter_subset _ _)
    (fun _ hx _ hy _ _ => bound ha.1 hx hy) (fun _ hx _ hy _ _ => bound hb.1 hx hy) rMono

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

theorem cofinalityStationary {μ ν : Cardinal.{u}} (reg : μ.IsRegular) (lreg : ν.IsRegular)
    (lbig : ℵ₀ < ν) (hl : ν < μ) : IsStationary {x : Z μ | x.toOrd.val.cof = ν} := by
  classical
  intro E hE
  have νcof : ℵ₀ < ν.ord.cof := by rwa [lreg.cof_ord]
  letI : NoMaxOrder (Z ν) := cof_nonmax νcof
  letI : Nonempty (Z ν) := ⟨Ordinal.ToType.mk ⟨0,lreg.ord_pos⟩⟩
  have μcof : ℵ₀ < μ.ord.cof := by rw [reg.cof_ord]; exact lbig.trans hl
  letI : NoMaxOrder (Z μ) := cof_nonmax μcof
  have next (i : Z ν) (p : {j : Z ν // j < i} → Z μ) :
      ∃ x ∈ E, ∀ j, p j < x := by
    have hb : (⨆ j, (p j).toOrd.val) < μ.ord :=
      Ordinal.iSup_lt_of_lt_cof (by rw [reg.cof_ord]; exact (initial_small i).trans hl)
        (fun j => (p j).toOrd.prop)
    let b := Ordinal.ToType.mk ⟨_,hb⟩
    have hb' : IsLUB (Set.range p) b := ord_lub _ hb
    obtain ⟨z,hz⟩ := exists_gt b
    obtain ⟨x,hx,hzx⟩ := hE.isCofinal z
    exact ⟨x,hx,fun j => (hb'.1 ⟨j,rfl⟩).trans_lt (hz.trans_le hzx)⟩
  let step (i : Z ν) (p : (j : Z ν) → j < i → Z μ) :=
    Classical.choose (next i (fun j => p j.val j.prop))
  let f : Z ν → Z μ := wellFounded_lt.fix step
  have H (i : Z ν) : f i ∈ E ∧ ∀ j < i, f j < f i := by
    have ef : f i = step i (fun j _ => f j) := wellFounded_lt.fix_eq step i
    rw [ef]
    have h := Classical.choose_spec (next i (fun j => f j.val))
    exact ⟨h.1,fun j hj => h.2 ⟨j,hj⟩⟩
  have hStrict : StrictMono f := fun a b h => (H b).2 a h
  have hBound : (⨆ i, (f i).toOrd.val) < μ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by simpa [reg.cof_ord] using hl) (fun i => (f i).toOrd.prop)
  let b := Ordinal.ToType.mk ⟨_,hBound⟩
  have hL : IsLUB (Set.range f) b := ord_lub _ hBound
  refine ⟨b,?_,hE.isLUB_mem (by rintro _ ⟨i,rfl⟩; exact (H i).1) (Set.range_nonempty _) hL⟩
  have hσ : StrictMono (fun i => (f i).toOrd.val) := fun i j h => point_lt.mpr (hStrict h)
  change ((Ordinal.ToType.mk.symm b).val).cof = ν
  simp only [b,OrderIso.symm_apply_apply]
  rw [Ordinal.cof_iSup hσ,cof_toType,lreg.cof_ord]

theorem fundamentalFor {μ ν : Cardinal.{u}} (b : Z μ) (hc : b.toOrd.val.cof = ν) :
    ∃ F : Z ν → Z μ, StrictMono F ∧ (∀ i, F i < b) ∧ (∀ a < b, ∃ i, a ≤ F i) := by
  obtain ⟨f,hf⟩ := Ordinal.exists_isFundamentalSeq (congrArg Cardinal.ord hc)
  let F (i : Z ν) : Z μ := Ordinal.ToType.mk ⟨(f i.toOrd).val,(show (f i.toOrd).val < b.toOrd.val from (f i.toOrd).prop).trans b.toOrd.prop⟩
  have Fval (i : Z ν) : (F i).toOrd.val = (f i.toOrd).val := by simp [F,Ordinal.ToType.toOrd]
  refine ⟨F,?_,?_,?_⟩
  · intro i j h
    apply point_lt.mp
    rw [Fval,Fval]
    exact hf.strictMono (Ordinal.ToType.mk.symm.strictMono h)
  · intro i
    exact point_lt.mp ((Fval i).trans_lt (f i.toOrd).prop)
  · intro a ha
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hf.isCofinal_range ⟨a.toOrd.val,point_lt.mpr ha⟩
    refine ⟨Ordinal.ToType.mk i,point_le.mp ?_⟩
    rw [Fval, show (Ordinal.ToType.mk i).toOrd = i from Ordinal.ToType.mk.symm_apply_apply i]
    exact hi

theorem ladderAtSuccessor {ν : Cardinal.{u}} (νreg : ν.IsRegular) (νbig : ℵ₀ < ν) :
    ∃ L : LadderSystem (Z (Order.succ ν)), ∀ b δ : Z (Order.succ ν), δ < b → δ.toOrd.val.cof = ν →
      ∃ a < δ, ∀ x ∈ L.C b, x < δ → x ≤ a := by
  classical
  let A := Z (Order.succ ν)
  choose F hmono hlt hreach using fun b : A => fundamentalFor b rfl
  let L : LadderSystem A :=
    { C := fun b => Set.range (F b)
      below := by intro b x hx; obtain ⟨i,rfl⟩ := hx; exact hlt _ _
      cofinal := by intro a b hab; obtain ⟨i,hi⟩ := hreach b a hab; exact ⟨F b i,⟨i,rfl⟩,hi⟩ }
  refine ⟨L,?_⟩
  intro b δ hδ hcf
  obtain ⟨i,hi⟩ := hreach b δ hδ
  have hν : b.toOrd.val.cof ≤ ν := by
    apply le_of_lt_succ
    exact (Ordinal.cof_le_card _).trans_lt (Cardinal.lt_ord.mp b.toOrd.prop)
  have hsmall : #(Set.Iio i) < ν := (initial_small i).trans_le hν
  let J := {j : Set.Iio i // F b j.val < δ}
  have hj : #J < ν := (Cardinal.mk_subtype_le _).trans_lt hsmall
  have hb : (⨆ j : J, (F b j.val.val).toOrd.val) < δ.toOrd.val :=
    Ordinal.iSup_lt_of_lt_cof (by rwa [hcf]) (fun j => point_lt.mpr j.prop)
  let a := Ordinal.ToType.mk ⟨_,hb.trans δ.toOrd.prop⟩
  have hLub : IsLUB (Set.range (fun j : J => F b j.val.val)) a := ord_lub _ (hb.trans δ.toOrd.prop)
  refine ⟨a,point_lt.mp ?_,?_⟩
  · simpa [a,Ordinal.ToType.toOrd] using hb
  · intro x hx hδx
    obtain ⟨j,rfl⟩ := hx
    have hji : j < i := by
      by_contra! hji
      exact hδx.not_ge (hi.trans ((hmono b).monotone hji))
    exact hLub.1 ⟨⟨⟨j,hji⟩,hδx⟩,rfl⟩

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

noncomputable def rankFromLadders {A R : Type u} [LinearOrder A] [LinearOrder R]
    [WellFoundedLT R] [Nonempty R] (F : A → R → A) (a b : A) : R := by
  classical
  exact if h : {r | a ≤ F b r}.Nonempty then wellFounded_lt.min _ h else Classical.choice inferInstance

lemma rankFromLadders_mono {A R : Type u} [LinearOrder A] [LinearOrder R]
    [WellFoundedLT R] [Nonempty R] {F : A → R → A} {a b d : A}
    (hab : a ≤ b) (hb : ∃ r, b ≤ F d r) :
    rankFromLadders F a d ≤ rankFromLadders F b d := by
  classical
  have hB : {r | b ≤ F d r}.Nonempty := hb
  have hA : {r | a ≤ F d r}.Nonempty := hB.mono (fun _ h => hab.trans h)
  unfold rankFromLadders
  rw [dif_pos hA,dif_pos hB]
  have hm : wellFounded_lt.min {r | b ≤ F d r} hB ∈ {r | a ≤ F d r} :=
    hab.trans (wellFounded_lt.min_mem _ hB)
  exact le_of_not_gt (wellFounded_lt.not_lt_min _ hm)

lemma rankFromLadders_at {A R : Type u} [LinearOrder A] [LinearOrder R]
    [WellFoundedLT R] [Nonempty R] {F : A → R → A} {d : A} (hF : StrictMono (F d)) (r : R) :
    rankFromLadders F (F d r) d = r := by
  classical
  have h : {v | F d r ≤ F d v}.Nonempty := ⟨r,le_rfl⟩
  unfold rankFromLadders
  rw [dif_pos h]
  apply le_antisymm
  · have hm : r ∈ {v | F d r ≤ F d v} := le_rfl
    exact le_of_not_gt (wellFounded_lt.not_lt_min _ hm)
  · exact hF.le_iff_le.mp (wellFounded_lt.min_mem _ h)

abbrev FiniteWordProperty (A C : Type u) [LinearOrder A] (c : List A → C) :=
  ∀ (U V : A → Finset (List A)), (∀ a xs, xs ∈ U a → a ∈ xs) → (∀ b ys, ys ∈ V b → b ∈ ys) →
    ∀ E : Set A, IsClub E → ∀ k : C,
      ∃ a ∈ E, ∃ b ∈ E, a < b ∧ ∀ xs ∈ U a, ∀ ys ∈ V b, c (xs ++ ys) = k

theorem finiteWordAtSuccessor {ν : Cardinal.{u}} (reg : ν.IsRegular) (hwide : ℵ₀ < ν)
    {C : Type u} (small : Cardinal.mk C ≤ Order.succ ν) (defaultValue : C) :
    ∃ c : List (Z (Order.succ ν)) → C, FiniteWordProperty (Z (Order.succ ν)) C c := by
  classical
  let μ := Order.succ ν
  let A := Z μ
  let R := Z ν
  let mark (b : A) := b.toOrd.val.cof = ν
  have hνμ : ν < μ := Order.lt_succ ν
  have μreg : μ.IsRegular := Cardinal.isRegular_succ hwide.le
  have νcof : ℵ₀ < ν.ord.cof := by rwa [reg.cof_ord]
  have μcof : ℵ₀ < μ.ord.cof := by rw [μreg.cof_ord]; exact hwide.trans hνμ
  letI : NoMaxOrder R := cof_nonmax νcof
  letI : Nonempty R := ⟨Ordinal.ToType.mk ⟨0,reg.ord_pos⟩⟩
  letI : NoMaxOrder A := cof_nonmax μcof
  have hS : IsStationary {b : A | mark b} := cofinalityStationary μreg reg hwide hνμ
  have mkA : Cardinal.mk A = μ := by simp [A]
  have mkR : Cardinal.mk R = ν := by simp [R]
  have hinj (b : A) : Nonempty ((Set.Iio b) ↪ R) := by
    change Cardinal.mk (Set.Iio b) ≤ Cardinal.mk R
    rw [mkR]
    exact le_of_lt_succ (initial_small b)
  obtain ⟨T,hd,hT⟩ := ulamStationary (by rw [mkA]; exact μreg) (by rw [mkA]; exact hwide.trans hνμ)
    (by rw [cof_toType,μreg.cof_ord,mkA]) (by rwa [mkR,mkA]) (fun b => Classical.choice (hinj b)) hS
  have hCA : Cardinal.mk C ≤ Cardinal.mk A := by rw [mkA]; exact small
  obtain ⟨e⟩ : Nonempty (C ↪ A) := hCA
  let tag (b : A) : C := if h : ∃ c, b ∈ T (e c) then h.choose else defaultValue
  have hTag (c : C) : IsStationary {b : A | mark b ∧ tag b = c} := by
    apply ((hT (e c)).2).mono
    intro b hb
    have he : ∃ d, b ∈ T (e d) := ⟨c,hb⟩
    refine ⟨(hT (e c)).1 hb,?_⟩
    change (if h : ∃ d, b ∈ T (e d) then h.choose else defaultValue) = c
    rw [dif_pos he]
    by_contra hn
    exact (Set.disjoint_left.mp (hd (e.injective.ne hn))) he.choose_spec hb
  choose L hL hbelow hreach using fun b : {b : A // mark b} => fundamentalFor b.val b.prop
  let F (d : A) (i : R) := if h : mark d then L ⟨d,h⟩ i else d
  let rank := rankFromLadders F
  refine ⟨wordDecode mark rank tag defaultValue,?_⟩
  intro U V hU hV E hE c
  apply finiteWordColoring μreg (hwide.trans hνμ) (by rw [mkR]; exact hνμ) mark rank tag defaultValue hTag _ _ U V hU hV E hE c
  · intro a b d hab hbd
    apply rankFromLadders_mono hab
    by_cases h : mark d
    · obtain ⟨i,hi⟩ := hreach ⟨d,h⟩ b hbd
      exact ⟨i,by simpa [F,h] using hi⟩
    · exact ⟨Classical.choice inferInstance,by simpa [F,h] using hbd.le⟩
  · intro b hb r
    obtain ⟨i,hi⟩ := exists_gt r
    have hF : StrictMono (F b) := by simpa [F,hb] using hL ⟨b,hb⟩
    refine ⟨F b i,by simpa [F,hb] using hbelow ⟨b,hb⟩ i,?_⟩
    change r < rankFromLadders F (F b i) b
    rwa [rankFromLadders_at hF]

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

variable {A K : Type u} [LinearOrder A] [WellFoundedLT A]

lemma uniformTraceGap (L : LadderSystem A) (δ : A) (P : Finset A) (hne : P.Nonempty)
    (hP : ∀ b ∈ P, δ < b)
    (gap : ∀ b, δ < b → ∃ a < δ, ∀ x ∈ L.C b, x < δ → x ≤ a) :
    ∃ a₀ < δ, ∀ a, a₀ < a → ∀ b ∈ P, ∀ y ∈ trace L δ b, ∀ x ∈ L.C y, x < δ → x < a := by
  classical
  let Q := P.biUnion (fun b => (trace L δ b).toFinset)
  have high (y : Q) : δ < y.val := by
    obtain ⟨b,hb,hy⟩ := Finset.mem_biUnion.mp y.prop
    exact trace_mem_gt L (List.mem_toFinset.mp hy)
  choose a ha hgap using fun y : Q => gap y.val (high y)
  obtain ⟨b,hb⟩ := hne
  have hy : b ∈ Q := Finset.mem_biUnion.mpr ⟨b,hb,List.mem_toFinset.mpr (by rw [trace_of_lt L (hP b hb)]; simp)⟩
  let U := Q.attach.image a
  have hU : U.Nonempty := ⟨a ⟨b,hy⟩,Finset.mem_image_of_mem a (Finset.mem_attach _ _)⟩
  refine ⟨U.max' hU,?_,?_⟩
  · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (Finset.max'_mem U hU)
    rw [← he]
    exact ha y
  · intro c hc b hb y hy x hx hxd
    have he : y ∈ Q := Finset.mem_biUnion.mpr ⟨b,hb,List.mem_toFinset.mpr hy⟩
    exact ((hgap ⟨y,he⟩ x hx hxd).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_attach _ _)))).trans_lt hc

lemma traceHits (L : LadderSystem A) {x δ y : A} (hx : x < δ) (hy : δ < y)
    (gap : ∀ z ∈ trace L δ y, ∀ w ∈ L.C z, w < δ → w < x) : δ ∈ trace L x y := by
  rw [trace_append L hx hy.le gap, trace_of_lt L hx]
  exact List.mem_append_right _ List.mem_cons_self

noncomputable def pairColorFromWords (L : LadderSystem A) (tag : A → Bool) (label : A → K)
    (f : A → K → Bool) (d : List K → FiniteMarker K) (a b : A) : Bool :=
  let t := trace L (min a b) (max a b)
  ((markerSelect f (d (t.map label)) t).map tag).getD false

lemma pairColor_symmetric (L : LadderSystem A) (tag : A → Bool) (label : A → K)
    (f : A → K → Bool) (d : List K → FiniteMarker K) (a b : A) :
    pairColorFromWords L tag label f d a b = pairColorFromWords L tag label f d b a := by
  simp [pairColorFromWords,min_comm,max_comm]

lemma pairColor_correct (L : LadderSystem A) (tag : A → Bool) (label : A → K)
    (f : A → K → Bool) (d : List K → FiniteMarker K) {a b δ : A} {p : FiniteMarker K}
    (h1 : a < δ) (h2 : δ < b)
    (hg : ∀ y ∈ trace L δ b, ∀ x ∈ L.C y, x < δ → x < a)
    (hd : d ((trace L a b).map label) = p) (hp : Consistent f δ p)
    (havoid : ∀ y ∈ trace L δ b, ¬ Consistent f y p) :
    pairColorFromWords L tag label f d a b = tag δ := by
  have hab := h1.trans h2
  unfold pairColorFromWords
  rw [min_eq_left hab.le,max_eq_right hab.le]
  dsimp only
  rw [hd,trace_append L h1 h2.le hg,trace_of_lt L h1]
  rw [markerSelect_prefix f p δ _ _ hp havoid]
  rfl

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

lemma selectBlockAbove {μ : Cardinal.{u}} (reg : μ.IsRegular) (hwide : ℵ₀ < μ)
    (P : Z μ → Finset (Z μ)) (disj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (a : Z μ) : ∃ i, ∀ b ∈ P i, a < b := by
  have hcof : ℵ₀ < μ.ord.cof := by rwa [reg.cof_ord]
  letI : NoMaxOrder (Z μ) := cof_nonmax hcof
  by_contra! h
  choose b hb hba using h
  let f (i : Z μ) : Set.Iio (Order.succ a) := ⟨b i,(hba i).trans_lt (Order.lt_succ a)⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hne
    have H : b i = b j := congrArg (fun z : Set.Iio (Order.succ a) => z.val) he
    exact (Finset.disjoint_left.mp (disj hne)) (hb i) (H ▸ hb j)
  have hc := (Cardinal.mk_le_of_injective hf).trans_lt (initial_small (Order.succ a))
  exact (by simpa using hc : μ < μ).false

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

theorem commonAccumulation {μ κ : Cardinal.{u}} (reg : μ.IsRegular) (hwide : ℵ₀ < μ)
    (κreg : κ.IsRegular) (κwide : ℵ₀ < κ) (κsmall : κ < μ) (H : Z κ → Set (Z μ))
    (hH : ∀ i, IsStationary (H i)) (a : Z μ) : ∃ δ > a, δ.toOrd.val.cof = κ ∧
      ∀ i, ∀ b < δ, ∃ t ∈ H i, b < t ∧ t < δ := by
  have hcof : ℵ₀ < μ.ord.cof := by rwa [reg.cof_ord]
  letI : NoMaxOrder (Z μ) := cof_nonmax hcof
  have hc : Order.cof (Z μ) ≠ ℵ₀ := by rw [cof_toType,reg.cof_ord]; exact hwide.ne'
  let D (i : Z κ) := {δ | ∀ b < δ, ∃ t ∈ H i, b < t ∧ t < δ}
  have hD (i) : IsClub (D i) := club_accumulation reg hwide (H i) (fun b => (stationary_tail hc (hH i) b).nonempty)
  have hsmall : Cardinal.mk (Z κ) < Order.cof (Z μ) := by simpa [cof_toType,reg.cof_ord] using κsmall
  have hd : IsClub (⋂ i, D i) := IsClub.iInter hc (by simpa using hsmall) hD
  have hmark := cofinalityStationary reg κreg κwide κsmall
  have hstat := stationary_tail hc hmark a
  obtain ⟨δ,hδ,he⟩ := hstat hd
  exact ⟨δ,hδ.2,hδ.1,fun i => Set.mem_iInter.mp he i⟩

theorem boundPrior {μ κ : Cardinal.{u}} {δ : Z μ} (hδ : δ.toOrd.val.cof = κ)
    (b : Z κ → Z μ) (hb : ∀ i, b i < δ) (i : Z κ) : ∃ a < δ, ∀ j < i, b j ≤ a := by
  let r := ⨆ j : Set.Iio i, (b j.val).toOrd.val
  have hr : r < δ.toOrd.val := by
    apply Ordinal.iSup_lt_of_lt_cof (by rw [hδ]; exact initial_small i)
    intro j
    exact point_lt.mpr (hb j.val)
  let a := Ordinal.ToType.mk ⟨r, hr.trans δ.toOrd.prop⟩
  refine ⟨a,point_lt.mp (by simpa [a,Ordinal.ToType.toOrd] using hr),?_⟩
  intro j hj
  apply point_le.mp
  simpa [a,Ordinal.ToType.toOrd] using Ordinal.le_iSup (fun k : Set.Iio i => (b k.val).toOrd.val) ⟨j,hj⟩

end OMA.Mo163210.Walks


namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

theorem stationaryMarker {μ : Cardinal.{u}} (reg : μ.IsRegular) (hwide : ℵ₀ < μ)
    {K : Type u} (smallM : Cardinal.mk (FiniteMarker K) < μ) (L : LadderSystem (Z μ))
    (f : Z μ → K → Bool) (hf : Function.Injective f)
    {S : Set (Z μ)} (hS : IsStationary S)
    (P : Z μ → Finset (Z μ)) (hne : ∀ t, (P t).Nonempty) (hP : ∀ t b, b ∈ P t → t < b)
    (gap : ∀ δ ∈ S, ∀ b, δ < b → ∃ a < δ, ∀ x ∈ L.C b, x < δ → x ≤ a) :
    ∃ r : Z μ, ∃ p : FiniteMarker K, ∃ T : Set (Z μ), IsStationary T ∧ T ⊆ S ∧
      ∀ δ ∈ T, r < δ ∧ Consistent f δ p ∧ (∀ b ∈ P δ, ∀ y ∈ trace L δ b, ¬ Consistent f y p) ∧
        ∀ a, r < a → ∀ b ∈ P δ, ∀ y ∈ trace L δ b, ∀ x ∈ L.C y, x < δ → x < a := by
  classical
  have hc : Order.cof (Z μ) ≠ ℵ₀ := by rw [cof_toType,reg.cof_ord]; exact hwide.ne'
  have cutoff (δ : S) := uniformTraceGap L δ.val (P δ.val) (hne δ.val) (hP δ.val) (gap δ.val δ.prop)
  choose a ha hh using cutoff
  obtain ⟨r,hR⟩ := stationaryFodor reg hwide hS a ha
  let R := {δ | ∃ h : δ ∈ S, a ⟨δ,h⟩ = r}
  have markers (δ : R) : ∃ p : FiniteMarker K, Consistent f δ.val p ∧
      ∀ b ∈ P δ.val, ∀ y ∈ trace L δ.val b, ¬ Consistent f y p := by
    let U := (P δ.val).biUnion (fun b => (trace L δ.val b).toFinset)
    have he : δ.val ∉ U := by
      intro hd
      obtain ⟨b,hb,hδ⟩ := Finset.mem_biUnion.mp hd
      exact (lt_irrefl _) (trace_mem_gt L (List.mem_toFinset.mp hδ))
    obtain ⟨p,hp,havoid⟩ := exclusiveMarker f hf δ.val U he
    exact ⟨p,hp,fun b hb y hy => havoid y (Finset.mem_biUnion.mpr ⟨b,hb,List.mem_toFinset.mpr hy⟩)⟩
  choose marker hmarker havoid using markers
  let T (p : FiniteMarker K) := {δ | ∃ h : δ ∈ R, marker ⟨δ,h⟩ = p}
  have hUnion : (⋃ p, T p) = R := by
    ext x
    constructor
    · intro h
      obtain ⟨p,hp,_⟩ := Set.mem_iUnion.mp h
      exact hp
    · intro h
      exact Set.mem_iUnion_of_mem (marker ⟨x,h⟩) ⟨h,rfl⟩
  obtain ⟨p,hT⟩ := (isStationary_iUnion_iff hc (by simpa [cof_toType,reg.cof_ord] using smallM)).mp
    (show IsStationary (⋃ p,T p) from hUnion.symm ▸ hR)
  refine ⟨r,p,T p,hT,?_,?_⟩
  · rintro δ ⟨⟨hs,_⟩,_⟩
    exact hs
  · intro δ hδ
    obtain ⟨hR',hp⟩ := hδ
    have hs := hR'.choose
    have he := hR'.choose_spec
    have ha' := ha ⟨δ,hs⟩
    have hh' := hh ⟨δ,hs⟩
    rw [he] at ha' hh'
    refine ⟨ha',?_,?_,hh'⟩
    · rw [← hp]
      exact hmarker ⟨δ,hR'⟩
    · rw [← hp]
      exact havoid ⟨δ,hR'⟩

end OMA.Mo163210.Walks

namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

theorem stationaryLabelsAtSuccessor {κ : Cardinal.{u}} (reg : κ.IsRegular) (hwide : ℵ₀ < κ)
    {C : Type u} (small : Cardinal.mk C ≤ Order.succ κ) (defaultValue : C) :
    ∃ label : Z (Order.succ κ) → C, ∀ c : C,
      IsStationary {b | b.toOrd.val.cof = κ ∧ label b = c} := by
  classical
  let μ := Order.succ κ
  let A := Z μ
  let R := Z κ
  have hκμ : κ < μ := Order.lt_succ κ
  have μreg : μ.IsRegular := Cardinal.isRegular_succ hwide.le
  have μcof : ℵ₀ < μ.ord.cof := by rw [μreg.cof_ord]; exact hwide.trans hκμ
  letI : NoMaxOrder A := cof_nonmax μcof
  have hS : IsStationary {b : A | b.toOrd.val.cof = κ} := cofinalityStationary μreg reg hwide hκμ
  have mkA : Cardinal.mk A = μ := by simp [A]
  have mkR : Cardinal.mk R = κ := by simp [R]
  have hinj (b : A) : Nonempty ((Set.Iio b) ↪ R) := by
    change Cardinal.mk (Set.Iio b) ≤ Cardinal.mk R
    rw [mkR]
    exact le_of_lt_succ (initial_small b)
  obtain ⟨T,hd,hT⟩ := ulamStationary (by rw [mkA]; exact μreg) (by rw [mkA]; exact hwide.trans hκμ)
    (by rw [cof_toType,μreg.cof_ord,mkA]) (by rwa [mkR,mkA]) (fun b => Classical.choice (hinj b)) hS
  have hCA : Cardinal.mk C ≤ Cardinal.mk A := by rw [mkA]; exact small
  obtain ⟨e⟩ : Nonempty (C ↪ A) := hCA
  let tag (b : A) : C := if h : ∃ c, b ∈ T (e c) then h.choose else defaultValue
  refine ⟨tag,fun c => ((hT (e c)).2).mono ?_⟩
  intro b hb
  have he : ∃ d, b ∈ T (e d) := ⟨c,hb⟩
  refine ⟨(hT (e c)).1 hb,?_⟩
  change (if h : ∃ d, b ∈ T (e d) then h.choose else defaultValue) = c
  rw [dif_pos he]
  by_contra hn
  exact (Set.disjoint_left.mp (hd (e.injective.ne hn))) he.choose_spec hb

theorem boundedSmallFamily {μ : Cardinal.{u}} (reg : μ.IsRegular) {I : Type u}
    (small : Cardinal.mk I < μ) (b : I → Z μ) :
    ∃ r : Z μ, ∀ i, b i ≤ r := by
  let s := ⨆ i, (b i).toOrd.val
  have hs : s < μ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by simpa [reg.cof_ord] using small) (fun i => (b i).toOrd.prop)
  exact ⟨Ordinal.ToType.mk ⟨s,hs⟩,fun i => (ord_lub _ hs).1 ⟨i,rfl⟩⟩

lemma betweenAtWideCofinality {μ : Cardinal.{u}} {a b : Z μ}
    (hb : ℵ₀ ≤ b.toOrd.val.cof) (hab : a < b) : ∃ x, a < x ∧ x < b := by
  have hl := Ordinal.one_lt_cof_iff.mp (Ordinal.aleph0_le_cof_iff.mp hb)
  have he : Order.succ a.toOrd.val < b.toOrd.val := hl.succ_lt (point_lt.mpr hab)
  let x := Ordinal.ToType.mk ⟨Order.succ a.toOrd.val,he.trans b.toOrd.prop⟩
  refine ⟨x,point_lt.mp ?_,point_lt.mp ?_⟩
  · simpa only [x,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using Order.lt_succ a.toOrd.val
  · simpa only [x,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using he

end OMA.Mo163210.Walks

namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

universe u

/-- Shelah's two-stage coloring, with a binary output and finite blocks. -/
theorem outerFromWords {κ : Cardinal.{u}} (reg : κ.IsRegular) (hwide : ℵ₀ < κ)
    (smallM : Cardinal.mk (FiniteMarker (Z κ)) < Order.succ κ)
    (L : LadderSystem (Z (Order.succ κ)))
    (gap : ∀ b δ : Z (Order.succ κ), δ < b → δ.toOrd.val.cof = κ →
      ∃ a < δ, ∀ x ∈ L.C b, x < δ → x ≤ a)
    (f : Z (Order.succ κ) → Z κ → Bool) (hf : Function.Injective f)
    (label : Z (Order.succ κ) → Z κ)
    (hlabel : ∀ c, IsStationary {b | b.toOrd.val.cof = κ ∧ label b = c})
    (tag : Z (Order.succ κ) → Bool)
    (htag : ∀ c, IsStationary {b | b.toOrd.val.cof = κ ∧ tag b = c})
    (decode : List (Z κ) → FiniteMarker (Z κ))
    (hdecode : FiniteWordProperty (Z κ) (FiniteMarker (Z κ)) decode)
    (P : Z (Order.succ κ) → Finset (Z (Order.succ κ))) (hne : ∀ i, (P i).Nonempty)
    (disj : Pairwise fun i j => Disjoint (P i) (P j)) (d : Bool) :
    ∃ i j, i ≠ j ∧ (∀ x ∈ P i, ∀ y ∈ P j, pairColorFromWords L tag label f decode x y = d) ∧
      (∀ y ∈ P j, ∀ x ∈ P i, pairColorFromWords L tag label f decode y x = d) := by
  classical
  let μ := Order.succ κ
  let A := Z μ
  let K := Z κ
  have hκμ : κ < μ := Order.lt_succ κ
  have μreg : μ.IsRegular := Cardinal.isRegular_succ hwide.le
  have μwide : ℵ₀ < μ := hwide.trans hκμ
  have μcof : ℵ₀ < μ.ord.cof := by rwa [μreg.cof_ord]
  letI : NoMaxOrder A := cof_nonmax μcof
  have hcof : Order.cof A ≠ ℵ₀ := by rw [cof_toType,μreg.cof_ord]; exact μwide.ne'
  choose pick hpick using selectBlockAbove μreg μwide P disj
  let W (a : A) := P (pick a)
  have wne (a : A) : (W a).Nonempty := hne (pick a)
  have whigh (a x : A) (hx : x ∈ W a) : a < x := hpick a x hx
  let S := {b : A | b.toOrd.val.cof = κ ∧ tag b = d}
  obtain ⟨r,p,T,hT,hTS,hmarker⟩ :=
    stationaryMarker μreg μwide smallM L f hf (show IsStationary S from htag d) W wne whigh
      (fun δ hδ b hb => gap b δ hb hδ.1)
  have sChoice (t : A) : ∃ s ∈ T, t < s := (stationary_tail hcof hT t).nonempty
  choose s hs hst using sChoice
  let E (i : K) := {b : A | b.toOrd.val.cof = κ ∧ label b = i}
  have perLabel (i : K) (b : E i) := uniformTraceGap L b.val (W (s b.val)) (wne _)
    (fun y hy => (hst b.val).trans (whigh _ _ hy)) (fun y hy => gap y b.val hy b.property.1)
  choose cutoff cutoff_lt cutoff_gap using perLabel
  have perLabelPressed (i : K) := stationaryFodor μreg μwide (hlabel i) (cutoff i) (cutoff_lt i)
  choose fix hfix using perLabelPressed
  let Conv := {b : A | ∀ a < b, ∀ x ∈ W a, x < b}
  have hConv : IsClub Conv := closureOfFiniteSets μreg μwide W
  let H (i : K) := {a : A | (∃ h : a ∈ E i, cutoff i ⟨a,h⟩ = fix i) ∧ a ∈ Conv}
  have hH (i : K) : IsStationary (H i) := by
    intro D hD
    obtain ⟨a,ha,haD⟩ := hfix i (hConv.inter hcof hD)
    exact ⟨a,⟨ha,haD.1⟩,haD.2⟩
  have small : Cardinal.mk K < μ := by simpa [K] using hκμ
  obtain ⟨q,hq⟩ := boundedSmallFamily μreg small fix
  let base : A := max q r
  obtain ⟨δ,hbase,hδ,hacc⟩ := commonAccumulation μreg μwide reg hwide hκμ H hH base
  have hδr : r < δ := (le_max_right _ _).trans_lt hbase
  have hδfix (i : K) : fix i < δ := ((hq i).trans (le_max_left _ _)).trans_lt hbase
  have getUpper (i : K) : ∃ t ∈ H i, δ < t := (stationary_tail hcof (hH i) δ).nonempty
  choose t ht hδt using getUpper
  have wUpper (i : K) (y : A) (hy : y ∈ W (s (t i))) : δ < y :=
    (hδt i).trans ((hst _).trans (whigh _ _ hy))
  have gapUpper (i : K) := uniformTraceGap L δ (W (s (t i))) (wne _)
    (wUpper i) (fun b hb => gap b δ hb hδ)
  choose v hv vg using gapUpper
  have upperHasLabel (i : K) (y : A) (hy : y ∈ W (s (t i))) :
      i ∈ (trace L δ y).map label := by
    obtain ⟨⟨htE,he⟩,_⟩ := ht i
    have hh := cutoff_gap i ⟨t i,htE⟩
    rw [he] at hh
    have hhit := traceHits L (hδt i) ((hst _).trans (whigh _ _ hy)) (hh δ (hδfix i) y hy)
    exact List.mem_map.mpr ⟨t i,hhit,htE.2⟩
  have lowerChoice (j : K) :
      ∃ a : A, r < a ∧ (∀ i < j, v i < a) ∧
        ∀ x ∈ W a, x < δ ∧ j ∈ (trace L x δ).map label := by
    obtain ⟨b,hb,hbnd⟩ := boundPrior hδ v hv j
    let u := max b base
    have hu : u < δ := max_lt hb hbase
    obtain ⟨η,hη,huη,hηδ⟩ := hacc j u hu
    obtain ⟨⟨hηE,_⟩,hηConv⟩ := hη
    have hsing (y : A) (hy : y ∈ ({δ} : Finset A)) : η < y := by
      rw [Finset.mem_singleton.mp hy]
      exact hηδ
    obtain ⟨cut,hcut,hcutg⟩ := uniformTraceGap L η {δ} (Finset.singleton_nonempty _)
      hsing (fun y hy => gap y η hy hηE.1)
    have hηcof : ℵ₀ ≤ η.toOrd.val.cof := by rw [hηE.1]; exact hwide.le
    obtain ⟨a,ha,haη⟩ := betweenAtWideCofinality hηcof (max_lt hcut huη)
    have hra : r < a := (le_max_right q r).trans_lt
      ((le_max_right b base).trans_lt ((le_max_right cut u).trans_lt ha))
    refine ⟨a,hra,fun i hi => (hbnd i hi).trans_lt
      ((le_max_left b base).trans_lt ((le_max_right cut u).trans_lt ha)),?_⟩
    intro x hx
    have hxη : x < η := hηConv a haη x hx
    have hcx : cut < x := ((le_max_left cut u).trans_lt ha).trans (whigh a x hx)
    have hhit := traceHits L hxη hηδ (hcutg x hcx δ (Finset.mem_singleton_self _))
    exact ⟨hxη.trans hηδ,List.mem_map.mpr ⟨η,hhit,hηE.2⟩⟩
  choose a har hav alower using lowerChoice
  let U (i : K) := (W (s (t i))).image (fun y => (trace L δ y).map label)
  let V (j : K) := (W (a j)).image (fun x => (trace L x δ).map label)
  have hU (i : K) (l : List K) (hl : l ∈ U i) : i ∈ l := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hl
    exact upperHasLabel i y hy
  have hV (j : K) (l : List K) (hl : l ∈ V j) : j ∈ l := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
    exact (alower j x hx).2
  obtain ⟨i,_,j,_,hij,hout⟩ := hdecode U V hU hV Set.univ IsClub.univ p
  have cross (x : A) (hx : x ∈ W (a j)) (y : A) (hy : y ∈ W (s (t i))) :
      pairColorFromWords L tag label f decode x y = d := by
    have hxδ := (alower j x hx).1
    have hyδ := wUpper i y hy
    have clear := vg i x ((hav j i hij).trans (whigh _ _ hx)) y hy
    have hd : decode ((trace L x y).map label) = p := by
      rw [trace_append L hxδ hyδ.le clear,List.map_append]
      exact hout _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hx)
    have hsx : x < s (t i) := hxδ.trans ((hδt i).trans (hst (t i)))
    have hsy : s (t i) < y := whigh _ _ hy
    obtain ⟨_,hm₁,hm₂,hm₃⟩ := hmarker (s (t i)) (hs (t i))
    have htgd : tag (s (t i)) = d := (hTS (hs (t i))).2
    exact (pairColor_correct L tag label f decode hsx hsy
      (hm₃ x ((har j).trans (whigh _ _ hx)) y hy) hd hm₁ (hm₂ y hy)).trans htgd
  have hne' : pick (a j) ≠ pick (s (t i)) := by
    intro he
    obtain ⟨x,hx⟩ := wne (a j)
    have hx' : x ∈ W (s (t i)) := by simpa only [W,← he] using hx
    exact (alower j x hx).1.not_gt (wUpper i x hx')
  refine ⟨pick (a j),pick (s (t i)),hne',cross,?_⟩
  intro y hy x hx
  rw [pairColor_symmetric L tag label f decode y x]
  exact cross x hx y hy

end OMA.Mo163210.Walks

namespace OMA.Mo163210.Walks

open Cardinal Ordinal Order Set

noncomputable abbrev innerBase : Cardinal.{0} := ℵ₁
noncomputable abbrev innerCard : Cardinal.{0} := Order.succ innerBase
noncomputable abbrev outerCard : Cardinal.{0} := Order.succ innerCard

lemma innerBaseWide : ℵ₀ < innerBase := Cardinal.aleph0_lt_aleph_one

lemma innerCardWide : ℵ₀ < innerCard := innerBaseWide.trans (Order.lt_succ innerBase)

lemma innerCardRegular : innerCard.IsRegular := Cardinal.isRegular_succ innerBaseWide.le

lemma outerCardWide : ℵ₀ < outerCard := innerCardWide.trans (Order.lt_succ innerCard)

lemma outerCardRegular : outerCard.IsRegular := Cardinal.isRegular_succ innerCardWide.le

lemma innerMarkerCard : Cardinal.mk (FiniteMarker (Z innerCard)) = innerCard := by
  letI : Infinite (Z innerCard) := Cardinal.aleph0_le_mk_iff.mp (by simpa using innerCardWide.le)
  letI : Infinite (Z innerCard × Bool) := Infinite.of_injective (fun z : Z innerCard => (z,false))
    (fun _ _ h => congrArg Prod.fst h)
  rw [Cardinal.mk_finset_of_infinite,Cardinal.mk_prod]
  simp only [Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_bool]
  exact Cardinal.mul_eq_left innerCardWide.le ((by simp : (2 : Cardinal) ≤ ℵ₀).trans innerCardWide.le) (by simp)

theorem binaryCodeAtOuterCard : ∃ f : Z outerCard → Z innerCard → Bool, Function.Injective f := by
  have h : Cardinal.mk (Z outerCard) ≤ Cardinal.mk (Z innerCard → Bool) := by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_bool]
    exact Order.succ_le_of_lt (Cardinal.cantor innerCard)
  obtain ⟨e⟩ : Nonempty (Z outerCard ↪ (Z innerCard → Bool)) := h
  exact ⟨e,e.injective⟩

theorem finiteStrongPairColor : ∃ color : Z outerCard → Z outerCard → Bool,
    ∀ (P : Z outerCard → Finset (Z outerCard)), (∀ i, (P i).Nonempty) →
      Pairwise (fun i j => Disjoint (P i) (P j)) →
      ∀ d, ∃ i j, i ≠ j ∧ (∀ x ∈ P i, ∀ y ∈ P j, color x y = d) ∧
        (∀ y ∈ P j, ∀ x ∈ P i, color y x = d) := by
  obtain ⟨decode,hdecode⟩ := finiteWordAtSuccessor Cardinal.isRegular_aleph_one innerBaseWide
    (by rw [innerMarkerCard]) (∅ : FiniteMarker (Z innerCard))
  obtain ⟨L,hL⟩ := ladderAtSuccessor innerCardRegular innerCardWide
  obtain ⟨f,hf⟩ := binaryCodeAtOuterCard
  have hcard : Cardinal.mk (Z innerCard) ≤ outerCard := by
    rw [Cardinal.mk_ord_toType]
    exact (Order.lt_succ innerCard).le
  let k₀ : Z innerCard := Ordinal.ToType.mk ⟨0,innerCardRegular.ord_pos⟩
  obtain ⟨label,hlabel⟩ := stationaryLabelsAtSuccessor innerCardRegular innerCardWide hcard k₀
  have hBool : Cardinal.mk Bool ≤ outerCard := by
    rw [Cardinal.mk_bool]
    exact (by simp : (2 : Cardinal) ≤ ℵ₀).trans outerCardWide.le
  obtain ⟨tag,htag⟩ := stationaryLabelsAtSuccessor innerCardRegular innerCardWide hBool false
  refine ⟨pairColorFromWords L tag label f decode,?_⟩
  exact outerFromWords innerCardRegular innerCardWide
    (by rw [innerMarkerCard]; exact Order.lt_succ innerCard) L hL f hf label hlabel tag htag decode hdecode

end OMA.Mo163210.Walks

namespace OMA.Mo163210.Lift

open scoped ENNReal
open OMA.S_mo_163210

universe u v w w'

abbrev LiftReal := ULift.{v} ℝ

noncomputable def downEquiv : LiftReal.{v} ≃+* ℝ := ULift.ringEquiv

noncomputable local instance liftRealRCLike : RCLike LiftReal.{v} where
  __ := (show NormedField LiftReal.{v} from
    { (inferInstance : Field LiftReal.{v}), (inferInstance : MetricSpace LiftReal.{v}),
      (inferInstance : Norm LiftReal.{v}) with
      dist_eq x y := (NormedField.dist_eq x.down y.down)
      norm_mul x y := norm_mul x.down y.down })
  __ := (starRingOfComm : StarRing LiftReal.{v})
  __ := (inferInstance : NormedAlgebra ℝ LiftReal.{v})
  __ := (inferInstance : CompleteSpace LiftReal.{v})
  lt_norm_lt x y hx hy := by
    obtain ⟨z,h₀,h₁⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx hy
    exact ⟨ULift.up z,h₀,h₁⟩
  re := downEquiv.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    apply ULift.ext
    change z.down + 0*0 = z.down
    ring
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by
    change z.down * w.down = z.down * w.down - 0*0
    ring
  mul_im_ax z w := by
    change (0 : ℝ) = z.down*0 + 0*w.down
    ring
  conj_re_ax z := rfl
  conj_im_ax _ := by change (0 : ℝ) = -0; simp
  conj_I_ax := by apply ULift.ext; change (0 : ℝ) = -0; simp
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down*z.down + 0*0
    rw [sq, Real.norm_eq_abs, ← abs_mul, abs_mul_self]
    ring
  mul_im_I_ax _ := by change (0 : ℝ)*0 = 0; simp
  toPartialOrder := inferInstance
  le_iff_re_im := (and_iff_left rfl).symm
  toDecidableEq := Classical.decEq _

noncomputable abbrev downHom : LiftReal.{v} →+* ℝ := downEquiv.toRingHom
noncomputable abbrev upHom : ℝ →+* LiftReal.{v} := downEquiv.symm.toRingHom

local instance liftDownInv : RingHomInvPair downHom.{v} upHom.{v} := RingHomInvPair.of_ringEquiv downEquiv

local instance liftUpInv : RingHomInvPair upHom.{v} downHom.{v} := RingHomInvPair.of_ringEquiv_symm downEquiv

noncomputable local instance liftedScalarSpace (E : Type w)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace LiftReal.{v} E :=
  { (inferInstance : Module LiftReal.{v} E) with
    norm_smul_le k x := (norm_smul_le k.down x :) }

noncomputable def spaceDown {E : Type w'} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ULift.{w} E ≃ₛₗᵢ[downHom.{v}] E where
  toFun := ULift.down
  invFun := ULift.up
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  norm_map' := fun _ => rfl

noncomputable def productDown {n : ℕ} (X : Fin n → Type w')
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] :
    ((i : Fin n) → ULift.{w} (X i)) ≃ₛₗᵢ[downHom.{v}] ((i : Fin n) → X i) where
  toFun x i := (x i).down
  invFun x i := ULift.up (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖fun i => (x i).down‖ = ‖x‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i => norm_le_pi_norm x i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (fun i => (x i).down))).mpr
        (fun i => norm_le_pi_norm (fun j => (x j).down) i)

lemma twoPos : 0 < (2 : ENNReal).toReal := by norm_num

set_option maxHeartbeats 600000 in
noncomputable def hilbertDown (Γ : Type w') :
    lp (fun _ : ULift.{u} Γ => LiftReal.{v}) (2 : ENNReal) ≃ₛₗᵢ[downHom.{v}]
      lp (fun _ : Γ => ℝ) (2 : ENNReal) := by
  let e : ULift.{u} Γ ≃ Γ := Equiv.ulift
  let L := lp (fun _ : ULift.{u} Γ => LiftReal.{v}) (2 : ENNReal)
  let H := lp (fun _ : Γ => ℝ) (2 : ENNReal)
  let down (x : L) : H := ⟨fun i => (x (e.symm i)).down,memℓp_gen ((e.symm.summable_iff).mpr ((lp.memℓp x).summable twoPos))⟩
  let up (x : H) : L := ⟨fun i => ULift.up (x (e i)),memℓp_gen ((e.summable_iff).mpr ((lp.memℓp x).summable twoPos))⟩
  refine
    { toFun := down
      invFun := up
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_
      norm_map' := ?_ }
  · intro x y
    apply lp.ext
    funext i
    rfl
  · intro k x
    apply lp.ext
    funext i
    rfl
  · intro x
    apply lp.ext
    funext i
    change ULift.up (x (e.symm (e i))).down = x i
    rw [e.symm_apply_apply]
  · intro x
    apply lp.ext
    funext i
    change x (e (e.symm i)) = x i
    rw [e.apply_symm_apply]
  · intro x
    change ‖down x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow twoPos,lp.norm_eq_tsum_rpow twoPos]
    congr 1
    exact e.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)

theorem containsDown_iff (Γ : Type w') {E : Type w} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace LiftReal.{v} E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃SL[downHom.{v}] F) :
    ContainsL2Copy LiftReal.{v} (ULift.{u} Γ) E ↔ ContainsL2Copy ℝ Γ F := by
  let d := (hilbertDown.{u,v,w'} Γ).toContinuousLinearEquiv
  constructor
  · rintro ⟨S,⟨t⟩⟩
    let a : lp (fun _ : Γ => ℝ) (2 : ENNReal) ≃SL[upHom.{v}] S := d.symm.trans t
    exact ⟨_,⟨a.trans (e.submoduleMap S)⟩⟩
  · rintro ⟨S,⟨t⟩⟩
    let a : lp (fun _ : ULift.{u} Γ => LiftReal.{v}) (2 : ENNReal) ≃SL[downHom.{v}] S := d.trans t
    exact ⟨_,⟨a.trans (e.symm.submoduleMap S)⟩⟩

lemma disproofInAllUniverses {Γ : Type} [Infinite Γ] (hΓ : Cardinal.aleph0 < Cardinal.mk Γ)
    (hreg : (Cardinal.mk Γ).IsRegular) {color : Γ → Γ → Bool} (hc : StrongPairColor color) :
    ¬ (type_of% @OMA.S_mo_163210.main.{u,v,w}) := by
  intro h
  let X (i : Fin 2) := ColorSpace color (decide (i = 1))
  let Y (i : Fin 2) : Type w := ULift.{w} (X i)
  have noCopy (i : Fin 2) : ¬ ContainsL2Copy LiftReal.{v} (ULift.{u} Γ) (Y i) :=
    (containsDown_iff Γ (spaceDown (E := X i)).toContinuousLinearEquiv).not.mpr
      (colorSpace_no_copy hΓ hreg hc _)
  have inProduct : ContainsL2Copy LiftReal.{v} (ULift.{u} Γ) ((i : Fin 2) → Y i) :=
    (containsDown_iff Γ (productDown X).toContinuousLinearEquiv).mpr (colorProduct_copy color)
  exact h (ULift.{u} Γ) LiftReal.{v} 2 Y noCopy inProduct

end OMA.Mo163210.Lift
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163210.main) := by
  let G := OMA.Mo163210.Walks.Z OMA.Mo163210.Walks.outerCard
  have hc : Cardinal.aleph0 < Cardinal.mk G := by
    change Cardinal.aleph0 < Cardinal.mk (OMA.Mo163210.Walks.Z OMA.Mo163210.Walks.outerCard)
    rw [Cardinal.mk_ord_toType]
    exact OMA.Mo163210.Walks.outerCardWide
  letI : Infinite G := Cardinal.aleph0_le_mk_iff.mp hc.le
  have hr : (Cardinal.mk G).IsRegular := by
    change (Cardinal.mk (OMA.Mo163210.Walks.Z OMA.Mo163210.Walks.outerCard)).IsRegular
    rw [Cardinal.mk_ord_toType]
    exact OMA.Mo163210.Walks.outerCardRegular
  obtain ⟨color,hcolor⟩ := OMA.Mo163210.Walks.finiteStrongPairColor
  exact OMA.Mo163210.Lift.disproofInAllUniverses hc hr hcolor
