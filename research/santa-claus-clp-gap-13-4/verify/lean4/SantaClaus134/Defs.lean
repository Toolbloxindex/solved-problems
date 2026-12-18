module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace SantaClaus134

section CoreDefs

variable {P R : Type*}

/-- Sum of item values over a finite set of items. -/
def setVal (v : R → ℝ) (S : Finset R) : ℝ :=
  ∑ i ∈ S, v i

lemma setVal_empty (v : R → ℝ) : setVal v ∅ = 0 := by
  simp [setVal]

lemma setVal_singleton (v : R → ℝ) (i : R) : setVal v {i} = v i := by
  simp [setVal]

lemma setVal_nonneg {v : R → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset R) :
    0 ≤ setVal v S :=
  Finset.sum_nonneg (fun i _ => hv i)

lemma setVal_mono {v : R → ℝ} (hv : ∀ i, 0 ≤ v i) {S T : Finset R} (h : S ⊆ T) :
    setVal v S ≤ setVal v T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hv i)

lemma setVal_union_le [DecidableEq R] {v : R → ℝ} (hv : ∀ i, 0 ≤ v i) (S T : Finset R) :
    setVal v (S ∪ T) ≤ setVal v S + setVal v T := by
  have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := v)
  have h2 : 0 ≤ ∑ i ∈ S ∩ T, v i := Finset.sum_nonneg (fun i _ => hv i)
  unfold setVal
  linarith

lemma setVal_union_disjoint [DecidableEq R] (v : R → ℝ) {S T : Finset R} (h : Disjoint S T) :
    setVal v (S ∪ T) = setVal v S + setVal v T :=
  Finset.sum_union h

lemma setVal_erase_add [DecidableEq R] (v : R → ℝ) {S : Finset R} {i : R} (hi : i ∈ S) :
    setVal v (S.erase i) + v i = setVal v S :=
  Finset.sum_erase_add S v hi

lemma setVal_insert [DecidableEq R] (v : R → ℝ) {S : Finset R} {i : R} (hi : i ∉ S) :
    setVal v (insert i S) = v i + setVal v S :=
  Finset.sum_insert hi

lemma setVal_sdiff_add [DecidableEq R] (v : R → ℝ) {S T : Finset R} (h : S ⊆ T) :
    setVal v (T \ S) + setVal v S = setVal v T :=
  Finset.sum_sdiff h

lemma setVal_scale (c : ℝ) (v : R → ℝ) (S : Finset R) :
    setVal (fun i => c * v i) S = c * setVal v S := by
  simp [setVal, Finset.mul_sum]

/-- Valid configurations for player `p` at threshold `T`. -/
noncomputable def validConfigs [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (T : ℝ) (p : P) : Finset (Finset R) :=
  letI := Classical.decPred (fun C : Finset R => T ≤ setVal v C)
  (R_p p).powerset.filter (fun C => T ≤ setVal v C)

lemma mem_validConfigs [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ} {T : ℝ}
    {p : P} {C : Finset R} :
    C ∈ validConfigs R_p v T p ↔ C ⊆ R_p p ∧ T ≤ setVal v C := by
  simp [validConfigs]

/-- Feasibility of the Configuration Linear Program at threshold `T`. -/
def CLPFeasible [Fintype P] [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (T : ℝ) : Prop :=
  ∃ x : P → Finset R → ℝ,
    (∀ p C, 0 ≤ x p C) ∧
    (∀ p, (1 : ℝ) ≤ ∑ C ∈ validConfigs R_p v T p, x p C) ∧
    (∀ i : R, ∑ p : P, ∑ C ∈ (validConfigs R_p v T p).filter (i ∈ ·), x p C ≤ 1)

/-- Existence of a disjoint integral allocation giving every player value at least `τ`. -/
def HasIntegralAllocation [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (τ : ℝ) : Prop :=
  ∃ A : P → Finset R,
    (∀ p, A p ⊆ R_p p) ∧
    (∀ p q, p ≠ q → Disjoint (A p) (A q)) ∧
    (∀ p, τ ≤ setVal v (A p))

lemma validConfigs_rescale [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {T c : ℝ} (hc : 0 < c) (p : P) :
    validConfigs R_p (fun i => c * v i) (c * T) p = validConfigs R_p v T p := by
  ext C
  simp only [mem_validConfigs, setVal_scale]
  constructor
  · rintro ⟨hsub, hval⟩
    exact ⟨hsub, le_of_mul_le_mul_left hval hc⟩
  · rintro ⟨hsub, hval⟩
    exact ⟨hsub, mul_le_mul_of_nonneg_left hval (le_of_lt hc)⟩

lemma clpFeasible_rescale [Fintype P] [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {T : ℝ} (hT : 0 < T) (h : CLPFeasible R_p v T) :
    CLPFeasible R_p (fun i => (13 / (4 * T)) * v i) (13 / 4) := by
  have hc : (0 : ℝ) < 13 / (4 * T) := by positivity
  have hEq : (13 / (4 * T)) * T = (13 / 4 : ℝ) := by
    field_simp [ne_of_gt hT]
  rcases h with ⟨x, hnonneg, hcov, hcap⟩
  refine ⟨x, hnonneg, ?_, ?_⟩
  · intro p
    rw [← hEq, validConfigs_rescale hc]
    exact hcov p
  · intro i
    have h1 : ∀ p, validConfigs R_p (fun j => 13 / (4 * T) * v j) (13 / 4) p =
        validConfigs R_p v T p := fun p => by rw [← hEq, validConfigs_rescale hc]
    simpa [h1] using hcap i

lemma hasIntegralAllocation_of_rescaled [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {T : ℝ} (hT : 0 < T)
    (h : HasIntegralAllocation R_p (fun i => (13 / (4 * T)) * v i) 1) :
    HasIntegralAllocation R_p v ((4 / 13 : ℝ) * T) := by
  rcases h with ⟨A, hsub, hdisj, hval⟩
  refine ⟨A, hsub, hdisj, ?_⟩
  intro p
  have hp := hval p
  rw [setVal_scale] at hp
  have hc : (0 : ℝ) < 4 * T / 13 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hp (le_of_lt hc)
  have hsimp : (4 * T / 13) * ((13 / (4 * T)) * setVal v (A p)) = setVal v (A p) := by
    field_simp [ne_of_gt hT]
  linarith

end CoreDefs

section ConstantsAndPrices

def M_const : ℝ := 5 / 2
def q_const : ℝ := 5 / 4
def t_const : ℝ := 1 / 4
def A_const : ℝ := 9 / 8
def B_const : ℝ := 17 / 16
def C_const : ℝ := 1
def U_const : ℝ := 1 / 2
def D_const : ℝ := 3 / 8
def LA_const : ℝ := 2
def LB_const : ℝ := 3 / 2

noncomputable def A_cap (x : ℝ) : ℝ :=
  if x ≤ 7 / 8 then max 1 (q_const * x - 1 / 16) else A_const

noncomputable def P_A (x : ℝ) : ℝ :=
  min (A_cap x) (min (LA_const * x) (max U_const (q_const * x)))

noncomputable def P_B (x : ℝ) : ℝ :=
  min B_const (min (LB_const * x) (max D_const (q_const * x)))

noncomputable def P_C (x : ℝ) : ℝ :=
  min C_const (q_const * x)

lemma one_le_A_cap (x : ℝ) : 1 ≤ A_cap x := by
  unfold A_cap A_const
  split_ifs
  · exact le_max_left _ _
  · norm_num

lemma A_cap_le_A_const (x : ℝ) : A_cap x ≤ A_const := by
  unfold A_cap A_const q_const
  split_ifs with h
  · exact max_le (by norm_num) (by linarith)
  · exact le_rfl

lemma A_cap_of_le {x : ℝ} (hx : x ≤ 7 / 8) :
    A_cap x = max 1 (q_const * x - 1 / 16) := by
  simp [A_cap, hx]

lemma A_cap_of_gt {x : ℝ} (hx : 7 / 8 < x) : A_cap x = A_const := by
  simp [A_cap, not_le.mpr hx]

lemma A_cap_ge_affine {x : ℝ} (hx : x ≤ 7 / 8) :
    q_const * x - 1 / 16 ≤ A_cap x := by
  rw [A_cap_of_le hx]
  exact le_max_right _ _

lemma A_cap_discount_eq {δ : ℝ} (h1 : 1 / 8 < δ) (h2 : δ < 3 / 20) :
    A_cap (1 - δ) = 19 / 16 - q_const * δ := by
  have hx : 1 - δ ≤ 7 / 8 := by linarith
  rw [A_cap_of_le hx]
  have hge : (1 : ℝ) ≤ q_const * (1 - δ) - 1 / 16 := by
    unfold q_const; linarith
  rw [max_eq_right hge]
  unfold q_const; ring

lemma P_A_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P_A x := by
  unfold P_A LA_const U_const q_const
  refine le_min ?_ (le_min ?_ ?_)
  · linarith [one_le_A_cap x]
  · linarith
  · exact le_trans (by norm_num) (le_max_left _ _)

lemma P_B_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P_B x := by
  unfold P_B B_const LB_const D_const q_const
  refine le_min (by norm_num) (le_min (by linarith) ?_)
  exact le_trans (by norm_num) (le_max_left _ _)

lemma P_C_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P_C x := by
  unfold P_C C_const q_const
  exact le_min (by norm_num) (by linarith)

lemma P_A_le_A_cap (x : ℝ) : P_A x ≤ A_cap x := min_le_left _ _
lemma P_A_le_A_const (x : ℝ) : P_A x ≤ A_const := le_trans (P_A_le_A_cap x) (A_cap_le_A_const x)
lemma P_A_le_LA (x : ℝ) : P_A x ≤ LA_const * x := le_trans (min_le_right _ _) (min_le_left _ _)
lemma P_A_le_max (x : ℝ) : P_A x ≤ max U_const (q_const * x) :=
  le_trans (min_le_right _ _) (min_le_right _ _)

lemma P_A_le_U_of_le {x : ℝ} (hx : x ≤ 2 / 5) : P_A x ≤ U_const := by
  refine le_trans (P_A_le_max x) ?_
  unfold U_const q_const
  exact max_le le_rfl (by linarith)

lemma P_B_le_B_const (x : ℝ) : P_B x ≤ B_const := min_le_left _ _
lemma P_B_le_LB (x : ℝ) : P_B x ≤ LB_const * x := le_trans (min_le_right _ _) (min_le_left _ _)
lemma P_B_le_max (x : ℝ) : P_B x ≤ max D_const (q_const * x) :=
  le_trans (min_le_right _ _) (min_le_right _ _)

lemma P_B_le_D_of_le {x : ℝ} (hx : x ≤ 3 / 10) : P_B x ≤ D_const := by
  refine le_trans (P_B_le_max x) ?_
  unfold D_const q_const
  exact max_le le_rfl (by linarith)

lemma P_C_le_C_const (x : ℝ) : P_C x ≤ C_const := min_le_left _ _
lemma P_C_le_q (x : ℝ) : P_C x ≤ q_const * x := min_le_right _ _

lemma P_A_ge_q_of_uncapped {x : ℝ} (hx : 0 ≤ x) (h : P_A x ≠ A_cap x) :
    q_const * x ≤ P_A x := by
  have hlt : min (LA_const * x) (max U_const (q_const * x)) < A_cap x := by
    by_contra hge
    push Not at hge
    exact h (min_eq_left hge)
  have hEq : P_A x = min (LA_const * x) (max U_const (q_const * x)) :=
    min_eq_right (le_of_lt hlt)
  rw [hEq]
  refine le_min ?_ (le_max_right _ _)
  unfold LA_const q_const; linarith

lemma P_B_ge_q_of_uncapped {x : ℝ} (hx : 0 ≤ x) (h : P_B x ≠ B_const) :
    q_const * x ≤ P_B x := by
  have hlt : min (LB_const * x) (max D_const (q_const * x)) < B_const := by
    by_contra hge
    push Not at hge
    exact h (min_eq_left hge)
  have hEq : P_B x = min (LB_const * x) (max D_const (q_const * x)) :=
    min_eq_right (le_of_lt hlt)
  rw [hEq]
  refine le_min ?_ (le_max_right _ _)
  unfold LB_const q_const; linarith

lemma P_C_ge_q_of_uncapped {x : ℝ} (h : P_C x ≠ C_const) :
    q_const * x ≤ P_C x := by
  have hlt : q_const * x < C_const := by
    by_contra hge
    push Not at hge
    exact h (min_eq_left hge)
  rw [P_C, min_eq_right (le_of_lt hlt)]

lemma P_A_eq_LA_of_lt_U {x : ℝ} (h : P_A x < U_const) : P_A x = LA_const * x := by
  have h1 : U_const < A_cap x := by
    have := one_le_A_cap x
    unfold U_const; linarith
  have h2 : U_const ≤ max U_const (q_const * x) := le_max_left _ _
  unfold P_A at h ⊢
  rcases min_cases (A_cap x) (min (LA_const * x) (max U_const (q_const * x))) with
    ⟨hEq, _⟩ | ⟨hEq, _⟩
  · linarith
  · rw [hEq] at h ⊢
    rcases min_cases (LA_const * x) (max U_const (q_const * x)) with ⟨hEq2, _⟩ | ⟨hEq2, _⟩
    · exact hEq2
    · linarith

lemma P_B_eq_LB_of_lt_D {x : ℝ} (h : P_B x < D_const) : P_B x = LB_const * x := by
  have h1 : D_const < B_const := by unfold D_const B_const; norm_num
  have h2 : D_const ≤ max D_const (q_const * x) := le_max_left _ _
  unfold P_B at h ⊢
  rcases min_cases B_const (min (LB_const * x) (max D_const (q_const * x))) with
    ⟨hEq, _⟩ | ⟨hEq, _⟩
  · linarith
  · rw [hEq] at h ⊢
    rcases min_cases (LB_const * x) (max D_const (q_const * x)) with ⟨hEq2, _⟩ | ⟨hEq2, _⟩
    · exact hEq2
    · linarith

end ConstantsAndPrices

section BundlesAndConflictGraph

variable {P R : Type*}

def IsFat (v : R → ℝ) (i : R) : Prop := (1 : ℝ) ≤ v i

def IsThin (v : R → ℝ) (i : R) : Prop := v i < 1

def IsBundle [DecidableEq R] (R_p : P → Finset R) (v : R → ℝ) (p : P) (e : Finset R) : Prop :=
  e ⊆ R_p p ∧ (1 : ℝ) ≤ setVal v e ∧ ∀ s ⊂ e, setVal v s < 1

def IsThinBundle [DecidableEq R] (R_p : P → Finset R) (v : R → ℝ) (p : P) (e : Finset R) : Prop :=
  IsBundle R_p v p e ∧ ∀ i ∈ e, IsThin v i

lemma isBundle_iff_erase_lt [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    (hv : ∀ i, 0 ≤ v i) {p : P} {e : Finset R} :
    IsBundle R_p v p e ↔
      e ⊆ R_p p ∧ (1 : ℝ) ≤ setVal v e ∧ ∀ i ∈ e, setVal v (e.erase i) < 1 := by
  constructor
  · rintro ⟨hsub, hge, hmin⟩
    exact ⟨hsub, hge, fun i hi => hmin (e.erase i) (Finset.erase_ssubset hi)⟩
  · rintro ⟨hsub, hge, herase⟩
    refine ⟨hsub, hge, ?_⟩
    intro s hs
    obtain ⟨i, hi_e, hi_s⟩ := Finset.exists_of_ssubset hs
    have hs_sub : s ⊆ e.erase i := Finset.subset_erase.mpr ⟨hs.subset, hi_s⟩
    exact lt_of_le_of_lt (setVal_mono hv hs_sub) (herase i hi_e)

/-- Every finite set of total value at least `δ` contains an inclusion-minimal subset of value
at least `δ`. -/
lemma exists_minimal_subset_ge [DecidableEq R] {v : R → ℝ}
    {O : Finset R} {δ : ℝ} (hge : δ ≤ setVal v O) :
    ∃ S ⊆ O, δ ≤ setVal v S ∧ ∀ T ⊂ S, setVal v T < δ := by
  induction hn : O.card using Nat.strong_induction_on generalizing O with
  | ind n ih =>
    by_cases hmin : ∀ T ⊂ O, setVal v T < δ
    · exact ⟨O, Finset.Subset.rfl, hge, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨T, hTss, hTge⟩
      have hcard : T.card < n := hn ▸ Finset.card_lt_card hTss
      rcases ih T.card hcard hTge rfl with ⟨S, hST, hSge, hSmin⟩
      exact ⟨S, Finset.Subset.trans hST hTss.subset, hSge, hSmin⟩

/-- Either pick a singleton of value at least `δ`, or pick an inclusion-minimal subset of size at
least `2` and value strictly less than `2 * δ`. -/
lemma exists_good_subset_ge [DecidableEq R] {v : R → ℝ}
    {O : Finset R} {δ : ℝ} (hδ : 0 < δ) (hge : δ ≤ setVal v O) :
    ∃ S ⊆ O, δ ≤ setVal v S ∧ (∀ T ⊂ S, setVal v T < δ) ∧
      (S.card = 1 ∨ (2 ≤ S.card ∧ setVal v S < 2 * δ)) := by
  by_cases hsing : ∃ x ∈ O, δ ≤ v x
  · rcases hsing with ⟨x, hxO, hvx⟩
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hxO, by simpa [setVal] using hvx, ?_, Or.inl rfl⟩
    intro T hT
    have hTempty : T = ∅ := by
      rcases Finset.ssubset_iff_subset_ne.mp hT with ⟨hsub, hne⟩
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
      · rfl
      · exact (hne rfl).elim
    subst hTempty
    simpa [setVal] using hδ
  · push Not at hsing
    rcases exists_minimal_subset_ge hge with ⟨S, hSO, hSge, hSmin⟩
    have hSne : S.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      simp [setVal] at hSge
      linarith
    have hScard : 2 ≤ S.card := by
      by_contra hlt
      have hle : S.card ≤ 1 := by omega
      have hEq1 : S.card = 1 := le_antisymm hle (Finset.one_le_card.mpr hSne)
      rcases Finset.card_eq_one.mp hEq1 with ⟨x, rfl⟩
      have hxO : x ∈ O := hSO (Finset.mem_singleton_self x)
      have := hsing x hxO
      simp [setVal] at hSge
      linarith
    rcases hSne with ⟨x, hxS⟩
    have herase : setVal v (S.erase x) < δ := hSmin _ (Finset.erase_ssubset hxS)
    have hvx : v x < δ := hsing x (hSO hxS)
    have hlt2 : setVal v S < 2 * δ := by
      have hsum := setVal_erase_add v hxS
      linarith
    exact ⟨S, hSO, hSge, hSmin, Or.inr ⟨hScard, hlt2⟩⟩

lemma exists_bundle_subset [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {p : P} {Y : Finset R} (hYsub : Y ⊆ R_p p) (hYge : 1 ≤ setVal v Y) :
    ∃ e ⊆ Y, IsBundle R_p v p e := by
  rcases exists_minimal_subset_ge hYge with ⟨e, heY, hege, hemin⟩
  exact ⟨e, heY, Finset.Subset.trans heY hYsub, hege, hemin⟩

lemma bundle_nonempty [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {p : P} {e : Finset R} (he : IsBundle R_p v p e) : e.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  have := he.2.1
  simp [setVal] at this
  linarith

lemma fat_singleton_isBundle [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {p : P} {i : R} (hiR : i ∈ R_p p) (hfat : IsFat v i) :
    IsBundle R_p v p {i} := by
  refine ⟨Finset.singleton_subset_iff.mpr hiR, by simpa [setVal, IsFat] using hfat, ?_⟩
  intro s hs
  rcases Finset.subset_singleton_iff.mp hs.subset with rfl | rfl
  · simp [setVal]
  · exact (hs.ne rfl).elim

lemma bundle_eq_singleton_of_fat [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {p : P} {e : Finset R} (he : IsBundle R_p v p e) {i : R} (hi : i ∈ e) (hfat : IsFat v i) :
    e = {i} := by
  by_contra hne
  have hss : {i} ⊂ e :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, Ne.symm hne⟩
  have hlt := he.2.2 {i} hss
  simp [setVal] at hlt
  exact not_lt_of_ge hfat hlt

lemma thinBundle_card_ge_two [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {p : P} {e : Finset R} (he : IsThinBundle R_p v p e) : 2 ≤ e.card := by
  have hne := bundle_nonempty he.1
  by_contra hlt
  have hEq1 : e.card = 1 := le_antisymm (by omega) (Finset.one_le_card.mpr hne)
  rcases Finset.card_eq_one.mp hEq1 with ⟨x, rfl⟩
  have hthin := he.2 x (Finset.mem_singleton_self x)
  have hge := he.1.2.1
  simp [setVal, IsThin] at hthin hge
  linarith

lemma thinBundle_val_lt_two [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {p : P} {e : Finset R} (he : IsThinBundle R_p v p e) : setVal v e < 2 := by
  rcases bundle_nonempty he.1 with ⟨x, hx⟩
  have h1 : setVal v (e.erase x) < 1 := he.1.2.2 _ (Finset.erase_ssubset hx)
  have h2 : v x < 1 := he.2 x hx
  have hsum := setVal_erase_add v hx
  linarith

/-- If a thin bundle `h` has cardinality at least `3` and contains `a`, then
`setVal v (h.erase a) < 2 * (1 - v a)`. -/
lemma thinBundle_erase_val_lt_two_mul [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    {p : P} {h : Finset R} (hh : IsThinBundle R_p v p h)
    {a : R} (ha : a ∈ h) (hcard : 3 ≤ h.card) :
    setVal v (h.erase a) < 2 * (1 - v a) := by
  have hne : (h.erase a).Nonempty := by
    have : 2 ≤ (h.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    exact Finset.card_pos.mp (by omega)
  obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (h.erase a) v hne
  have hcard_er : 2 ≤ (h.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  have hle_sum : ((h.erase a).card : ℝ) * v r ≤ setVal v (h.erase a) := by
    calc
      ((h.erase a).card : ℝ) * v r = ∑ _x ∈ h.erase a, v r := by simp
      _ ≤ ∑ x ∈ h.erase a, v x := Finset.sum_le_sum (fun x hx => hr_min x hx)
  have hr_in_h : r ∈ h := Finset.mem_of_mem_erase hr_mem
  have hlt1 : setVal v (h.erase r) < 1 := hh.1.2.2 _ (Finset.erase_ssubset hr_in_h)
  have hsum_a := setVal_erase_add v ha
  have hsum_r := setVal_erase_add v hr_in_h
  have hvr_pos : 0 < v r := by linarith [hh.1.2.1]
  have h2vr : 2 * v r ≤ setVal v (h.erase a) := by
    have hc2 : (2 : ℝ) ≤ (h.erase a).card := by exact_mod_cast hcard_er
    nlinarith
  linarith

/-- Equation (3.2): for overlapping bundles `e, h` and any `i ∈ e ∪ h`,
`v((e ∪ h) \ {i}) < 2`. -/
lemma bundle_union_erase_lt_two [DecidableEq R] {R_p : P → Finset R} {v : R → ℝ}
    (hv : ∀ i, 0 ≤ v i) {p q : P} {e h : Finset R}
    (he : IsBundle R_p v p e) (hh : IsBundle R_p v q h)
    (hnd : ¬ Disjoint e h) {i : R} (hi : i ∈ e ∪ h) :
    setVal v ((e ∪ h).erase i) < 2 := by
  have helper : ∀ {p1 p2 : P} {a b : Finset R},
      IsBundle R_p v p1 a → IsBundle R_p v p2 b → ¬ Disjoint a b →
      ∀ {x : R}, x ∈ a → setVal v ((a ∪ b).erase x) < 2 := by
    intro p1 p2 a b ha hb hnd_ab x hx
    have hsub : (a ∪ b).erase x ⊆ a.erase x ∪ (b \ a) := by
      intro y hy
      rw [Finset.mem_erase, Finset.mem_union] at hy
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      by_cases hya : y ∈ a
      · exact Or.inl ⟨hy.1, hya⟩
      · exact Or.inr ⟨hy.2.resolve_left hya, hya⟩
    have h1 : setVal v (a.erase x) < 1 := ha.2.2 _ (Finset.erase_ssubset hx)
    have h2 : setVal v (b \ a) < 1 := by
      apply hb.2.2
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro hEq
      apply hnd_ab
      rw [Finset.disjoint_left]
      intro y hya hyb
      have : y ∈ b \ a := hEq.symm ▸ hyb
      exact (Finset.mem_sdiff.mp this).2 hya
    have hle := le_trans (setVal_mono hv hsub) (setVal_union_le hv _ _)
    linarith
  rcases Finset.mem_union.mp hi with hie | hih
  · exact helper he hh hnd hie
  · rw [Finset.union_comm]
    exact helper hh he (fun hd => hnd hd.symm) hih

/-- Bundle conflict graph vertices: pairs `(p, e)` with `e` a bundle of player `p`. -/
abbrev BundleVert [DecidableEq R] (R_p : P → Finset R) (v : R → ℝ) :=
  { u : P × Finset R // IsBundle R_p v u.1 u.2 }

/-- The bundle conflict graph: edges join bundles of distinct players sharing at least one item. -/
def conflictGraph [DecidableEq R] (R_p : P → Finset R) (v : R → ℝ) :
    SimpleGraph (BundleVert R_p v) where
  Adj u w := u.1.1 ≠ w.1.1 ∧ ¬ Disjoint u.1.2 w.1.2
  symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun hd => hnd hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

end BundlesAndConflictGraph

end SantaClaus134

end
end
