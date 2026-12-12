module

public import EvoMoranAsymptotics.Drift

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

theorem fix_pos (h : Valid G) (hr : 0 < r) (hs : S.Nonempty) : 0 < fixationProb G r S := by
  let f := fixationProb G r
  by_contra! hbad
  let z := univ.filter (fun T : State n => T.Nonempty ∧ f T = 0)
  have mem (T : State n) (ht : T.Nonempty) (hf : f T = 0) : T ∈ z :=
    mem_filter.mpr ⟨mem_univ _,ht,hf⟩
  obtain ⟨T,ht,hm⟩ := z.exists_max_image card
    ⟨S,mem S hs (le_antisymm hbad (fix_nonneg h hr S))⟩
  obtain ⟨ht',he⟩ := (mem_filter.mp ht).2
  have hi : Interior T := by
    refine ⟨ht'.ne_empty,fun e => ?_⟩
    rw [e] at he
    exact one_ne_zero ((fixation_spec h hr).2.1.symm.trans he)
  obtain ⟨v,hv,u,hu,e⟩ := h.cross hi
  have hp : 0 < f (insert u T) := (show 0 ≤ f (insert u T) from fix_nonneg h hr _).lt_of_ne
    (fun eq => by
      have := hm _ (mem _ (insert_nonempty _ _) eq.symm)
      rw [card_insert_of_notMem hu] at this
      omega)
  have hn (a b : Fin n) : 0 ≤ arrow G a b * (fit r T a * (f (copySite T a b) - f T)) :=
    mul_nonneg (arrow_nonneg _ _ _) (mul_nonneg (fit_pos hr _ _).le
      (sub_nonneg.mpr (he.le.trans (fix_nonneg h hr _))))
  apply (fix_gen h hr hi).le.not_gt
  refine sum_pos' (fun a _ => sum_nonneg fun b _ => hn a b) ⟨v,mem_univ _,?_⟩
  refine sum_pos' (fun b _ => hn v b) ⟨u,mem_univ _,?_⟩
  apply mul_pos (h.arrow_pos e)
  apply mul_pos (fit_pos hr _ _)
  unfold f at he
  rw [copySite, ite_eq_left hv, he, sub_zero]
  exact hp

lemma rho_pos (h : Valid G) (hr : 0 < r) : 0 < rho G r := by
  have := h.conn.nonempty
  exact mul_pos (one_div_pos.mpr h.npos)
    (sum_pos (fun v _ => fix_pos h hr (singleton_nonempty v)) univ_nonempty)

def absorption (G : Graph n) (r : ℝ) := value G r 0 1
def jointTime (G : Graph n) (r : ℝ) := value G r 0 (fixationProb G r)
def conditional (G : Graph n) (r : ℝ) := jointTime G r / fixationProb G r
def absTime (G : Graph n) (r : ℝ) := initialMean (absorption G r)
def fixTime (G : Graph n) (r : ℝ) := initialMean (jointTime G r) / rho G r
def extinction (G : Graph n) (r : ℝ) := 1 - rho G r

/-- Each interior step costs one unit, including an unchanged state. -/
theorem absorption_spec (h : Valid G) (hr : 0 < r) :
    Equations G r 0 1 (absorption G r) := value_spec h hr 0 1

theorem absorption_exists_unique (h : Valid G) (hr : 0 < r) :
    ∃! f, Equations G r 0 1 f :=
  ⟨_,absorption_spec h hr,fun _ e => value_unique h hr e⟩

theorem joint_spec (h : Valid G) (hr : 0 < r) :
    Equations G r 0 (fixationProb G r) (jointTime G r) := value_spec h hr 0 _

lemma joint_eq (h : Valid G) (hr : 0 < r) :
    fixationProb G r * conditional G r = jointTime G r := by
  funext T
  rw [conditional, Pi.mul_apply, Pi.div_apply]
  by_cases ht : T = ∅
  · simp [ht, (joint_spec h hr).1]
  · exact mul_div_cancel₀ _ (fix_pos h hr (ne_empty_iff_nonempty.mp ht)).ne'

/-- The conditional recurrence after multiplying by the probability of fixation. -/
def ConditionalEq (G : Graph n) (r : ℝ) (t : State n → ℝ) : Prop :=
  t ∅ = 0 ∧ t univ = 0 ∧
  ∀ S, Interior S → fixationProb G r S * t S =
    fixationProb G r S + ∑ T, kernel G r S T * (fixationProb G r T * t T)

theorem conditional_spec (h : Valid G) (hr : 0 < r) :
    ConditionalEq G r (conditional G r) := by
  obtain ⟨he,hu,hi⟩ := joint_spec h hr
  refine ⟨by simp [conditional, he], by simp [conditional, hu], ?_⟩
  intro T ht
  specialize hi T ht
  rw [step_kernel, ← joint_eq h hr] at hi
  exact hi

theorem conditional_exists_unique (h : Valid G) (hr : 0 < r) :
    ∃! t, ConditionalEq G r t := by
  refine ⟨_,conditional_spec h hr, ?_⟩
  intro t ht
  have e : fixationProb G r * t = jointTime G r := by
    apply value_unique h hr
    refine ⟨by simp [ht.1],by simp [ht.2.1],fun T hT => ?_⟩
    rw [step_kernel]
    exact ht.2.2 T hT
  rw [← joint_eq h hr] at e
  funext T
  by_cases he : T = ∅
  · rw [he,ht.1,(conditional_spec h hr).1]
  exact mul_left_cancel₀ (fix_pos h hr (ne_empty_iff_nonempty.mp he)).ne' (congrFun e T)

lemma fixTime_mean (h : Valid G) (hr : 0 < r) :
    rho G r * fixTime G r = initialMean (jointTime G r) :=
  mul_div_cancel₀ _ (rho_pos h hr).ne'

theorem joint_le_absorption (h : Valid G) (hr : 0 < r) : jointTime G r ≤ absorption G r := by
  obtain ⟨a,b,c⟩ := joint_spec h hr
  obtain ⟨x,y,z⟩ := absorption_spec h hr
  apply compare h hr (a.trans x.symm).le (b.trans y.symm).le
  intro T ht _
  have e := (equation_iff h hr T _ _).mp (c T ht)
  have f := (equation_iff h hr T _ _).mp (z T ht)
  exact neg_le_neg_iff.mp (e.trans_le ((mul_le_mul_of_nonneg_left
    (fix_le_one h hr T) (h.total_pos hr T).le).trans f.ge))

theorem time_comparison (h : Valid G) (hr : 0 < r) :
    rho G r * fixTime G r ≤ absTime G r := by
  rw [fixTime_mean h hr]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => joint_le_absorption h hr _)
    (one_div_pos.mpr h.npos).le

end EvoMoranAsymptotics
