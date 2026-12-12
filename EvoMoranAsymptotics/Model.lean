module

public import EvoMoranAsymptotics.Dirichlet

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

/-- Expected reward up to absorption with a terminal payment at fixation. -/
def value (G : Graph n) (r c : ℝ) (q : State n → ℝ) :=
  solve G r fun S => if Interior S then total r S * q S else if S = univ then c else 0

def Equations (G : Graph n) (r c : ℝ) (q f : State n → ℝ) : Prop :=
  f ∅ = 0 ∧ f univ = c ∧ ∀ S, Interior S → f S = q S + step G r S f

lemma equation_iff (h : Valid G) (hr : 0 < r) (S : State n) (f : State n → ℝ) (x : ℝ) :
    f S = x + step G r S f ↔ -gen G r S f = total r S * x := by
  rw [h.step_eq hr]
  constructor
  · intro e
    have := (div_eq_iff (h.total_pos hr S).ne').mp
      (show gen G r S f / total r S = -x by linarith)
    linarith
  · intro e
    have : gen G r S f / total r S = -x := (div_eq_iff (h.total_pos hr S).ne').mpr (by linarith)
    linarith

theorem value_spec (h : Valid G) (hr : 0 < r) (c : ℝ) (q : State n → ℝ) :
    Equations G r c q (value G r c q) := by
  have := h.conn.nonempty
  have e := solve_spec h hr (fun S =>
    if Interior S then total r S * q S else if S = univ then c else 0)
  refine ⟨?_,?_,fun S hs => (equation_iff h hr _ _ _).mpr ?_⟩
  · simpa [value, system, boundaryOp, Interior, (univ_nonempty (α := Fin n)).ne_empty.symm] using congrFun e ∅
  · simpa [value, system, boundaryOp, Interior] using congrFun e univ
  · simpa [value, system, boundaryOp, hs] using congrFun e S

theorem value_unique (h : Valid G) (hr : 0 < r) {c : ℝ} {q f : State n → ℝ}
    (hf : Equations G r c q f) : f = value G r c q := by
  apply system_inj h hr
  rw [value, solve_spec h hr]
  funext S
  by_cases hs : Interior S
  · simpa [system, boundaryOp, hs] using (equation_iff h hr S f _).mp (hf.2.2 S hs)
  · by_cases hu : S = univ
    · simp [system, boundaryOp, hu, Interior, hf.2.1]
    · have he : S = ∅ := by_contra fun he => hs ⟨he, hu⟩
      simp only [system, boundaryOp, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hs, ite_eq_right hu]
      rw [he, hf.1]

def fixationProb (G : Graph n) (r : ℝ) := value G r 1 0

/-- Fixation probability as a function of the initial mutant set. -/
abbrev fixation (G : Graph n) (r : ℝ) := fixationProb G r

def Harmonic (G : Graph n) (r : ℝ) (f : State n → ℝ) : Prop :=
  f ∅ = 0 ∧ f univ = 1 ∧ ∀ S, Interior S → f S = ∑ T, kernel G r S T * f T

theorem fixation_spec (h : Valid G) (hr : 0 < r) :
    Harmonic G r (fixationProb G r) := by
  simpa [Harmonic, Equations, fixationProb, step_kernel] using value_spec h hr 1 0

theorem fixation_exists_unique (h : Valid G) (hr : 0 < r) :
    ∃! f, Harmonic G r f := by
  refine ⟨fixationProb G r, fixation_spec h hr, fun f hf => value_unique h hr ?_⟩
  simpa [Equations, Harmonic, step_kernel] using (show Harmonic G r f from hf)

lemma fix_gen (h : Valid G) (hr : 0 < r) (hs : Interior S) :
    gen G r S (fixationProb G r) = 0 := by
  have e := (equation_iff h hr S _ _).mp ((value_spec h hr 1 0).2.2 S hs)
  simpa [fixationProb] using e

lemma fix_nonneg (h : Valid G) (hr : 0 < r) : 0 ≤ fixationProb G r := by
  obtain ⟨he,hu,_⟩ := fixation_spec h hr
  apply compare h hr
  · simp [he]
  · simp [hu]
  · intro S hs _
    rw [fix_gen h hr hs]
    simp [gen]

lemma fix_le_one (h : Valid G) (hr : 0 < r) : fixationProb G r ≤ 1 := by
  obtain ⟨he,hu,_⟩ := fixation_spec h hr
  apply compare h hr
  · simp [he]
  · simp [hu]
  · intro S hs _
    rw [fix_gen h hr hs]
    simp [gen]

def initialMean (f : State n → ℝ) : ℝ := (1 / (n : ℝ)) * ∑ v, f {v}

def rho (G : Graph n) (r : ℝ) := initialMean (fixationProb G r)

lemma scale_mean (h : Valid G) (f : State n → ℝ) :
    n * initialMean f = ∑ v, f {v} := by
  rw [initialMean, ← mul_assoc, mul_one_div_cancel h.npos.ne', one_mul]

lemma scale_rho (h : Valid G) (r : ℝ) :
    n * rho G r = ∑ v, fixationProb G r {v} := scale_mean h _

def minima (n : ℕ) (r : ℝ) : Finset ℝ :=
  (univ.filter fun G : Graph n => G.Connected).image fun G => rho G r

def p_min (n : ℕ) (r : ℝ) : ℝ :=
  if e : (minima n r).Nonempty then (minima n r).min' e else 0

theorem minimum_attained (hn : 2 ≤ n) (r : ℝ) :
    (∃ G : Graph n, G.Connected ∧ rho G r = p_min n r) ∧
    ∀ H : Graph n, H.Connected → p_min n r ≤ rho H r := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have mem (G : Graph n) (h : G.Connected) : rho G r ∈ minima n r :=
    mem_image.mpr ⟨G,mem_filter.mpr ⟨mem_univ _, h⟩,rfl⟩
  have e : (minima n r).Nonempty := ⟨_,mem _ SimpleGraph.connected_top⟩
  rw [p_min, dite_eq_left e]
  refine ⟨?_,fun H hH => min'_le _ _ (mem H hH)⟩
  obtain ⟨G,hG,hg⟩ := mem_image.mp ((minima n r).min'_mem e)
  exact ⟨G,(mem_filter.mp hG).2,hg⟩

end EvoMoranAsymptotics
