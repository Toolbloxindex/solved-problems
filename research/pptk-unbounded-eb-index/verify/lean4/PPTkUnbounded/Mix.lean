module
public import PPTkUnbounded.Witness

/-! Depolarizing noise makes the Choi matrix positive definite. The depolarizing
channel absorbs a unital trace preserving channel on both sides. The pairing
at each fixed power is consequently a polynomial in the mixture coefficient. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

open Filter Topology
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

def white (A : Type) [Fintype A] [DecidableEq A] : MapR A A :=
  act ((Fintype.card A : ℝ)⁻¹ • (1 : M (A × A)))

lemma white_good : Good (white A) ∧ (choi (white A)).PosDef ∧ EB (white A) := by
  have p : 0 < (Fintype.card A : ℝ)⁻¹ := by positivity
  have d : (choi (white A)).PosDef := by rw [white, choi_act]; exact PosDef.one.smul p
  have e : EB (white A) := by
    rw [EB, white, choi_act, ← one_kronecker_one]
    exact .scale p.le (sep_kron .one .one)
  refine ⟨⟨?_, d.posSemidef, Sep.ipt e⟩, d,e⟩
  rw [white, choi_act]
  exact RM.one.smul (Rq.nat _).inv

omit [Nonempty A] in
lemma white_apply (X : M A) :
    white A X = (X.trace * (Fintype.card A : ℝ)⁻¹) • (1 : M A) := by
  ext i j
  simp [white, act_apply, trace, Matrix.one_apply, ite_and, sum_mul]

lemma white_one : white A (1 : M A) = 1 := by
  rw [white_apply, trace_one, mul_inv_cancel₀ (by positivity), one_smul]

lemma white_trace (X : M A) : trace (white A X) = trace X := by
  rw [white_apply, trace_smul, trace_one, smul_eq_mul, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

def mix (P : MapR A A) (x : ℝ) := x • P + (1 - x) • white A

lemma mix_pow {P : MapR A A} {k : ℕ} (h : Balanced P k) (x : ℝ) (n : ℕ) :
    mix P x ^ n = mix (P^n) (x^n) := by
  have pw : P * white A = white A := by
    apply LinearMap.ext
    intro X
    rw [Module.End.mul_apply, white_apply, map_smul, h.unital]
  have wp (m : ℕ) : white A * P^m = white A := by
    have e (X : M A) : trace ((P ^ m) X) = trace X := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Module.End.mul_apply, h.tp, ih]
    apply LinearMap.ext
    intro X
    rw [Module.End.mul_apply, white_apply, e, white_apply]
  have ww : white A * white A = white A := by
    apply LinearMap.ext
    intro X
    rw [Module.End.mul_apply, white_apply, white_trace, white_apply]
  induction n with
  | zero => simp [mix]
  | succ n ih =>
    rw [pow_succ', ih, mix, mix, mix, pow_succ' P, pow_succ' x, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, pw, wp, ww, smul_smul]
    module

omit [Fintype A] [DecidableEq A] [Nonempty A] in
lemma small_mix (k : ℕ) (u v : ℝ) (hu : u < 0) :
    ∃ x : ℝ, Rq x ∧ 0 < x ∧ x < 1 ∧ x^k * u + (1-x^k) * v < 0 := by
  let f (x : ℝ) := x^k * u + (1-x^k) * v
  have h : Continuous f := by unfold f; fun_prop
  have g : ∀ᶠ x in 𝓝 (1:ℝ), f x < 0 := h.continuousAt.eventually
    (gt_mem_nhds (by simpa [f] using hu : f 1 < 0))
  obtain ⟨r, hr, hg⟩ := Metric.eventually_nhds_iff.mp g
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (show max 0 (1-r) < (1:ℝ) by simp [hr])
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hx
  refine ⟨x,.cast x,hp,hx',hg ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma Balanced.strict {P : MapR A A} {k : ℕ} (h : Balanced P k) :
    ∃ T : MapR A A, Balanced T k ∧ (choi T).PosDef := by
  obtain ⟨W,r,t,p,n⟩ := h.wit
  obtain ⟨x,q,hx,hx',e⟩ := small_mix k _ (trace (W * choi (white A))) n
  obtain ⟨wg,wp,we⟩ := white_good (A := A)
  have hc : 0 < 1-x := sub_pos.mpr hx'
  refine ⟨mix P x, ⟨(h.good.scale q hx.le).add (wg.scale (Rq.one.sub q) hc.le),
    ?_,?_,?_,?_⟩,?_⟩
  · simp only [mix, LinearMap.add_apply, LinearMap.smul_apply, h.unital, white_one,
      ← add_smul, add_sub_cancel, one_smul]
  · intro X
    simp only [mix, LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul,
      h.tp, white_trace, smul_eq_mul]
    ring
  · rw [mix_pow h]
    refine ⟨W,r,t,p,?_⟩
    change trace (W * (x^k • choi (P^k) + (1-x^k) • choi (white A))) < 0
    rwa [mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
  · rw [mix_pow h]
    exact Sep.add (Sep.scale (pow_nonneg hx.le _) h.eb)
      (Sep.scale (sub_nonneg.mpr (pow_le_one₀ hx.le hx'.le)) we)
  · exact (wp.smul hc).posSemidef_add (h.good.2.1.smul hx.le)
