module
public import PPTkUnbounded.Tiles

/-! Common upper bound K for all questions. First choose the allowed error in
the word sums. After the words are available, choose the coefficient of their
diagonal budgets small enough. K is rational and strictly positive. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A Q W : Type} [Fintype A] [Fintype Q] [Fintype W]

lemma cost_mono {H X Y : M A} (h : H.PosSemidef) (g : X ≤ Y) : cost H X ≤ cost H Y :=
  sub_nonneg.mp ((cost_sub H Y X) ▸ cost_nn h (Matrix.le_iff.mp g))

lemma young {t : ℝ} (ht : 0 < t) (x y : Vec A) :
    proj y ≤ (1+t) • proj x + (1+t⁻¹) • proj (x-y) := by
  rw [Matrix.le_iff]
  have e : (1+t) • proj x + (1+t⁻¹) • proj (x-y) - proj y =
      t⁻¹ • proj (t • x + (x-y)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, proj, vecMulVec_apply,
      star_trivial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact (proj_psd _).smul (inv_nonneg.mpr ht.le)

lemma budget_psd (v : W → Vec A) : (budget v).PosSemidef :=
  (posSemidef_sum _ fun _ _ => proj_psd _).smul (Nat.cast_nonneg _)

lemma tiny_rat {b : ℝ} (hb : 0 < b) : ∃ t : ℝ, Rq t ∧ 0 < t ∧ t < b := by
  obtain ⟨q,h,g⟩ := exists_rat_btwn hb
  exact ⟨q,.cast q,h,g⟩

lemma tiny_mul {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    ∃ t : ℝ, Rq t ∧ 0 < t ∧ t * c < b := by
  obtain ⟨t,r,p,h⟩ := tiny_rat (div_pos hb (show 0 < c+1 by linarith))
  exact ⟨t,r,p,by linarith [(lt_div_iff₀ (show 0 < c+1 by linarith)).mp h]⟩

lemma envelope (Q : Type) [Fintype Q] {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (A W : Type) [Fintype A] [DecidableEq A] [Fintype W] (H : M A) (d : Vec A)
      (v : Q → W → Vec A), H.PosSemidef → RV d → (∀ q i, RV (v q i)) →
      0 < en H d → (∀ q, en H (d - ∑ i, v q i) ≤ δ * en H d) →
    ∃ (K : M A) (r : ℝ), K.PosDef ∧ RM K ∧ Rq r ∧ 0 < r ∧ 0 < cost H K ∧
      ∀ q, let X := proj (∑ i, v q i) + r • budget (v q)
           X ≤ K ∧ cost H K - cost H X ≤ ε * cost H K := by
  obtain ⟨t,rt,ht,te⟩ := tiny_rat (show 0 < ε/6 by positivity)
  let c := 1+t⁻¹
  have hc : 0 < c := by unfold c; positivity
  let m := (Fintype.card Q : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let δ := t / (c * (m+1))
  have hd : 0 < δ := by unfold δ; positivity
  have dt : c * (m+1) * δ = t := mul_div_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  intro A W _ _ _ H d v ph rd rv hμ small
  let μ := en H d
  let s (q : Q) := ∑ i, v q i
  let U := ∑ q, proj (d - s q)
  let V := (1 : M A) + ∑ q, budget (v q)
  have vpos : V.PosDef := PosDef.one.add_posSemidef (posSemidef_sum _ fun _ _ => budget_psd _)
  have up : U.PosSemidef := posSemidef_sum _ fun _ _ => proj_psd _
  have cu := cost_nn ph up
  have cv := cost_nn ph vpos.posSemidef
  obtain ⟨r,rr,hr,rh⟩ := tiny_mul (mul_pos ht hμ) cv
  let K := ((1+t) • proj d + c • U) + r • V
  have kp : K.PosDef :=
    (vpos.smul hr).posSemidef_add (((proj_psd _).smul (by positivity : 0 ≤ 1+t)).add (up.smul hc.le))
  have kr : RM K := by
    have ru : RM U := RM.sum fun q => (rd.sub (RV.sum (rv q))).proj
    have rb (q) : RM (budget (v q)) :=
      (RM.sum fun i => (rv q i).proj).smul (.nat _)
    exact ((rd.proj.smul (Rq.one.add rt)).add (ru.smul (Rq.one.add rt.inv))).add
      ((RM.one.add (RM.sum rb)).smul rr)
  have upper : cost H U ≤ m * (δ * μ) := by
    unfold U; rw [cost_sum]
    simpa [m, μ, s, en] using (sum_le_sum (s := univ) (fun q _ => small q))
  have ct : c * (m+1) * δ * μ = t * μ := by rw [dt]
  have ke : cost H K = (1+t)*μ + c * cost H U + r * cost H V := by
    simp only [K, cost_add, cost_smul]; rfl
  have kd : μ ≤ cost H K := by
    rw [ke]
    linarith only [mul_nonneg hc.le cu, mul_nonneg hr.le cv, mul_pos ht hμ, show μ = en H d from rfl]
  have ku : cost H K ≤ μ + 3*t*μ := by
    rw [ke]
    change r * cost H V < t * μ at rh
    change 0 < μ at hμ
    linarith only [rh, mul_le_mul_of_nonneg_left upper hc.le, ct, mul_pos (mul_pos hc hd) hμ]
  refine ⟨K,r,kp,kr,rr,hr,lt_of_lt_of_le hμ kd,?_⟩
  intro q
  have lu : proj (d-s q) ≤ U :=
    single_le_sum (f := fun q => proj (d-s q)) (fun _ _ => (proj_psd _).nonneg) (mem_univ q)
  have lv : budget (v q) ≤ V := by
    apply le_trans (single_le_sum (f := fun i => budget (v i))
      (fun _ _ => (budget_psd _).nonneg) (mem_univ q))
    exact le_add_of_nonneg_left PosSemidef.one.nonneg
  constructor
  · have sc {X Y : M A} (g : X ≤ Y) {b : ℝ} (p : 0 ≤ b) : b • X ≤ b • Y := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp g).smul p
    exact add_le_add ((young ht d (s q)).trans
      (add_le_add le_rfl (sc lu hc.le))) (sc lv hr.le)
  · have e := cost_mono ph (young ht (s q) d)
    have ep : proj (s q - d) = proj (d - s q) := by
      ext; simp only [proj, vecMulVec_apply, star_trivial, Pi.sub_apply]; ring
    rw [cost_add, cost_smul, cost_smul, ep] at e
    change μ ≤ (1+t) * en H (s q) + c * en H (d - s q) at e
    have g : en H (d - s q) ≤ δ * μ := small q
    change 0 < μ at hμ
    have low : μ - 2*t*μ ≤ en H (s q) := by
      by_contra! h
      linarith only [e, mul_le_mul_of_nonneg_left g hc.le, ct, mul_nonneg (mul_nonneg
        (mul_nonneg hc.le hm) hd.le) hμ.le, h, mul_lt_mul_of_pos_left h ht, mul_nonneg (sq_nonneg t) hμ.le]
    change cost H K - cost H (proj (s q) + r • budget (v q)) ≤ _
    rw [cost_add H (proj (s q)), cost_smul H (budget _) r]
    change cost H K - (en H (s q) + _) ≤ _
    linarith only [ku, low, mul_le_mul_of_nonneg_left kd he.le, mul_lt_mul_of_pos_right te hμ,
      mul_nonneg hr.le (cost_nn ph (budget_psd (v q))), mul_pos ht hμ]
