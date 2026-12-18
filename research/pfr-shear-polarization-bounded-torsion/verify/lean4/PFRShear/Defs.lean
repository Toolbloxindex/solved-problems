module

public import PFRShear.Entropy
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Core PFR Definitions, Admissible Penalties, Chain Lifts, and Universal Constants

This module formalizes the foundational objects from Sections 1, 2, 3, and 6 of
*Polarizing the Shear in Bounded-Torsion PFR*:

- `logCeil m := Nat.clog 2 m` (`L = ceil(log_2 m)`), `IsTorsion m G`.
- Entropic Ruzsa difference and sum distances `ruzsaDiff`, `ruzsaSum` and their
  nonnegativity, symmetry, triangle inequality, and zero-distance characterization.
- Two-sided-admissible penalties `AdmissiblePenalty G`, total-variation modulus of
  continuity `|F(P) - F(Q)| ≤ 2 h_2(z) + 2 z log_2 |G|`, and continuity on the
  compact simplex of probability laws.
- Subgroup minimum `penMinSubgroup F` (`m_0`), subgroup KL functional `subgroupKL P`
  (`K(P)`), and universal constants `constB m`, `constBPlus m`, `constCKL m`.
- Chain-power lift `F.chainLift N` on `Fin N → G`, the independent-label ensemble
  rule, pair-cap `b + 1`, one-law `1 + b/2`, two-law `b_pair + 3`, and the
  elementary cyclic cap `(b, b)`.
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Bounded Torsion and `L = ceil(log_2 m)` -/

/-- `L(m) = ceil(log_2 m)` for `m ≥ 2`. -/
def logCeil (m : ℕ) : ℕ := Nat.clog 2 m

/-- A group `G` is annihilated by `m` (`m`-torsion). -/
def IsTorsion (m : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, m • x = 0

lemma logCeil_pos {m : ℕ} (hm : 2 ≤ m) : 1 ≤ logCeil m := by
  unfold logCeil
  exact Nat.clog_pos (by norm_num) (by omega)

lemma le_two_pow_logCeil {m : ℕ} : m ≤ 2 ^ logCeil m :=
  Nat.le_pow_clog (by norm_num) m

lemma two_pow_logCeil_sub_one_lt {m : ℕ} (hm : 2 ≤ m) : 2 ^ (logCeil m - 1) < m := by
  have hpos := logCeil_pos hm
  have hlt : logCeil m - 1 < Nat.clog 2 m := by unfold logCeil at *; omega
  exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt

lemma logCeil_two : logCeil 2 = 1 := by decide
lemma logCeil_three : logCeil 3 = 2 := by decide
lemma logCeil_four : logCeil 4 = 2 := by decide
lemma logCeil_five : logCeil 5 = 3 := by decide

lemma logCeil_ge_three_of_ge_five {m : ℕ} (hm : 5 ≤ m) : 3 ≤ logCeil m := by
  by_contra h
  have hle : logCeil m ≤ 2 := by omega
  have h1 : m ≤ 2 ^ logCeil m := le_two_pow_logCeil
  have h2 : 2 ^ logCeil m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
  omega

lemma isTorsion_pi {m : ℕ} {ι : Type*} {G : Type*} [AddCommGroup G] (h : IsTorsion m G) :
    IsTorsion m (ι → G) := by
  intro f; funext i; exact h (f i)

lemma isTorsion_of_addEquiv {m : ℕ} {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (h : IsTorsion m G₁) : IsTorsion m G₂ := by
  intro y
  have := congrArg e (h (e.symm y))
  simpa [map_nsmul] using this

lemma isTorsion_zmod (m : ℕ) [NeZero m] : IsTorsion m (ZMod m) := by
  intro x
  simp

/-! ## Entropic Ruzsa Difference and Sum Distances -/

section RuzsaDist

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Entropic Ruzsa difference distance `d(X, Y) = H(X - Y) - (H(X) + H(Y)) / 2`. -/
noncomputable def ruzsaDiff (X Y : FinLaw G) : ℝ :=
  shannonH (X.convSub Y) - (shannonH X + shannonH Y) / 2

/-- Entropic Ruzsa sum distance `D(X, Y) = H(X + Y) - (H(X) + H(Y)) / 2`. -/
noncomputable def ruzsaSum (X Y : FinLaw G) : ℝ :=
  shannonH (X.convAdd Y) - (shannonH X + shannonH Y) / 2

lemma ruzsaDiff_eq_ruzsaSum_neg (X Y : FinLaw G) :
    ruzsaDiff X Y = ruzsaSum X Y.neg := by
  unfold ruzsaDiff ruzsaSum
  rw [FinLaw.convSub_eq_convAdd_neg, shannonH_neg]

lemma ruzsaSum_eq_ruzsaDiff_neg (X Y : FinLaw G) :
    ruzsaSum X Y = ruzsaDiff X Y.neg := by
  rw [ruzsaDiff_eq_ruzsaSum_neg, FinLaw.neg_neg]

lemma ruzsaSum_comm (X Y : FinLaw G) : ruzsaSum X Y = ruzsaSum Y X := by
  unfold ruzsaSum
  rw [FinLaw.convAdd_comm]
  ring

lemma ruzsaDiff_comm (X Y : FinLaw G) : ruzsaDiff X Y = ruzsaDiff Y X := by
  unfold ruzsaDiff
  have hneg : (X.convSub Y).neg = Y.convSub X := by
    unfold FinLaw.neg FinLaw.convSub
    rw [FinLaw.map_comp]
    have hswap : (X.prod Y).swap = Y.prod X := by
      ext ⟨y, x⟩
      rw [FinLaw.swap_p]
      simp [FinLaw.prod, mul_comm]
    rw [← hswap]
    unfold FinLaw.swap
    rw [FinLaw.map_comp]
    congr 1; funext ⟨x, y⟩; simp
  rw [← shannonH_neg (X.convSub Y), hneg]
  ring

lemma ruzsaSum_nonneg (X Y : FinLaw G) : 0 ≤ ruzsaSum X Y := by
  unfold ruzsaSum
  linarith [shannonH_le_convAdd_left X Y, shannonH_le_convAdd_right X Y]

lemma ruzsaDiff_nonneg (X Y : FinLaw G) : 0 ≤ ruzsaDiff X Y := by
  rw [ruzsaDiff_eq_ruzsaSum_neg]
  exact ruzsaSum_nonneg X Y.neg

lemma ruzsaDiff_self (X : FinLaw G) :
    ruzsaDiff X X = shannonH (X.convSub X) - shannonH X := by
  unfold ruzsaDiff; ring

lemma ruzsaSum_self (X : FinLaw G) :
    ruzsaSum X X = shannonH (X.convAdd X) - shannonH X := by
  unfold ruzsaSum; ring

lemma ruzsaDiff_neg_neg (X Y : FinLaw G) : ruzsaDiff X.neg Y.neg = ruzsaDiff X Y := by
  rw [ruzsaDiff_eq_ruzsaSum_neg, FinLaw.neg_neg, ruzsaSum_comm, ← ruzsaDiff_eq_ruzsaSum_neg,
    ruzsaDiff_comm]

lemma ruzsaSum_neg_neg (X Y : FinLaw G) : ruzsaSum X.neg Y.neg = ruzsaSum X Y := by
  rw [ruzsaSum_eq_ruzsaDiff_neg, ruzsaSum_eq_ruzsaDiff_neg, FinLaw.neg_neg,
    ← ruzsaDiff_neg_neg X Y.neg, FinLaw.neg_neg]

lemma ruzsaDiff_translate_left (X Y : FinLaw G) (a : G) :
    ruzsaDiff (X.translate a) Y = ruzsaDiff X Y := by
  unfold ruzsaDiff
  have hconv : (X.translate a).convSub Y = (X.convSub Y).translate a := by
    unfold FinLaw.translate FinLaw.convSub
    have hprod : (X.map (· + a)).prod Y = (X.prod Y).map (Prod.map (· + a) id) := by
      rw [FinLaw.map_prod_map, FinLaw.map_id]
    rw [hprod, FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext ⟨x, y⟩; simp only [Function.comp_apply, Prod.map, id_eq]; abel
  rw [hconv, shannonH_translate, shannonH_translate]

lemma ruzsaSum_translate_left (X Y : FinLaw G) (a : G) :
    ruzsaSum (X.translate a) Y = ruzsaSum X Y := by
  rw [ruzsaSum_eq_ruzsaDiff_neg, ruzsaSum_eq_ruzsaDiff_neg, ruzsaDiff_translate_left]

lemma ruzsaDiff_triangle (X Y Z : FinLaw G) :
    ruzsaDiff X Z ≤ ruzsaDiff X Y + ruzsaDiff Y Z := by
  unfold ruzsaDiff
  have h := ruzsa_triangle_indep X Z Y
  have hsymm : shannonH (Z.convSub Y) = shannonH (Y.convSub Z) := by
    have := ruzsaDiff_comm Z Y
    unfold ruzsaDiff at this
    linarith
  linarith

lemma ruzsaDiff_self_le_two_mul (X Y : FinLaw G) :
    ruzsaDiff X X ≤ 2 * ruzsaDiff X Y := by
  have h := ruzsaDiff_triangle X Y X
  rw [ruzsaDiff_comm Y X] at h
  linarith

lemma ruzsaSum_eq_zero_iff (X Y : FinLaw G) :
    ruzsaSum X Y = 0 ↔
      ∃ (H : AddSubgroup G) (a b : G),
        X = (FinLaw.uniformSubgroup H).translate a ∧
        Y = (FinLaw.uniformSubgroup H).translate b := by
  unfold ruzsaSum
  rw [sub_eq_zero]
  exact convAdd_entropy_eq_avg_iff X Y

lemma shannonH_map_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂) (X : FinLaw G₁) :
    shannonH (X.map e) = shannonH X :=
  shannonH_map_equiv X e.toEquiv

lemma map_p_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂) (X : FinLaw G₁) (y : G₂) :
    (X.map e).p y = X.p (e.symm y) :=
  FinLaw.map_p_of_equiv X e.toEquiv y

lemma ruzsaDiff_map_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂) (X Y : FinLaw G₁) :
    ruzsaDiff (X.map e) (Y.map e) = ruzsaDiff X Y := by
  unfold ruzsaDiff
  have hconv : (X.map e).convSub (Y.map e) = (X.convSub Y).map e := by
    unfold FinLaw.convSub
    rw [← FinLaw.map_prod_map, FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext ⟨x, y⟩; exact (map_sub e x y).symm
  rw [hconv, shannonH_map_addEquiv e, shannonH_map_addEquiv e, shannonH_map_addEquiv e]

lemma ruzsaSum_map_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂) (X Y : FinLaw G₁) :
    ruzsaSum (X.map e) (Y.map e) = ruzsaSum X Y := by
  unfold ruzsaSum
  have hconv : (X.map e).convAdd (Y.map e) = (X.convAdd Y).map e := by
    unfold FinLaw.convAdd
    rw [← FinLaw.map_prod_map, FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext ⟨x, y⟩; exact (map_add e x y).symm
  rw [hconv, shannonH_map_addEquiv e, shannonH_map_addEquiv e, shannonH_map_addEquiv e]

end RuzsaDist

/-! ## Two-Sided-Admissible Penalties and Their Properties -/

/-- A two-sided-admissible translation-invariant penalty functional on laws on `G`. -/
structure AdmissiblePenalty (G : Type*) [AddCommGroup G] [Fintype G] where
  val : FinLaw G → ℝ
  translate_inv : ∀ (X : FinLaw G) (a : G), val (X.translate a) = val X
  admissible : ∀ {γ : Type} [Fintype γ] (J : FinLaw (G × γ)),
    |∑ c, J.snd.p c * val (J.condSnd c) - val J.fst| ≤ mutInfo J

namespace AdmissiblePenalty

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Averaged conditional penalty `F(X | C)` for a joint law `J` on `G × γ`. -/
noncomputable def condVal {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (J : FinLaw (G × γ)) : ℝ :=
  ∑ c, J.snd.p c * F.val (J.condSnd c)

/-- Universe-polymorphic two-sided admissibility for any finite conditioning type `γ : Type u`. -/
theorem admissible_any {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (J : FinLaw (G × γ)) :
    |F.condVal J - F.val J.fst| ≤ mutInfo J := by
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let eProd : G × γ ≃ G × Fin (Fintype.card γ) := Equiv.prodCongr (Equiv.refl G) e
  let J' : FinLaw (G × Fin (Fintype.card γ)) := J.map eProd
  have hfst : J'.fst = J.fst := by
    unfold J' FinLaw.fst
    rw [FinLaw.map_comp]
    rfl
  have hsnd : J'.snd = J.snd.map e := by
    unfold J' FinLaw.snd
    rw [FinLaw.map_comp, FinLaw.map_comp]
    rfl
  have hI : mutInfo J' = mutInfo J := by
    unfold mutInfo
    rw [hfst, hsnd, shannonH_map_equiv J.snd e, shannonH_map_equiv J eProd]
  have hcond : ∑ k : Fin (Fintype.card γ), J'.snd.p k * F.val (J'.condSnd k) = F.condVal J := by
    unfold condVal
    refine Fintype.sum_equiv e.symm _ _ (fun k => ?_)
    have hpk : J'.snd.p k = J.snd.p (e.symm k) := by
      rw [hsnd, FinLaw.map_p_of_equiv]
    rw [hpk]
    rcases eq_or_lt_of_le (J.snd.nonneg (e.symm k)) with h0 | hpos
    · simp [← h0]
    · congr 2
      have hpos' : 0 < J'.snd.p k := by rwa [hpk]
      ext x
      rw [J'.condSnd_p_of_pos hpos', J.condSnd_p_of_pos hpos, hpk]
      unfold J'
      rw [FinLaw.map_p_of_equiv]
      rfl
  have hadm := F.admissible J'
  rwa [hcond, hfst, hI] at hadm

/-- Concavity of `F + H`: `F(X | C) + H(X | C) ≤ F(X) + H(X)`. -/
lemma condVal_add_condH_le {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (J : FinLaw (G × γ)) :
    F.condVal J + condH J ≤ F.val J.fst + shannonH J.fst := by
  have h := (abs_le.mp (F.admissible_any J)).2
  have hI : mutInfo J = shannonH J.fst - condH J := by
    unfold mutInfo; rw [chain_rule J]; ring
  linarith

/-- Conditional two-sided admissibility given external data `C`:
    `|F(X | Y, C) - F(X | C)| ≤ I(X : Y | C)`. -/
lemma admissible_cond {β γ : Type*} [Fintype β] [Fintype γ] (F : AdmissiblePenalty G)
    (J : FinLaw ((G × β) × γ)) :
    |F.condVal (J.map (fun t => (t.1.1, (t.1.2, t.2)))) -
      F.condVal (J.map (fun t => (t.1.1, t.2)))| ≤ condMutInfo J := by
  let J1 : FinLaw (G × γ) := J.map (fun t => (t.1.1, t.2))
  let J2 : FinLaw (G × (β × γ)) := J.map (fun t => (t.1.1, (t.1.2, t.2)))
  have h1snd : J1.snd = J.snd := by
    unfold J1 FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have h2snd_p : ∀ b c, J2.snd.p (b, c) = J.snd.p c * (J.condSnd c).snd.p b := by
    intro b c
    rw [FinLaw.snd_p J2, FinLaw.snd_p (J.condSnd c), Finset.mul_sum]
    have hleft : ∀ x : G, J2.p (x, (b, c)) = J.p ((x, b), c) := by
      intro x
      unfold J2
      exact FinLaw.map_p_of_equiv J
        { toFun := fun t : (G × β) × γ => (t.1.1, (t.1.2, t.2))
          invFun := fun t : G × (β × γ) => ((t.1, t.2.1), t.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (x, (b, c))
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hleft, J.snd_mul_condSnd_p]
  have hdiff : F.condVal J2 - F.condVal J1 =
      ∑ c, J.snd.p c * (F.condVal (J.condSnd c) - F.val (J.condSnd c).fst) := by
    unfold condVal
    rw [Fintype.sum_prod_type_right, h1snd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
    · have hzero : ∑ b, J2.snd.p (b, c) * F.val (J2.condSnd (b, c)) = 0 :=
        Finset.sum_eq_zero (fun b _ => by rw [h2snd_p, ← hc0, zero_mul, zero_mul])
      rw [hzero, ← hc0, zero_mul, zero_mul, sub_zero]
    · rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [h2snd_p b c, mul_assoc]
        rcases eq_or_lt_of_le ((J.condSnd c).snd.nonneg b) with hb0 | hbpos
        · simp [← hb0]
        · congr 2
          have hbc : 0 < J2.snd.p (b, c) := by rw [h2snd_p]; exact mul_pos hcpos hbpos
          congr 1
          ext x
          rw [J2.condSnd_p_of_pos hbc, (J.condSnd c).condSnd_p_of_pos hbpos, h2snd_p,
            J.condSnd_p_of_pos hcpos]
          have hJ2p : J2.p (x, (b, c)) = J.p ((x, b), c) := by
            unfold J2
            exact FinLaw.map_p_of_equiv J
              { toFun := fun t : (G × β) × γ => (t.1.1, (t.1.2, t.2))
                invFun := fun t : G × (β × γ) => ((t.1, t.2.1), t.2.2)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } (x, (b, c))
          rw [hJ2p]
          field_simp [ne_of_gt hcpos, ne_of_gt hbpos]
      · congr 2
        have hc1 : 0 < J1.snd.p c := by rwa [h1snd]
        ext x
        rw [J1.condSnd_p_of_pos hc1, h1snd, FinLaw.fst_p]
        have hterm : ∀ b : β, (J.condSnd c).p (x, b) = J.p ((x, b), c) / J.snd.p c :=
          fun b => J.condSnd_p_of_pos hcpos (x, b)
        simp_rw [hterm]
        rw [← Finset.sum_div]
        congr 1
        classical
        unfold J1
        rw [FinLaw.map_p]
        have hfilt : Finset.univ.filter (fun t : (G × β) × γ => (t.1.1, t.2) = (x, c)) =
            Finset.univ.image (fun b : β => ((x, b), c)) := by
          ext ⟨⟨x', b'⟩, c'⟩
          simp [eq_comm]
        rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2)]
  rw [hdiff, condMutInfo_eq_sum]
  calc
    |∑ c, J.snd.p c * (F.condVal (J.condSnd c) - F.val (J.condSnd c).fst)|
        ≤ ∑ c, |J.snd.p c * (F.condVal (J.condSnd c) - F.val (J.condSnd c).fst)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, J.snd.p c * |F.condVal (J.condSnd c) - F.val (J.condSnd c).fst| := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [abs_mul, abs_of_nonneg (J.snd.nonneg c)]
    _ ≤ ∑ c, J.snd.p c * mutInfo (J.condSnd c) :=
          Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left
            (F.admissible_any (J.condSnd c)) (J.snd.nonneg c))

/-- Adding an independent random variable changes `F` by at most the entropy increase:
    `|F(X + Y) - F(X)| ≤ H(X + Y) - H(X)`. -/
lemma admissible_convAdd (F : AdmissiblePenalty G) (X Y : FinLaw G) :
    |F.val (X.convAdd Y) - F.val X| ≤ shannonH (X.convAdd Y) - shannonH X := by
  let J : FinLaw (G × G) := (X.prod Y).map (fun p => (p.1 + p.2, p.2))
  have hfst : J.fst = X.convAdd Y := by
    unfold J FinLaw.fst FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
  have hsnd : J.snd = Y := by
    unfold J FinLaw.snd; rw [FinLaw.map_comp]; exact FinLaw.prod_snd X Y
  have hJ_H : shannonH J = shannonH X + shannonH Y := by
    have hbij : shannonH J = shannonH (X.prod Y) :=
      shannonH_map_eq_self_of_bij (X.prod Y) _ (fun p => (p.1 - p.2, p.2)) (fun p => by simp)
    rw [hbij, shannonH_prod]
  have hI : mutInfo J = shannonH (X.convAdd Y) - shannonH X := by
    unfold mutInfo; rw [hfst, hsnd, hJ_H]; ring
  have hcond : F.condVal J = F.val X := by
    unfold condVal
    rw [hsnd]
    have hterm : ∀ y : G, Y.p y * F.val (J.condSnd y) = Y.p y * F.val X := by
      intro y
      rcases eq_or_lt_of_le (Y.nonneg y) with hy0 | hypos
      · simp [← hy0]
      · congr 1
        have hcond_eq : J.condSnd y = X.translate y := by
          have hyJ : 0 < J.snd.p y := by rwa [hsnd]
          ext z
          rw [J.condSnd_p_of_pos hyJ, hsnd, FinLaw.translate_p]
          have hJp : J.p (z, y) = X.p (z - y) * Y.p y := by
            unfold J
            have := FinLaw.map_p_of_equiv (X.prod Y)
              { toFun := fun p : G × G => (p.1 + p.2, p.2)
                invFun := fun p : G × G => (p.1 - p.2, p.2)
                left_inv := fun p => by simp
                right_inv := fun p => by simp } (z, y)
            simpa [FinLaw.prod] using this
          rw [hJp, mul_div_cancel_right₀ _ (ne_of_gt hypos)]
        rw [hcond_eq, F.translate_inv]
    simp_rw [hterm, ← Finset.sum_mul, Y.sum_eq_one, one_mul]
  have hadm := F.admissible_any J
  rw [hcond, hfst, hI] at hadm
  rwa [abs_sub_comm] at hadm

/-- Deviation from a point mass is bounded by entropy: `|F(X) - F(δ_0)| ≤ H(X)`. -/
lemma abs_sub_dirac_le (F : AdmissiblePenalty G) (X : FinLaw G) :
    |F.val X - F.val (FinLaw.dirac 0)| ≤ shannonH X := by
  let J : FinLaw (G × G) := X.map (fun x => (x, x))
  have hfst : J.fst = X := by
    unfold J FinLaw.fst; rw [FinLaw.map_comp]; exact FinLaw.map_id X
  have hsnd : J.snd = X := by
    unfold J FinLaw.snd; rw [FinLaw.map_comp]; exact FinLaw.map_id X
  have hJ_H : shannonH J = shannonH X :=
    shannonH_pair_self_map X id id |>.trans (by rw [FinLaw.map_id])
  have hI : mutInfo J = shannonH X := by
    unfold mutInfo; rw [hfst, hsnd, hJ_H]; ring
  have hcond : F.condVal J = F.val (FinLaw.dirac 0) := by
    unfold condVal
    rw [hsnd]
    have hterm : ∀ x : G, X.p x * F.val (J.condSnd x) = X.p x * F.val (FinLaw.dirac 0) := by
      intro x
      rcases eq_or_lt_of_le (X.nonneg x) with hx0 | hxpos
      · simp [← hx0]
      · congr 1
        have hcond_eq : J.condSnd x = (FinLaw.dirac 0).translate x := by
          have hxJ : 0 < J.snd.p x := by rwa [hsnd]
          classical
          ext z
          rw [J.condSnd_p_of_pos hxJ, hsnd, FinLaw.translate_p]
          unfold J FinLaw.dirac
          rw [FinLaw.map_p]
          simp only
          by_cases hzx : z = x
          · subst hzx
            have hf : Finset.univ.filter (fun a : G => (a, a) = (z, z)) = {z} := by
              ext a; simp
            rw [hf, Finset.sum_singleton, div_self (ne_of_gt hxpos), sub_self]
            simp
          · have hf : Finset.univ.filter (fun a : G => (a, a) = (z, x)) = ∅ := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, Prod.mk.injEq]
              rintro ⟨rfl, h⟩; exact hzx h
            have hne0 : z - x ≠ 0 := sub_ne_zero.mpr hzx
            rw [hf, Finset.sum_empty, zero_div]
            simp [hne0]
        rw [hcond_eq, F.translate_inv]
    simp_rw [hterm, ← Finset.sum_mul, X.sum_eq_one, one_mul]
  have hadm := F.admissible_any J
  rw [hcond, hfst, hI] at hadm
  rwa [abs_sub_comm] at hadm

/-- Total-variation modulus of continuity for any two-sided-admissible penalty
    (Section 2 of paper.tex): for `z = (1/2) ∑ |P(x) - Q(x)| < 1`,
    `|F(P) - F(Q)| ≤ 2 h_2(z) + 2 z log_2 |G|`. -/
theorem tv_continuity (F : AdmissiblePenalty G) (P Q : FinLaw G)
    (hz : (1 / 2 : ℝ) * ∑ x, |P.p x - Q.p x| < 1) :
    |F.val P - F.val Q| ≤
      2 * binEntropy ((1 / 2 : ℝ) * ∑ x, |P.p x - Q.p x|) +
        2 * ((1 / 2 : ℝ) * ∑ x, |P.p x - Q.p x|) * Real.logb 2 (Fintype.card G : ℝ) := by
  set z := (1 / 2 : ℝ) * ∑ x, |P.p x - Q.p x|
  have hz_nonneg : 0 ≤ z := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  rcases eq_or_lt_of_le hz_nonneg with hz0 | hzpos
  · have hPQ : P = Q := by
      ext x
      have hsum0 : ∑ y, |P.p y - Q.p y| = 0 := by
        have hzdef : z = (1 / 2 : ℝ) * ∑ y, |P.p y - Q.p y| := rfl
        linarith
      have hxle : |P.p x - Q.p x| ≤ 0 := by
        have h1 := Finset.single_le_sum (fun y _ => abs_nonneg (P.p y - Q.p y)) (Finset.mem_univ x)
        linarith
      have hx0 : |P.p x - Q.p x| = 0 := le_antisymm hxle (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hx0)
    rw [hPQ, sub_self, abs_zero, ← hz0, binEntropy_zero]
    ring_nf; norm_num
  · have h1mz : 0 < 1 - z := by linarith
    have hsum_min : ∑ x, min (P.p x) (Q.p x) = 1 - z := by
      have hpt : ∀ x, min (P.p x) (Q.p x) = (P.p x + Q.p x - |P.p x - Q.p x|) / 2 := by
        intro x
        rcases le_total (P.p x) (Q.p x) with h | h
        · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        P.sum_eq_one, Q.sum_eq_one]
      change (1 + 1 - ∑ x, |P.p x - Q.p x|) / 2 = 1 - (1 / 2) * ∑ x, |P.p x - Q.p x|
      ring
    have hsum_Psub : ∑ x, (P.p x - min (P.p x) (Q.p x)) = z := by
      rw [Finset.sum_sub_distrib, P.sum_eq_one, hsum_min]; ring
    have hsum_Qsub : ∑ x, (Q.p x - min (P.p x) (Q.p x)) = z := by
      rw [Finset.sum_sub_distrib, Q.sum_eq_one, hsum_min]; ring
    let R : FinLaw G :=
      { p := fun x => min (P.p x) (Q.p x) / (1 - z)
        nonneg := fun x => div_nonneg (le_min (P.nonneg x) (Q.nonneg x)) (le_of_lt h1mz)
        sum_eq_one := by rw [← Finset.sum_div, hsum_min, div_self (ne_of_gt h1mz)] }
    let P' : FinLaw G :=
      { p := fun x => (P.p x - min (P.p x) (Q.p x)) / z
        nonneg := fun x => div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (le_of_lt hzpos)
        sum_eq_one := by rw [← Finset.sum_div, hsum_Psub, div_self (ne_of_gt hzpos)] }
    let Q' : FinLaw G :=
      { p := fun x => (Q.p x - min (P.p x) (Q.p x)) / z
        nonneg := fun x => div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (le_of_lt hzpos)
        sum_eq_one := by rw [← Finset.sum_div, hsum_Qsub, div_self (ne_of_gt hzpos)] }
    let C : FinLaw Bool :=
      { p := fun b => if b then z else 1 - z
        nonneg := fun b => by cases b <;> simp <;> linarith
        sum_eq_one := by simp }
    have hHC : shannonH C = binEntropy z := by
      unfold shannonH binEntropy C; simp
    let JP : FinLaw (G × Bool) := (C.bind (fun b => if b then P' else R)).swap
    let JQ : FinLaw (G × Bool) := (C.bind (fun b => if b then Q' else R)).swap
    have hJP_snd : JP.snd = C := by
      unfold JP; rw [FinLaw.swap_snd, FinLaw.bind_fst]
    have hJQ_snd : JQ.snd = C := by
      unfold JQ; rw [FinLaw.swap_snd, FinLaw.bind_fst]
    have hJP_fst : JP.fst = P := by
      ext x
      rw [FinLaw.fst_p]
      simp only [JP, FinLaw.swap_p, FinLaw.bind, C, R, P', Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      field_simp [ne_of_gt hzpos, ne_of_gt h1mz]
      ring
    have hJQ_fst : JQ.fst = Q := by
      ext x
      rw [FinLaw.fst_p]
      simp only [JQ, FinLaw.swap_p, FinLaw.bind, C, R, Q', Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      field_simp [ne_of_gt hzpos, ne_of_gt h1mz]
      ring
    have hJP_cond : F.condVal JP = (1 - z) * F.val R + z * F.val P' := by
      unfold condVal
      rw [hJP_snd, Fintype.sum_bool]
      have hT : JP.condSnd true = P' := by
        have hpos : 0 < JP.snd.p true := by rw [hJP_snd]; simpa [C] using hzpos
        ext x; rw [JP.condSnd_p_of_pos hpos, hJP_snd]
        simp only [JP, FinLaw.swap_p, FinLaw.bind, C, ↓reduceIte]
        exact mul_div_cancel_left₀ _ (ne_of_gt hzpos)
      have hF : JP.condSnd false = R := by
        have hpos : 0 < JP.snd.p false := by rw [hJP_snd]; simpa [C] using h1mz
        ext x; rw [JP.condSnd_p_of_pos hpos, hJP_snd]
        simp only [JP, FinLaw.swap_p, FinLaw.bind, C, Bool.false_eq_true, ↓reduceIte]
        exact mul_div_cancel_left₀ _ (ne_of_gt h1mz)
      rw [hT, hF]
      simp only [C, ↓reduceIte, Bool.false_eq_true]; ring
    have hJQ_cond : F.condVal JQ = (1 - z) * F.val R + z * F.val Q' := by
      unfold condVal
      rw [hJQ_snd, Fintype.sum_bool]
      have hT : JQ.condSnd true = Q' := by
        have hpos : 0 < JQ.snd.p true := by rw [hJQ_snd]; simpa [C] using hzpos
        ext x; rw [JQ.condSnd_p_of_pos hpos, hJQ_snd]
        simp only [JQ, FinLaw.swap_p, FinLaw.bind, C, ↓reduceIte]
        exact mul_div_cancel_left₀ _ (ne_of_gt hzpos)
      have hF : JQ.condSnd false = R := by
        have hpos : 0 < JQ.snd.p false := by rw [hJQ_snd]; simpa [C] using h1mz
        ext x; rw [JQ.condSnd_p_of_pos hpos, hJQ_snd]
        simp only [JQ, FinLaw.swap_p, FinLaw.bind, C, Bool.false_eq_true, ↓reduceIte]
        exact mul_div_cancel_left₀ _ (ne_of_gt h1mz)
      rw [hT, hF]
      simp only [C, ↓reduceIte, Bool.false_eq_true]; ring
    have h1 : |(1 - z) * F.val R + z * F.val P' - F.val P| ≤ binEntropy z := by
      have h := F.admissible_any JP
      rw [hJP_cond, hJP_fst] at h
      exact h.trans ((mutInfo_le_snd JP).trans (by rw [hJP_snd, hHC]))
    have h2 : |(1 - z) * F.val R + z * F.val Q' - F.val Q| ≤ binEntropy z := by
      have h := F.admissible_any JQ
      rw [hJQ_cond, hJQ_fst] at h
      exact h.trans ((mutInfo_le_snd JQ).trans (by rw [hJQ_snd, hHC]))
    have h3 : |F.val P' - F.val Q'| ≤ 2 * Real.logb 2 (Fintype.card G : ℝ) := by
      have hP' := (F.abs_sub_dirac_le P').trans (shannonH_le_log_card P')
      have hQ' := (F.abs_sub_dirac_le Q').trans (shannonH_le_log_card Q')
      calc
        |F.val P' - F.val Q'| = |(F.val P' - F.val (FinLaw.dirac 0)) -
            (F.val Q' - F.val (FinLaw.dirac 0))| := by ring_nf
        _ ≤ |F.val P' - F.val (FinLaw.dirac 0)| + |F.val Q' - F.val (FinLaw.dirac 0)| :=
            abs_sub _ _
        _ ≤ 2 * Real.logb 2 (Fintype.card G : ℝ) := by linarith
    have htri : |F.val P - F.val Q| ≤
        |(1 - z) * F.val R + z * F.val P' - F.val P| +
        |(1 - z) * F.val R + z * F.val Q' - F.val Q| +
        z * |F.val P' - F.val Q'| := by
      have hid : F.val P - F.val Q =
          -((1 - z) * F.val R + z * F.val P' - F.val P) +
          ((1 - z) * F.val R + z * F.val Q' - F.val Q) +
          z * (F.val P' - F.val Q') := by ring
      rw [hid]
      calc
        |-((1 - z) * F.val R + z * F.val P' - F.val P) +
            ((1 - z) * F.val R + z * F.val Q' - F.val Q) +
            z * (F.val P' - F.val Q')|
            ≤ |-((1 - z) * F.val R + z * F.val P' - F.val P) +
                ((1 - z) * F.val R + z * F.val Q' - F.val Q)| +
              |z * (F.val P' - F.val Q')| := abs_add_le _ _
        _ ≤ |-((1 - z) * F.val R + z * F.val P' - F.val P)| +
              |(1 - z) * F.val R + z * F.val Q' - F.val Q| +
              |z * (F.val P' - F.val Q')| := by
              gcongr; exact abs_add_le _ _
        _ = |(1 - z) * F.val R + z * F.val P' - F.val P| +
              |(1 - z) * F.val R + z * F.val Q' - F.val Q| +
              z * |F.val P' - F.val Q'| := by
              rw [abs_neg, abs_mul, abs_of_pos hzpos]
    have hmul : z * |F.val P' - F.val Q'| ≤ 2 * z * Real.logb 2 (Fintype.card G : ℝ) := by
      have := mul_le_mul_of_nonneg_left h3 (le_of_lt hzpos)
      linarith
    linarith

/-- Scaling a two-sided-admissible penalty by `1 / lam` for `lam ≥ 1`. -/
noncomputable def scale (F : AdmissiblePenalty G) (lam : ℝ) (hlam : 1 ≤ lam) :
    AdmissiblePenalty G where
  val := fun X => F.val X / lam
  translate_inv := fun X a => by rw [F.translate_inv]
  admissible := fun {γ} _ J => by
    have hpos : 0 < lam := by linarith
    have heq : ∑ c, J.snd.p c * (F.val (J.condSnd c) / lam) - F.val J.fst / lam =
        (∑ c, J.snd.p c * F.val (J.condSnd c) - F.val J.fst) / lam := by
      simp_rw [← mul_div_assoc, ← Finset.sum_div, sub_div]
    rw [heq, abs_div, abs_of_pos hpos]
    have hadm := F.admissible J
    have h1 : |∑ c, J.snd.p c * F.val (J.condSnd c) - F.val J.fst| / lam ≤
        mutInfo J / lam := div_le_div_of_nonneg_right hadm (le_of_lt hpos)
    have h2 : mutInfo J / lam ≤ mutInfo J :=
      div_le_self (mutInfo_nonneg J) hlam
    exact h1.trans h2

/-- Negating the input of a two-sided-admissible penalty preserves admissibility. -/
noncomputable def negInput (F : AdmissiblePenalty G) : AdmissiblePenalty G where
  val := fun X => F.val X.neg
  translate_inv := fun X a => by
    have h : (X.translate a).neg = X.neg.translate (-a) := by
      ext x; rw [FinLaw.neg_p, FinLaw.translate_p, FinLaw.translate_p, FinLaw.neg_p]
      congr 1; abel
    rw [h, F.translate_inv]
  admissible := fun {γ} _ J => by
    let J' : FinLaw (G × γ) := J.map (Prod.map (fun x => -x) id)
    have hfst : J'.fst = J.fst.neg := by
      unfold J' FinLaw.fst FinLaw.neg; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hsnd : J'.snd = J.snd := by
      unfold J' FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hI : mutInfo J' = mutInfo J := by
      unfold mutInfo
      rw [hfst, hsnd, shannonH_neg]
      have heq : shannonH J' = shannonH J :=
        shannonH_map_equiv J (Equiv.prodCongr (Equiv.neg G) (Equiv.refl γ))
      rw [heq]
    have hcond : ∑ c, J.snd.p c * F.val (J.condSnd c).neg =
        ∑ c, J'.snd.p c * F.val (J'.condSnd c) := by
      rw [hsnd]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
      · simp [← hc0]
      · congr 2
        have hc' : 0 < J'.snd.p c := by rwa [hsnd]
        ext x
        rw [FinLaw.neg_p, J.condSnd_p_of_pos hcpos, J'.condSnd_p_of_pos hc', hsnd]
        congr 1
        unfold J'
        have h := FinLaw.map_p_of_equiv J (Equiv.prodCongr (Equiv.neg G) (Equiv.refl γ)) (x, c)
        simpa using h.symm
    rw [hcond, ← hfst, ← hI]
    exact F.admissible J'

/-- Pullback of a two-sided-admissible penalty along a group isomorphism `e : G₁ ≃+ G₂`. -/
noncomputable def comapEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂) (F : AdmissiblePenalty G₂) :
    AdmissiblePenalty G₁ where
  val := fun X => F.val (X.map e)
  translate_inv := fun X a => by
    have h : (X.translate a).map e = (X.map e).translate (e a) := by
      unfold FinLaw.translate; rw [FinLaw.map_comp, FinLaw.map_comp]
      congr 1; funext x; exact map_add e x a
    rw [h, F.translate_inv]
  admissible := fun {γ} _ J => by
    let eProd : G₁ × γ ≃ G₂ × γ := Equiv.prodCongr e.toEquiv (Equiv.refl γ)
    let J' : FinLaw (G₂ × γ) := J.map eProd
    have hfst : J'.fst = J.fst.map e := by
      unfold J' FinLaw.fst; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hsnd : J'.snd = J.snd := by
      unfold J' FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hI : mutInfo J' = mutInfo J := by
      unfold mutInfo
      rw [hfst, hsnd, shannonH_map_addEquiv e J.fst, shannonH_map_equiv J eProd]
    have hcond : ∑ c, J.snd.p c * F.val ((J.condSnd c).map e) =
        ∑ c, J'.snd.p c * F.val (J'.condSnd c) := by
      rw [hsnd]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
      · simp [← hc0]
      · congr 2
        have hc' : 0 < J'.snd.p c := by rwa [hsnd]
        ext y
        rw [map_p_of_addEquiv e, J.condSnd_p_of_pos hcpos,
          J'.condSnd_p_of_pos hc', hsnd]
        unfold J'
        rw [FinLaw.map_p_of_equiv J eProd]
        rfl
    rw [hcond, ← hfst, ← hI]
    exact F.admissible J'

/-- Helper for Ruzsa distance penalties: conditioning changes `d(Z, W)` by
    `I(Z : C) / 2 - I(Z - W : C)`, where `0 ≤ I(Z - W : C) ≤ I(Z : C)`. -/
lemma cond_ruzsaDiff_sub {γ : Type*} [Fintype γ] (J : FinLaw (G × γ)) (W : FinLaw G) :
    let JW : FinLaw (G × γ) := (J.prod W).map (fun t => (t.1.1 - t.2, t.1.2))
    (∑ c, J.snd.p c * ruzsaDiff (J.condSnd c) W - ruzsaDiff J.fst W =
      mutInfo J / 2 - mutInfo JW) ∧ 0 ≤ mutInfo JW ∧ mutInfo JW ≤ mutInfo J := by
  intro JW
  have hJW_fst : JW.fst = J.fst.convSub W := by
    change JW.map Prod.fst = (J.fst.prod W).map (fun p => p.1 - p.2)
    unfold JW
    rw [FinLaw.map_comp]
    have h1 : (J.prod W).map (fun t => (t.1.1, t.2)) = J.fst.prod W := by
      have := FinLaw.map_prod_map J W Prod.fst id
      rwa [FinLaw.map_id] at this
    change (J.prod W).map ((fun p : G × G => p.1 - p.2) ∘ (fun t => (t.1.1, t.2))) = _
    rw [← FinLaw.map_comp, h1]
  have hJW_snd : JW.snd = J.snd := by
    change JW.map Prod.snd = J.map Prod.snd
    unfold JW
    rw [FinLaw.map_comp]
    have h1 : (J.prod W).map Prod.fst = J := FinLaw.prod_fst J W
    change (J.prod W).map (Prod.snd ∘ Prod.fst) = _
    rw [← FinLaw.map_comp, h1]
  have hJW_cond : condH JW = ∑ c, J.snd.p c * shannonH ((J.condSnd c).convSub W) := by
    unfold condH
    rw [hJW_snd]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
    · simp [← hc0]
    · congr 2
      have hc' : 0 < JW.snd.p c := by rwa [hJW_snd]
      ext z
      rw [JW.condSnd_p_of_pos hc', hJW_snd, FinLaw.convSub_eq_convAdd_neg, FinLaw.convAdd_p]
      classical
      unfold JW
      rw [FinLaw.map_p]
      have hbij : ∑ t ∈ Finset.univ.filter (fun t : (G × γ) × G => (t.1.1 - t.2, t.1.2) = (z, c)),
          (J.prod W).p t = ∑ y : G, J.p (z - y, c) * W.p (-y) := by
        refine Finset.sum_bij (fun t _ => -t.2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ hEq
          have h2 : t₁.2 = t₂.2 := neg_inj.mp hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ht₁ ht₂
          have h11 : t₁.1.1 = t₂.1.1 := by
            have := ht₁.1.trans ht₂.1.symm; rw [h2] at this; exact sub_left_inj.mp this
          exact Prod.ext (Prod.ext h11 (ht₁.2.trans ht₂.2.symm)) h2
        · intro y _
          exact ⟨((z - y, c), -y), by simp [sub_eq_add_neg], by simp⟩
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ht
          have h1 : t.1 = (z - -t.2, c) := Prod.ext (by rw [← ht.1]; abel_nf) ht.2
          simp [FinLaw.prod, h1]
      rw [hbij, Finset.sum_div]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [J.condSnd_p_of_pos hcpos, FinLaw.neg_p]
      ring
  have hI_JW : mutInfo JW = shannonH (J.fst.convSub W) - condH JW := by
    unfold mutInfo; rw [hJW_fst, chain_rule JW]; ring
  have hI_J : mutInfo J = shannonH J.fst - condH J := by
    unfold mutInfo; rw [chain_rule J]; ring
  have hdiff : ∑ c, J.snd.p c * ruzsaDiff (J.condSnd c) W - ruzsaDiff J.fst W =
      mutInfo J / 2 - mutInfo JW := by
    unfold ruzsaDiff
    have hsum : ∑ c, J.snd.p c * (shannonH ((J.condSnd c).convSub W) -
        (shannonH (J.condSnd c) + shannonH W) / 2) =
        condH JW - (condH J + shannonH W) / 2 := by
      have hterm : ∀ c, J.snd.p c * (shannonH ((J.condSnd c).convSub W) -
          (shannonH (J.condSnd c) + shannonH W) / 2) =
          J.snd.p c * shannonH ((J.condSnd c).convSub W) -
          (J.snd.p c * shannonH (J.condSnd c)) / 2 - (J.snd.p c * shannonH W) / 2 := fun c => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, J.snd.sum_eq_one,
        one_mul]
      rw [← hJW_cond]
      unfold condH
      ring
    rw [hsum, hI_JW, hI_J]
    ring
  have hle : mutInfo JW ≤ mutInfo J := by
    let Jbig : FinLaw ((G × G) × γ) := (J.prod W).map (fun t => ((t.1.1, t.2), t.1.2))
    have hmap : Jbig.map (fun p => (p.1.1 - p.1.2, p.2)) = JW := by
      unfold Jbig JW; rw [FinLaw.map_comp]; rfl
    have hdp := mutInfo_map_fst_le Jbig (fun p : G × G => p.1 - p.2)
    rw [hmap] at hdp
    have hIbig : mutInfo Jbig = mutInfo J := by
      unfold mutInfo
      have hf : Jbig.fst = J.fst.prod W := by
        unfold Jbig FinLaw.fst
        rw [FinLaw.map_comp]
        have := FinLaw.map_prod_map J W Prod.fst id
        rwa [FinLaw.map_id] at this
      have hs : Jbig.snd = J.snd := by
        change Jbig.map Prod.snd = J.map Prod.snd
        unfold Jbig
        rw [FinLaw.map_comp]
        have h1 : (J.prod W).map Prod.fst = J := FinLaw.prod_fst J W
        change (J.prod W).map (Prod.snd ∘ Prod.fst) = _
        rw [← FinLaw.map_comp, h1]
      have hH : shannonH Jbig = shannonH J + shannonH W := by
        have hbij : shannonH Jbig = shannonH (J.prod W) :=
          shannonH_map_eq_self_of_bij (J.prod W) _ (fun q => ((q.1.1, q.2), q.1.2)) (fun _ => rfl)
        rw [hbij, shannonH_prod]
      rw [hf, hs, hH, shannonH_prod]
      ring
    rwa [hIbig] at hdp
  exact ⟨hdiff, mutInfo_nonneg JW, hle⟩

/-- The penalty `F(Z) = d(Z, X) + d(Z, Y)` is two-sided admissible. -/
noncomputable def ruzsaPairPenalty (X Y : FinLaw G) : AdmissiblePenalty G where
  val := fun Z => ruzsaDiff Z X + ruzsaDiff Z Y
  translate_inv := fun Z a => by
    rw [ruzsaDiff_translate_left, ruzsaDiff_translate_left]
  admissible := fun {γ} _ J => by
    have ⟨hX, hX0, hXle⟩ := cond_ruzsaDiff_sub J X
    have ⟨hY, hY0, hYle⟩ := cond_ruzsaDiff_sub J Y
    have hsplit : ∑ c, J.snd.p c * (ruzsaDiff (J.condSnd c) X + ruzsaDiff (J.condSnd c) Y) -
        (ruzsaDiff J.fst X + ruzsaDiff J.fst Y) =
        (∑ c, J.snd.p c * ruzsaDiff (J.condSnd c) X - ruzsaDiff J.fst X) +
        (∑ c, J.snd.p c * ruzsaDiff (J.condSnd c) Y - ruzsaDiff J.fst Y) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    rw [hsplit, hX, hY, abs_le]
    constructor <;> linarith

/-- The penalty `F(Z) = 2 d(Z, X)` is two-sided admissible (special case `X = Y`). -/
noncomputable def ruzsaOnePenalty (X : FinLaw G) : AdmissiblePenalty G :=
  ruzsaPairPenalty X X

lemma ruzsaOnePenalty_val (X Z : FinLaw G) :
    (ruzsaOnePenalty X).val Z = 2 * ruzsaDiff Z X := by
  unfold ruzsaOnePenalty ruzsaPairPenalty
  ring

end AdmissiblePenalty

/-! ## Subgroup Minimum `m_0` and Subgroup KL Functional `K(P)` -/

section SubgroupObjectives

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `m_0(F) = min_{H ≤ G} F(U_H)`. -/
noncomputable def penMinSubgroup (F : AdmissiblePenalty G) : ℝ :=
  sInf (Set.range (fun H : AddSubgroup G => F.val (FinLaw.uniformSubgroup H)))

lemma penMinSubgroup_range_finite (F : AdmissiblePenalty G) :
    (Set.range (fun H : AddSubgroup G => F.val (FinLaw.uniformSubgroup H))).Finite :=
  Set.finite_range _

lemma penMinSubgroup_range_nonempty (F : AdmissiblePenalty G) :
    (Set.range (fun H : AddSubgroup G => F.val (FinLaw.uniformSubgroup H))).Nonempty :=
  ⟨F.val (FinLaw.uniformSubgroup ⊥), ⊥, rfl⟩

lemma penMinSubgroup_le (F : AdmissiblePenalty G) (H : AddSubgroup G) :
    penMinSubgroup F ≤ F.val (FinLaw.uniformSubgroup H) :=
  csInf_le (penMinSubgroup_range_finite F).bddBelow ⟨H, rfl⟩

/-- Any nonempty finite set of real numbers attains its infimum. -/
lemma finite_csInf_mem {s : Set ℝ} (hf : s.Finite) (hne : s.Nonempty) : sInf s ∈ s := by
  have hne' : hf.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hf).mpr hne
  have hmem : hf.toFinset.min' hne' ∈ s := (Set.Finite.mem_toFinset hf).mp (Finset.min'_mem _ hne')
  have heq : sInf s = hf.toFinset.min' hne' := by
    apply le_antisymm
    · exact csInf_le hf.bddBelow hmem
    · refine le_csInf hne (fun x hx => ?_)
      exact Finset.min'_le _ _ ((Set.Finite.mem_toFinset hf).mpr hx)
  rwa [heq]

lemma exists_penMinSubgroup (F : AdmissiblePenalty G) :
    ∃ H : AddSubgroup G, F.val (FinLaw.uniformSubgroup H) = penMinSubgroup F := by
  have hmem := finite_csInf_mem (penMinSubgroup_range_finite F) (penMinSubgroup_range_nonempty F)
  rcases hmem with ⟨H, hH⟩
  exact ⟨H, hH⟩

lemma le_penMinSubgroup {F : AdmissiblePenalty G} {r : ℝ}
    (h : ∀ H : AddSubgroup G, r ≤ F.val (FinLaw.uniformSubgroup H)) :
    r ≤ penMinSubgroup F :=
  le_csInf (penMinSubgroup_range_nonempty F) (by rintro _ ⟨H, rfl⟩; exact h H)

lemma penMinSubgroup_scale (F : AdmissiblePenalty G) (lam : ℝ) (hlam : 1 ≤ lam) :
    penMinSubgroup (F.scale lam hlam) = penMinSubgroup F / lam := by
  have hpos : 0 < lam := by linarith
  apply le_antisymm
  · obtain ⟨H, hH⟩ := exists_penMinSubgroup F
    calc
      penMinSubgroup (F.scale lam hlam) ≤ (F.scale lam hlam).val (FinLaw.uniformSubgroup H) :=
        penMinSubgroup_le _ H
      _ = F.val (FinLaw.uniformSubgroup H) / lam := rfl
      _ = penMinSubgroup F / lam := by rw [hH]
  · refine le_penMinSubgroup (fun H => ?_)
    exact div_le_div_of_nonneg_right (penMinSubgroup_le F H) (le_of_lt hpos)

lemma penMinSubgroup_negInput (F : AdmissiblePenalty G) :
    penMinSubgroup F.negInput = penMinSubgroup F := by
  have hunif : ∀ H : AddSubgroup G, (FinLaw.uniformSubgroup H).neg = FinLaw.uniformSubgroup H := by
    intro H
    classical
    ext x
    rw [FinLaw.neg_p]
    unfold FinLaw.uniformSubgroup
    rw [FinLaw.uniform_p, FinLaw.uniform_p]
    have hiff : -x ∈ subgroupFinset H ↔ x ∈ subgroupFinset H := by
      rw [mem_subgroupFinset, mem_subgroupFinset]; exact H.neg_mem_iff
    by_cases hx : x ∈ subgroupFinset H
    · simp [hx, hiff.mpr hx]
    · simp [hx, mt hiff.mp hx]
  unfold penMinSubgroup AdmissiblePenalty.negInput
  simp only [hunif]

lemma penMinSubgroup_comapEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂) (F : AdmissiblePenalty G₂) :
    penMinSubgroup (F.comapEquiv e) = penMinSubgroup F := by
  have hmap : ∀ H : AddSubgroup G₁,
      (FinLaw.uniformSubgroup H).map e = FinLaw.uniformSubgroup (H.map e.toAddMonoidHom) := by
    intro H
    classical
    ext y
    rw [map_p_of_addEquiv e]
    unfold FinLaw.uniformSubgroup
    rw [FinLaw.uniform_p, FinLaw.uniform_p]
    have hiff : e.symm y ∈ subgroupFinset H ↔ y ∈ subgroupFinset (H.map e.toAddMonoidHom) := by
      rw [mem_subgroupFinset, mem_subgroupFinset, AddSubgroup.mem_map]
      constructor
      · intro h; exact ⟨e.symm y, h, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    have hcard : (subgroupFinset H).card = (subgroupFinset (H.map e.toAddMonoidHom)).card :=
      Finset.card_bij (fun x _ => e x)
        (fun x hx => by
          rw [mem_subgroupFinset] at hx ⊢
          exact AddSubgroup.mem_map_of_mem _ hx)
        (fun _ _ _ _ h => e.injective h)
        (fun y hy => ⟨e.symm y, by
          rw [mem_subgroupFinset] at hy ⊢
          rcases AddSubgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
          simpa using hx, e.apply_symm_apply y⟩)
    simp only [hiff, hcard]
  apply le_antisymm
  · obtain ⟨H₂, hH₂⟩ := exists_penMinSubgroup F
    let H₁ := H₂.comap e.toAddMonoidHom
    have hH : H₁.map e.toAddMonoidHom = H₂ := by
      ext y
      simp only [H₁, AddSubgroup.mem_map, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩
    calc
      penMinSubgroup (F.comapEquiv e) ≤ (F.comapEquiv e).val (FinLaw.uniformSubgroup H₁) :=
        penMinSubgroup_le _ H₁
      _ = F.val (FinLaw.uniformSubgroup H₂) := by
        change F.val ((FinLaw.uniformSubgroup H₁).map e) = _
        rw [hmap, hH]
      _ = penMinSubgroup F := hH₂
  · refine le_penMinSubgroup (fun H₁ => ?_)
    change penMinSubgroup F ≤ F.val ((FinLaw.uniformSubgroup H₁).map e)
    rw [hmap]
    exact penMinSubgroup_le F _

/-- Coset mass `P(x + H) = ∑_{h ∈ H} P(x + h)` of a subprobability law `P`. -/
noncomputable def cosetMass (P : SubLaw G) (H : AddSubgroup G) (x : G) : ℝ :=
  ∑ h ∈ subgroupFinset H, P.p (x + h)

/-- Maximum coset mass `M_P(H) = max_{x ∈ G} P(x + H)`. -/
noncomputable def maxCosetMass (P : SubLaw G) (H : AddSubgroup G) : ℝ :=
  Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ (fun x => cosetMass P H x)

lemma cosetMass_le_maxCosetMass (P : SubLaw G) (H : AddSubgroup G) (x : G) :
    cosetMass P H x ≤ maxCosetMass P H :=
  Finset.le_sup' (fun y => cosetMass P H y) (Finset.mem_univ x)

lemma exists_maxCosetMass (P : SubLaw G) (H : AddSubgroup G) :
    ∃ x : G, cosetMass P H x = maxCosetMass P H := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (fun y => cosetMass P H y)
  exact ⟨x, hx.symm⟩

lemma maxCosetMass_pos (P : SubLaw G) (H : AddSubgroup G) : 0 < maxCosetMass P H := by
  have hsum : ∑ x : G, cosetMass P H x = (subgroupFinset H).card * P.mass := by
    unfold cosetMass SubLaw.mass
    rw [Finset.sum_comm]
    have hshift : ∀ h ∈ subgroupFinset H, ∑ x : G, P.p (x + h) = ∑ x : G, P.p x := fun h _ =>
      Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < ∑ x : G, cosetMass P H x := by
    rw [hsum]
    exact mul_pos (Nat.cast_pos.mpr (subgroupFinset_nonempty H).card_pos) P.mass_pos
  have hle : ∑ x : G, cosetMass P H x ≤ (Fintype.card G : ℝ) * maxCosetMass P H := by
    calc
      ∑ x : G, cosetMass P H x ≤ ∑ _x : G, maxCosetMass P H :=
        Finset.sum_le_sum (fun x _ => cosetMass_le_maxCosetMass P H x)
      _ = (Fintype.card G : ℝ) * maxCosetMass P H := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  nlinarith

lemma maxCosetMass_le_one (P : SubLaw G) (H : AddSubgroup G) : maxCosetMass P H ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_maxCosetMass P H
  rw [← hx]
  unfold cosetMass
  calc
    ∑ h ∈ subgroupFinset H, P.p (x + h) ≤ ∑ h : G, P.p (x + h) :=
      Finset.sum_le_univ_sum_of_nonneg (fun h => P.nonneg (x + h))
    _ = ∑ y : G, P.p y := Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    _ ≤ 1 := P.mass_le_one

/-- Subgroup KL objective `log_2 |H| - H(P) - 2 log_2 M_P(H)`. -/
noncomputable def klObjective (P : FinLaw G) (H : AddSubgroup G) : ℝ :=
  Real.logb 2 (Nat.card H : ℝ) - shannonH P - 2 * Real.logb 2 (maxCosetMass P.toSubLaw H)

/-- Subgroup KL functional `K(P) = min_{H ≤ G} [log_2 |H| - H(P) - 2 log_2 M_P(H)]` (eq. 1.2). -/
noncomputable def subgroupKL (P : FinLaw G) : ℝ :=
  sInf (Set.range (klObjective P))

lemma subgroupKL_le (P : FinLaw G) (H : AddSubgroup G) :
    subgroupKL P ≤ klObjective P H :=
  csInf_le (Set.finite_range _).bddBelow ⟨H, rfl⟩

lemma exists_subgroupKL (P : FinLaw G) :
    ∃ H : AddSubgroup G, klObjective P H = subgroupKL P :=
  finite_csInf_mem (Set.finite_range _) ⟨klObjective P ⊥, ⊥, rfl⟩

lemma le_subgroupKL {P : FinLaw G} {r : ℝ} (h : ∀ H : AddSubgroup G, r ≤ klObjective P H) :
    r ≤ subgroupKL P :=
  le_csInf ⟨klObjective P ⊥, ⊥, rfl⟩ (by rintro _ ⟨H, rfl⟩; exact h H)

lemma subgroupKL_map_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂) (P : FinLaw G₁) :
    subgroupKL (P.map e) = subgroupKL P := by
  have hobj : ∀ H : AddSubgroup G₁,
      klObjective (P.map e) (H.map e.toAddMonoidHom) = klObjective P H := by
    intro H
    unfold klObjective
    rw [shannonH_map_addEquiv e P]
    have hcard : Nat.card ↥(H.map e.toAddMonoidHom) = Nat.card ↥H := by
      rw [← card_subgroupFinset, ← card_subgroupFinset]
      exact Finset.card_bij (fun y _ => e.symm y)
        (fun y hy => by
          rw [mem_subgroupFinset] at hy ⊢
          rcases AddSubgroup.mem_map.mp hy with ⟨x, hx, rfl⟩; simpa using hx)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun x hx => ⟨e x, by
          rw [mem_subgroupFinset] at hx ⊢
          exact AddSubgroup.mem_map_of_mem _ hx, e.symm_apply_apply x⟩)
    have hmax : maxCosetMass (P.map e).toSubLaw (H.map e.toAddMonoidHom) =
        maxCosetMass P.toSubLaw H := by
      have hcoset : ∀ x : G₁,
          cosetMass (P.map e).toSubLaw (H.map e.toAddMonoidHom) (e x) = cosetMass P.toSubLaw H x := by
        intro x
        unfold cosetMass FinLaw.toSubLaw
        simp only
        refine Finset.sum_bij (fun h _ => e.symm h) ?_ ?_ ?_ ?_
        · intro h hh
          rw [mem_subgroupFinset] at hh ⊢
          rcases AddSubgroup.mem_map.mp hh with ⟨g, hg, rfl⟩; simpa using hg
        · intro _ _ _ _ h; exact e.symm.injective h
        · intro g hg
          exact ⟨e g, by rw [mem_subgroupFinset] at hg ⊢; exact AddSubgroup.mem_map_of_mem _ hg,
            e.symm_apply_apply g⟩
        · intro h _
          rw [map_p_of_addEquiv e P, map_add, e.symm_apply_apply]
      apply le_antisymm
      · obtain ⟨y, hy⟩ := exists_maxCosetMass (P.map e).toSubLaw (H.map e.toAddMonoidHom)
        rw [← hy, ← e.apply_symm_apply y, hcoset]
        exact cosetMass_le_maxCosetMass P.toSubLaw H (e.symm y)
      · obtain ⟨x, hx⟩ := exists_maxCosetMass P.toSubLaw H
        rw [← hx, ← hcoset x]
        exact cosetMass_le_maxCosetMass (P.map e).toSubLaw (H.map e.toAddMonoidHom) (e x)
    rw [hcard, hmax]
  apply le_antisymm
  · obtain ⟨H, hH⟩ := exists_subgroupKL P
    rw [← hH, ← hobj H]
    exact subgroupKL_le (P.map e) _
  · refine le_subgroupKL (fun H₂ => ?_)
    let H₁ := H₂.comap e.toAddMonoidHom
    have hH : H₁.map e.toAddMonoidHom = H₂ := by
      ext y
      simp only [H₁, AddSubgroup.mem_map, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩
    rw [← hH, hobj H₁]
    exact subgroupKL_le P H₁

end SubgroupObjectives

/-! ## Universal Constants `B(m)`, `B_+(m)`, `c_KL(m)` and Caps -/

section UniversalConstants

/-- Universal difference-sign diagonal penalty cap `B(m) ≤ b`. -/
def IsDiffCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (F : AdmissiblePenalty G) (X : FinLaw G),
      penMinSubgroup F - F.val X ≤ b * ruzsaDiff X X

/-- Universal sum-sign diagonal penalty cap `B_+(m) ≤ b`. -/
def IsSumCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (F : AdmissiblePenalty G) (X : FinLaw G),
      penMinSubgroup F - F.val X ≤ b * ruzsaSum X X

/-- Universal KL difference-sign cap. -/
def IsKLDiffCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (P : FinLaw G), subgroupKL P ≤ b * (shannonH (P.convSub P) - shannonH P)

/-- Universal KL sum-sign cap. -/
def IsKLSumCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (P : FinLaw G), subgroupKL P ≤ b * (shannonH (P.convAdd P) - shannonH P)

/-- Combined two-sign KL cap `c_KL(m) ≤ b`. -/
def IsKLCap (m : ℕ) (b : ℝ) : Prop :=
  IsKLDiffCap m b ∧ IsKLSumCap m b

/-- Universal pair penalty cap for sum distance (and hence difference distance by negating `Y`). -/
def IsPairCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (F : AdmissiblePenalty G) (X Y : FinLaw G),
      (max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) +
       max (penMinSubgroup F - F.val Y) (penMinSubgroup F - F.val Y.neg)) / 2 ≤
        b * ruzsaSum X Y

/-- Universal cyclic cap `(a, c)`: for every triple `A + B + C = 0`,
    `m_0 - F(A | C) ≤ a I(A : B) + c (I(A : C) + I(B : C))`. -/
def IsCyclicCap (m : ℕ) (a c : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ {ω : Type} [Fintype ω] (Ω : FinLaw ω) (A B C : ω → G),
      (∀ w, A w + B w + C w = 0) →
      ∀ (F : AdmissiblePenalty G),
        penMinSubgroup F - F.condVal (Ω.map (fun w => (A w, C w))) ≤
          a * mutInfo (Ω.map (fun w => (A w, B w))) +
          c * (mutInfo (Ω.map (fun w => (A w, C w))) + mutInfo (Ω.map (fun w => (B w, C w))))

/-- A fresh `Type 0` wrapper around `Fin n` with no default algebraic instances,
    used to transport any finite abelian group in `Type u` into `Type 0`. -/
structure ShrinkGroup (n : ℕ) where
  idx : Fin n

/-- Transfer a finite abelian group in an arbitrary universe `Type u` to `Type 0`. -/
lemma exists_addEquiv_type0 (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ (G₀ : Type) (_ : AddCommGroup G₀) (_ : Fintype G₀), Nonempty (G ≃+ G₀) := by
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let e₀ : G ≃ ShrinkGroup (Fintype.card G) :=
    e.trans
      { toFun := ShrinkGroup.mk
        invFun := ShrinkGroup.idx
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let instACG : AddCommGroup (ShrinkGroup (Fintype.card G)) := e₀.symm.addCommGroup
  let instFin : Fintype (ShrinkGroup (Fintype.card G)) := Fintype.ofEquiv G e₀
  let eAdd : @AddEquiv G (ShrinkGroup (Fintype.card G)) _ instACG.toAdd :=
    e₀.symm.addEquiv.symm
  exact ⟨ShrinkGroup (Fintype.card G), instACG, instFin, ⟨eAdd⟩⟩

/-- Universe-polymorphic application of `IsDiffCap`. -/
lemma IsDiffCap.apply {m : ℕ} {b : ℝ} (hb : IsDiffCap m b)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    (F : AdmissiblePenalty G) (X : FinLaw G) :
    penMinSubgroup F - F.val X ≤ b * ruzsaDiff X X := by
  obtain ⟨G₀, instACG, instFin, ⟨e⟩⟩ := exists_addEquiv_type0 G
  let _ := instACG
  let _ := instFin
  have ht₀ : IsTorsion m G₀ := isTorsion_of_addEquiv e ht
  let F₀ : AdmissiblePenalty G₀ := F.comapEquiv e.symm
  have h := hb G₀ ht₀ F₀ (X.map e)
  have hm₀ : penMinSubgroup F₀ = penMinSubgroup F := penMinSubgroup_comapEquiv e.symm F
  have hval : F₀.val (X.map e) = F.val X := by
    change F.val ((X.map e).map e.symm) = F.val X
    rw [FinLaw.map_comp]
    have hid : ((e.symm : G₀ → G) ∘ (e : G → G₀)) = id := by funext x; exact e.symm_apply_apply x
    rw [hid, FinLaw.map_id]
  have hd : ruzsaDiff (X.map e) (X.map e) = ruzsaDiff X X := ruzsaDiff_map_addEquiv e X X
  rwa [hm₀, hval, hd] at h

/-- Universe-polymorphic application of `IsSumCap`. -/
lemma IsSumCap.apply {m : ℕ} {b : ℝ} (hb : IsSumCap m b)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    (F : AdmissiblePenalty G) (X : FinLaw G) :
    penMinSubgroup F - F.val X ≤ b * ruzsaSum X X := by
  obtain ⟨G₀, instACG, instFin, ⟨e⟩⟩ := exists_addEquiv_type0 G
  let _ := instACG
  let _ := instFin
  have ht₀ : IsTorsion m G₀ := isTorsion_of_addEquiv e ht
  let F₀ : AdmissiblePenalty G₀ := F.comapEquiv e.symm
  have h := hb G₀ ht₀ F₀ (X.map e)
  have hm₀ : penMinSubgroup F₀ = penMinSubgroup F := penMinSubgroup_comapEquiv e.symm F
  have hval : F₀.val (X.map e) = F.val X := by
    change F.val ((X.map e).map e.symm) = F.val X
    rw [FinLaw.map_comp]
    have hid : ((e.symm : G₀ → G) ∘ (e : G → G₀)) = id := by funext x; exact e.symm_apply_apply x
    rw [hid, FinLaw.map_id]
  have hd : ruzsaSum (X.map e) (X.map e) = ruzsaSum X X := ruzsaSum_map_addEquiv e X X
  rwa [hm₀, hval, hd] at h

/-- Universe-polymorphic application of `IsKLDiffCap`. -/
lemma IsKLDiffCap.apply {m : ℕ} {b : ℝ} (hb : IsKLDiffCap m b)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G) (P : FinLaw G) :
    subgroupKL P ≤ b * (shannonH (P.convSub P) - shannonH P) := by
  obtain ⟨G₀, instACG, instFin, ⟨e⟩⟩ := exists_addEquiv_type0 G
  let _ := instACG
  let _ := instFin
  have h := hb G₀ (isTorsion_of_addEquiv e ht) (P.map e)
  rw [subgroupKL_map_addEquiv] at h
  have hd := ruzsaDiff_map_addEquiv e P P
  rw [ruzsaDiff_self, ruzsaDiff_self] at hd
  rwa [hd] at h

/-- Universe-polymorphic application of `IsKLSumCap`. -/
lemma IsKLSumCap.apply {m : ℕ} {b : ℝ} (hb : IsKLSumCap m b)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G) (P : FinLaw G) :
    subgroupKL P ≤ b * (shannonH (P.convAdd P) - shannonH P) := by
  obtain ⟨G₀, instACG, instFin, ⟨e⟩⟩ := exists_addEquiv_type0 G
  let _ := instACG
  let _ := instFin
  have h := hb G₀ (isTorsion_of_addEquiv e ht) (P.map e)
  rw [subgroupKL_map_addEquiv] at h
  have hd := ruzsaSum_map_addEquiv e P P
  rw [ruzsaSum_self, ruzsaSum_self] at hd
  rwa [hd] at h

/-- Universe-polymorphic application of `IsPairCap`. -/
lemma IsPairCap.apply {m : ℕ} {b : ℝ} (hb : IsPairCap m b)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    (F : AdmissiblePenalty G) (X Y : FinLaw G) :
    (max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) +
     max (penMinSubgroup F - F.val Y) (penMinSubgroup F - F.val Y.neg)) / 2 ≤
      b * ruzsaSum X Y := by
  obtain ⟨G₀, instACG, instFin, ⟨e⟩⟩ := exists_addEquiv_type0 G
  let _ := instACG
  let _ := instFin
  let F₀ : AdmissiblePenalty G₀ := F.comapEquiv e.symm
  have h := hb G₀ (isTorsion_of_addEquiv e ht) F₀ (X.map e) (Y.map e)
  have hm₀ : penMinSubgroup F₀ = penMinSubgroup F := penMinSubgroup_comapEquiv e.symm F
  have hback : ∀ Z : FinLaw G, (Z.map e).map e.symm = Z := fun Z => by
    rw [FinLaw.map_comp]
    have hid : ((e.symm : G₀ → G) ∘ (e : G → G₀)) = id := by funext x; exact e.symm_apply_apply x
    rw [hid, FinLaw.map_id]
  have hbackNeg : ∀ Z : FinLaw G, (Z.map e).neg.map e.symm = Z.neg := fun Z => by
    unfold FinLaw.neg
    rw [FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext x; simp
  have h1 : F₀.val (X.map e) = F.val X := by change F.val ((X.map e).map e.symm) = _; rw [hback]
  have h2 : F₀.val (X.map e).neg = F.val X.neg := by
    change F.val ((X.map e).neg.map e.symm) = _; rw [hbackNeg]
  have h3 : F₀.val (Y.map e) = F.val Y := by change F.val ((Y.map e).map e.symm) = _; rw [hback]
  have h4 : F₀.val (Y.map e).neg = F.val Y.neg := by
    change F.val ((Y.map e).neg.map e.symm) = _; rw [hbackNeg]
  rw [hm₀, h1, h2, h3, h4, ruzsaSum_map_addEquiv] at h
  exact h

/-- A pair cap implies both difference and sum diagonal caps. -/
lemma IsPairCap.to_diff_and_sum {m : ℕ} {b : ℝ} (hb : IsPairCap m b) :
    IsDiffCap m b ∧ IsSumCap m b := by
  constructor
  · intro G _ _ ht F X
    have h := hb G ht F X X.neg
    rw [FinLaw.neg_neg, ← ruzsaDiff_eq_ruzsaSum_neg] at h
    have h1 : penMinSubgroup F - F.val X ≤
        max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) := le_max_left _ _
    have h2 : penMinSubgroup F - F.val X ≤
        max (penMinSubgroup F - F.val X.neg) (penMinSubgroup F - F.val X) := le_max_right _ _
    linarith
  · intro G _ _ ht F X
    have h := hb G ht F X X
    have hle : penMinSubgroup F - F.val X ≤
        max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) := le_max_left _ _
    linarith

/-- Universe-polymorphic application of `IsCyclicCap`. -/
lemma IsCyclicCap.apply {m : ℕ} {a c : ℝ} (hcap : IsCyclicCap m a c)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    {ω : Type*} [Fintype ω] (Ω : FinLaw ω) (A B C : ω → G) (hsum : ∀ w, A w + B w + C w = 0)
    (F : AdmissiblePenalty G) :
    penMinSubgroup F - F.condVal (Ω.map (fun w => (A w, C w))) ≤
      a * mutInfo (Ω.map (fun w => (A w, B w))) +
      c * (mutInfo (Ω.map (fun w => (A w, C w))) + mutInfo (Ω.map (fun w => (B w, C w)))) := by
  obtain ⟨G₀, instACG, instFin, ⟨e⟩⟩ := exists_addEquiv_type0 G
  let _ := instACG
  let _ := instFin
  let eω : ω ≃ Fin (Fintype.card ω) := Fintype.equivFin ω
  let Ω₀ : FinLaw (Fin (Fintype.card ω)) := Ω.map eω
  let A₀ : Fin (Fintype.card ω) → G₀ := fun i => e (A (eω.symm i))
  let B₀ : Fin (Fintype.card ω) → G₀ := fun i => e (B (eω.symm i))
  let C₀ : Fin (Fintype.card ω) → G₀ := fun i => e (C (eω.symm i))
  have hsum₀ : ∀ i, A₀ i + B₀ i + C₀ i = 0 := by
    intro i
    simp only [A₀, B₀, C₀, ← map_add, hsum (eω.symm i), map_zero]
  let F₀ : AdmissiblePenalty G₀ := F.comapEquiv e.symm
  have h := hcap G₀ (isTorsion_of_addEquiv e ht) Ω₀ A₀ B₀ C₀ hsum₀ F₀
  have hpair : ∀ (U V : ω → G),
      Ω₀.map (fun i => (e (U (eω.symm i)), e (V (eω.symm i)))) =
        (Ω.map (fun w => (U w, V w))).map (Equiv.prodCongr e.toEquiv e.toEquiv) := by
    intro U V
    unfold Ω₀
    rw [FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext w; simp
  have hIeq : ∀ (U V : ω → G),
      mutInfo (Ω₀.map (fun i => (e (U (eω.symm i)), e (V (eω.symm i))))) =
        mutInfo (Ω.map (fun w => (U w, V w))) := by
    intro U V
    rw [hpair U V]
    unfold mutInfo
    have hf : ((Ω.map (fun w => (U w, V w))).map (Equiv.prodCongr e.toEquiv e.toEquiv)).fst =
        (Ω.map (fun w => (U w, V w))).fst.map e.toEquiv := by
      change (((Ω.map _).map (Equiv.prodCongr e.toEquiv e.toEquiv)).map Prod.fst) =
        ((Ω.map _).map Prod.fst).map e.toEquiv
      simp only [FinLaw.map_comp]; rfl
    have hs : ((Ω.map (fun w => (U w, V w))).map (Equiv.prodCongr e.toEquiv e.toEquiv)).snd =
        (Ω.map (fun w => (U w, V w))).snd.map e.toEquiv := by
      change (((Ω.map _).map (Equiv.prodCongr e.toEquiv e.toEquiv)).map Prod.snd) =
        ((Ω.map _).map Prod.snd).map e.toEquiv
      simp only [FinLaw.map_comp]; rfl
    rw [hf, hs, shannonH_map_equiv _ e.toEquiv, shannonH_map_equiv _ e.toEquiv,
      shannonH_map_equiv _ (Equiv.prodCongr e.toEquiv e.toEquiv)]
  have hcond : F₀.condVal (Ω₀.map (fun i => (A₀ i, C₀ i))) =
      F.condVal (Ω.map (fun w => (A w, C w))) := by
    change F₀.condVal (Ω₀.map (fun i => (e (A (eω.symm i)), e (C (eω.symm i))))) = _
    rw [hpair A C]
    set J := Ω.map (fun w => (A w, C w))
    set eProd := Equiv.prodCongr e.toEquiv e.toEquiv
    unfold AdmissiblePenalty.condVal
    have hsnd : (J.map eProd).snd = J.snd.map e.toEquiv := by
      change (J.map eProd).map Prod.snd = (J.map Prod.snd).map e.toEquiv
      simp only [FinLaw.map_comp]; rfl
    rw [hsnd]
    refine Fintype.sum_equiv e.toEquiv.symm _ _ (fun y => ?_)
    rw [FinLaw.map_p_of_equiv]
    rcases eq_or_lt_of_le (J.snd.nonneg (e.symm y)) with h0 | hpos
    · simp [← h0]
    · congr 1
      change F.val (((J.map eProd).condSnd y).map e.symm) = F.val (J.condSnd (e.symm y))
      congr 1
      have hpos' : 0 < (J.map eProd).snd.p y := by
        rw [hsnd, FinLaw.map_p_of_equiv]; exact hpos
      ext x
      rw [map_p_of_addEquiv e.symm, (J.map eProd).condSnd_p_of_pos hpos',
        J.condSnd_p_of_pos hpos, hsnd, FinLaw.map_p_of_equiv, FinLaw.map_p_of_equiv]
      simp [eProd]
  rw [penMinSubgroup_comapEquiv, hcond] at h
  change penMinSubgroup F - F.condVal (Ω.map (fun w => (A w, C w))) ≤
      a * mutInfo (Ω₀.map (fun i => (e (A (eω.symm i)), e (B (eω.symm i))))) +
      c * (mutInfo (Ω₀.map (fun i => (e (A (eω.symm i)), e (C (eω.symm i))))) +
           mutInfo (Ω₀.map (fun i => (e (B (eω.symm i)), e (C (eω.symm i)))))) at h
  rwa [hIeq A B, hIeq A C, hIeq B C] at h

/-- Universal constant `B(m)` (optimal difference-sign diagonal penalty constant). -/
noncomputable def constB (m : ℕ) : ℝ := sInf {b : ℝ | IsDiffCap m b}

/-- Universal constant `B_+(m)` (optimal sum-sign diagonal penalty constant). -/
noncomputable def constBPlus (m : ℕ) : ℝ := sInf {b : ℝ | IsSumCap m b}

/-- Optimal difference-sign KL constant `c_{KL,-}(m)`. -/
noncomputable def constCKLDiff (m : ℕ) : ℝ := sInf {b : ℝ | IsKLDiffCap m b}

/-- Optimal sum-sign KL constant `c_{KL,+}(m)`. -/
noncomputable def constCKLSum (m : ℕ) : ℝ := sInf {b : ℝ | IsKLSumCap m b}

/-- Combined two-sign universal KL constant `c_KL(m)`. -/
noncomputable def constCKL (m : ℕ) : ℝ := sInf {b : ℝ | IsKLCap m b}

/-- The 2-point tilted witness `(2/3) δ_0 + (1/3) δ_1` on `ZMod m` (`m ≥ 2`) has
    strictly positive `subgroupKL`, `ruzsaDiff`, and `ruzsaSum`. -/
lemma exists_pos_kl_and_dist {m : ℕ} (hm : 2 ≤ m) :
    ∃ (_ : NeZero m) (P : FinLaw (ZMod m)),
      0 < subgroupKL P ∧ 0 < ruzsaDiff P P ∧ 0 < ruzsaSum P P := by
  have : NeZero m := ⟨by omega⟩
  have h01 : (0 : ZMod m) ≠ 1 := by
    intro h
    have hdiv : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h.symm)
    have := Nat.le_of_dvd (by norm_num) hdiv
    omega
  let P : FinLaw (ZMod m) := by
    classical
    refine
      { p := fun x => if x = 0 then 2 / 3 else if x = 1 then 1 / 3 else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sum_eq_one := ?_ }
    rw [Finset.sum_ite, Finset.sum_const, Finset.filter_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_singleton, one_smul]
    have hfilt : (Finset.univ.filter (fun x : ZMod m => ¬x = 0)).filter (fun x => x = 1) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ h01.symm, h⟩⟩
    rw [Finset.sum_ite, hfilt, Finset.sum_const, Finset.card_singleton, one_smul,
      Finset.sum_const_zero, add_zero]
    norm_num
  have hP0 : P.p 0 = 2 / 3 := by simp [P]
  have hP1 : P.p 1 = 1 / 3 := by simp [P, h01.symm]
  have hPother : ∀ x : ZMod m, x ≠ 0 → x ≠ 1 → P.p x = 0 := fun x hx0 hx1 => by simp [P, hx0, hx1]
  have hHP : shannonH P = Real.logb 2 3 - 2 / 3 := by
    unfold shannonH
    have hsub : ∑ x : ZMod m, eta (P.p x) = eta (P.p 0) + eta (P.p 1) := by
      rw [← Finset.sum_subset (s₁ := {0, 1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair h01]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [hPother x hx.1 hx.2, eta_zero]
    rw [hsub, hP0, hP1]
    unfold eta
    rw [logb_two_div (by norm_num) (by norm_num), logb_two_div (by norm_num) (by norm_num),
      logb_two_two, logb_two_one]
    ring
  have hlog3_gt : (4 : ℝ) / 3 < Real.logb 2 3 := by
    rw [logb_two_eq, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) log2_pos]
    have h1 : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog3_lt : Real.logb 2 3 < (5 : ℝ) / 3 := by
    rw [logb_two_eq, div_lt_div_iff₀ log2_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hKL_pos : 0 < subgroupKL P := by
    obtain ⟨H, hH⟩ := exists_subgroupKL P
    rw [← hH]
    unfold klObjective
    by_cases hHbot : Nat.card ↥H = 1
    · have hHsub : subgroupFinset H = {0} := by
        have hcard : (subgroupFinset H).card = 1 := by rw [card_subgroupFinset, hHbot]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        have h0mem : (0 : ZMod m) ∈ subgroupFinset H := (mem_subgroupFinset H 0).mpr H.zero_mem
        rw [ha, Finset.mem_singleton] at h0mem
        rw [ha, h0mem]
      have hM : maxCosetMass P.toSubLaw H = 2 / 3 := by
        apply le_antisymm
        · obtain ⟨x, hx⟩ := exists_maxCosetMass P.toSubLaw H
          rw [← hx]
          unfold cosetMass FinLaw.toSubLaw
          rw [hHsub, Finset.sum_singleton]
          simp only [add_zero]
          by_cases hx0 : x = 0
          · rw [hx0, hP0]
          · by_cases hx1 : x = 1
            · rw [hx1, hP1]; norm_num
            · rw [hPother x hx0 hx1]; norm_num
        · have h0 : cosetMass P.toSubLaw H 0 = 2 / 3 := by
            unfold cosetMass FinLaw.toSubLaw
            rw [hHsub, Finset.sum_singleton]
            simpa only [add_zero] using hP0
          linarith [cosetMass_le_maxCosetMass P.toSubLaw H 0]
      rw [hHbot, Nat.cast_one, logb_two_one, hHP, hM,
        logb_two_div (by norm_num) (by norm_num), logb_two_two]
      linarith
    · have hHpos : 0 < Nat.card ↥H := by
        rw [← card_subgroupFinset]; exact (subgroupFinset_nonempty H).card_pos
      have hHge2 : 2 ≤ Nat.card ↥H := by omega
      have hlogH : 1 ≤ Real.logb 2 (Nat.card ↥H : ℝ) := by
        rw [← logb_two_two]
        exact logb_two_le_logb_two (by norm_num) (by exact_mod_cast hHge2)
      have hlogM : Real.logb 2 (maxCosetMass P.toSubLaw H) ≤ 0 :=
        logb_two_nonpos (le_of_lt (maxCosetMass_pos P.toSubLaw H)) (maxCosetMass_le_one P.toSubLaw H)
      rw [hHP]
      linarith
  have hnot_unif : ∀ (H : AddSubgroup (ZMod m)) (a : ZMod m),
      P ≠ (FinLaw.uniformSubgroup H).translate a := by
    intro H a hP
    classical
    have hEq : P.p 0 = P.p 1 := by
      have h0mem : 0 - a ∈ subgroupFinset H := by
        by_contra hnot
        have : P.p 0 = 0 := by
          rw [hP, FinLaw.translate_p]; unfold FinLaw.uniformSubgroup
          rw [FinLaw.uniform_p, ite_eq_right_iff]
          intro h; exact absurd h hnot
        linarith
      have h1mem : 1 - a ∈ subgroupFinset H := by
        by_contra hnot
        have : P.p 1 = 0 := by
          rw [hP, FinLaw.translate_p]; unfold FinLaw.uniformSubgroup
          rw [FinLaw.uniform_p, ite_eq_right_iff]
          intro h; exact absurd h hnot
        linarith
      rw [hP, FinLaw.translate_p, FinLaw.translate_p]
      unfold FinLaw.uniformSubgroup
      rw [FinLaw.uniform_p, FinLaw.uniform_p]
      simp only [h0mem, h1mem, ↓reduceIte]
    linarith
  have hd_pos : 0 < ruzsaDiff P P := by
    by_contra hle; push Not at hle
    have h0 : ruzsaDiff P P = 0 := le_antisymm hle (ruzsaDiff_nonneg P P)
    rw [ruzsaDiff_eq_ruzsaSum_neg, ruzsaSum_eq_zero_iff] at h0
    rcases h0 with ⟨H, a, _, hP, _⟩
    exact hnot_unif H a hP
  have hD_pos : 0 < ruzsaSum P P := by
    by_contra hle; push Not at hle
    have h0 : ruzsaSum P P = 0 := le_antisymm hle (ruzsaSum_nonneg P P)
    rw [ruzsaSum_eq_zero_iff] at h0
    rcases h0 with ⟨H, a, _, hP, _⟩
    exact hnot_unif H a hP
  exact ⟨inferInstance, P, hKL_pos, hd_pos, hD_pos⟩

lemma isDiffCap_nonneg {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsDiffCap m b) : 0 ≤ b := by
  obtain ⟨hNZ, P, _, hd_pos, _⟩ := exists_pos_kl_and_dist hm
  have _ := hNZ
  let F0 : AdmissiblePenalty (ZMod m) :=
    { val := fun _ => 0
      translate_inv := fun _ _ => rfl
      admissible := fun J => by simp [mutInfo_nonneg J] }
  have hm0 : penMinSubgroup F0 = 0 :=
    le_antisymm (penMinSubgroup_le F0 ⊥) (le_penMinSubgroup (fun _ => le_refl 0))
  have h := hb (ZMod m) (isTorsion_zmod m) F0 P
  rw [hm0] at h
  change 0 - 0 ≤ b * ruzsaDiff P P at h
  nlinarith

lemma isSumCap_nonneg {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsSumCap m b) : 0 ≤ b := by
  obtain ⟨hNZ, P, _, _, hD_pos⟩ := exists_pos_kl_and_dist hm
  have _ := hNZ
  let F0 : AdmissiblePenalty (ZMod m) :=
    { val := fun _ => 0
      translate_inv := fun _ _ => rfl
      admissible := fun J => by simp [mutInfo_nonneg J] }
  have hm0 : penMinSubgroup F0 = 0 :=
    le_antisymm (penMinSubgroup_le F0 ⊥) (le_penMinSubgroup (fun _ => le_refl 0))
  have h := hb (ZMod m) (isTorsion_zmod m) F0 P
  rw [hm0] at h
  change 0 - 0 ≤ b * ruzsaSum P P at h
  nlinarith

lemma constB_le {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsDiffCap m b) : constB m ≤ b :=
  csInf_le ⟨0, fun _ hx => isDiffCap_nonneg hm hx⟩ hb

lemma constBPlus_le {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsSumCap m b) : constBPlus m ≤ b :=
  csInf_le ⟨0, fun _ hx => isSumCap_nonneg hm hx⟩ hb

lemma isKLDiffCap_nonneg {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLDiffCap m b) : 0 ≤ b := by
  obtain ⟨hNZ, P, hKL, hd, _⟩ := exists_pos_kl_and_dist hm
  have _ := hNZ
  have h := hb (ZMod m) (isTorsion_zmod m) P
  rw [← ruzsaDiff_self] at h
  nlinarith

lemma isKLSumCap_nonneg {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLSumCap m b) : 0 ≤ b := by
  obtain ⟨hNZ, P, hKL, _, hD⟩ := exists_pos_kl_and_dist hm
  have _ := hNZ
  have h := hb (ZMod m) (isTorsion_zmod m) P
  rw [← ruzsaSum_self] at h
  nlinarith

lemma isKLCap_nonneg {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLCap m b) : 0 ≤ b :=
  isKLDiffCap_nonneg hm hb.1

lemma constCKLDiff_le {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLDiffCap m b) :
    constCKLDiff m ≤ b :=
  csInf_le ⟨0, fun _ hx => isKLDiffCap_nonneg hm hx⟩ hb

lemma constCKLSum_le {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLSumCap m b) :
    constCKLSum m ≤ b :=
  csInf_le ⟨0, fun _ hx => isKLSumCap_nonneg hm hx⟩ hb

lemma constCKL_le {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLCap m b) :
    constCKL m ≤ b :=
  csInf_le ⟨0, fun _ hx => isKLCap_nonneg hm hx⟩ hb

lemma le_constB {m : ℕ} {r : ℝ} (hne : {b : ℝ | IsDiffCap m b}.Nonempty)
    (h : ∀ b, IsDiffCap m b → r ≤ b) : r ≤ constB m :=
  le_csInf hne (fun b hb => h b hb)

lemma le_constBPlus {m : ℕ} {r : ℝ} (hne : {b : ℝ | IsSumCap m b}.Nonempty)
    (h : ∀ b, IsSumCap m b → r ≤ b) : r ≤ constBPlus m :=
  le_csInf hne (fun b hb => h b hb)

lemma le_constCKL {m : ℕ} {r : ℝ} (hne : {b : ℝ | IsKLCap m b}.Nonempty)
    (h : ∀ b, IsKLCap m b → r ≤ b) : r ≤ constCKL m :=
  le_csInf hne (fun b hb => h b hb)

lemma isDiffCap_mono {m : ℕ} {b₁ b₂ : ℝ} (h1 : IsDiffCap m b₁) (hle : b₁ ≤ b₂) :
    IsDiffCap m b₂ := fun G _ _ ht F X =>
  (h1 G ht F X).trans (mul_le_mul_of_nonneg_right hle (ruzsaDiff_nonneg X X))

lemma isSumCap_mono {m : ℕ} {b₁ b₂ : ℝ} (h1 : IsSumCap m b₁) (hle : b₁ ≤ b₂) :
    IsSumCap m b₂ := fun G _ _ ht F X =>
  (h1 G ht F X).trans (mul_le_mul_of_nonneg_right hle (ruzsaSum_nonneg X X))

lemma isKLDiffCap_mono {m : ℕ} {b₁ b₂ : ℝ} (h1 : IsKLDiffCap m b₁) (hle : b₁ ≤ b₂) :
    IsKLDiffCap m b₂ := fun G _ _ ht P => by
  have hd : 0 ≤ shannonH (P.convSub P) - shannonH P := by
    rw [← ruzsaDiff_self]; exact ruzsaDiff_nonneg P P
  exact (h1 G ht P).trans (mul_le_mul_of_nonneg_right hle hd)

lemma isKLSumCap_mono {m : ℕ} {b₁ b₂ : ℝ} (h1 : IsKLSumCap m b₁) (hle : b₁ ≤ b₂) :
    IsKLSumCap m b₂ := fun G _ _ ht P => by
  have hd : 0 ≤ shannonH (P.convAdd P) - shannonH P := by
    rw [← ruzsaSum_self]; exact ruzsaSum_nonneg P P
  exact (h1 G ht P).trans (mul_le_mul_of_nonneg_right hle hd)

lemma constCKL_eq_max (m : ℕ) (hm : 2 ≤ m)
    (h1 : {b : ℝ | IsKLDiffCap m b}.Nonempty) (h2 : {b : ℝ | IsKLSumCap m b}.Nonempty) :
    constCKL m = max (constCKLDiff m) (constCKLSum m) := by
  have hne : {b : ℝ | IsKLCap m b}.Nonempty := by
    obtain ⟨b₁, hb₁⟩ := h1
    obtain ⟨b₂, hb₂⟩ := h2
    exact ⟨max b₁ b₂, isKLDiffCap_mono hb₁ (le_max_left _ _), isKLSumCap_mono hb₂ (le_max_right _ _)⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hlt1 : constCKLDiff m < constCKLDiff m + ε := by linarith
    have hlt2 : constCKLSum m < constCKLSum m + ε := by linarith
    obtain ⟨b₁, hb₁, hlt₁⟩ := exists_lt_of_csInf_lt h1 hlt1
    obtain ⟨b₂, hb₂, hlt₂⟩ := exists_lt_of_csInf_lt h2 hlt2
    have hcap : IsKLCap m (max b₁ b₂) :=
      ⟨isKLDiffCap_mono hb₁ (le_max_left _ _), isKLSumCap_mono hb₂ (le_max_right _ _)⟩
    have hle := constCKL_le hm hcap
    have hmax : max b₁ b₂ ≤ max (constCKLDiff m) (constCKLSum m) + ε := by
      apply max_le
      · exact (le_of_lt hlt₁).trans (by linarith [le_max_left (constCKLDiff m) (constCKLSum m)])
      · exact (le_of_lt hlt₂).trans (by linarith [le_max_right (constCKLDiff m) (constCKLSum m)])
    linarith
  · apply max_le
    · refine le_csInf hne (fun b hb => constCKLDiff_le hm hb.1)
    · refine le_csInf hne (fun b hb => constCKLSum_le hm hb.2)

end UniversalConstants

/-! ## Compactness and Continuity on the Probability Simplex -/

section SimplexTopology

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The probability simplex in `G → ℝ`. -/
def Simplex (G : Type*) [Fintype G] : Set (G → ℝ) :=
  {p : G → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

/-- Convert a point of `Simplex G` into a `FinLaw G`. -/
def simplexToLaw {p : G → ℝ} (hp : p ∈ Simplex G) : FinLaw G :=
  ⟨p, hp.1, hp.2⟩

omit [AddCommGroup G] in
lemma law_mem_simplex (X : FinLaw G) : X.p ∈ Simplex G :=
  ⟨X.nonneg, X.sum_eq_one⟩

lemma simplex_nonempty : (Simplex G).Nonempty :=
  ⟨(FinLaw.dirac (0 : G)).p, law_mem_simplex _⟩

private lemma continuous_finset_sum' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | insert a s ha ih =>
    have hf_a : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact hf_a.add hf_s

omit [AddCommGroup G] in
/-- The probability simplex `Simplex G` is compact. -/
theorem isCompact_simplex : IsCompact (Simplex G) := by
  have hsub : Simplex G ⊆ Set.pi Set.univ (fun _ : G => Set.Icc (0 : ℝ) 1) := by
    intro p hp x _
    refine ⟨hp.1 x, ?_⟩
    have hle : p x ≤ ∑ y, p y := Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
    linarith [hp.2]
  have hbox : IsCompact (Set.pi Set.univ (fun _ : G => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hclosed : IsClosed (Simplex G) := by
    have heq : Simplex G = (⋂ x : G, {p : G → ℝ | 0 ≤ p x}) ∩
        {p : G → ℝ | ∑ x : G, p x = 1} := by
      ext p; simp [Simplex]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x))
      (isClosed_eq (continuous_finset_sum' _ _ fun x _ => continuous_apply x) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Continuity of `eta x = -x * log_2 x` on `ℝ` (using `Real.continuous_mul_log`). -/
lemma continuous_eta : Continuous eta := by
  have heq : eta = fun x => -(x * Real.log x) / Real.log 2 := by
    funext x; unfold eta; rw [logb_two_eq]; ring
  rw [heq]
  exact (Real.continuous_mul_log.neg).div_const _

lemma continuous_binEntropy : Continuous binEntropy :=
  continuous_eta.add (continuous_eta.comp (continuous_const.sub continuous_id))

omit [AddCommGroup G] in
/-- Continuity of `shannonH` on the probability simplex. -/
lemma continuous_shannonH_on_simplex :
    Continuous (fun p : Simplex G => shannonH (simplexToLaw p.2)) := by
  change Continuous (fun p : Simplex G => ∑ x : G, eta (p.1 x))
  exact continuous_finset_sum' _ _ (fun x _ => continuous_eta.comp ((continuous_apply x).comp continuous_subtypeVal))

/-- Continuity of `convAdd` on pairs of probability laws. -/
lemma continuous_convAdd_on_simplex :
    Continuous (fun pq : Simplex G × Simplex G =>
      ((simplexToLaw pq.1.2).convAdd (simplexToLaw pq.2.2)).p) := by
  refine continuous_pi (fun z => ?_)
  have heq : (fun pq : Simplex G × Simplex G =>
      ((simplexToLaw pq.1.2).convAdd (simplexToLaw pq.2.2)).p z) =
      fun pq => ∑ y : G, pq.1.1 (z - y) * pq.2.1 y := by
    funext ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    exact FinLaw.convAdd_p (simplexToLaw hp) (simplexToLaw hq) z
  rw [heq]
  exact continuous_finset_sum' _ _ (fun y _ =>
    ((continuous_apply (z - y)).comp (continuous_subtypeVal.comp continuous_fst)).mul
    ((continuous_apply y).comp (continuous_subtypeVal.comp continuous_snd)))

/-- Continuity of `ruzsaSum` on pairs of probability laws. -/
lemma continuous_ruzsaSum_on_simplex :
    Continuous (fun pq : Simplex G × Simplex G =>
      ruzsaSum (simplexToLaw pq.1.2) (simplexToLaw pq.2.2)) := by
  unfold ruzsaSum
  have h1 : Continuous (fun pq : Simplex G × Simplex G =>
      shannonH ((simplexToLaw pq.1.2).convAdd (simplexToLaw pq.2.2))) := by
    change Continuous (fun pq : Simplex G × Simplex G =>
      ∑ z : G, eta (((simplexToLaw pq.1.2).convAdd (simplexToLaw pq.2.2)).p z))
    exact continuous_finset_sum' _ _ (fun z _ =>
      continuous_eta.comp ((continuous_apply z).comp continuous_convAdd_on_simplex))
  have h2 : Continuous (fun pq : Simplex G × Simplex G => shannonH (simplexToLaw pq.1.2)) :=
    continuous_shannonH_on_simplex.comp continuous_fst
  have h3 : Continuous (fun pq : Simplex G × Simplex G => shannonH (simplexToLaw pq.2.2)) :=
    continuous_shannonH_on_simplex.comp continuous_snd
  exact h1.sub ((h2.add h3).div_const 2)

/-- Continuity of any two-sided-admissible penalty `F` on `Simplex G` via `tv_continuity`. -/
theorem continuous_penalty_on_simplex (F : AdmissiblePenalty G) :
    Continuous (fun p : Simplex G => F.val (simplexToLaw p.2)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  -- As z → 0, 2 h_2(z) + 2 z log_2 |G| → 0
  let φ : ℝ → ℝ := fun z => 2 * binEntropy z + 2 * z * Real.logb 2 (Fintype.card G : ℝ)
  have hφ_cont : Continuous φ :=
    (continuous_const.mul continuous_binEntropy).add
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hφ0 : φ 0 = 0 := by simp [φ, binEntropy_zero]
  have hlim := Metric.continuous_iff.mp hφ_cont 0 ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlim
  set δ₂ := min (1 / 2 : ℝ) δ₁
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) hδ₁_pos
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  refine ⟨δ₂ / (Fintype.card G : ℝ), div_pos hδ₂_pos hcard, fun q hq => ?_⟩
  have hdist_pt : ∀ x : G, |q.1 x - p.1 x| < δ₂ / (Fintype.card G : ℝ) := by
    intro x
    have hle : dist (q.1 x) (p.1 x) ≤ dist q p := by
      change dist (q.1 x) (p.1 x) ≤ dist q.1 p.1
      exact dist_le_pi_dist q.1 p.1 x
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle hq
  set z := (1 / 2 : ℝ) * ∑ x : G, |q.1 x - p.1 x|
  have hz_nonneg : 0 ≤ z := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hz_lt : z < δ₂ := by
    have hsum : ∑ x : G, |q.1 x - p.1 x| < (Fintype.card G : ℝ) * (δ₂ / (Fintype.card G : ℝ)) := by
      have hne : (Finset.univ : Finset G).Nonempty := ⟨0, Finset.mem_univ 0⟩
      have h1 : ∑ x : G, |q.1 x - p.1 x| < ∑ _x : G, (δ₂ / (Fintype.card G : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne (fun x _ => hdist_pt x)
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
    have hsimp : (Fintype.card G : ℝ) * (δ₂ / (Fintype.card G : ℝ)) = δ₂ :=
      mul_div_cancel₀ _ (ne_of_gt hcard)
    rw [hsimp] at hsum
    have hzdef : z = (1 / 2 : ℝ) * ∑ x : G, |q.1 x - p.1 x| := rfl
    linarith
  have hz_lt1 : z < 1 := lt_of_lt_of_le hz_lt (le_trans (min_le_left _ _) (by norm_num))
  have hz_ltδ₁ : z < δ₁ := lt_of_lt_of_le hz_lt (min_le_right _ _)
  have htv := F.tv_continuity (simplexToLaw q.2) (simplexToLaw p.2) hz_lt1
  have hφ_lt : φ z < ε := by
    have h := hδ₁ z (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hz_nonneg]; exact hz_ltδ₁)
    rw [Real.dist_eq, hφ0, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt htv hφ_lt

/-- Existence of a maximizer `(X*, Y*)` for `(g(X) + g(Y))/2 - b * D(X, Y)` on `FinLaw G × FinLaw G`. -/
theorem exists_maximizer_pair (F : AdmissiblePenalty G) (b : ℝ) :
    ∃ X Y : FinLaw G, ∀ X' Y' : FinLaw G,
      (max (penMinSubgroup F - F.val X') (penMinSubgroup F - F.val X'.neg) +
       max (penMinSubgroup F - F.val Y') (penMinSubgroup F - F.val Y'.neg)) / 2 - b * ruzsaSum X' Y' ≤
      (max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) +
       max (penMinSubgroup F - F.val Y) (penMinSubgroup F - F.val Y.neg)) / 2 - b * ruzsaSum X Y := by
  let obj : Simplex G × Simplex G → ℝ := fun pq =>
    let X := simplexToLaw pq.1.2
    let Y := simplexToLaw pq.2.2
    (max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) +
     max (penMinSubgroup F - F.val Y) (penMinSubgroup F - F.val Y.neg)) / 2 - b * ruzsaSum X Y
  have hcont_g : Continuous (fun p : Simplex G =>
      max (penMinSubgroup F - F.val (simplexToLaw p.2))
          (penMinSubgroup F - F.val (simplexToLaw p.2).neg)) := by
    have h1 : Continuous (fun p : Simplex G => penMinSubgroup F - F.val (simplexToLaw p.2)) :=
      continuous_const.sub (continuous_penalty_on_simplex F)
    have h2 : Continuous (fun p : Simplex G => penMinSubgroup F - F.val (simplexToLaw p.2).neg) := by
      exact continuous_const.sub (continuous_penalty_on_simplex F.negInput)
    exact h1.max h2
  have hobj_cont : Continuous obj :=
    (((hcont_g.comp continuous_fst).add (hcont_g.comp continuous_snd)).div_const 2).sub
      (continuous_const.mul continuous_ruzsaSum_on_simplex)
  have _ : CompactSpace (Simplex G) := isCompact_iff_compactSpace.mp isCompact_simplex
  have _ : Nonempty (Simplex G) :=
    let ⟨p, hp⟩ := simplex_nonempty (G := G); ⟨⟨p, hp⟩⟩
  obtain ⟨⟨p, q⟩, _, hmax⟩ := IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty
    hobj_cont.continuousOn
  refine ⟨simplexToLaw p.2, simplexToLaw q.2, fun X' Y' => ?_⟩
  exact hmax (Set.mem_univ (⟨X'.p, law_mem_simplex X'⟩, ⟨Y'.p, law_mem_simplex Y'⟩))

end SimplexTopology

end PFRShear

