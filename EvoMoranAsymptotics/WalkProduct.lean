module

public import EvoMoranAsymptotics.Walk

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Rigidity
open EvoMoranAsymptotics.Path
variable {t : Fin n → ℝ} {ε L q γ D : ℝ} {m p : Flow G t ε}
variable {v : Fin n} {J j : ℕ}

lemma initial_fee (hq : 1 < q) (hD : 0 < D) (hγ : profile q 0 + D ≤ γ)
    {a b : ℝ} (ha : 1 < a) (hb : γ ≤ log b) (i k : ℕ) (hi : i ≤ J) :
    chargeAt q i (k+1) + (D * ((i:ℝ)+(k+1)) - γ * J) ≤
      i * log a + ((k:ℝ)+1) * log b := by
  have hp := zero_lt_one.trans hq
  have gp : 0 < γ := by
    linarith [(log_pos hq).trans_le (profile_min_log hq (Set.left_mem_Icc.mpr zero_le_one))]
  let z := (i:ℝ)+((k:ℝ)+1)
  have zp : 0 < z := by unfold z; positivity
  have hx : (i:ℝ)/z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one zp).mpr (by unfold z; linarith)⟩
  have low := (profile_decreases hq (Set.left_mem_Icc.mpr zero_le_one) hx hx.1)
  have d := mul_le_mul_of_nonneg_left (show profile q (i/z) + D ≤ γ by linarith) zp.le
  rw [chargeAt,ite_eq_right (Nat.succ_ne_zero _),Nat.cast_succ]
  change z * profile q (i/z) + (D*z - γ*J) ≤ _
  have f := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ J by exact_mod_cast hi) gp.le
  have e := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k:ℝ)+1)
  unfold z at *
  linarith only [f,e,d,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (log_pos ha).le]

theorem walk_product (h : Valid G) (hq : 1 < q) (hD : 0 < D) (hγ : profile q 0 + D ≤ γ)
    (ht : ∀ i, t i = 0 ∨ 1 ≤ t i)
    (hm : ∀ v w, 0 < m.b v w → 0 < t w → γ ≤ log (m.g v w))
    (hp : ∀ v w, 0 < p.b v w → 0 < t w → q < t v / t w ∧ p.g v w = Gamma q (t v / t w))
    {x : ℝ} (path : Walk m p L j v x) (hv : 0 < t v) (J : ℕ) (hj : j ≤ J) :
    0 < x ∧ ∃ k : ℕ, ∀ i : ℕ, (0 < j → i+j ≤ J) → ∀ z : ℝ, 0 < z →
      ((k:ℝ)+1)*(1+log z) + log (deg G v) - log L + fees (chargeAt q) i k +
        j*(D*((i:ℝ)+k) - γ*J) ≤ z*x + i*log (t v) := by
  have nn : 0 ≤ t := fun i => show 0 ≤ t i from by rcases ht i with e|e <;> linarith
  have gp : D ≤ γ := by
    linarith [(log_pos hq).trans_le (profile_min_log hq (Set.left_mem_Icc.mpr zero_le_one))]
  induction path with
  | stop he _ => exact (hv.ne' he).elim
  | @move j v u x e pth ih =>
    have vp := (ht v).resolve_left hv.ne'
    have g := zero_lt_one.trans_le ((current m p j).gain v u)
    by_cases zero : t u = 0
    · have a : x = 0 ∧ deg G u < L := by
        cases pth with
        | stop _ hend => exact ⟨rfl,hend⟩
        | move e _ =>
          have d := Flow.drops _ _ _ e
          exact (not_lt.mpr (show t u ≤ _ by rw [zero]; apply nn) d).elim
      rw [a.1,mul_zero,add_zero]
      refine ⟨cost_pos h t v u,0,fun i hi z hz => ?_⟩
      have b := cost_log h hz v u t
      simp only [zero,max_eq_left zero_le_one,log_one] at b
      have c : (j:ℝ)*(D*i - γ*J) ≤ 0 := by
        rcases Nat.eq_zero_or_pos j with e'|e'
        · simp [e']
        apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        have u : (i:ℝ) ≤ J := by exact_mod_cast (show i ≤ J by have := hi e'; omega)
        exact sub_nonpos.mpr (mul_le_mul gp u (Nat.cast_nonneg _) (hD.le.trans gp))
      rw [fees,Nat.cast_zero,add_zero]
      linarith only [b,log_le_log (h.deg_pos u) a.2.le,c,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (log_nonneg vp)]
    · have up := (ht u).resolve_left zero
      have hu := zero_lt_one.trans_le up
      obtain ⟨xp,k,ind⟩ := ih hu (by omega)
      refine ⟨add_pos (cost_pos h t v u) (mul_pos g xp),k+1,fun i hi z hz => ?_⟩
      have c := ind (i+1) (by intro w; have := hi (by omega); omega)
        (z * (current m p j).g v u) (mul_pos hz g)
      rw [log_mul hz.ne' g.ne'] at c
      have d := cost_log h hz v u t
      rw [max_eq_right up] at d
      rw [fees]
      cases j with
      | zero =>
        simp only [current,ite_true,Nat.zero_sub] at c e ⊢
        obtain ⟨z',y⟩ := hp v u e hu
        have b := charge_bound hq i (k+1) _ z'
        rw [log_div hv.ne' hu.ne',← y] at b
        push_cast at b c ⊢
        linarith only [b,c,d]
      | succ j =>
        simp only [current,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at c e ⊢
        have b := initial_fee hq hD hγ ((one_lt_div hu).mpr (m.drops v u e))
          (hm v u e hu) i k (J := J) (by have := hi (by omega); omega)
        rw [log_div hv.ne' hu.ne'] at b
        push_cast at b c ⊢
        linarith only [b,c,d]

theorem walk_order (h : Valid G) (hq : 1 < q) (hD : 0 < D) (hγ : profile q 0 + D ≤ γ)
    (ht : ∀ i, t i = 0 ∨ 1 ≤ t i)
    (hm : ∀ v w, 0 < m.b v w → 0 < t w → γ ≤ log (m.g v w))
    (hp : ∀ v w, 0 < p.b v w → 0 < t w → q < t v / t w ∧ p.g v w = Gamma q (t v / t w))
    {x A : ℝ} (path : Walk m p L J v x) (hv : 0 < t v) (ha : x < A) :
    ∃ k : ℕ, log (deg G v) - log L ≤
      ((k:ℝ)+1)*log A - k^2*I q - J*(D*k - γ*J) := by
  obtain ⟨xp,k,w⟩ := walk_product h hq hD hγ ht hm hp path hv J le_rfl
  have ap := xp.trans ha
  have z := w 0 (by simp) (1/A) (by positivity)
  have d := (mul_le_mul_of_nonneg_left ha.le (by positivity : 0 ≤ 1/A))
  rw [one_div_mul_cancel ap.ne'] at d
  rw [one_div,log_inv,Nat.cast_zero] at z
  have c := fees_lower hq 0 k
  rw [Nat.cast_zero,zero_add,zero_div,profile_integral hq] at c
  exact ⟨k,by rw [one_div] at d; linarith only [z,d,c,Nat.cast_nonneg (α := ℝ) k]⟩

end Rigidity

end EvoMoranAsymptotics
