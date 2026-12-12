module

public import EvoMoranAsymptotics.PairLabels
public import EvoMoranAsymptotics.Mix
public import EvoMoranAsymptotics.WalkProduct

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Rigidity

structure Settings (r R : ℝ) where
  a : ℝ
  b : ℝ
  p : ℝ
  P : ℝ
  q : ℝ
  ε : ℝ
  γ : ℝ
  D : ℝ
  fit : 1 < r
  lt : r < R
  first : 1 < a
  snd : 0 ≤ b
  low : 1 < q
  below : q < p
  high : 1 < P
  pr : p < r
  PR : P < R
  ep : 0 < ε
  pure : ε ≤ 1 - q/p
  mix : ε ≤ 1 - a/p - b/P
  gap : 0 < D
  better : profile q 0 + D ≤ γ
  enough : γ ≤ profile (a+b) 0

variable {R A U H : ℝ}
namespace Settings
variable (s : Settings r R)
include s

lemma path (h : Valid G) (ha : 0 < A) {J : ℕ} {t u : Fin n → ℝ}
    (l : Label G s.p H U t) (k : Label G s.P H H u)
    (hs : ∀ v ∈ S, 0 < restrict t u v)
    (hd : 1/2 ≤ ∑ v ∈ S, ∑ w ∈ S, conduct G v w)
    (budget : (1/s.ε + J) * expense G (restrict t u) (H^32) A < s.ε/2 * A) :
    ∃ v ∈ S, ∃ i : ℕ, log (deg G v) - log (H^32) ≤
      ((i:ℝ)+1)*log A - i^2*I s.q - J*(s.D*i - s.γ*J) := by
  let v := restrict t u
  let w := restrict u t
  have hp := s.low.trans s.below
  obtain ⟨tv,dv⟩ := reduced (u := u) l hp
  obtain ⟨tw,dw⟩ := reduced (u := t) k s.high
  have vn : 0 ≤ v := fun i => show 0 ≤ restrict t u i from by rcases tv i with e|e <;> linarith
  have wn : 0 ≤ w := fun i => show 0 ≤ restrict u t i from by rcases tw i with e|e <;> linarith
  have both (i : Fin n) (hv : 0 < v i) : 0 < w i := by
    unfold v restrict at hv
    unfold w restrict
    split at hv
    next ht => rw [ite_eq_left hv]; exact ht
    next => exact (lt_irrefl _ hv).elim
  have m : Blend G v w s.a s.b s.p s.P s.ε := ⟨h,s.first,s.snd,zero_lt_one.trans hp,
    zero_lt_one.trans s.high,s.mix,vn,wn,both,dv,fun i hi => dw i (both i hi)⟩
  have p : Blend G v w s.q 0 s.p s.P s.ε := ⟨h,s.low,le_rfl,zero_lt_one.trans hp,
    zero_lt_one.trans s.high,by simpa using s.pure,vn,wn,both,dv,fun i hi => dw i (both i hi)⟩
  obtain ⟨i,hi,x,hx,ax⟩ := cheap_walk h ha vn s.ep m.rule.flow p.rule.flow J hs hd budget
  exact ⟨i,hi,walk_order h s.low s.gap s.better tv
    (fun i j he hj => s.enough.trans (m.premium_bound i j he hj)) p.pure hx (hs i hi) ax⟩

lemma order (h : Valid G) (ha : 0 < A) {J : ℕ} (hh : 32 ≤ H) (rh : R ≤ H)
    (gr : goal r s.p ≤ log H) (gR : goal R s.P ≤ log H) (uh : U ≤ H/2)
    (lr : factorCost r * (n * rho G r) ≤ U) (lR : factorCost R * (n * rho G R) ≤ H)
    (hn : H^36 ≤ n)
    (hb : (1/s.ε + J) * (U+U+2/H^3*A) < s.ε/2*A) :
    ∃ i : ℕ, log n - 36*log H ≤
      ((i:ℝ)+1)*log A - i^2*I s.q - J*(s.D*i - s.γ*J) := by
  have hp : 0 < H := by linarith
  obtain ⟨w,t,l⟩ := label h s.fit (s.low.trans s.below) s.pr (by linarith) (s.lt.le.trans rh)
    gr (by linarith) lr
  obtain ⟨_,u,f⟩ := label h (s.fit.trans s.lt) s.high s.PR (by linarith) rh gR le_rfl lR
  let v := restrict t u
  have vn : 0 ≤ v := by
    intro i
    unfold v restrict
    split
    · exact l.nn i
    · exact le_rfl
  have a : error G v (H^32) ≤ 2/H^3 := union_error h l f
  have z : error G v (H^32) ≤ 1/(H/2)^3 := a.trans (by field_simp; norm_num)
  have d : 0 < (H/2)^4 := by positivity
  have e : H^32 ≤ (n:ℝ)/(H/2)^4 := by
    rw [le_div_iff₀ d]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (half_le_self hp.le) 4)
      (by positivity : 0 ≤ H^32)).trans (by rw [← pow_add]; exact hn)
  have dens := Path.density h ((mul_le_mul_of_nonneg_left (Path.lost_bulk h vn d e)
    (add_nonneg zero_le_one (phi_nonneg h univ))).trans
      (Suppression.bulk_error (by linarith) (phi_nonneg h univ) (w.trans uh) z h.npos.le))
  have b : expense G v (H^32) A ≤ U+U+2/H^3*A := by
    have bd : (∑ i, v i / deg G i) ≤ U := (sum_le_sum (fun i _ =>
      div_le_div_of_nonneg_right (restrict_le l.nn u i) (h.deg_pos i).le)).trans l.cost
    exact add_le_add (add_le_add w bd) (mul_le_mul_of_nonneg_right a ha.le)
  obtain ⟨i,hi,k,hk⟩ := s.path h ha l f (fun i hi => (mem_filter.mp hi).2.2) dens
    ((mul_le_mul_of_nonneg_left b (by have := s.ep; positivity)).trans_lt hb)
  have g := log_le_log (div_pos h.npos d) (mem_filter.mp hi).2.1
  rw [log_div h.npos.ne' d.ne',log_pow] at g
  rw [log_pow] at hk
  have m := log_le_log (half_pos hp) (half_le_self hp.le)
  norm_num at g hk
  exact ⟨k,by linarith⟩

end Settings
end Rigidity

end EvoMoranAsymptotics
