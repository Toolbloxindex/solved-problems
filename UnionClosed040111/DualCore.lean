module

public import UnionClosed040111.Cubic
public import UnionClosed040111.Grid

@[expose] public section

namespace UnionClosed040111.Cert
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

lemma post_mono {t a b : ℝ} {x y : Dist Outcome} (ht : t ≤ 1) (hab : a ≤ b)
    (h : post t x y b) : post t x y a :=
  le_trans (mul_le_mul_of_nonneg_left hab (mul_nonneg (by norm_num) (sub_nonneg.mpr ht))) h

lemma post_nonpos (t B : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hB : B ≤ 0)
    (x y : Dist Outcome) (hac : AbsCont x y) : post t x y B := by
  have hw := total_mem y
  have hn : 0 ≤ 2/3*(total y)*(1-total y) :=
    mul_nonneg (mul_nonneg (by norm_num) hw.1) (sub_nonneg.mpr hw.2)
  exact post_mono ht.2 (hB.trans (hn.trans (B₀_quadratic hw))) (scalar_posterior x y hac t ht)

lemma tilted_square {x : ℝ} (hx : 0 ≤ x) : tilted x ^ 2 = x^3 := by
  rw [tilted,mul_pow, sq_sqrt hx]
  ring

lemma scalar_test {v a z w e : ℕ} (hv : 0 < v) (hw : (a*z)^3 ≤ w^2)
    (hc : e*(a^3+z^3+2*w) ≤ S*v^3)
    {B : ℝ} (he : (S:ℝ)*exp (4*B) ≤ e)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hu1 : u = (a:ℝ)/v) (hu2 : 1-u = (z:ℝ)/v) : B ≤ B₀ u := by
  have hp : (0:ℝ) < v := by positivity
  have hl : tilted u * tilted (1-u) ≤ (w:ℝ)/(v:ℝ)^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, tilted_square hu.1, tilted_square (sub_nonneg.mpr hu.2),hu2,hu1]
    have h : ((a:ℝ)*z)^3 ≤ (w:ℝ)^2 := by exact_mod_cast hw
    rw [← mul_pow, div_mul_div_comm, ← sq, div_pow, div_pow, ← pow_mul, ← pow_mul,
      show 2*3 = 3*2 by decide]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hn : normalizer u ^ 2 ≤ ((a:ℝ)^3 + (z:ℝ)^3 + 2*w)/(v:ℝ)^3 := by
    rw [normalizer,add_sq, tilted_square hu.1, tilted_square (sub_nonneg.mpr hu.2)]
    have h1 := congrArg (fun q : ℝ => q^3) hu1
    have h2 := congrArg (fun q : ℝ => q^3) hu2
    rw [div_pow] at h1 h2
    rw [add_div,add_div,mul_div_assoc]
    linarith
  have hh : exp (4*B)*normalizer u^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ scale_pos
    rw [← mul_assoc]
    refine (mul_le_mul he hn (sq_nonneg _) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity),mul_one]
    exact_mod_cast hc
  have hlog := log_le_log (mul_pos (exp_pos _) (pow_pos (norm_pos hu) 2)) hh
  rw [log_mul (exp_pos _).ne' (pow_pos (norm_pos hu) 2).ne', log_exp,log_pow,log_one] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  unfold B₀
  linarith

def baseDen := 5*N^4
def common (p q : ℕ) := 4*entry p 0*entry q 0 + entry p 1*entry q 1
def requested (p q : ℕ) := (score p + score q)/2 + feature p*feature q
def posTerm (p q : ℕ) := (entry p 3+entry q 3)*P + 2*entry p 4*entry q 4
def negTerm (p q : ℕ) := 2*(entry p 4+entry q 4)*P
def num (p q : ℕ) := posTerm p q - negTerm p q

def probs (p q : ℕ) :=
  let v := common p q
  let d := entry p 2
  let t := entry q 2
  five (baseDen-v*N^2) (v*d*t) (v*d*(N-t)) (v*(N-d)*t) (v*(N-d)*(N-t))

lemma request_eq (p q : ℕ) :
    4*requested p q = 2*((posTerm p q:ℝ) - negTerm p q)/(↑(P^2):ℝ) := by
  unfold requested score feature posTerm negTerm
  push_cast
  norm_num [P]
  ring

lemma exp_request {p q : ℕ} (hn : num p q ≤ P^2) :
    (S:ℝ)*exp (4*requested p q) ≤ expHi (2*num p q) (P^2) := by
  apply le_trans _ (exp_hi (by decide : 0 < P^2) (Nat.mul_le_mul_left 2 hn))
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  apply exp_le_exp.mpr
  rw [request_eq,Nat.cast_mul,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show posTerm p q ≤ num p q + negTerm p q by unfold num; omega)

end
end UnionClosed040111.Cert
