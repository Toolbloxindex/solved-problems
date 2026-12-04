module

public import EndpointEvaluation
public import FourRowSource
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import PolynomialTables
public import RankIdentities
public import ShiftedCounts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

section
section
namespace A181198Reduction

/-- The explicit shifted-hook double sum for the literal OEIS A181198 count. -/
theorem source_eq_hook_sum (n : ℕ) (hn : 2≤n) :
    (OMA.S_oeis_a181198.a n : ℚ) = (RectangleCatalan.value (n-1))^2 +
      ∑ c ∈ Finset.range (n-1), ∑ d ∈ Finset.range c, hookTerm n c d := by
  rw [source_eq_shiftedSum n hn]
  exact fourRowSum_eq_hooks n hn

/-- At width m+2, group the source cut by rank. The two moments have j=0,1;
the sum starts at rank one, including the empty range when m=0. -/
theorem source_eq_rank_convolution (m : ℕ) :
    scale m * (OMA.S_oeis_a181198.a (m+2) : ℚ) = scale m * (RectangleCatalan.value (m+1))^2 +
      ∑ s ∈ Finset.range (2*m), rankTerm m (s+1) := by
  rw [source_eq_shiftedSum _ (by omega),scaled_fourRowSum,Finset.sum_range_succ']
  simp [rankTerm,rankWeight]

end A181198Reduction
end

section
namespace A181198Reduction

open OMA.S_oeis_a181198 (a)

theorem width_one : a 1 = 1 := by
  classical
  let M : Fin 4 → Fin 1 → ℕ := fun i _ => i.val+1
  have mem : M ∈ sourceSet 1 := by
    apply (mem_sourceSet _).2
    refine ⟨?_,?_,(edge_iff_incr M).2 ?_⟩
    · intro p
      have h := p.1.isLt
      exact ⟨by simp [M],by dsimp [M]; omega⟩
    · intro p q eq
      apply Prod.ext
      · apply Fin.ext
        simpa [M] using eq
      · exact Subsingleton.elim _ _
    · refine ⟨?_,?_,?_⟩
      · intro i j k h
        have := j.isLt; have := k.isLt; omega
      · intro i l j h
        dsimp [M]; omega
      · intro i l j k _ h
        have := j.isLt; have := k.isLt; omega
  have unique {N} (hn : N ∈ sourceSet 1) : N=M := by
    obtain ⟨bounds,_,incr⟩ := (mem_sourceSet _).1 hn
    have down := ((edge_iff_incr N).1 incr).2.1
    have h0 := (bounds ((0:Fin 4),(0:Fin 1))).1
    have h3 := (bounds ((3:Fin 4),(0:Fin 1))).2
    have h01 := down 0 1 0 (by decide)
    have h12 := down 1 2 0 (by decide)
    have h23 := down 2 3 0 (by decide)
    change 1≤N 0 0 at h0
    change N 3 0≤4 at h3
    funext i j
    have j0 : j=0 := Subsingleton.elim _ _
    subst j
    rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> dsimp [M] <;> omega
  have singleton : sourceSet 1 = {M} := by
    ext N
    simpa only [Finset.mem_singleton] using (⟨unique,fun h => h ▸ mem⟩ : N ∈ sourceSet 1 ↔ N=M)
  have source_card : a 1 = (sourceSet 1).card := by
    unfold a sourceSet
    congr 1
    ext N
    simp only [Finset.mem_filter]
  rw [source_card, singleton, Finset.card_singleton]

/-- Direct integer-binomial convolutions at the four small scaled widths. -/
theorem small_counts : a 2 = 1 ∧ a 3 = 8 ∧ a 4 = 169 ∧ a 5 = 6392 := by
  have count (m v : ℕ) (test : scale m*(v:ℚ) = scale m * (RectangleCatalan.value (m+1))^2 +
      ∑ s ∈ Finset.range (2*m), rankTerm m (s+1)) : a (m+2)=v := by
    have equal := (source_eq_rank_convolution m).trans test.symm
    have pos : 0<scale m := by unfold scale fac; positivity
    exact_mod_cast (mul_left_cancel₀ pos.ne' equal)
  exact ⟨count 0 1 (by decide +kernel),count 1 8 (by decide +kernel),
    count 2 169 (by decide +kernel),count 3 6392 (by decide +kernel)⟩

end A181198Reduction
end

section
namespace A181198Reduction.Boundary

noncomputable def scaledCount (m : ℕ) : ℚ := scale m * (OMA.S_oeis_a181198.a (m+2):ℚ)

private theorem interval (N : ℕ) (f : ℕ→ℚ) :
    ∑ s ∈ Finset.Icc 1 N, f s = ∑ k ∈ Finset.range N, f (k+1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem split_top (N k : ℕ) (f : ℕ→ℚ) :
    ∑ s ∈ Finset.Icc 1 (N+k), f s =
      (∑ s ∈ Finset.Icc 1 N, f s) + ∑ d ∈ Finset.range k, f (N+1+d) := by
  rw [interval,interval,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [show N+d+1=N+1+d by omega]

private theorem split_bottom (N : ℕ) (h : 4≤N) (f : ℕ→ℚ) :
    ∑ s ∈ Finset.Icc 1 N, f s = f 1 + f 2 + f 3 + ∑ s ∈ Finset.Icc 4 N, f s := by
  have whole : Finset.Icc 1 N = Finset.Icc 1 3 ∪ Finset.Icc 4 N := by
    ext i
    simp only [Finset.mem_union,Finset.mem_Icc]
    omega
  have disjoint : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 N) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc]; omega
  rw [whole,Finset.sum_union disjoint,interval]
  norm_num [Finset.sum_range_succ]

theorem source_slices (m j : ℕ) (hm : 2≤m) (hj : j≤2) :
    scaledCount (m+j) = mass m * lowBlock m j +
      (∑ s ∈ Finset.Icc 4 (2*m), commonTerm m j s) +
      fac (4*m+3)*highBlock m j := by
  rw [scaledCount,source_eq_rank_convolution,← interval, sum_transported _ _ hj]
  conv_lhs =>
    arg 2; arg 1
    rw [show 2*(m+j)=2*m+2*j by omega,split_top]
  have sumEq : (∑ s ∈ Finset.Icc 1 (2*m), rankWeight (m+j) s * binRank m j s) +
      (∑ s ∈ Finset.Icc 1 (2*m), ordinaryRank m j s * moment m s 0) =
      ∑ s ∈ Finset.Icc 1 (2*m), commonTerm m j s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    exact add_comm _ _
  have group (a b c d : ℚ) : a+((b+c)+d)=a+(b+d)+c := by ring
  rw [group,sumEq,split_bottom _ (by omega),common_low m j 1 (by omega),
      common_low m j 2 (by omega),common_low m j 3 (by omega),low_catalan]
  simp only [tail_term,← Finset.mul_sum,lowBlock,highBlock]
  ring

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

def inhom (m : ℕ) : ℚ := fac (4*m+3)*forcing m 0

theorem inhom_one (m : ℕ) : fac (4*m+3)*forcing m 1=inhom (m+1) := by
  have core (x : ℚ) : forcing x 1 = riseQ (4*x+4) 4 * forcing (x+1) 0 := by
    unfold forcing
    norm_num [riseQ]
    ring
  have rise (a : ℕ) : fac (a+4)=fac a*riseQ ((a:ℚ)+1) 4 := by
    rw [show (a:ℚ)+1=((a+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
    unfold fac; exact_mod_cast (a.factorial_mul_ascFactorial 4).symm
  rw [inhom,show 4*(m+1)+3=(4*m+3)+4 by omega,rise,core]
  push_cast
  ring

theorem scaled_recurrence (m : ℕ) (hm : 2≤m) :
    Certificate.x0 m*scaledCount m + Certificate.x1 m*scaledCount (m+1) + scaledCount (m+2) =
      inhom (m+1)+(Certificate.x1 m-lambda ((m:ℚ)+1))*inhom m := by
  have a := source_slices m 0 hm (by decide)
  have b := source_slices m 1 hm (by decide)
  have c := source_slices m 2 hm (by decide)
  simp only [Nat.add_zero] at a
  have sum := common_interval_sum m hm
  simp only [combinedTerm,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  rw [upper_flux,lower_flux m hm] at sum
  have low := lower_identity (m:=(m:ℚ)) (by exact_mod_cast hm)
  have high := upper_identity (m:=(m:ℚ)) (by exact_mod_cast hm)
  rw [← inhom_one,inhom]
  apply RectangleEquality.finish (RectangleEquality.plus (RectangleEquality.plus (RectangleEquality.plus (RectangleEquality.plus (RectangleEquality.plus (RectangleEquality.scaled (Certificate.x0 m) a) (RectangleEquality.scaled (Certificate.x1 m) b)) c) (RectangleEquality.scaled (mass m) low)) (RectangleEquality.scaled (fac (4*m+3)) high)) sum); ring

theorem scaled_step (m : ℕ) (hm : 2≤m) :
    scaledCount (m+1)+lambda m*scaledCount m=inhom m := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨_,_,h4,h5⟩ := small_counts
    norm_num [scaledCount,show 2+1+2=5 by decide,h4,h5,scale,inhom,forcing,lambda,scaleStep,
      fac,riseQ,Nat.factorial_succ]
  | succ m hm ih =>
    have h := scaled_recurrence m hm
    rw [factor_width (by exact_mod_cast hm : (2:ℚ)≤m)] at h
    push_cast
    apply RectangleEquality.finish (RectangleEquality.minus h (RectangleEquality.scaled (Certificate.x1 m-lambda ((m:ℚ)+1)) ih)); ring

end A181198Reduction.Boundary
end

section
namespace FourRowRecurrence

noncomputable section
def poch (x : ℚ) (n : ℕ) := RectangleFactorials.rising x n
def gbinom (x : ℚ) (n : ℕ) := RectangleFactorials.generalizedChoose x n

def prefactor (n : ℕ) : ℚ := (-64 : ℚ)^n * ((n : ℚ)-1) *
  poch (-1/2) (2*n) * poch (1/2) n / (4*((3*n).factorial : ℚ))

def term (n : ℕ) : ℚ := (-4 : ℚ)^n * (7*(n:ℚ)^2-1) /
  (((n:ℚ)-1)*n*(n+1)^2*(2*n-1)^2*(2*n+1)^3) *
  (Nat.choose (3*n) (2*n) : ℚ) * gbinom ((n:ℚ)+1/2) n

def closed (n : ℕ) : ℚ := prefactor n * (-1 + 3*∑ k ∈ Finset.Ico 2 n, term k)

def q (x : ℚ) : ℚ := (4*x-1)*(4*x)*(4*x+1)*(4*x+2) /
  ((x-1)*(3*x+1)*(3*x+2)*(3*x+3))

def u (x : ℚ) : ℚ := -((7*(x+1)^2-1)*(3*x+1)*(3*x+2)*(3*x+3)*(x-1)*(2*x-1)^2) /
  ((7*x^2-1)*(x+1)^2*(x+2)^2*(2*x+3)^2)

def A (x : ℚ) := -64*(2*x-1)^2*(2*x+1)*(4*x-1)*(4*x+1)*(4*x+3)*(4*x+5)*(7*x^2+14*x+6)
def B (x : ℚ) := -8*(x+1)*(2*x+1)*(4*x+3)*(4*x+5)*(364*x^5+84*x^4-1025*x^3-534*x^2+157*x+54)
def C (x : ℚ) := 3*(x+1)*(2*x+3)*(3*x+4)*(3*x+5)*(7*x^2-1)*(x+2)^3

private theorem fsucc3 (n : ℕ) :
    (((3*(n+1)).factorial : ℕ) : ℚ) =
    ((3*(n:ℚ)+3)*(3*n+2)*(3*n+1))*((3*n).factorial : ℚ) := by
  rw [show 3*(n+1)=3*n+3 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  push_cast
  ring

private theorem poch_succ (x : ℚ) (n : ℕ) :
    poch x (n+1) = poch x n * (x+n) := rfl

theorem prefactor_step (n : ℕ) (hn : 2 ≤ n) :
    prefactor (n+1) = -q n * prefactor n := by
  have hnq : (2:ℚ) ≤ n := by exact_mod_cast hn
  unfold prefactor q
  rw [show 2*(n+1)=2*n+1+1 by omega, poch_succ, poch_succ (-1/2), poch_succ (1/2),
    pow_succ, fsucc3]
  push_cast
  field_simp [show (n:ℚ)-1≠0 by linarith, show ((3*n).factorial : ℚ) ≠ 0 by positivity]
  ring

private theorem choose_eq (n : ℕ) :
    (Nat.choose (3*n) (2*n) : ℚ) =
    ((3*n).factorial : ℚ) / (((2*n).factorial : ℚ) * (n.factorial : ℚ)) := by
  apply (eq_div_iff (by positivity)).2
  have h := Nat.choose_mul_factorial_mul_factorial (show 2*n ≤ 3*n by omega)
  rw [show 3*n-2*n=n by omega] at h
  rw [← mul_assoc]
  exact_mod_cast h

private theorem gbinom_eq (n : ℕ) :
    gbinom ((n:ℚ)+1/2) n = poch (3/2) n / (n.factorial : ℚ) := by
  unfold gbinom poch RectangleFactorials.generalizedChoose
  rw [show (n:ℚ)+1/2-n+1=3/2 by ring]

private theorem fsucc2 (n : ℕ) :
    (((2*(n+1)).factorial : ℕ) : ℚ) =
    ((2*(n:ℚ)+2)*(2*n+1))*((2*n).factorial : ℚ) := by
  rw [show 2*(n+1)=2*n+2 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  push_cast
  ring

theorem term_step (n : ℕ) (hn : 2 ≤ n) :
    term (n+1) = u n * term n := by
  have hnq : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hns : (7:ℚ)*(n:ℚ)^2-1≠0 := by nlinarith [sq_nonneg ((n:ℚ)-2)]
  unfold term u
  rw [choose_eq, choose_eq, gbinom_eq, gbinom_eq, poch_succ, pow_succ, fsucc3, fsucc2,
    Nat.factorial_succ]
  push_cast
  have hnpos : 0 < (n:ℚ) := by linarith
  have hn2 : (2*(n:ℚ)-1) > 0 := by linarith
  field_simp (disch := first | positivity | assumption | linarith | nlinarith)
  ring

private theorem closed_step (n : ℕ) (hn : 2 ≤ n) :
    closed (n+1) + q n * closed n = 3 * prefactor (n+1) * term n := by
  unfold closed
  rw [Finset.sum_Ico_succ_top hn, prefactor_step n hn]
  ring

private theorem factors (x : ℚ) (hx : 2 ≤ x) :
    A x = C x * q x * q (x+1) * u x ∧
      B x = C x * (q (x+1) + q (x+1) * u x) := by
  have h : 7*x^2-1≠0 := by nlinarith [sq_nonneg (x-2)]
  have hxp : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hxp2 : 0 < 7*x^2-1 := by nlinarith [sq_nonneg (x-2)]
  unfold A B C q u
  constructor <;> field_simp (disch := first | positivity | assumption | linarith | nlinarith) <;> ring

def Satisfies (a : ℕ → ℚ) (n : ℕ) : Prop :=
  C n * a (n+2) + B n * a (n+1) + A n * a n = 0

theorem closed_recurrence (n : ℕ) (hn : 2 ≤ n) : Satisfies closed n := by
  have hnext : 2 ≤ n+1 := by omega
  have f := factors (n:ℚ) (by exact_mod_cast hn)
  have one := closed_step n hn
  have two := closed_step (n+1) hnext
  rw [prefactor_step (n+1) hnext, term_step n hn] at two
  rw [Nat.cast_succ] at two
  unfold Satisfies
  rw [f.1, f.2]
  apply RectangleEquality.finish (RectangleEquality.plus (RectangleEquality.scaled (C n) two) (RectangleEquality.scaled (C n * q ((n:ℚ)+1) * u n) one)); ring

private theorem closed_two : closed 2 = 1 := by
  decide +kernel

private theorem closed_three : closed 3 = 8 := by
  decide +kernel

private theorem leading_ne_zero (n : ℕ) (hn : 2 ≤ n) : C n ≠ 0 := by
  have h : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hs : 0 < 7*(n:ℚ)^2-1 := by nlinarith [sq_nonneg ((n:ℚ)-2)]
  unfold C
  positivity

theorem recurrence_iff_closed (a : ℕ → ℚ) (a1 : a 1 = 1) (a2 : a 2 = 1) :
    (∀ n, 1 ≤ n → Satisfies a n) ↔ (∀ n, 2 ≤ n → a n = closed n) := by
  constructor
  · intro rec
    have a3 : a 3 = 8 := by
      have h := rec 1 (by omega)
      norm_num [Satisfies, A, B, C, a1, a2] at h
      linarith
    have pair (n : ℕ) (hn : 2 ≤ n) : a n = closed n ∧ a (n+1) = closed (n+1) := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨a2.trans closed_two.symm, a3.trans closed_three.symm⟩
      | succ n hn ih =>
        refine ⟨ih.2, ?_⟩
        have h := rec n (by omega)
        have hc := closed_recurrence n hn
        unfold Satisfies at h hc
        rw [ih.1,ih.2] at h
        have zero : C n * (a (n+2)-closed (n+2)) = 0 := by apply RectangleEquality.finish (RectangleEquality.minus h hc); ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (leading_ne_zero n hn))
    exact fun n hn => (pair n hn).1
  · intro all n hn
    by_cases h : n=1
    · subst n
      have a3 := (all 3 (by omega)).trans closed_three
      norm_num [Satisfies, A, B, C, a1, a2, a3]
    · have h2 : 2 ≤ n := by omega
      have hc := closed_recurrence n h2
      unfold Satisfies at hc ⊢
      rwa [all n h2, all (n+1) (by omega), all (n+2) (by omega)]

end
end FourRowRecurrence
end

section
namespace A181198Reduction

open OMA.S_oeis_a181198
open FourRowRecurrence (Satisfies)

theorem source_of_recurrence
    (hone : a 1 = 1) (htwo : a 2 = 1)
    (hrec : ∀ n, 1 ≤ n → Satisfies (fun i => (a i : ℚ)) n) :
    OMA.S_oeis_a181198.claim := by
  constructor
  · intro n hn
    have h := hrec n hn
    unfold Satisfies FourRowRecurrence.A FourRowRecurrence.B FourRowRecurrence.C at h
    apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    apply RectangleEquality.finish (h); ring
  · exact (FourRowRecurrence.recurrence_iff_closed _ (by exact_mod_cast hone)
      (by exact_mod_cast htwo)).mp hrec

end A181198Reduction
end

section
namespace A181198Reduction.Boundary
open FourRowRecurrence (q u A B C Satisfies)
open OMA.S_oeis_a181198 (a)

theorem scale_step (m : ℕ) : scale (m+1) = scale m*scaleStep ((m:ℚ)+2) := by
  have fac_step (k : ℕ) : fac (k+1)=((k:ℚ)+1)*fac k := by simp [fac,Nat.factorial_succ]
  unfold scale scaleStep
  rw [show m+1+2=(m+2)+1 by omega,fac_step (m+2),fac_step (m+1),fac_step m]
  push_cast
  field_simp (disch := first | positivity | linarith)
  ring

def residual (m : ℕ) : ℚ := inhom m/scale (m+1)

private theorem scalePos (m : ℕ) : 0<scale m := by unfold scale fac; positivity

theorem first_difference (m : ℕ) (hm : 2≤m) :
    (a (m+3):ℚ)+q ((m:ℚ)+2)*(a (m+2):ℚ)=residual m := by
  apply (eq_div_iff (scalePos _).ne').mpr
  have h := scaled_step m hm
  unfold scaledCount at h
  change scale (m+1)*(a (m+3):ℚ) +
    (q ((m:ℚ)+2)*scaleStep ((m:ℚ)+2))*(scale m*(a (m+2):ℚ)) = inhom m at h
  rw [scale_step] at h ⊢
  apply RectangleEquality.finish (h); ring

private theorem forcing_step {x : ℚ} (hx : 2≤x) :
    forcing x 1 = -q (x+2+1)*u (x+2)*scaleStep (x+2+1)*forcing x 0 := by
  have xp : 0<x := by linarith
  have quad : 0<7*(x+2)^2-1 := by nlinarith [sq_nonneg x]
  unfold forcing q u scaleStep
  norm_num [riseQ]
  field_simp (disch := first | positivity | assumption | linarith | nlinarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.forcing_step x x

theorem residual_step (m : ℕ) (hm : 2≤m) :
    residual (m+1) = -q ((m:ℚ)+2+1)*u ((m:ℚ)+2)*residual m := by
  unfold residual
  rw [← inhom_one, forcing_step (by exact_mod_cast hm : (2:ℚ)≤m),inhom,scale_step (m+1)]
  push_cast
  rw [show (m:ℚ)+1+2=m+2+1 by ring]
  have sp : 0<scaleStep ((m:ℚ)+2+1) := by
    unfold scaleStep
    have hp : 0<(m:ℚ)+2+1-1 := by linarith [Nat.cast_nonneg (α:=ℚ) m]
    have hq : 0<2*((m:ℚ)+2+1)-1 := by linarith [Nat.cast_nonneg (α:=ℚ) m]
    positivity
  field_simp [(scalePos (m+1)).ne',sp.ne']

private theorem factors {x : ℚ} (hx : 2≤x) : A x=C x*q x*q (x+1)*u x ∧
    B x=C x*(q (x+1)+q (x+1)*u x) := by
  have xp : 0<x := by linarith
  have quad : 0<7*x^2-1 := by nlinarith [sq_nonneg (x-2)]
  unfold A B C q u
  constructor <;> field_simp (disch := first | positivity | linarith | nlinarith) <;> ring

theorem recurrence_all (n : ℕ) (hn : 1≤n) : Satisfies (fun k => (a k:ℚ)) n := by
  by_cases hsmall : n<4
  · have h1 := width_one
    obtain ⟨h2,h3,h4,h5⟩ := small_counts
    rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;>
      norm_num [Satisfies,A,B,C,h1,h2,h3,h4,h5]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    have hm : 2≤m := by omega
    have h0 := first_difference m hm
    have h1 := first_difference (m+1) (by omega)
    rw [residual_step m hm,← h0] at h1
    push_cast at h1
    rw [show (m:ℚ)+1+2=m+2+1 by ring] at h1
    obtain ⟨ac,bc⟩ := factors (x:=(m:ℚ)+2) (by linarith [Nat.cast_nonneg (α:=ℚ) m])
    unfold Satisfies
    push_cast
    rw [ac,bc]
    apply RectangleEquality.finish (RectangleEquality.scaled (C ((m:ℚ)+2)) h1); ring

theorem four_row_source : OMA.S_oeis_a181198.claim :=
  source_of_recurrence width_one small_counts.1 recurrence_all

end A181198Reduction.Boundary
end
end

section
open OMA.S_oeis_a181198 in
theorem OMA.solution :
    (∀ n : ℕ, 1 ≤ n →
      3 * ((n : ℤ) + 1) * (2 * n + 3) * (3 * n + 4) * (3 * n + 5) * (7 * n ^ 2 - 1) * (n + 2) ^ 3 *
          (a (n + 2) : ℤ)
        - 8 * ((n : ℤ) + 1) * (2 * n + 1) * (4 * n + 3) * (4 * n + 5) *
          (364 * n ^ 5 + 84 * n ^ 4 - 1025 * n ^ 3 - 534 * n ^ 2 + 157 * n + 54) * (a (n + 1) : ℤ)
        - 64 * (2 * (n : ℤ) - 1) ^ 2 * (2 * n + 1) * (4 * n - 1) * (4 * n + 1) * (4 * n + 3) *
          (4 * n + 5) * (7 * n ^ 2 + 14 * n + 6) * (a n : ℤ) = 0) ∧
    (∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = (-64 : ℚ) ^ n * ((n : ℚ) - 1) * poch (-1 / 2) (2 * n) * poch (1 / 2) n /
        (4 * ((3 * n).factorial : ℚ)) *
        (-1 + 3 * ∑ k ∈ Finset.Ico 2 n,
          (-4 : ℚ) ^ k * (7 * (k : ℚ) ^ 2 - 1) /
            (((k : ℚ) - 1) * k * (k + 1) ^ 2 * (2 * k - 1) ^ 2 * (2 * k + 1) ^ 3) *
            ((Nat.choose (3 * k) (2 * k) : ℕ) : ℚ) * gbinom ((k : ℚ) + 1 / 2) k)) := A181198Reduction.Boundary.four_row_source
end
