module

public import MomentIdentities
public import ShiftedCounts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

section
namespace A181198Reduction

open FixedRowTableaux.HookBranch

def fac (n : ℕ) : ℚ := n.factorial

private theorem fac_ne (n : ℕ) : fac n ≠ 0 := by
  unfold fac
  exact_mod_cast n.factorial_ne_zero

private theorem fac_succ (n : ℕ) : fac (n+1) = (n+1 : ℚ)*fac n := by
  simp [fac,Nat.factorial_succ]

/-- Scale used in the coefficient form of the four-row sum, at width m+2. -/
def scale (m : ℕ) : ℚ := fac (m+2)*fac (m+1)*(2*m+3)*fac m^2

private theorem four_expand (a b c d : ℕ) :
    hookValue [a,b,c,d] =
      fac (a+b+c+d) / (fac a*fac b*fac c*fac d) *
      (skew a b*skew a c*skew a d*skew b c*skew b d*skew c d) := by
  simp only [hookValue,normalized,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,add_zero,fac,div_eq_mul_inv,mul_inv_rev]
  rw [show a+(b+(c+d))=a+b+c+d by omega]
  ring

private theorem two_expand (a b : ℕ) :
    hookValue [a,b] = fac (a+b) / (fac a*fac b) * skew a b := by
  simp [hookValue,normalized,fac,div_eq_mul_inv]
  ring

private theorem choose_factors (m i : ℕ) (hi : i≤m) :
    (m.choose i : ℚ) =
    fac m * ((m:ℚ)+2-i) * ((m:ℚ)+1-i) / (fac i*fac (m+2-i)) := by
  have h : (m.choose i : ℚ) * fac i * fac (m-i) = fac m := by
    unfold fac
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have cast : ((m-i : ℕ) : ℚ) = (m:ℚ)-i := Nat.cast_sub hi
  apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
  rw [show m+2-i=(m-i+1)+1 by omega,fac_succ (m-i+1),fac_succ (m-i)]
  push_cast
  rw [cast]
  apply RectangleEquality.finish (RectangleEquality.scaled (((m:ℚ)+2-i)*((m:ℚ)+1-i)) h); ring

def cutKernel (m c d : ℕ) : ℚ :=
  fac (2*m+3+(c+d)) * fac (2*m+3-(c+d)) / (c+d : ℚ) *
  (m.choose c : ℚ)*(m.choose d : ℚ) * ((c:ℚ)-d)^2 /
  (((m:ℚ)+c+1)*((m:ℚ)+d+1)*((m:ℚ)+c+2)*((m:ℚ)+d+2))

theorem scale_hookTerm (m c d : ℕ) (hc : c≤m) (hd : d<c) :
    scale m * hookTerm (m+2) c d = cutKernel m c d := by
  have hdm : d≤m := by omega
  have unit : 0 < c+d := by omega
  have ht : 0<2*m+4-(c+d) := by omega
  have fc : ((m+2-c : ℕ) : ℚ) = (m:ℚ)+2-c := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have fd : ((m+2-d : ℕ) : ℚ) = (m:ℚ)+2-d := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have last : fac ((m+2-d)+(m+2-c)) =
      (2*(m:ℚ)+4-(c+d))*fac (2*m+3-(c+d)) := by
    rw [show (m+2-d)+(m+2-c)=(2*m+3-(c+d))+1 by omega,fac_succ,Nat.cast_sub (by omega)]
    push_cast
    ring
  have factor : 2*(m:ℚ)+4-(c+d) ≠ 0 := by
    have : (c:ℚ) ≤ m := by exact_mod_cast hc
    have : (d:ℚ) ≤ m := by exact_mod_cast hdm
    linarith
  have s : (c:ℚ)+d ≠ 0 := by exact_mod_cast (Nat.ne_of_gt unit)
  rw [hookTerm,four_expand,two_expand,show m+2-1=m+1 by omega,
    show (m+2)+(m+1)+c+d=2*m+3+(c+d) by omega,last]
  unfold scale cutKernel skew
  rw [choose_factors m c hc,choose_factors m d hdm,fc,fd]
  push_cast
  have sum1 : (m:ℚ)+2 + (m+1) = 2*m+3 := by ring
  have sum2 : (m:ℚ)+2-d+(m+2-c) = 2*m+4-(c+d) := by ring
  rw [sum1,sum2]
  field_simp [fac_ne,factor,s]
  ring

end A181198Reduction
end

section
namespace A181198Reduction

def rankWeight (m s : ℕ) : ℚ := fac (2*m+2+s)*fac (2*m+3-s)/s

def rankTerm (m s : ℕ) : ℚ :=
  rankWeight m s * (((s:ℚ)+2*m+2)*moment m s 0 - ((s:ℚ)+2*m+4)*moment m s 1)

private def oriented (m c d : ℕ) : ℚ :=
  rankWeight m (c+d) * ((m.choose c : ℚ)*(m.choose d : ℚ)) *
    ((((c+d:ℕ):ℚ)+2*m+2)/((m:ℚ)+c+1) - (((c+d:ℕ):ℚ)+2*m+4)/((m:ℚ)+c+2))

private theorem split_kernel (m c d : ℕ) (hd : d<c) :
    cutKernel m c d = oriented m c d + oriented m d c := by
  have pos : (c:ℚ)+d ≠ 0 := by exact_mod_cast (show c+d ≠ 0 by omega)
  unfold cutKernel oriented rankWeight
  rw [Nat.add_comm d c,show 2*m+3+(c+d)=(2*m+2+(c+d))+1 by omega]
  simp only [fac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp [pos]
  ring

private theorem diag_zero (m c : ℕ) : oriented m c c = 0 := by
  unfold oriented
  push_cast
  have a : (c:ℚ)+c+2*m+2=2*((m:ℚ)+c+1) := by ring
  have b : (c:ℚ)+c+2*m+4=2*((m:ℚ)+c+2) := by ring
  rw [a,b]
  field_simp
  ring

private theorem outside_zero (m c d : ℕ) (h : m<c ∨ m<d) : oriented m c d=0 := by
  rcases h with h|h <;> simp [oriented,Nat.choose_eq_zero_of_lt h]

private theorem triangular_sum (M : ℕ) (f : ℕ → ℕ → ℚ) (diag : ∀ c, f c c=0) :
    ∑ c ∈ Finset.range M, ∑ d ∈ Finset.range M, f c d =
    ∑ c ∈ Finset.range M, ∑ d ∈ Finset.range c, (f c d+f d c) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ (f := fun c => ∑ d ∈ Finset.range (M+1), f c d),
        Finset.sum_range_succ (f := fun c => ∑ d ∈ Finset.range c, (f c d+f d c))]
    simp_rw [Finset.sum_range_succ (f := fun d => f _ d)]
    rw [Finset.sum_add_distrib,ih,diag,add_zero,Finset.sum_add_distrib]
    ring

private theorem group_square (m : ℕ) (f : ℕ→ℕ→ℚ) (outside : ∀ c d, m<c ∨ m<d → f c d=0) :
    ∑ c ∈ Finset.range (m+1), ∑ d ∈ Finset.range (m+1), f c d =
      ∑ s ∈ Finset.range (2*m+1), ∑ c ∈ Finset.range (s+1), f c (s-c) := by
  classical
  let sq := (Finset.range (m+1)) ×ˢ (Finset.range (m+1))
  let total (p : ℕ×ℕ) := p.1+p.2
  have inside (p : ℕ×ℕ) (h : p∈sq) : total p ∈ Finset.range (2*m+1) := by
    simp only [sq,Finset.mem_product,Finset.mem_range] at h
    simp only [total,Finset.mem_range]
    omega
  rw [← Finset.sum_product']
  change (∑ p ∈ sq, f p.1 p.2) = _
  rw [← Finset.sum_fiberwise_of_maps_to inside]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_bij_ne_zero (fun p _ _ => p.1)
  · intro p hp _
    have e := (Finset.mem_filter.mp hp).2
    change p.1+p.2=s at e
    exact Finset.mem_range.mpr (by omega)
  · intro p hp _ q hq _ eq
    have ep := (Finset.mem_filter.mp hp).2
    have eq' := (Finset.mem_filter.mp hq).2
    change p.1+p.2=s at ep
    change q.1+q.2=s at eq'
    exact Prod.ext eq (by omega)
  · intro c hc ne
    have le : c≤s := by have := Finset.mem_range.mp hc; omega
    have bounds : c≤m ∧ s-c≤m := by
      by_contra! h
      exact ne (outside c (s-c) (by omega))
    refine ⟨(c,s-c),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩,ne,rfl⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
    · change c+(s-c)=s
      omega
  · intro p hp _
    have e := (Finset.mem_filter.mp hp).2
    change p.1+p.2=s at e
    rw [show s-p.1=p.2 by omega]

private theorem on_rank (m s : ℕ) :
    (∑ c ∈ Finset.range (s+1), oriented m c (s-c)) = rankTerm m s := by
  unfold rankTerm moment
  simp only [Finset.mul_sum,mul_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have le : c≤s := by have := Finset.mem_range.mp hc; omega
  simp only [oriented,Nat.add_sub_of_le le,Nat.cast_zero,Nat.cast_one,add_zero]
  rw [show (m:ℚ)+c+1+1=m+c+2 by ring]
  ring

/-- The Catalan square is kept separate, and the two orientations at rank zero have weight zero. -/
theorem scaled_fourRowSum (m : ℕ) :
    scale m*(FixedRowTableaux.fourRowSum (m+2) : ℚ) =
      scale m*RectangleCatalan.value (m+1)^2 + ∑ s ∈ Finset.range (2*m+1), rankTerm m s := by
  rw [fourRowSum_eq_hooks _ (by omega)]
  simp only [show m+2-1=m+1 by omega,mul_add]
  congr 1
  rw [Finset.mul_sum]
  calc
    _ = ∑ c ∈ Finset.range (m+1), ∑ d ∈ Finset.range c, (oriented m c d+oriented m d c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hc' := Finset.mem_range.mp hc
      have hd' := Finset.mem_range.mp hd
      rw [scale_hookTerm _ _ _ (by omega) hd',split_kernel _ _ _ hd']
    _ = _ := by
      rw [← triangular_sum (m+1) (oriented m) (diag_zero m),group_square m (oriented m) (outside_zero m)]
      simp_rw [on_rank]

end A181198Reduction
end


section
namespace A181198Reduction

/-- Constant part of a width shift after eliminating the first moment of that width. -/
def binPart (m : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1, s =>
    (((2*(m+j)+2).choose (s+1) : ℚ) + 2*((2*(m+j)+2).choose s : ℚ) -
      ((m+j:ℕ)+1:ℚ)*(binPart m j s + binPart m j (s+1))) / (2*(2*(m+j:ℕ)+3:ℚ))

def shiftFactor (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => -((m+j:ℕ)+1:ℚ) / (2*(2*(m+j:ℕ)+3:ℚ)) * shiftFactor m j

/-- Repeated adjacent sums of the base-width moment. -/
def adjacentSum (m : ℕ) : ℕ → ℕ → ℚ
  | 0, s => moment m s 0
  | j+1, s => adjacentSum m j s + adjacentSum m j (s+1)

theorem moment_transport (m j s : ℕ) :
    moment (m+j) s 0 = binPart m j s + shiftFactor m j * adjacentSum m j s := by
  induction j generalizing s with
  | zero => simp [binPart,shiftFactor,adjacentSum]
  | succ j ih =>
    have eq := moment_width_step (m+j) s
    have pos : (2*(2*(m+j:ℕ)+3:ℚ)) ≠ 0 := by positivity
    rw [Nat.add_succ]
    calc
      moment (m+j+1) s 0 = _ := (eq_div_iff pos).mpr ((mul_comm _ _).trans eq)
      _ = _ := by rw [ih s,ih (s+1)]; simp only [binPart,shiftFactor,adjacentSum]; ring

private theorem second_as_first (m s : ℕ) :
    moment m s 1 = (((2*m+1).choose (s+1):ℚ)/((m:ℚ)+1)-moment m (s+1) 0)/2 := by
  have h := moment_second m s
  field_simp
  apply RectangleEquality.finish (h); ring

def binRank (m j s : ℕ) : ℚ :=
  ((s:ℚ)+2*(m+j:ℕ)+2)*binPart m j s +
  (((s:ℚ)+2*(m+j:ℕ)+4)/2) *
    (binPart m j (s+1)-((2*(m+j)+1).choose (s+1):ℚ)/((m+j:ℕ)+1:ℚ))

theorem rank_transport (m j s : ℕ) :
    rankTerm (m+j) s = rankWeight (m+j) s * (binRank m j s +
      shiftFactor m j * (((s:ℚ)+2*(m+j:ℕ)+2)*adjacentSum m j s +
                        (((s:ℚ)+2*(m+j:ℕ)+4)/2)*adjacentSum m j (s+1))) := by
  rw [rankTerm,second_as_first,moment_transport m j s,moment_transport m j (s+1)]
  unfold binRank
  ring

theorem moment_outside (m s t : ℕ) (out : 2*m<s) : moment m s t=0 := by
  unfold moment
  apply Finset.sum_eq_zero
  intro c hc
  by_cases left : m<c
  · simp [Nat.choose_eq_zero_of_lt left]
  · have right : m<s-c := by omega
    simp [Nat.choose_eq_zero_of_lt right]

private theorem adjacent_outside (m j s : ℕ) (out : 2*m<s) : adjacentSum m j s=0 := by
  induction j generalizing s with
  | zero => exact moment_outside m s 0 out
  | succ j ih => simp [adjacentSum,ih s out,ih (s+1) (by omega)]

/-- All ranks above the base support are carried by the binomial part, including
the extra ranks at the upper boundary of each shifted width. -/
theorem rank_above_base (m j s : ℕ) (out : 2*m<s) :
    rankTerm (m+j) s = rankWeight (m+j) s * binRank m j s := by
  rw [rank_transport,adjacent_outside m j s out,adjacent_outside m j (s+1) (by omega)]
  ring

end A181198Reduction
end

section
namespace A181198Reduction

/-- The step ratio with the factors retained on opposite sides, so that neither
a reciprocal rank nor a negative factorial argument enters the endpoint proof. -/
private theorem weight_step (m s : ℕ) (pos : 0<s) (hi : s≤2*m+2) :
    ((s:ℚ)+1)*rankWeight m (s+1)*(2*(m:ℚ)+3-s) =
      (s:ℚ)*rankWeight m s*(2*(m:ℚ)+3+s) := by
  unfold rankWeight
  have same : 2*m+3-s = (2*m+3-(s+1))+1 := by omega
  rw [show 2*m+2+(s+1)=(2*m+2+s)+1 by omega,same]
  simp only [fac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp [show (s:ℚ)≠0 by exact_mod_cast (Nat.ne_of_gt pos)]
  ring

def flux (m : ℕ) (r : ℕ→ℚ) (s : ℕ) : ℚ :=
  s*rankWeight m s*(2*(m:ℚ)+4-s)*r s*moment m (s-1) 0

def adjoint (m : ℕ) (r : ℕ→ℚ) (s : ℕ) : ℚ :=
  ((s:ℚ)+m+1)*(2*(m:ℚ)+4-s)*r s + s*((s:ℚ)+2*m+3)*r (s+1)

/-- Summation by parts for the actual binomial convolution at all positive
interior indices, for an arbitrary rational-valued certificate. -/
theorem weighted_adjoint (m s : ℕ) (pos : 0<s) (hi : s≤2*m+2) (r : ℕ→ℚ) :
    rankWeight m s * adjoint m r s * moment m s 0 =
      rankWeight m s*(2*(m:ℚ)+4-s)*r s*((2*m+1).choose s:ℚ) + flux m r (s+1) - flux m r s := by
  have e := moment_rank_step m (s-1)
  have hp : s-1+1=s := by omega
  rw [hp,Nat.cast_sub (by omega),Nat.cast_one] at e
  have w := weight_step m s pos hi
  simp only [adjoint,flux,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply RectangleEquality.finish (RectangleEquality.minus (RectangleEquality.scaled (rankWeight m s*(2*(m:ℚ)+4-s)*r s) e) (RectangleEquality.scaled (r (s+1)*moment m s 0) w)); ring

private theorem diagonal_choose (a s : ℕ) :
    ((a+s+1).choose (s+1):ℚ)*((s:ℚ)+1) =
      ((a+s).choose s:ℚ)*((a:ℚ)+s+1) := by
  have h := Nat.add_one_mul_choose_eq (a+s) s
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

def binFlux (m : ℕ) (z : ℕ→ℚ) (s : ℕ) : ℚ :=
  fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s:ℚ)*z s

/-- Telescope the binomial remainder against its diagonal binomial coefficient. -/
theorem binomial_flux_step (m s : ℕ) (z : ℕ→ℚ) :
    fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s:ℚ)*
      ((((s:ℚ)+2*m+3)/((s:ℚ)+1))*z (s+1)-z s) = binFlux m z (s+1)-binFlux m z s := by
  have e := diagonal_choose (2*m+2) s
  push_cast at e
  unfold binFlux
  rw [show 2*m+2+(s+1)=2*m+2+s+1 by omega]
  field_simp
  apply RectangleEquality.finish (RectangleEquality.scaled (-fac (2*m+1)*fac (2*m+2)*z (s+1)) e); ring

end A181198Reduction
end

section
namespace A181198Reduction

/-- The ratio (a+k)!/a!, defined also when k=0. -/
def factorialRise (a k : ℕ) : ℚ := (a+1).ascFactorial k

private theorem rise_ne (a k : ℕ) : factorialRise a k ≠ 0 := by
  unfold factorialRise
  exact_mod_cast (Nat.ne_of_gt (Nat.ascFactorial_pos a k))

private theorem facNZ (a : ℕ) : fac a ≠ 0 := by unfold fac; exact_mod_cast a.factorial_ne_zero

private theorem fac_add (a k : ℕ) : fac (a+k) = fac a * factorialRise a k := by
  unfold fac factorialRise
  exact_mod_cast (a.factorial_mul_ascFactorial k).symm

private theorem choose_quotient (a s : ℕ) (h : s≤a) :
    (a.choose s : ℚ) = fac a / (fac s*fac (a-s)) := by
  apply (eq_div_iff (mul_ne_zero (facNZ _) (facNZ _))).2
  rw [← mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

/-- This ratio handles a numerator factorial that moves backwards by one
in the unshifted-width, one-rank-back term. -/
def factorialRatio (a j b : ℕ) : ℚ :=
  if b≤j then factorialRise a (j-b) else (factorialRise (a+j-b) (b-j))⁻¹

private theorem fac_ratio (a j b : ℕ) (h : b≤a+j) :
    fac (a+j-b) = fac a * factorialRatio a j b := by
  unfold factorialRatio
  split
  · rename_i le
    rw [show a+j-b=a+(j-b) by omega,fac_add]
  · rename_i lt
    have e := fac_add (a+j-b) (b-j)
    rw [show a+j-b+(b-j)=a by omega] at e
    rw [e]
    field_simp [rise_ne]

def shiftedWeightRatio (m s j b : ℕ) : ℚ :=
  (s:ℚ)/(s-b:ℕ) * factorialRatio (2*m+2+s) (2*j) b *
    factorialRise (2*m+3-s) (2*j+b)

theorem rankWeight_shift (m s j b : ℕ) (pos : b<s) (upper : s≤2*m+3) :
    rankWeight (m+j) (s-b) = rankWeight m s * shiftedWeightRatio m s j b := by
  have hs : (s:ℚ)≠0 := by exact_mod_cast (show s≠0 by omega)
  unfold rankWeight shiftedWeightRatio
  rw [show 2*(m+j)+2+(s-b)=(2*m+2+s)+2*j-b by omega,fac_ratio _ _ _ (by omega)]
  rw [show 2*(m+j)+3-(s-b)=(2*m+3-s)+(2*j+b) by omega,fac_add (2*m+3-s) (2*j+b)]
  field_simp [hs]

/-- Shift both indices of a binomial coefficient. If the new lower index
exceeds the new upper index, the descending factorial gives zero. -/
def shiftedChooseRatio (N s δ e : ℕ) : ℚ :=
  factorialRise N δ / factorialRise s e *
    (if e≤δ then (factorialRise (N-s) (δ-e))⁻¹ else ((N-s).descFactorial (e-δ) : ℚ))

theorem choose_shift (N s δ e : ℕ) (inside : s≤N) :
    ((N+δ).choose (s+e):ℚ) = (N.choose s:ℚ)*shiftedChooseRatio N s δ e := by
  unfold shiftedChooseRatio
  by_cases target : s+e≤N+δ
  · rw [choose_quotient _ _ target,choose_quotient _ _ inside,fac_add N δ,fac_add s e]
    split
    · rename_i h
      rw [show N+δ-(s+e)=(N-s)+(δ-e) by omega,fac_add]
      ring
    · rename_i h
      have cancel : fac (N-s) = fac (N+δ-(s+e))*((N-s).descFactorial (e-δ) : ℚ) := by
        rw [show N+δ-(s+e)=(N-s)-(e-δ) by omega]
        unfold fac
        exact_mod_cast (Nat.factorial_mul_descFactorial (show e-δ≤N-s by omega)).symm
      have nz : ((N-s).descFactorial (e-δ) : ℚ) ≠ 0 := by
        exact_mod_cast (fun h0 => (by have := Nat.descFactorial_eq_zero_iff_lt.mp h0; omega : False))
      rw [cancel]
      field_simp [facNZ,rise_ne,nz]
  · have excess : N-s<e-δ := by omega
    have z := Nat.descFactorial_eq_zero_iff_lt.mpr excess
    simp [Nat.choose_eq_zero_of_lt (show N+δ<s+e by omega),show ¬e≤δ by omega,z]

/-- Normalizing the ordinary binomial factor leaves the diagonal binomial of
the second telescoping difference and two complementary linear factors. -/
theorem weight_choose (m s : ℕ) (inside : s≤2*m+1) :
    rankWeight m s * ((2*m+1).choose s : ℚ) =
      fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s : ℚ) *
        ((2*(m:ℚ)+3-s)*(2*(m:ℚ)+2-s)/s) := by
  unfold rankWeight
  rw [choose_quotient _ _ inside,choose_quotient _ _ (by omega)]
  rw [show 2*m+2+s-s=2*m+2 by omega,
    show 2*m+3-s=(2*m+1-s)+2 by omega,fac_add (2*m+1-s) 2]
  have comp : ((2*m+1-s:ℕ):ℚ)=2*(m:ℚ)+1-s := by
    rw [Nat.cast_sub inside]
    push_cast
    ring
  simp only [factorialRise,Nat.ascFactorial_succ,Nat.ascFactorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  rw [comp]
  field_simp [facNZ]
  ring

end A181198Reduction
end

section
namespace A181198Reduction

/-- The part independent of the base moment, divided by the binomial at the
base index. The offset is retained even when the numerator binomial is zero. -/
def normalizedPart (m s : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1, e =>
    (shiftedChooseRatio (2*m+1) s (2*j+1) (e+1) +
      2*shiftedChooseRatio (2*m+1) s (2*j+1) e -
      ((m+j:ℕ)+1:ℚ)*(normalizedPart m s j e + normalizedPart m s j (e+1))) /
      (2*(2*(m+j:ℕ)+3:ℚ))

theorem binPart_eq_normalized (m s j e : ℕ) (inside : s≤2*m+1) :
    binPart m j (s+e) = ((2*m+1).choose s : ℚ)*normalizedPart m s j e := by
  induction j generalizing e with
  | zero => simp [binPart,normalizedPart]
  | succ j ih =>
    simp only [binPart,normalizedPart]
    rw [show 2*(m+j)+2=(2*m+1)+(2*j+1) by omega, Nat.add_assoc s e 1,
      choose_shift _ _ _ _ inside,choose_shift _ _ _ _ inside,ih e,ih (e+1)]
    ring

def normalizedRank (m j s : ℕ) : ℚ :=
  ((s:ℚ)+2*(m+j:ℕ)+2)*normalizedPart m s j 0 +
    (((s:ℚ)+2*(m+j:ℕ)+4)/2)*
      (normalizedPart m s j 1-shiftedChooseRatio (2*m+1) s (2*j) 1 / ((m+j:ℕ)+1:ℚ))

theorem binRank_eq_normalized (m j s : ℕ) (inside : s≤2*m+1) :
    binRank m j s = ((2*m+1).choose s : ℚ)*normalizedRank m j s := by
  unfold binRank normalizedRank
  rw [show 2*(m+j)+1=2*m+1+2*j by omega,choose_shift _ _ _ _ inside,
    binPart_eq_normalized m s j 1 inside]
  have eq := binPart_eq_normalized m s j 0 inside
  rw [Nat.add_zero] at eq
  rw [eq]
  ring

/-- On the common positive ranks all shifted binomial-only terms normalize
without assuming that their shifted binomial numerators are positive. -/
theorem normalized_binomial_term (m j s : ℕ) (pos : 0<s) (inside : s≤2*m+1) :
    rankWeight (m+j) s * binRank m j s =
      (rankWeight m s * ((2*m+1).choose s : ℚ)) *
      (shiftedWeightRatio m s j 0 * normalizedRank m j s) := by
  have h := rankWeight_shift m s j 0 pos (by omega)
  simp only [Nat.sub_zero] at h
  rw [h,binRank_eq_normalized m j s inside]
  ring

end A181198Reduction
end
