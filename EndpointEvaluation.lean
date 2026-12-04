module

public import CertificateCore
public import CertifiedInterior
public import PolynomialTables

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

section
namespace A181198Reduction.Boundary

def mass (m : ℕ) : ℚ := fac (2*m+1)*fac (2*m+2)

def chooseSmall (x : ℚ) (k : ℕ) : ℚ := riseQ (x+1-k) k / fac k

theorem choose_small (a k : ℕ) : (a.choose k : ℚ) = chooseSmall a k := by
  rw [chooseSmall,riseQ_falling,Nat.descFactorial_eq_factorial_mul_choose]
  unfold fac
  push_cast
  field_simp

private theorem fac_rise (a k : ℕ) : fac (a+k) = fac a * riseQ ((a:ℚ)+1) k := by
  rw [show (a:ℚ)+1=((a+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
  unfold fac
  exact_mod_cast (a.factorial_mul_ascFactorial k).symm

def fracRise (x : ℚ) (j k : ℕ) :=
  if k≤j then riseQ (x+1) (j-k) else (riseQ (x+1+j-k) (k-j))⁻¹

theorem fac_difference (a j k : ℕ) (h : k≤a+j) :
    fac (a+j-k) = fac a * fracRise a j k := by
  unfold fracRise
  split
  · rename_i le
    rw [← fac_rise,show a+j-k=a+(j-k) by omega]
  · rename_i lt
    have eq := fac_rise (a+j-k) (k-j)
    rw [show a+j-k+(k-j)=a by omega] at eq
    have arg : ((a+j-k:ℕ):ℚ)+1=(a:ℚ)+1+j-k := by rw [Nat.cast_sub h]; push_cast; ring
    rw [← arg,eq]
    have nz : riseQ ((a+j-k:ℕ)+1:ℚ) (k-j) ≠ 0 := by
      rw [show ((a+j-k:ℕ):ℚ)+1=((a+j-k+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
      exact_mod_cast (Nat.ne_of_gt (Nat.ascFactorial_pos (a+j-k) (k-j)))
    field_simp [nz]

def lowWeight (m : ℚ) (j k : ℕ) : ℚ :=
  riseQ (2*m+3) (2*j+k) * fracRise (2*m+1) (2*j+2) k / k

theorem lower_weight (m j k : ℕ) (h : k≤2*m+3+2*j) :
    rankWeight (m+j) k = mass m * lowWeight m j k := by
  unfold rankWeight mass lowWeight
  rw [show 2*(m+j)+2+k=2*m+2+(2*j+k) by omega,fac_rise,
    show 2*(m+j)+3-k=(2*m+1)+(2*j+2)-k by omega,fac_difference _ _ _ (by omega)]
  push_cast
  ring

def smallMoment (m : ℚ) (k : ℕ) : ℚ :=
  ∑ c ∈ Finset.range (k+1), chooseSmall m c * chooseSmall m (k-c) / (m+c+1)

theorem low_moment (m k : ℕ) : moment m k 0 = smallMoment m k := by
  simp only [moment,smallMoment,choose_small,Nat.cast_zero,add_zero]

def tailChoose (m : ℚ) (offset δ e : ℕ) : ℚ :=
  if offset+e≤δ then chooseSmall (2*m+1+δ) (δ-(offset+e)) else 0

theorem tail_choose (m d δ e : ℕ) :
    ((2*m+1+δ).choose (2*m+1+d+e):ℚ) = tailChoose m d δ e := by
  unfold tailChoose
  split
  · rw [← Nat.choose_symm (show 2*m+1+d+e ≤ 2*m+1+δ by omega),
      show 2*m+1+δ-(2*m+1+d+e)=δ-(d+e) by omega,choose_small]
    push_cast
    rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

def rawPart (m : ℚ) (C : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1,e => (C (2*j+1) (e+1) + 2*C (2*j+1) e -
      (m+j+1)*(rawPart m C j e+rawPart m C j (e+1))) / (2*(2*(m+j)+3))

def rawRank (m s : ℚ) (j : ℕ) (C : ℕ → ℕ → ℚ) : ℚ :=
  (s+2*(m+j)+2)*rawPart m C j 0 +
    ((s+2*(m+j)+4)/2)*(rawPart m C j 1-C (2*j) 1/(m+j+1))

private theorem raw_part (m k j e : ℕ) (C : ℕ → ℕ → ℚ)
    (h : ∀ δ t, ((2*m+1+δ).choose (k+t):ℚ)=C δ t) :
    binPart m j (k+e) = rawPart m C j e := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    simp only [binPart,rawPart,show 2*(m+j)+2=2*m+1+(2*j+1) by omega,
      Nat.add_assoc k e 1, h, ih, Nat.cast_add]

theorem raw_rank (m k j : ℕ) (C : ℕ → ℕ → ℚ)
    (h : ∀ δ t, ((2*m+1+δ).choose (k+t):ℚ)=C δ t) :
    binRank m j k = rawRank m k j C := by
  unfold binRank rawRank
  rw [show 2*(m+j)+1=2*m+1+2*j by omega,h,
    raw_part m k j 1 C h,← Nat.add_zero k,raw_part m k j 0 C h]
  simp only [Nat.add_zero,Nat.cast_add]

theorem low_binRank (m k j : ℕ) :
    binRank m j k = rawRank m k j (fun δ e => chooseSmall (2*(m:ℚ)+1+δ) (k+e)) := by
  apply raw_rank
  intro δ e
  rw [choose_small]; push_cast; rfl

theorem high_binRank (m d j : ℕ) :
    binRank m j (2*m+1+d) = rawRank m (2*(m:ℚ)+1+d) j (tailChoose m d) := by
  rw [raw_rank _ _ _ _ (tail_choose m d)]
  push_cast
  rfl

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

private theorem fac_nz (a : ℕ) : fac a ≠ 0 := by
  unfold fac; exact_mod_cast a.factorial_ne_zero

private theorem fac_step (a : ℕ) : fac (a+1)=((a:ℚ)+1)*fac a := by
  simp [fac,Nat.factorial_succ]

private theorem multiple (a k : ℕ) :
    fac (a+k)=fac a*riseQ ((a:ℚ)+1) k := by
  rw [show (a:ℚ)+1=((a+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
  unfold fac
  exact_mod_cast (a.factorial_mul_ascFactorial k).symm

def lowCatalan (m : ℚ) (j : ℕ) : ℚ :=
  riseQ (2*m+2) (2*j)*riseQ (2*m+3) (2*j)*2*(2*(m+j)+3)/((m+j+1)*(m+j+2))

theorem catalan_base (b : ℕ) :
    scale b*(RectangleCatalan.value (b+1))^2 = mass b*(2*(2*(b:ℚ)+3)/((b+1)*(b+2))) := by
  have eq := RectangleCatalan.factorial (b+1)
  change (((b+1:ℕ):ℚ)+1)*RectangleCatalan.value (b+1)*fac (b+1)*fac (b+1) = fac (2*(b+1)) at eq
  rw [show 2*(b+1)=2*b+2 by omega,fac_step (2*b+1)] at eq
  push_cast at eq
  change (((b:ℚ)+1+1)*(RectangleCatalan.value (b+1)))*fac (b+1)*fac (b+1)=_ at eq
  have solved : (RectangleCatalan.value (b+1)) = ((2*(b:ℚ)+1+1)*fac (2*b+1)) /
      (((b:ℚ)+1+1)*fac (b+1)^2) := by
    apply (eq_div_iff (by have := fac_nz (b+1); positivity)).mpr
    apply RectangleEquality.finish (eq); ring
  rw [solved]
  unfold scale mass
  rw [fac_step (b+1),fac_step b,fac_step (2*b+1)]
  push_cast
  field_simp [fac_nz]
  ring

theorem low_catalan (m j : ℕ) :
    scale (m+j)*(RectangleCatalan.value (m+j+1))^2 = mass m*lowCatalan m j := by
  rw [catalan_base]
  unfold mass lowCatalan
  rw [show 2*(m+j)+1=2*m+1+2*j by omega, multiple (2*m+1),
    show 2*(m+j)+2=2*m+2+2*j by omega, multiple (2*m+2)]
  push_cast
  ring

def lowFlux (m : ℚ) : ℚ :=
  8*m*lowWeight m 0 4*smallMoment m 3*Certificate.r m 4 +
  chooseSmall (2*m+6) 4*Certificate.z m 4

theorem lower_flux (m : ℕ) (hm : 2≤m) : combinedFlux m 4 = mass m*lowFlux m := by
  unfold combinedFlux flux binFlux lowFlux
  have lw := lower_weight m 0 4 (by omega)
  simp only [Nat.add_zero] at lw
  rw [lw,show 4-1=3 by decide,low_moment,choose_small]
  unfold mass
  push_cast
  ring

def highWeight (m : ℚ) (j d : ℕ) : ℚ :=
  riseQ (4*m+4) (2*j+d)*fac (2*j+2-d)/(2*m+1+d)

theorem upper_weight (m j d : ℕ) :
    rankWeight (m+j) (2*m+1+d) = fac (4*m+3)*highWeight m j d := by
  unfold rankWeight highWeight
  rw [show 2*(m+j)+2+(2*m+1+d)=4*m+3+(2*j+d) by omega, multiple,
    show 2*(m+j)+3-(2*m+1+d)=2*j+2-d by omega]
  push_cast
  ring

theorem top_moment (m : ℕ) : moment m (2*m) 0 = 1/(2*(m:ℚ)+1) := by
  unfold moment
  rw [Finset.sum_eq_single m]
  · rw [show 2*m-m=m by omega]
    simp only [Nat.choose_self,Nat.cast_one,Nat.cast_zero,add_zero,one_mul]
    ring
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h|h
    · simp [Nat.choose_eq_zero_of_lt (show m<2*m-c by omega)]
    · simp [Nat.choose_eq_zero_of_lt h]
  · simp [Finset.mem_range,show m<2*m+1 by omega]

theorem top_diagonal (m : ℕ) :
    mass m * ((2*m+2+(2*m+1)).choose (2*m+1):ℚ) = fac (4*m+3) := by
  have eq := Nat.choose_mul_factorial_mul_factorial (show 2*m+1≤2*m+2+(2*m+1) by omega)
  rw [show 2*m+2+(2*m+1)-(2*m+1)=2*m+2 by omega,
    show 2*m+2+(2*m+1)=4*m+3 by omega] at eq
  rw [show 2*m+2+(2*m+1)=4*m+3 by omega]
  unfold mass fac
  exact_mod_cast (by simpa only [mul_comm,mul_left_comm,mul_assoc] using eq :
    (2*m+1).factorial*(2*m+2).factorial*((4*m+3).choose (2*m+1))=(4*m+3).factorial)

def highFlux (m : ℚ) : ℚ := 6*Certificate.r m (2*m+1)/(2*m+1)+Certificate.z m (2*m+1)

theorem upper_flux (m : ℕ) : combinedFlux m (2*m+1) = fac (4*m+3)*highFlux m := by
  unfold combinedFlux flux binFlux highFlux
  rw [show 2*m+1-1=2*m by omega,top_moment,← mass,top_diagonal]
  have w := upper_weight m 0 0
  simp only [Nat.add_zero] at w
  rw [w]
  norm_num [highWeight,riseQ,fac] at *
  field_simp
  ring

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

def shift (m : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => -(m+j+1)/(2*(2*(m+j)+3))*shift m j

theorem shift_cast (m j : ℕ) : shiftFactor m j = shift m j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [shiftFactor,shift,ih,Nat.cast_add]

def lowSlice (m : ℚ) (j t e s : ℕ) : ℚ :=
  if t+e<s then lowWeight m j (s-(t+e)) * shift m j * (j.choose t:ℚ) *
    (((s-(t+e):ℕ):ℚ)+2*(m+j)+2+2*e) / 2^e else 0

private theorem slice_cast (m j t e s : ℕ) (hi : s≤2*m) :
    atBaseRank m j t e s = mass m * lowSlice m j t e s := by
  unfold atBaseRank lowSlice
  by_cases h : t+e<s
  · rw [ite_eq_left ⟨h,by omega⟩,ite_eq_left h,sliceWeight,lower_weight _ _ _ (by omega),shift_cast]
    push_cast
    ring
  · simp [h]

def lowTerm (m : ℚ) (j s : ℕ) : ℚ :=
  (∑ t ∈ Finset.range (j+1), (lowSlice m j t 0 s + lowSlice m j t 1 s))*smallMoment m s +
    lowWeight m j s*rawRank m s j (fun δ e => chooseSmall (2*m+1+δ) (s+e))

theorem common_low (m j s : ℕ) (hi : s≤2*m) :
    commonTerm m j s = mass m * lowTerm m j s := by
  simp only [commonTerm,ordinaryRank,slice_cast _ _ _ _ _ hi,low_moment,lowTerm,
    low_binRank,lower_weight m j s (by omega),← mul_add,← Finset.mul_sum]
  ring

def lowBlock (m : ℚ) (j : ℕ) : ℚ :=
  lowCatalan m j + lowTerm m j 1 + lowTerm m j 2 + lowTerm m j 3

def highTerm (m : ℚ) (j d : ℕ) : ℚ :=
  highWeight m j d * rawRank m (2*m+1+d) j (tailChoose m d)

theorem tail_term (m j d : ℕ) :
    rankWeight (m+j) (2*m+1+d) * binRank m j (2*m+1+d) =
      fac (4*m+3)*highTerm m j d := by
  rw [upper_weight,high_binRank,highTerm,mul_assoc]

def highBlock (m : ℚ) (j : ℕ) : ℚ :=
  ∑ d ∈ Finset.range (2*j), highTerm m j d

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_0_1 {m : ℚ} (hm : 2≤m) :
    lowTerm m 0 1 = (-m*(2*m + 3)*(4*m^3 + 12*m^2 + 5*m - 8)) / (m + 2) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_0_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_0_2 {m : ℚ} (hm : 2≤m) :
    lowTerm m 0 2 = (-m*(2*m + 3)*(2*m + 5)*(2*m^5 + 3*m^4 - 21*m^3 - 47*m^2 - 9*m + 24)) / (3*(m + 1)*(m + 2)*(m + 3)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_0_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_0_3 {m : ℚ} (hm : 2≤m) :
    lowTerm m 0 3 = (-m*(m - 1)*(2*m + 3)*(2*m + 5)*(8*m^6 + 44*m^5 - 38*m^4 - 551*m^3 - 825*m^2 + 30*m + 540)) / (18*(m + 1)*(m + 3)*(m + 4)*(2*m + 1)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_0_3 m m

def low0 (m : ℚ) : ℚ := (-(2*m + 3)*(16*m^10 + 192*m^9 + 792*m^8 + 888*m^7 - 2283*m^6 - 6042*m^5 - 583*m^4 + 7356*m^3 + 1140*m^2 - 5364*m - 432))/(18*(m + 1)*(m + 2)*(m + 3)*(m + 4)*(2*m + 1))

theorem low_block_0 {m : ℚ} (hm : 2≤m) :
    lowBlock m 0 = low0 m := by
  have mp : 0<m := by linarith
  simp only [lowBlock,low_0_1 hm,low_0_2 hm,low_0_3 hm]
  norm_num [lowCatalan,riseQ,low0]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_block_0 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_1_1 {m : ℚ} (hm : 2≤m) :
    lowTerm m 1 1 = (4*(m + 1)*(m + 2)*(2*m + 3)^2*(2*m + 5)*(2*m^4 + 11*m^3 + 9*m^2 - 8*m + 1)) / (3) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_1_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_1_2 {m : ℚ} (hm : 2≤m) :
    lowTerm m 1 2 = (m*(m + 1)*(2*m + 3)*(2*m + 5)*(4*m^7 + 52*m^6 + 163*m^5 - 213*m^4 - 1799*m^3 - 2449*m^2 + 6*m + 1212)) / (3*(m + 3)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_1_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_1_3 {m : ℚ} (hm : 2≤m) :
    lowTerm m 1 3 = (2*m*(m + 1)*(2*m + 5)*(16*m^10 + 320*m^9 + 1856*m^8 + 420*m^7 - 32497*m^6 - 115425*m^5 - 113972*m^4 + 115495*m^3 + 248556*m^2 + 17055*m - 100224)) / (45*(m + 3)*(m + 4)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_1_3 m m

def low1 (m : ℚ) : ℚ := ((m + 1)*(2*m + 5)*(32*m^11 + 760*m^10 + 6412*m^9 + 23430*m^8 + 25231*m^7 - 62085*m^6 - 154669*m^5 + 34565*m^4 + 298062*m^3 + 140670*m^2 - 34128*m + 25920))/(45*(m + 3)*(m + 4))

theorem low_block_1 {m : ℚ} (hm : 2≤m) :
    lowBlock m 1 = low1 m := by
  have mp : 0<m := by linarith
  simp only [lowBlock,low_1_1 hm,low_1_2 hm,low_1_3 hm]
  norm_num [lowCatalan,riseQ,low1]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_block_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_2_1 {m : ℚ} (hm : 2≤m) :
    lowTerm m 2 1 = (-2*(m + 1)*(m + 2)^2*(m + 3)*(2*m + 3)^2*(2*m + 5)*(2*m + 7)*(4*m^6 + 44*m^5 + 173*m^4 + 290*m^3 + 111*m^2 - 190*m - 48)) / (3) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_2_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_2_2 {m : ℚ} (hm : 2≤m) :
    lowTerm m 2 2 = (-2*(m + 1)*(m + 2)^2*(2*m + 3)*(2*m + 5)*(2*m + 7)*(8*m^9 + 132*m^8 + 858*m^7 + 2107*m^6 - 2503*m^5 - 22917*m^4 - 36703*m^3 - 8482*m^2 + 11340*m - 2160)) / (15) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_2_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_2_3 {m : ℚ} (hm : 2≤m) :
    lowTerm m 2 3 = (-2*(m + 1)*(m + 2)^2*(2*m + 3)*(2*m + 7)*(32*m^11 + 656*m^10 + 5376*m^9 + 12024*m^8 - 78318*m^7 - 512043*m^6 - 938441*m^5 - 299*m^4 + 1339131*m^3 + 137862*m^2 - 936900*m - 38880)) / (135) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_2_3 m m

def low2 (m : ℚ) : ℚ := (-2*(m + 1)*(m + 2)^2*(2*m + 3)*(2*m + 7)*(32*m^12 + 928*m^11 + 12032*m^10 + 81696*m^9 + 281610*m^8 + 325290*m^7 - 735695*m^6 - 2408671*m^5 - 1467617*m^4 + 323517*m^3 - 2754882*m^2 - 4416120*m - 1095120))/(135*(m + 4))

theorem low_block_2 {m : ℚ} (hm : 2≤m) :
    lowBlock m 2 = low2 m := by
  have mp : 0<m := by linarith
  simp only [lowBlock,low_2_1 hm,low_2_2 hm,low_2_3 hm]
  norm_num [lowCatalan,riseQ,low2]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_block_2 m m

def high0 (_m : ℚ) : ℚ := 0

theorem high_block_0 {m : ℚ} (hm : 2≤m) :
    highBlock m 0 = high0 m := by
  have mp : 0<m := by linarith
  norm_num [highBlock,Finset.sum_range_succ,high0]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_1_0 {m : ℚ} (hm : 2≤m) :
    highTerm m 1 0 = (48*(m + 1)*(4*m + 5)) / ((m + 2)*(2*m + 1)*(2*m + 3)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.high_1_0 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_1_1 {m : ℚ} (hm : 2≤m) :
    highTerm m 1 1 = 0 := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)

  right; ring

def high1 (m : ℚ) : ℚ := (48*(m + 1)*(4*m + 5))/((m + 2)*(2*m + 1)*(2*m + 3))

theorem high_block_1 {m : ℚ} (hm : 2≤m) :
    highBlock m 1 = high1 m := by
  have mp : 0<m := by linarith
  norm_num [highBlock,Finset.sum_range_succ,high1,high_1_0 hm,high_1_1 hm]




set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_0 {m : ℚ} (hm : 2≤m) :
    highTerm m 2 0 = (2880*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(4*m^2 + 10*m + 3)) / ((m + 3)*(2*m + 1)*(2*m + 5)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.high_2_0 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_1 {m : ℚ} (hm : 2≤m) :
    highTerm m 2 1 = (960*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(4*m + 9)) / ((m + 3)*(2*m + 5)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.high_2_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_2 {m : ℚ} (hm : 2≤m) :
    highTerm m 2 2 = (384*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(4*m + 9)) / ((m + 3)*(2*m + 5)) := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.high_2_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_3 {m : ℚ} (hm : 2≤m) :
    highTerm m 2 3 = 0 := by
  have mp : 0<m := by linarith
  have mixed : 0<2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)

  right; ring

def high2 (m : ℚ) : ℚ := (768*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(29*m^2 + 76*m + 27))/((m + 3)*(2*m + 1)*(2*m + 5))

theorem high_block_2 {m : ℚ} (hm : 2≤m) :
    highBlock m 2 = high2 m := by
  have mp : 0<m := by linarith
  norm_num [highBlock,Finset.sum_range_succ,high2,high_2_0 hm,high_2_1 hm,high_2_2 hm,high_2_3 hm]
  field_simp (disch := first | positivity | linarith)

  exact A181198Reduction.Certificate.Polynomial.Tables.high_block_2 m m

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

def scaleStep (n : ℚ) : ℚ := (n+1)*n*(n-1)^2*(2*n+1)/(2*n-1)

def lambda (m : ℚ) : ℚ :=
  let n := m+2
  (4*n-1)*(4*n)*(4*n+1)*(4*n+2)/((n-1)*(3*n+1)*(3*n+2)*(3*n+3)) * scaleStep n

def forcing (m : ℚ) (j : ℕ) : ℚ :=
  let n := m+2+j
  3*(7*n^2-1)*riseQ (4*m+4) (7+4*j) /
    ((n-1)*n^2*(n+1)*(2*n-1)^2*(2*n+1)*(3*n+1)*(3*n+2)*(3*n+3))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem lower_identity {m : ℚ} (hm : 2≤m) :
    Certificate.x0 m * lowBlock m 0 + Certificate.x1 m * lowBlock m 1 + lowBlock m 2 =
      lowFlux m := by
  have mp : 0<m := by linarith
  have commonPos : 0<Certificate.common m := by unfold Certificate.common; positivity
  rw [low_block_0 hm,low_block_1 hm,low_block_2 hm]
  unfold low0 low1 low2 lowFlux Certificate.x0 Certificate.x1 Certificate.r Certificate.z
  unfold Certificate.widthDen Certificate.rDen Certificate.zDen Certificate.middleDen
  norm_num [lowWeight,fracRise,smallMoment,chooseSmall,riseQ,fac,Finset.sum_range_succ,
    Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  unfold Certificate.x0Num Certificate.x1Num Certificate.rNum Certificate.zNum Certificate.common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.lower_identity m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem upper_identity {m : ℚ} (hm : 2≤m) :
    highFlux m + (Certificate.x0 m * highBlock m 0 +
      Certificate.x1 m * highBlock m 1 + highBlock m 2) =
      forcing m 1 + (Certificate.x1 m-lambda (m+1))*forcing m 0 := by
  have mp : 0<m := by linarith
  have hs : 0<2*m+1-3 := by linarith
  have hs' : 0<2*m+1-2 := by linarith
  have commonPos : 0<Certificate.common m := by unfold Certificate.common; positivity
  rw [high_block_0 hm,high_block_1 hm,high_block_2 hm]
  unfold high0 high1 high2 highFlux Certificate.x0 Certificate.x1 Certificate.r Certificate.z
  unfold Certificate.widthDen Certificate.rDen Certificate.zDen Certificate.middleDen
  norm_num [lambda,scaleStep,forcing,riseQ]
  field_simp (disch := first | positivity | linarith)
  unfold Certificate.x1Num Certificate.rNum Certificate.zNum Certificate.common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.upper_identity m m

set_option maxHeartbeats 2000000 in
theorem factor_width {m : ℚ} (hm : 2≤m) :
    Certificate.x0 m = (Certificate.x1 m-lambda (m+1))*lambda m := by
  have mp : 0<m := by linarith
  have commonPos : 0<Certificate.common m := by unfold Certificate.common; positivity
  unfold Certificate.x0 Certificate.x1 Certificate.widthDen lambda scaleStep
  field_simp (disch := first | positivity | linarith)
  unfold Certificate.x1Num Certificate.x0Num Certificate.common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.factor_width m m

end A181198Reduction.Boundary
end
