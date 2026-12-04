module

public import CertificateCore
public import PolynomialTables

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

section
namespace A181198Reduction.Certificate

def complement (m s : ℚ) : ℚ := (2*m+3-s)*(2*m+2-s)/s

def width0Num (m s : ℚ) : ℚ :=
  (-2*m + s - 3)*(-2*m + s - 2)*(-2*m + s - 1)*(2*m + s + 4)

def width0Den (m s : ℚ) : ℚ :=
  2*s*(m + 1)*(s + 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bin_width_0 {m s : ℚ} (hm : 2≤m) (hs : 4≤s) (upper : s≤2*m) :
    weightQ m s 0 0 * bQ m s 0 * complement m s =
      width0Num m s / width0Den m s := by
  have mp : 0<m := by linarith
  have hc : 0<2*(m+1)-s := by linarith
  have sp : 0<s := by linarith
  have hp : 0<2*m+2-s := by linarith
  have hq : 0<2*m+2-s+1 := by linarith
  have hr : 0<2*m+2-s+2 := by linarith
  unfold width0Num width0Den complement
  norm_num [weightQ,bQ,dQ,chooseQ,riseQ]
  field_simp
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.bin_width_0 m s

def width1Num (m s : ℚ) : ℚ :=
  -(m + 1)*(-2*m + s - 5)*(-2*m + s - 4)*(-2*m + s - 3)*(-2*m + s - 2)*(2*m + s + 3)*(2*m + s + 4)*(-4*m^3 - 22*m^2 + m*s^2 + 5*m*s - 34*m + 2*s^2 + 8*s - 16)

def width1Den (m s : ℚ) : ℚ :=
  2*s*(m + 2)*(2*m + 3)*(s + 1)*(s + 2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bin_width_1 {m s : ℚ} (hm : 2≤m) (hs : 4≤s) (upper : s≤2*m) :
    weightQ m s 1 0 * bQ m s 1 * complement m s =
      width1Num m s / width1Den m s := by
  have mp : 0<m := by linarith
  have hc : 0<2*(m+1)-s := by linarith
  have sp : 0<s := by linarith
  have hp : 0<2*m+2-s := by linarith
  have hq : 0<2*m+2-s+1 := by linarith
  have hr : 0<2*m+2-s+2 := by linarith
  unfold width1Num width1Den complement
  norm_num [weightQ,bQ,dQ,chooseQ,riseQ]
  field_simp
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.bin_width_1 m s

def width2Num (m s : ℚ) : ℚ :=
  (m + 1)*(m + 2)*(-2*m + s - 7)*(-2*m + s - 6)*(-2*m + s - 5)*(-2*m + s - 4)*(2*m + s + 3)*(2*m + s + 4)*(2*m + s + 5)*(2*m + s + 6)*(-16*m^5 + 16*m^4*s - 160*m^4 + 168*m^3*s - 572*m^3 - 4*m^2*s^3 - 36*m^2*s^2 + 536*m^2*s - 944*m^2 + m*s^4 - 10*m*s^3 - 121*m*s^2 + 690*m*s - 732*m + 3*s^4 + 6*s^3 - 63*s^2 + 366*s - 216)

def width2Den (m s : ℚ) : ℚ :=
  4*s*(m + 3)*(2*m + 5)*(s + 1)*(s + 2)*(s + 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bin_width_2 {m s : ℚ} (hm : 2≤m) (hs : 4≤s) (upper : s≤2*m) :
    weightQ m s 2 0 * bQ m s 2 * complement m s =
      width2Num m s / width2Den m s := by
  have mp : 0<m := by linarith
  have hc : 0<2*(m+1)-s := by linarith
  have sp : 0<s := by linarith
  have hp : 0<2*m+2-s := by linarith
  have hq : 0<2*m+2-s+1 := by linarith
  have hr : 0<2*m+2-s+2 := by linarith
  unfold width2Num width2Den complement
  norm_num [weightQ,bQ,dQ,chooseQ,riseQ]
  field_simp
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.bin_width_2 m s

end A181198Reduction.Certificate
end

section
namespace A181198Reduction.Certificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
/-- The second interior identity holds up to and including the last common
rank. Only denominators are cancelled in the three individual width steps. -/
theorem actual_binomial {m s : ℚ} (hm : 2≤m) (hs : 4≤s) (upper : s≤2*m) :
    ((s+2*m+3)/(s+1))*z m (s+1)-z m s = remainder m s * complement m s := by
  have mp : 0<m := by linarith
  have sp : 0<s := by linarith
  have s1 : 0<s-1 := by linarith
  have s2 : 0<s-2 := by linarith
  have s3 : 0<s-3 := by linarith
  have commonPos : 0<common m := by unfold common; positivity
  have splitRhs : remainder m s * complement m s =
      (2*m+4-s)*r m s*complement m s +
      x0 m*(weightQ m s 0 0 * bQ m s 0 * complement m s) +
      x1 m*(weightQ m s 1 0 * bQ m s 1 * complement m s) +
      weightQ m s 2 0 * bQ m s 2 * complement m s := by unfold remainder; ring
  rw [splitRhs, bin_width_0 hm hs upper, bin_width_1 hm hs upper, bin_width_2 hm hs upper]
  unfold z r x0 x1 complement width0Den width1Den width2Den zDen rDen middleDen widthDen
  rw [show s+1-3=s-2 by ring, show s+1-2=s-1 by ring, show s+1-1=s by ring,
      show s+1+1=s+2 by ring, show s+1+2=s+3 by ring,
      show 2*m+(s+1)+2=2*m+s+3 by ring]
  field_simp
  unfold zNum rNum x0Num x1Num width0Num width1Num width2Num common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.actual_binomial m s

end A181198Reduction.Certificate
end

section
namespace A181198Reduction

/-- A width's contribution at a common rank after shifting the moment indices. -/
def commonTerm (m j s : ℕ) : ℚ :=
  ordinaryRank m j s * moment m s 0 + rankWeight (m+j) s * binRank m j s

def combinedTerm (m s : ℕ) : ℚ :=
  Certificate.x0 m * commonTerm m 0 s + Certificate.x1 m * commonTerm m 1 s +
    commonTerm m 2 s

def combinedFlux (m s : ℕ) : ℚ :=
  flux m (fun k => Certificate.r m k) s + binFlux m (fun k => Certificate.z m k) s

private theorem width_bin (m j s : ℕ) (hs : 0<s) (hi : s≤2*m) :
    rankWeight (m+j) s * binRank m j s =
      (rankWeight m s * ((2*m+1).choose s : ℚ)) *
      (weightQ m s j 0 * Certificate.bQ m s j) := by
  rw [normalized_binomial_term m j s hs (by omega),weightQ_nat _ _ _ _ hs (by omega),
    Certificate.bQ_nat _ _ _ (by omega)]

theorem combined_step (m s : ℕ) (hm : 2≤m) (hs : 4≤s) (hi : s≤2*m) :
    combinedTerm m s = combinedFlux m (s+1) - combinedFlux m s := by
  have ordinary := ordinary_adjoint m s hm hs hi
  have momentStep := weighted_adjoint m s (by omega) (by omega) (fun k => Certificate.r m k)
  have binStep := binomial_flux_step m s (fun k => Certificate.z m k)
  have cert := Certificate.actual_binomial (m:=(m:ℚ)) (s:=(s:ℚ))
    (by exact_mod_cast hm) (by exact_mod_cast hs) (by exact_mod_cast hi)
  simp only [Nat.cast_add,Nat.cast_one] at binStep
  rw [cert] at binStep
  let D : ℚ := fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s:ℚ)
  have ratio : rankWeight m s * ((2*m+1).choose s:ℚ) =
      D * Certificate.complement m s := weight_choose m s (by omega)
  change D * (Certificate.remainder m s * Certificate.complement m s) = _ at binStep
  rw [show D * (Certificate.remainder m s * Certificate.complement m s) =
    (D * Certificate.complement m s) * Certificate.remainder m s by ring, ← ratio] at binStep
  unfold Certificate.remainder at binStep
  unfold combinedTerm commonTerm combinedFlux
  rw [width_bin m 0 s (by omega) hi, width_bin m 1 s (by omega) hi,
      width_bin m 2 s (by omega) hi]
  apply RectangleEquality.finish (RectangleEquality.plus (RectangleEquality.plus (RectangleEquality.scaled (moment m s 0) ordinary) momentStep) binStep); ring

/-- The full common interval, including the singleton interval at m=2. -/
theorem common_interval_sum (m : ℕ) (hm : 2≤m) :
    ∑ s ∈ Finset.Icc 4 (2*m), combinedTerm m s = combinedFlux m (2*m+1) - combinedFlux m 4 := by
  have partialSum (k : ℕ) (hi : 4+k≤2*m) :
      ∑ s ∈ Finset.Icc 4 (4+k), combinedTerm m s =
        combinedFlux m (4+k+1) - combinedFlux m 4 := by
    induction k with
    | zero => simpa using combined_step m 4 hm (by omega) hi
    | succ k ih =>
      rw [show 4+(k+1)=(4+k)+1 by omega, Finset.sum_Icc_succ_top (by omega),ih (by omega),
        combined_step m (4+k+1) hm (by omega) hi]
      ring
  simpa [show 4+(2*m-4)=2*m by omega] using partialSum (2*m-4) (by omega)

end A181198Reduction
end
