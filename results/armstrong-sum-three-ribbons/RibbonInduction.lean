import RibbonSchedule
import RibbonStretch
import RibbonLabels

section

-- TerminalFlags
namespace ArmstrongInnerShell.Interface

private theorem terminalRank_cast (k i : ℕ) (hn : 10≤k) :
    ((terminalRank k i : ℕ) : ℤ)=2*(3*(k:ℤ)+2)-11+(i:ℤ) := by
  unfold terminalRank
  omega

private theorem terminal_index_cases (i : ℕ) (hi : i<12) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by
  omega

/-- The ordinate of the terminal birth, including the two swaps. -/
def terminalBirthOrdinate (k r : ℕ) : ℕ :=
  let n := 3*k+2
  if r=2*n-8 then n-4
  else if r=2*n-2 then n-2
  else (upperRow (n:ℤ) (r:ℤ) 0).toNat

private theorem terminal_initial_bounds (k : ℕ) (hn : 10≤k) :
    let n : ℤ := 3*(k:ℤ)+2
    let j : ℤ := ((k-3 : ℕ):ℤ)
    rowBounds n ((terminalRank k 0:ℕ):ℤ) = ((2*j,k+1+2*j),(2*j,k+2*j)) ∧
    rowBounds n ((terminalRank k 1:ℕ):ℤ) = ((2*j,k+2+2*j),(2*j+1,k+1+2*j)) ∧
    rowBounds n ((terminalRank k 2:ℕ):ℤ) = ((2*j+1,k+2+2*j),(2*j+2,k+2+2*j)) := by
  have h := regular_row_formula (k:ℤ) ((k-3 : ℕ):ℤ) (by omega) (by omega)
  dsimp only at h ⊢
  have h0 : ((terminalRank k 0:ℕ):ℤ)=3*(k:ℤ)+2+3*↑(k-3:ℕ) := by
    rw [terminalRank_cast k 0 hn]; omega
  have h1 : ((terminalRank k 1:ℕ):ℤ)=3*(k:ℤ)+2+3*↑(k-3:ℕ)+1 := by
    rw [terminalRank_cast k 1 hn]; omega
  have h2 : ((terminalRank k 2:ℕ):ℤ)=3*(k:ℤ)+2+3*↑(k-3:ℕ)+2 := by
    rw [terminalRank_cast k 2 hn]; omega
  rw [h0,h1,h2]
  exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem terminal_final_bounds (k i : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hi : 3≤i) (hj : i<12) :
    let n : ℤ := 3*(k:ℤ)+2
    let R := tailOffsets ((i:ℤ)-11)
    rowBounds n ((terminalRank k i:ℕ):ℤ) =
      ((2*(k:ℤ)+R.1.1,n+R.1.2),(2*(k:ℤ)+R.2.1,n+R.2.2)) := by
  dsimp only
  have h := tail_rows_even k hk hn ((i:ℤ)-11) (by omega) (by omega)
  rw [terminalRank_cast k i hn]
  rw [show 2*(3*(k:ℤ)+2)-11+(i:ℤ)=2*(3*(k:ℤ)+2)+((i:ℤ)-11) by omega]
  exact h

private theorem terminal_born_rank (k i : ℕ) (hn : 10≤k) (hi : i<12) :
    let n := 3*k+2
    let r := terminalRank k i
    r<2*n-1 ∧ r%3≠1 ↔ i=0 ∨ i=1 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 ∨ i=9 := by
  dsimp only
  unfold terminalRank
  omega

private theorem terminal_ended_rank (k i : ℕ) (hn : 10≤k) (hi : i<12) :
    let n := 3*k+2
    let r := terminalRank k i
    n+2≤r ∧ r≤3*n ∧ (r-(n+2))%3≠1 ↔ i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ i=7 ∨ i=8 ∨ i=10 ∨ i=11 := by
  dsimp only
  unfold terminalRank
  omega

private theorem iff_of_ordinate_eq (p : Position) {a b : ℕ} (h : a=b) :
    p=(false,a) ↔ p=(false,b) := by rw [h]

theorem terminal_born_iff (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i<12) (p : Position) :
    let n := 3*k+2
    let r := terminalRank k i
    (terminalFrame k i).born p ↔ r<2*n-1 ∧ r%3≠1 ∧ p=(false,terminalBirthOrdinate k r) := by
  dsimp only
  have hr := terminal_born_rank k i hn hi
  dsimp only at hr
  rw [← and_assoc, hr]
  rcases terminal_index_cases i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [terminalFrame,regularFrame]
  all_goals try solve | exact id
  · change ((0:ℕ)=0 ∧ p=(false,k+1+2*(k-3)) ∨
      (0:ℕ)=1 ∧ p=(false,k+2+2*(k-3))) ↔ _
    simp
    apply iff_of_ordinate_eq
    unfold terminalBirthOrdinate
    rw [ite_eq_right (by unfold terminalRank; omega), ite_eq_right (by unfold terminalRank; omega)]
    push_cast
    change (k+1+2*(k-3)) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 0:ℤ)).1.2).toNat
    exact (congrArg (fun a : (ℤ × ℤ) × (ℤ × ℤ) => a.1.2.toNat) (terminal_initial_bounds k hn).1).symm.trans (by omega)
  · change p=(false,k+2+2*(k-3)) ↔ _
    apply iff_of_ordinate_eq
    unfold terminalBirthOrdinate
    rw [ite_eq_right (by unfold terminalRank; omega), ite_eq_right (by unfold terminalRank; omega)]
    push_cast
    change (k+2+2*(k-3)) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 1:ℤ)).1.2).toNat
    exact (congrArg (fun a : (ℤ × ℤ) × (ℤ × ℤ) => a.1.2.toNat) (terminal_initial_bounds k hn).2.1).symm.trans (by omega)
  · change p=(false,3*k-2) ↔ _
    unfold terminalBirthOrdinate
    rw [ite_eq_left (by unfold terminalRank; omega)]
    apply iff_of_ordinate_eq
    omega
  · change p=(false,defectHigh k) ↔ _
    apply iff_of_ordinate_eq
    unfold terminalBirthOrdinate
    rw [ite_eq_right (by unfold terminalRank; omega), ite_eq_right (by unfold terminalRank; omega)]
    push_cast
    change defectHigh k = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 4:ℤ)).1.2).toNat
    rw [terminal_final_bounds k 4 hk hn (by omega) (by omega)]
    unfold defectHigh
    change _ = (3*(k:ℤ)+2-4).toNat
    omega
  · change p=(false,k+1+2*(k-1)) ↔ _
    apply iff_of_ordinate_eq
    unfold terminalBirthOrdinate
    rw [ite_eq_right (by unfold terminalRank; omega), ite_eq_right (by unfold terminalRank; omega)]
    push_cast
    change (k+1+2*(k-1)) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 6:ℤ)).1.2).toNat
    rw [terminal_final_bounds k 6 hk hn (by omega) (by omega)]
    change _ = (3*(k:ℤ)+2-3).toNat
    omega
  · change p=(false,k+1+2*(k-1)+1) ↔ _
    apply iff_of_ordinate_eq
    unfold terminalBirthOrdinate
    rw [ite_eq_right (by unfold terminalRank; omega), ite_eq_right (by unfold terminalRank; omega)]
    push_cast
    change (k+1+2*(k-1)+1) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 7:ℤ)).1.2).toNat
    rw [terminal_final_bounds k 7 hk hn (by omega) (by omega)]
    change _ = (3*(k:ℤ)+2-2).toNat
    omega
  · change p=(false,3*k) ↔ _
    unfold terminalBirthOrdinate
    rw [ite_eq_right (by unfold terminalRank; omega), ite_eq_left (by unfold terminalRank; omega)]
    apply iff_of_ordinate_eq
    omega

theorem terminal_ended_iff (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i<12) (p : Position) :
    let n := 3*k+2
    let r := terminalRank k i
    (terminalFrame k i).ended p ↔
      n+2≤r ∧ r≤3*n ∧ (r-(n+2))%3≠1 ∧ p=(false,(lowerRow (n:ℤ) (r:ℤ) 0).toNat) := by
  dsimp only
  have hr := terminal_ended_rank k i hn hi
  dsimp only at hr
  rw [← @and_assoc (terminalRank k i≤3*(3*k+2)) _ _, ← @and_assoc (3*k+2+2≤terminalRank k i) _ _, hr]
  rcases terminal_index_cases i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [terminalFrame,regularFrame]
  all_goals try solve | exact id
  · change ¬((0:ℕ)=1 ∧ p=(false,2*(k-3)) ∨ (0:ℕ)=2 ∧ p=(false,2*(k-3)+1))
    simp
  · change p=(false,2*(k-3)) ↔ _
    apply iff_of_ordinate_eq
    change (2*(k-3)) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 1:ℤ)).1.1).toNat
    exact (congrArg (fun a : (ℤ × ℤ) × (ℤ × ℤ) => a.1.1.toNat) (terminal_initial_bounds k hn).2.1).symm.trans (by omega)
  · change p=(false,2*(k-3)+1) ↔ _
    apply iff_of_ordinate_eq
    change (2*(k-3)+1) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 2:ℤ)).1.1).toNat
    exact (congrArg (fun a : (ℤ × ℤ) × (ℤ × ℤ) => a.1.1.toNat) (terminal_initial_bounds k hn).2.2).symm.trans (by omega)
  · change p=(false,defectLow k) ↔ _
    apply iff_of_ordinate_eq
    change defectLow k = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 4:ℤ)).1.1).toNat
    rw [terminal_final_bounds k 4 hk hn (by omega) (by omega)]
    unfold defectLow
    change _ = (2*(k:ℤ)-4).toNat
    omega
  · change p=(false,2*(k-1)-1) ↔ _
    apply iff_of_ordinate_eq
    change (2*(k-1)-1) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 5:ℤ)).1.1).toNat
    rw [terminal_final_bounds k 5 hk hn (by omega) (by omega)]
    change _ = (2*(k:ℤ)-3).toNat
    omega
  · change p=(false,2*k-2) ↔ _
    apply iff_of_ordinate_eq
    change (2*k-2) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 7:ℤ)).1.1).toNat
    rw [terminal_final_bounds k 7 hk hn (by omega) (by omega)]
    change _ = (2*(k:ℤ)-2).toNat
    omega
  · change p=(false,2*k-1) ↔ _
    apply iff_of_ordinate_eq
    change (2*k-1) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 8:ℤ)).1.1).toNat
    rw [terminal_final_bounds k 8 hk hn (by omega) (by omega)]
    change _ = (2*(k:ℤ)-1).toNat
    omega
  · change p=(false,2*k) ↔ _
    apply iff_of_ordinate_eq
    change (2*k) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 10:ℤ)).1.1).toNat
    rw [terminal_final_bounds k 10 hk hn (by omega) (by omega)]
    change _ = (2*(k:ℤ)).toNat
    omega
  · change p=(false,2*k+1) ↔ _
    apply iff_of_ordinate_eq
    change (2*k+1) = ((rowBounds (3*(k:ℤ)+2) (terminalRank k 11:ℤ)).1.1).toNat
    rw [terminal_final_bounds k 11 hk hn (by omega) (by omega)]
    change _ = (2*(k:ℤ)+1).toNat
    omega

end ArmstrongInnerShell.Interface

end

section

-- OutputFlagMasks
namespace ArmstrongInnerShell.Interface

def outputBirthY (k r : ℕ) : ℕ :=
  let n := 3*k+2
  if r=2*n-8 then n-4
  else if r=2*n-2 then n-2
  else (upperRow (3*(k:ℤ)+2) r 0).toNat

def outputEndY (k r : ℕ) : ℕ := (lowerRow (3*(k:ℤ)+2) r 0).toNat

abbrev outputEndRank (n r : ℕ) : Prop := n+2≤r ∧ r≤3*n ∧ r%3≠2

private theorem lower_nonneg (k r : ℕ) (hk : k%2=0) (hn : 10≤k) :
    0≤lowerRow (3*(k:ℤ)+2) r 0 := by
  unfold lowerRow upperRow
  have h := oldPortCount_nonneg ((k:ℤ)/2) (3*(3*(k:ℤ)+2)-(r:ℤ)) 0 (by omega)
  rw [show 6*((k:ℤ)/2)+2=3*(k:ℤ)+2 by omega] at h
  split <;> omega

private theorem outer_bounds_of_model (k r lo hi : ℕ) (hk : k%2=0) (hn : 10≤k) (hlo : lo≤hi)
    (h : ∀ y, geometricRow k r (false,y) ↔ lo≤y ∧ y≤hi) :
    (upperRow (3*(k:ℤ)+2) r 0).toNat=hi ∧ outputEndY k r=lo := by
  let u := upperRow (3*(k:ℤ)+2) r 0
  let l := lowerRow (3*(k:ℤ)+2) r 0
  have model (y : ℕ) : l≤(y:ℤ) ∧ (y:ℤ)≤u ↔ lo≤y ∧ y≤hi := by
    simpa [geometricRow,inRow,rowBounds,l,u] using h y
  have h₀ := (model lo).mpr ⟨le_rfl,hlo⟩
  have h₁ := (model hi).mpr ⟨hlo,le_rfl⟩
  have h₂ : 0≤l := lower_nonneg k r hk hn
  have h₃ := (model l.toNat).mp (by omega)
  have h₄ := (model u.toNat).mp (by omega)
  change u.toNat=hi ∧ l.toNat=lo
  exact ⟨by omega,by omega⟩

theorem opening_flag_masks (k r : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hr : r<3*k+2-1) (p : Position) :
    ((openingFrame k r).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((openingFrame k r).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  have hu := congrArg (fun b : (ℤ × ℤ) × (ℤ × ℤ) => b.1.2)
    (opening_row_bounds k r hk hn (by omega))
  change upperRow (3*(k:ℤ)+2) r 0=((r:ℤ)+1)/3 at hu
  have hy : (upperRow (3*(k:ℤ)+2) r 0).toNat=(r+1)/3 := by rw [hu]; omega
  have hbirth : r%3=0 ∨ r%3=2 ↔ canonicalBirthRank (3*k+2) r := by unfold canonicalBirthRank; omega
  have he : ¬outputEndRank (3*k+2) r := by change ¬(_ ∧ _ ∧ _); omega
  simp [openingFrame,openingBirth,outputBirthY,show r≠2*(3*k+2)-8 by omega,
    show r≠2*(3*k+2)-2 by omega,hy,hbirth,he]

theorem seam_flag_masks (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i<4)
    (p : Position) :
    let r := 3*k+2-1+i
    ((seamFrame k i).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((seamFrame k i).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  dsimp only
  have hmodel := seam_row_model k i hk hn (by omega)
  dsimp only at hmodel
  have hz : ((3*k+2-1+i:ℕ):ℤ)=3*(k:ℤ)+2-1+(i:ℤ) := by omega
  have hm y : geometricRow k (3*k+2-1+i) (false,y) ↔ seamRow k i (false,y) := by
    simpa only [geometricRow,hz] using hmodel (false,y)
  obtain h|h|h|h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  all_goals subst i
  · simp only [seamFrame,seamBirth,seamEnd]
    unfold canonicalBirthRank outputEndRank
    simp
  · have hcap := outer_bounds_of_model k (3*k+2-1+1) 0 (k+1) hk hn (by omega)
      (fun y => by simpa [seamRow] using hm y)
    have hy : outputBirthY k (3*k+2-1+1)=k+1 := by
      unfold outputBirthY
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact hcap.1
    simp only [seamFrame,seamBirth,seamEnd,hy]
    unfold canonicalBirthRank outputEndRank
    simp; omega
  · have hcap := outer_bounds_of_model k (3*k+2-1+2) 1 (k+2) hk hn (by omega)
      (fun y => by simpa [seamRow] using hm y)
    have hy : outputBirthY k (3*k+2-1+2)=k+2 := by
      unfold outputBirthY
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact hcap.1
    simp only [seamFrame,seamBirth,seamEnd,hy]
    unfold canonicalBirthRank outputEndRank
    simp; omega
  · have hcap := outer_bounds_of_model k (3*k+2-1+3) 1 (k+2) hk hn (by omega)
      (fun y => by simpa [seamRow] using hm y)
    simp only [seamFrame,seamBirth,seamEnd,hcap.2]
    unfold canonicalBirthRank outputEndRank
    simp; omega

theorem early_flag_masks (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i<6)
    (p : Position) :
    let r := 3*k+2+3+i
    ((earlyFrame k i).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((earlyFrame k i).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  let r := 3*k+2+3+i
  change ((earlyFrame k i).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((earlyFrame k i).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r))
  have hz : (r:ℤ)=3*(k:ℤ)+2+3+(i:ℤ) := by unfold r; omega
  have hlo : earlyOuterLow i≤earlyOuterHigh k i := by
    obtain h|h|h|h|h|h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    all_goals subst i; simp [earlyOuterLow,earlyOuterHigh]
  have hcap := outer_bounds_of_model k r (earlyOuterLow i) (earlyOuterHigh k i) hk hn hlo
    (fun y => by
      have hm := early_row_model k i hn (by omega) (false,y)
      dsimp only at hm
      unfold geometricRow
      rw [hz,hm]
      simp [earlyRow])
  have hy : outputBirthY k r=earlyOuterHigh k i := by
    have h₀ : r≠2*(3*k+2)-8 := by unfold r; omega
    have h₁ : r≠2*(3*k+2)-2 := by unfold r; omega
    simp [outputBirthY,h₀,h₁,hcap.1]
  have hb : canonicalBirthRank (3*k+2) r ↔ i%3≠2 := by unfold canonicalBirthRank r; omega
  have he : outputEndRank (3*k+2) r ↔ i%3≠0 := by unfold outputEndRank r; omega
  obtain h|h|h|h|h|h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  all_goals
    subst i
    simp [earlyFrame,earlyBirth,earlyEnd,seamBirth,hy,hcap.2,hb,he,earlyOuterHigh]

theorem regular_flag_masks (k j i : ℕ) (hj : 3≤j) (hj' : j+4≤k) (hi : i<3) (p : Position) :
    let r := 3*k+2+3*j+i
    ((regularFrame k j i).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((regularFrame k j i).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  let r := 3*k+2+3*j+i
  have h0 : r≠2*(3*k+2)-8 := by unfold r; omega
  have h1 : r≠2*(3*k+2)-2 := by unfold r; omega
  have hb : canonicalBirthRank (3*k+2) r ↔ i≠2 := by unfold canonicalBirthRank r; omega
  have he : outputEndRank (3*k+2) r ↔ i≠0 := by unfold outputEndRank r; omega
  have hz : (r:ℤ)=3*(k:ℤ)+2+3*(j:ℤ)+(i:ℤ) := by unfold r; omega
  have hrows := regular_row_formula (k:ℤ) (j:ℤ) (by omega) (by omega)
  dsimp only at hrows
  change _ ↔ _ at hb he
  change ((i=0 ∧ p=(false,k+1+2*j) ∨ i=1 ∧ p=(false,k+2+2*j)) ↔
    canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((i=1 ∧ p=(false,2*j) ∨ i=2 ∧ p=(false,2*j+1)) ↔
    outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r))
  obtain h|h|h : i=0 ∨ i=1 ∨ i=2 := by omega
  all_goals subst i
  · have hu := congrArg (fun b : (ℤ × ℤ) × (ℤ × ℤ) => b.1.2) hrows.1
    have hc : outputBirthY k r=k+1+2*j := by
      simp [outputBirthY,h0,h1,hz]
      change upperRow (3*(k:ℤ)+2) (3*(k:ℤ)+2+3*(j:ℤ)) 0=(k:ℤ)+1+2*(j:ℤ) at hu
      rw [hu]
      omega
    simp [hb,he,hc]
  · have hu := congrArg (fun b : (ℤ × ℤ) × (ℤ × ℤ) => b.1.2) hrows.2.1
    have hl := congrArg (fun b : (ℤ × ℤ) × (ℤ × ℤ) => b.1.1) hrows.2.1
    have hc : outputBirthY k r=k+2+2*j := by
      simp [outputBirthY,h0,h1,hz]
      rw [show upperRow (3*(k:ℤ)+2) (3*(k:ℤ)+2+3*(j:ℤ)+1) 0=k+2+2*(j:ℤ) from hu]
      omega
    have hd : outputEndY k r=2*j := by
      unfold outputEndY
      rw [hz]
      change (lowerRow (3*(k:ℤ)+2) (3*(k:ℤ)+2+3*(j:ℤ)+1) 0).toNat=2*j
      rw [show lowerRow (3*(k:ℤ)+2) (3*(k:ℤ)+2+3*(j:ℤ)+1) 0=2*(j:ℤ) from hl]
      omega
    simp [hb,he,hc,hd]
  · have hl := congrArg (fun b : (ℤ × ℤ) × (ℤ × ℤ) => b.1.1) hrows.2.2.1
    have hd : outputEndY k r=2*j+1 := by
      unfold outputEndY
      rw [hz]
      change (lowerRow (3*(k:ℤ)+2) (3*(k:ℤ)+2+3*(j:ℤ)+2) 0).toNat=2*j+1
      rw [show lowerRow (3*(k:ℤ)+2) (3*(k:ℤ)+2+3*(j:ℤ)+2) 0=2*(j:ℤ)+1 from hl]
      omega
    simp [hb,he,hd]

theorem suffix_flag_masks (k r : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hr : 2*(3*k+2)+1≤r) (ht : r≤3*(3*k+2)) (p : Position) (hp : p.2≤3*k+2) :
    ((suffixFrame k r).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((suffixFrame k r).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  let n := 3*k+2
  let j := 3*n-r
  have he : outputEndRank n r ↔ j%3=0 ∨ j%3=2 := by unfold outputEndRank j n; omega
  have hc : (j:ℤ)=3*(3*(k:ℤ)+2)-(r:ℤ) := by unfold j n; omega
  have hh := congrArg (fun b : (ℤ × ℤ) × (ℤ × ℤ) => b.1.2)
    (opening_row_bounds k j hk hn (by unfold j n; omega))
  change upperRow (3*(k:ℤ)+2) j 0=((j:ℤ)+1)/3 at hh
  have hy : outputEndY k r=n-(j+1)/3 := by
    unfold outputEndY lowerRow
    rw [←hc,hh]
    unfold n
    omega
  have hb : ¬canonicalBirthRank n r := by unfold canonicalBirthRank n; omega
  change (False ↔ canonicalBirthRank n r ∧ _) ∧ (closingEnd n j p ↔ outputEndRank n r ∧ _)
  constructor
  · simp [hb]
  · rcases p with ⟨b,y⟩
    simp [closingEnd,openingBirth,reflectPosition,hy,he]
    intro _ _
    omega

private theorem prefix_masks (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2+9)
    (p : Position) :
    ((prefixFrame k r).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((prefixFrame k r).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  unfold prefixFrame
  split
  · exact opening_flag_masks k r hk hn (by omega) p
  · split
    · let i := r-(3*k+2-1)
      have he : 3*k+2-1+i=r := by dsimp [i]; omega
      have h := seam_flag_masks k i hk hn (by dsimp [i]; omega) p
      dsimp only at h
      rwa [he] at h
    · let i := r-(3*k+2+3)
      have he : 3*k+2+3+i=r := by dsimp [i]; omega
      have h := early_flag_masks k i hk hn (by dsimp [i]; omega) p
      dsimp only at h
      rwa [he] at h

private theorem through_regular_masks (k r : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hr : r<terminalRank k 0) (p : Position) :
    ((throughRegularFrame k r).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((throughRegularFrame k r).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  unfold throughRegularFrame
  split
  · exact prefix_masks k r hk hn (by omega) p
  · let i := (r-(3*k+2))%3
    let j := (r-(3*k+2))/3
    have he : 3*k+2+3*j+i=r := by dsimp [i,j]; omega
    unfold terminalRank at hr
    have h := regular_flag_masks k j i (by dsimp [j]; omega) (by dsimp [j]; omega)
      (by dsimp [i]; omega) p
    dsimp only at h
    rwa [he] at h

/-- The exact global row flags, including the two changes in the birth
ordinate and the unchanged reflected end ordinate. -/
theorem linked_flag_masks (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r≤3*(3*k+2))
    (p : Position) (hp : p.2≤3*k+2) :
    ((linkedFrame k r).born p ↔ canonicalBirthRank (3*k+2) r ∧ p=(false,outputBirthY k r)) ∧
    ((linkedFrame k r).ended p ↔ outputEndRank (3*k+2) r ∧ p=(false,outputEndY k r)) := by
  unfold linkedFrame
  split
  · exact through_regular_masks k r hk hn (by omega) p
  · rename_i hlo
    split
    · rename_i hhi
      let i := r-terminalRank k 0
      have he : terminalRank k i=r := by dsimp [i]; unfold terminalRank at hlo ⊢; omega
      have hlt : i<12 := by dsimp [i]; unfold terminalRank at hlo hhi ⊢; omega
      have hb := terminal_born_iff k i hk hn hlt p
      have he' := terminal_ended_iff k i hk hn hlt p
      dsimp only at hb he'
      rw [he] at hb he'
      have hm : 3*k+2+2≤r ∧ r≤3*(3*k+2) ∧ (r-(3*k+2+2))%3≠1 ↔
          outputEndRank (3*k+2) r := by unfold outputEndRank; omega
      refine ⟨?_,?_⟩
      · simpa [canonicalBirthRank,terminalBirthOrdinate,outputBirthY,and_assoc] using hb
      · rw [he']
        have hk' : (lowerRow (↑(3*k+2):ℤ) (r:ℤ) 0).toNat=outputEndY k r := by
          unfold outputEndY
          push_cast
          rw [show (3*(k:ℤ)+1+1)=3*(k:ℤ)+2 by omega]
        simpa only [hk',and_assoc] using
          (and_congr hm (Iff.rfl : p=(false,outputEndY k r) ↔ _))
    · rename_i hh
      exact suffix_flag_masks k r hk hn (by unfold terminalRank at hh; omega) hr p hp

end ArmstrongInnerShell.Interface

end

section

-- RowEndpointCensus
namespace ArmstrongInnerShell.Interface.RowSchedule

variable {n top span : ℕ} (s : RowSchedule n top span)

/-- A triple is the first point of a path precisely when it lies in the
schedule and its position is marked as a birth. -/
theorem exists_first_point_iff (p : Triple) :
    (∃ b : s.Birth, s.point b 0=p) ↔ s.contains p ∧ s.born p.rank (position n p) := by
  constructor
  · rintro ⟨b,rfl⟩
    have hi : 0≤span := Nat.zero_le _
    refine ⟨s.point_mem b 0 hi,?_⟩
    obtain ⟨_,hr,hpos⟩ := s.point_spec b 0 hi
    simpa only [hr,hpos,Nat.add_zero] using (s.point_endpoints b).1
  · rintro ⟨hp,hborn⟩
    obtain ⟨b,i,hi,hpoint⟩ := s.point_complete p hp
    obtain ⟨_,hr,hpos⟩ := s.point_spec b i hi
    have hlabel := (s.slot_spec b i hi).2
    rw [hpoint] at hr hpos
    rw [←hr,←hpos,(s.birth _ _ hborn).2] at hlabel
    have hzero : i=0 := by omega
    exact ⟨b,hzero ▸ hpoint⟩

/-- A triple is the final point of a path precisely when it lies in the
schedule and its position is marked as an end. -/
theorem exists_last_point_iff (p : Triple) :
    (∃ b : s.Birth, s.point b span=p) ↔ s.contains p ∧ s.ended p.rank (position n p) := by
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨s.point_mem b span le_rfl,?_⟩
    obtain ⟨_,hr,hpos⟩ := s.point_spec b span le_rfl
    simpa only [hr,hpos] using (s.point_endpoints b).2
  · rintro ⟨hp,hend⟩
    obtain ⟨b,i,hi,hpoint⟩ := s.point_complete p hp
    obtain ⟨_,hr,hpos⟩ := s.point_spec b i hi
    have hlabel := (s.slot_spec b i hi).2
    rw [hpoint] at hr hpos
    rw [←hr,←hpos] at hlabel
    have hlast := s.end_rank _ _ hend
    have heq : i=span := by omega
    exact ⟨b,heq ▸ hpoint⟩

end ArmstrongInnerShell.Interface.RowSchedule

end

section

-- OutputPortPreservation
namespace ArmstrongInnerShell.Interface

private theorem nw (t : ℕ) : 3*(2*t)+2=shellWidth t := by unfold shellWidth; omega
private theorem nwi (t : ℕ) : 3*(↑(2*t):ℤ)+2=(shellWidth t:ℤ) := by unfold shellWidth; omega

private theorem fitted_rank_bound (n : ℕ) (p : Triple) (hp : fits n p) : p.rank≤3*n := by
  unfold fits at hp
  unfold Triple.rank
  omega

private theorem same_outer_key (n : ℕ) (p q : Triple) (hp : fits n p) (hq : fits n q)
    (dp : layer n p≤1) (dq : layer n q≤1) (hr : p.rank=q.rank)
    (hy : position n p=position n q) : p=q := by
  rw [←rowPoint_inverse n p hp dp,←rowPoint_inverse n q hq dq,hr,hy]

private structure OuterSpot (t : ℕ) (p : Triple) (r y : ℕ) : Prop where
  fit : fits (shellWidth t) p
  face : p.x=0
  rank : p.rank=r
  y_eq : p.y=y

private theorem outer_spot_key {t : ℕ} {q : Triple} {r y : ℕ}
    (hq : OuterSpot t q r y) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    p=q ↔ p.rank=r ∧ position (shellWidth t) p=(false,y) := by
  have hl : layer (shellWidth t) q=0 := by simp [layer,hq.face]
  have hk : position (shellWidth t) q=(false,y) := by simp [position,hl,hq.y_eq]
  constructor
  · rintro rfl
    exact ⟨hq.rank,hk⟩
  · rintro ⟨hr,hy⟩
    exact same_outer_key _ _ _ hp hq.fit hd (by omega) (hr.trans hq.rank.symm) (hy.trans hk.symm)

private theorem restored_key (t : ℕ) (ht : 5≤t) :
    OuterSpot t (restoredPoint t 0) (2*shellWidth t-8) (shellWidth t-4) := by
  constructor <;> simp only [restoredPoint,lowAttachment,oldRemoved,oldWidth,shellWidth,fits,Triple.rank] <;> omega

private theorem occupied_key (t : ℕ) (ht : 5≤t) :
    OuterSpot t (occupiedPoint t 0) (2*shellWidth t-8) (shellWidth t-5) := by
  constructor <;> simp only [occupiedPoint,lowAttachment,oldInserted,oldWidth,shellWidth,fits,Triple.rank] <;> omega

private theorem fresh_removed_key (t : ℕ) (ht : 5≤t) :
    OuterSpot t (freshRemoved (shellWidth t)) (2*shellWidth t-2) (shellWidth t-1) := by
  constructor <;> simp only [freshRemoved,shellWidth,fits,Triple.rank] <;> omega

private theorem fresh_inserted_key (t : ℕ) (ht : 5≤t) :
    OuterSpot t (freshInserted (shellWidth t)) (2*shellWidth t-2) (shellWidth t-2) := by
  constructor <;> simp only [freshInserted,shellWidth,fits,Triple.rank] <;> omega

private theorem swapped_key (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    residualSwappedStart t p ↔ canonicalBirthRank (shellWidth t) p.rank ∧
      position (shellWidth t) p=(false,outputBirthY (2*t) p.rank) := by
  have hg : 2*(shellWidth t)-8≠2*(shellWidth t)-2 := by unfold shellWidth; omega
  have hO := outer_spot_key (occupied_key t ht) p hp hd
  have hR := outer_spot_key (restored_key t ht) p hp hd
  have hF := outer_spot_key (fresh_removed_key t ht) p hp hd
  have hI := outer_spot_key (fresh_inserted_key t ht) p hp hd
  have hC := residual_start_key t ht p hp hd
  unfold residualSwappedStart
  simp only [ne_eq,hC,hO,hR,hF,hI]
  have hy' : outputBirthY (2*t) p.rank =
      if p.rank=2*shellWidth t-8 then shellWidth t-4
      else if p.rank=2*shellWidth t-2 then shellWidth t-2
      else (upperRow (shellWidth t) p.rank 0).toNat := by
    unfold outputBirthY
    dsimp only
    rw [nw,nwi]
  rw [hy']
  by_cases h₀ : p.rank=2*(shellWidth t)-8
  · have hr : canonicalBirthRank (shellWidth t) (2*(shellWidth t)-8) := by unfold shellWidth canonicalBirthRank; omega
    have hy : (upperRow (shellWidth t) (2*(shellWidth t)-8:ℕ) 0).toNat=(shellWidth t)-5 := by
      rw [upper_at_birth_rank t _ hr,inherited_count t ht]
      unfold shellWidth
      omega
    simp [h₀,hg,hy]
    exact ⟨fun h => ⟨hr,h.elim (fun h' => (h'.2 h'.1.2).elim) id⟩,fun h => Or.inr h.2⟩
  · by_cases h₁ : p.rank=2*(shellWidth t)-2
    · have hr : canonicalBirthRank (shellWidth t) (2*(shellWidth t)-2) := by unfold shellWidth canonicalBirthRank; omega
      have hy : (upperRow (shellWidth t) (2*(shellWidth t)-2:ℕ) 0).toNat=(shellWidth t)-1 := by
        rw [upper_at_birth_rank t _ hr,fresh_count t ht]
        unfold shellWidth
        omega
      simp [h₁,Ne.symm hg,hy]
      exact ⟨fun h => ⟨hr,h.elim (fun h' => (h'.2 h'.1.2).elim) id⟩,fun h => Or.inr h.2⟩
    · simp [h₀,h₁]

private theorem outer_old_swapped (t : ℕ) (p : Triple) (hx : p.x=0) :
    swappedLowAttachment t p ↔ inheritedSwappedStart t p := by
  constructor
  · rintro ⟨d,q,_,hq,he⟩
    have hd := congrArg Triple.x he
    change p.x=d at hd
    rw [hx] at hd
    subst d
    exact ⟨q,hq,he⟩
  · rintro ⟨q,hq,he⟩
    exact ⟨0,q,by decide,hq,he⟩

private theorem no_high_on_low_face (t : ℕ) (ht : 5≤t) (p : Triple) (hx : p.x=0) :
    ¬canonicalHighAttachment t p := by
  rintro ⟨d,q,_,hq,he⟩
  have hz := congrArg Triple.z he
  have hm := hq.1.2.2
  change shellWidth t-p.x=q.z+2 at hz
  unfold shellWidth at hz
  unfold oldWidth at hm
  omega

private theorem residual_swapped_fits (t : ℕ) (ht : 5≤t) (p : Triple)
    (h : residualSwappedStart t p) : fits (shellWidth t) p ∧ p.x=0 := by
  rcases h with ⟨h,_,_⟩|rfl|rfl
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨(restored_key t ht).fit,(restored_key t ht).face⟩
  · exact ⟨(fresh_inserted_key t ht).fit,(fresh_inserted_key t ht).face⟩

private theorem residual_swapped_shell (t : ℕ) (ht : 5≤t) (p : Triple)
    (h : residualSwappedStart t p) : literalShell t p := by
  obtain ⟨hp,hx⟩ := residual_swapped_fits t ht p h
  have hd : layer (shellWidth t) p=0 := by simp [layer,hx]
  refine ⟨hp,by omega,?_,no_high_on_low_face t ht p hx⟩
  rw [outer_old_swapped t p hx,inherited_swapped_split]
  rcases h with ⟨hr,ho,_⟩|h|h
  · rintro (⟨h,_⟩|h)
    · exact inherited_not_residual t ht p h hr
    · exact ho h
  · rintro (⟨_,h'⟩|h')
    · exact h' h
    · have he := congrArg Triple.y (h.symm.trans h')
      simp only [restoredPoint,occupiedPoint,oldRemoved,oldInserted,oldWidth,lowAttachment] at he
      omega
  · rintro (⟨hi,_⟩|h')
    · have hc := (inherited_start_cutoff t ht p hp hx).mp hi
      have hr := (fresh_inserted_key t ht).rank
      rw [h,hr,fresh_count t ht] at hc
      unfold freshInserted shellWidth at hc
      dsimp only at hc
      omega
    · have he := congrArg Triple.rank (h.symm.trans h')
      rw [(fresh_inserted_key t ht).rank,(occupied_key t ht).rank] at he
      unfold shellWidth at he
      omega

private abbrev sched (t : ℕ) (ht : 5≤t) := analyticSchedule (2*t) (by omega) (by omega)

theorem shell_start_points (t : ℕ) (ht : 5≤t) (p : Triple) :
    (∃ b : (sched t ht).Birth, (sched t ht).point b 0=p) ↔ residualSwappedStart t p := by
  rw [(sched t ht).exists_first_point_iff]
  change ((sched t ht).contains p ∧ (linkedFrame (2*t) p.rank).born (position (3*(2*t)+2) p)) ↔ _
  have he : (sched t ht).contains p ↔ literalShell t p :=
    (analytic_shell_iff (2*t) (by omega) (by omega) p).trans (literal_analytic_shell t ht p).symm
  rw [he,nw]
  have hkey (h : literalShell t p) :=
    (linked_flag_masks (2*t) p.rank (by omega) (by omega)
      (by rw [nw]; exact fitted_rank_bound _ p h.1) (position (shellWidth t) p)
      (by rw [nw]; exact le_trans h.1.2.1 h.1.2.2)).1
  constructor
  · rintro ⟨h,hb⟩
    have hm := (hkey h).mp hb
    rw [nw] at hm
    exact (swapped_key t ht p h.1 h.2.1).mpr hm
  · intro h
    have hs := residual_swapped_shell t ht p h
    refine ⟨hs,(hkey hs).mpr ?_⟩
    rw [nw]
    exact (swapped_key t ht p hs.1 hs.2.1).mp h

private theorem reflect_data (n : ℕ) (p : Triple) (hp : fits n p) :
    fits n (reflected n p) ∧ (reflected n p).rank=3*n-p.rank ∧
      layer n (reflected n p)=layer n p ∧ reflected n (reflected n p)=p := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [fits,reflected] at hp ⊢
    omega
  · unfold fits at hp
    simp only [Triple.rank,reflected]
    omega
  · unfold layer
    simp only [reflected]
    rw [show n-(n-p.x)=p.x by unfold fits at hp; omega,min_comm]
  · rcases p with ⟨x,y,z⟩
    simp only [fits,reflected,Triple.mk.injEq] at hp ⊢
    omega

private theorem reflected_residual_key (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    residualStart t (reflected (shellWidth t) p) ↔ outputEndRank (shellWidth t) p.rank ∧
      position (shellWidth t) p=(false,outputEndY (2*t) p.rank) := by
  let q := reflected (shellWidth t) p
  obtain ⟨hq,hr,hl,_⟩ := reflect_data (shellWidth t) p hp
  change q.rank=3*(shellWidth t)-p.rank at hr
  change layer (shellWidth t) q=layer (shellWidth t) p at hl
  have hpz := hp.2.2
  have hpzy := hp.2.1
  have ht' := fitted_rank_bound (shellWidth t) p hp
  rw [residual_start_key t ht q hq (by rw [hl]; exact hd)]
  change (canonicalBirthRank (shellWidth t) q.rank ∧ position (shellWidth t) q=(false,(upperRow (shellWidth t) q.rank 0).toNat)) ↔
    outputEndRank (shellWidth t) p.rank ∧ position (shellWidth t) p=(false,outputEndY (2*t) p.rank)
  have hm : canonicalBirthRank (shellWidth t) q.rank ↔ outputEndRank (shellWidth t) p.rank := by
    rw [hr]
    unfold canonicalBirthRank outputEndRank shellWidth at *
    omega
  rw [hm]
  by_cases he : outputEndRank (shellWidth t) p.rank
  · have hy0 := birth_upper_nonneg t q.rank ht (hm.mpr he)
    have hy1 : upperRow (shellWidth t) q.rank 0≤((shellWidth t):ℤ) := by
      rw [upper_at_birth_rank t _ (hm.mpr he)]
      have hc := oldPortCount_nonneg (t:ℤ) q.rank 0 (by omega)
      have h := (hm.mpr he).1
      have he : (shellWidth t:ℤ)=6*(t:ℤ)+2 := by simp [shellWidth]
      rw [he]
      omega
    have hlower : outputEndY (2*t) p.rank=(shellWidth t)-(upperRow (shellWidth t) q.rank 0).toNat := by
      unfold outputEndY lowerRow
      rw [nwi]
      rw [show 3*((shellWidth t):ℤ)-(p.rank:ℤ)=(q.rank:ℤ) by omega]
      have hcast := Int.toNat_of_nonneg hy0
      omega
    have hqY : q.y=(shellWidth t)-p.y := rfl
    rw [hlower]
    constructor
    · rintro ⟨hb,hs⟩
      unfold position at hs ⊢
      rw [hl,hqY] at hs
      simp only [Prod.mk.injEq] at hs
      exact ⟨hb,Prod.ext hs.1 (by omega)⟩
    · rintro ⟨hb,hs⟩
      unfold position at hs ⊢
      rw [hl,hqY]
      simp only [Prod.mk.injEq] at hs
      exact ⟨hb,Prod.ext hs.1 (by omega)⟩
  · exact ⟨fun h => (he h.1).elim,fun h => (he h.1).elim⟩

private theorem reflected_residual_shell (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (h : residualStart t (reflected (shellWidth t) p)) :
    literalShell t p := by
  have hz : p.z=shellWidth t := by
    have he := h.2.1
    change shellWidth t-p.z=0 at he
    have := hp.2.2
    omega
  have hd : layer (shellWidth t) p=0 := by simp [layer,hz]
  refine ⟨hp,by omega,?_,?_⟩
  · rintro ⟨d,q,_,hq,he⟩
    change oldCanonicalStart t q ∧ q≠oldRemoved t ∨ q=oldInserted t at hq
    have hqf : fits (oldWidth t) q := by
      rcases hq with ⟨hq,_⟩|rfl
      · exact hq.1
      · unfold fits oldInserted oldWidth
        dsimp only
        omega
    have h' := congrArg Triple.z he
    change p.z=q.z+2 at h'
    unfold fits oldWidth at hqf
    unfold shellWidth at hz
    omega
  · rintro ⟨d,q,_,hq,he⟩
    have h' := congrArg Triple.x he
    change (reflected (shellWidth t) p).x=d at h'
    rw [h.2.1] at h'
    subst d
    exact inherited_not_residual t ht _ ⟨q,hq,he⟩ h

theorem shell_end_points (t : ℕ) (ht : 5≤t) (p : Triple) :
    (∃ b : (sched t ht).Birth, (sched t ht).point b (shellWidth t+2)=p) ↔
      fits (shellWidth t) p ∧ residualStart t (reflected (shellWidth t) p) := by
  have hw : shellWidth t+2=3*(2*t)+2+2 := by unfold shellWidth; omega
  rw [hw,(sched t ht).exists_last_point_iff]
  change ((sched t ht).contains p ∧ (linkedFrame (2*t) p.rank).ended (position (3*(2*t)+2) p)) ↔ _
  have he : (sched t ht).contains p ↔ literalShell t p :=
    (analytic_shell_iff (2*t) (by omega) (by omega) p).trans (literal_analytic_shell t ht p).symm
  rw [he,nw]
  have hkey (h : literalShell t p) :=
    (linked_flag_masks (2*t) p.rank (by omega) (by omega)
      (by rw [nw]; exact fitted_rank_bound _ p h.1) (position (shellWidth t) p)
      (by rw [nw]; exact le_trans h.1.2.1 h.1.2.2)).2
  constructor
  · rintro ⟨h,he⟩
    have hm := (hkey h).mp he
    rw [nw] at hm
    exact ⟨h.1,(reflected_residual_key t ht p h.1 h.2.1).mpr hm⟩
  · rintro ⟨hp,h⟩
    have hs := reflected_residual_shell t ht p hp h
    refine ⟨hs,(hkey hs).mpr ?_⟩
    rw [nw]
    exact (reflected_residual_key t ht p hp hs.2.1).mp h

theorem extendTwoLayer_starts {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (ports : OldPortPrescription old) (p : Triple) :
    (∃ j, (extendTwoLayer old ht ports).atPoint j 0=p) ↔ newSwappedStart t p := by
  rw [target_swapped_split t ht]
  constructor
  · rintro ⟨j,h⟩
    rcases j with j|b
    · exact Or.inl ⟨old.atPoint j 0,(ports.starts _).mpr ⟨j,rfl⟩,h.symm⟩
    · exact Or.inr ((shell_start_points t ht p).mp ⟨b,h⟩)
  · rintro (⟨q,hq,he⟩|h)
    · obtain ⟨j,hj⟩ := (ports.starts q).mp hq
      refine ⟨Sum.inl j,?_⟩
      change lowAttachment 0 (old.atPoint j 0)=p
      rw [hj,←he]
    · obtain ⟨b,hb⟩ := (shell_start_points t ht p).mpr h
      exact ⟨Sum.inr b,hb⟩

private theorem stretch_last {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (j : I) :
    reflected (shellWidth t) (stretchedPoint old j (shellWidth t+2)) =
        lowAttachment 0 (reflected (oldWidth t) (old.atPoint j (oldWidth t+2))) := by
  have hw : shellWidth t=oldWidth t+4 := by unfold shellWidth oldWidth; omega
  rw [stretchedPoint,ite_eq_right (by omega),ite_eq_right (by omega),
    show oldWidth t+6-(shellWidth t+2)=0 by omega]
  have hf := old.valid j (oldWidth t+2) (by omega)
  unfold fits at hf
  simp only [reflected,highAttachment,lowAttachment,Triple.mk.injEq]
  omega

theorem extendTwoLayer_ends {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (ports : OldPortPrescription old) (p : Triple) :
    (∃ j, (extendTwoLayer old ht ports).atPoint j (shellWidth t+2)=p) ↔
      fits (shellWidth t) p ∧ newCanonicalStart t (reflected (shellWidth t) p) := by
  rw [canonical_start_split t ht]
  constructor
  · rintro ⟨j,h⟩
    rcases j with j|b
    · change stretchedPoint old j (shellWidth t+2)=p at h
      have hf := stretched_valid old ht j (shellWidth t+2) (by omega)
      rw [h] at hf
      have hh := stretch_last old ht j
      rw [h] at hh
      exact ⟨hf,Or.inl ⟨_,(ports.ends _).mpr ⟨j,rfl⟩,hh⟩⟩
    · have h' := (shell_end_points t ht p).mp ⟨b,h⟩
      exact ⟨h'.1,Or.inr h'.2⟩
  · rintro ⟨hp,(⟨q,hq,he⟩|h)⟩
    · obtain ⟨j,hj⟩ := (ports.ends q).mp hq
      refine ⟨Sum.inl j,?_⟩
      change stretchedPoint old j (shellWidth t+2)=p
      have hh := stretch_last old ht j
      rw [hj,←he] at hh
      have hf := stretched_valid old ht j (shellWidth t+2) (by omega)
      have hh' := congrArg (reflected (shellWidth t)) hh
      rwa [(reflect_data _ _ hf).2.2.2,(reflect_data _ p hp).2.2.2] at hh'
    · obtain ⟨b,hb⟩ := (shell_end_points t ht p).mpr ⟨hp,h⟩
      exact ⟨Sum.inr b,hb⟩

end ArmstrongInnerShell.Interface

end

section

-- OneLayerCoefficient
namespace ArmstrongInnerShell.Interface

private theorem unrestricted_difference_two (s : ℤ) :
    unrestricted s - unrestricted (s-2) =
      if 0≤s ∧ s%3=0 then 1 else 0 := by
  have h : s%6=0 ∨ s%6=1 ∨ s%6=2 ∨ s%6=3 ∨ s%6=4 ∨ s%6=5 := by omega
  unfold unrestricted
  rcases h with h|h|h|h|h|h <;>
    (repeat' split) <;> omega

private theorem shifted_next_count (t r : ℕ) (ht : 1≤t) :
    nextStartNumeratorCount (6*(t:ℤ)+2) ((r:ℤ)-2) =
      if 2≤r then ((openingStartPairs (2*t) (r-2)).card:ℤ) else 0 := by
  split
  · rename_i hr
    have he : ((r-2:ℕ):ℤ)=(r:ℤ)-2 := by omega
    rw [←he, next_count_eq_pair_card t (r-2) ht]
  · rename_i hr
    unfold nextStartNumeratorCount unrestricted
    repeat' split
    all_goals omega

/-- The target coefficient at width `6*t+4` exceeds the translated input
coefficient by one at each multiple of three below `2*(6*t+4)+1`. -/
theorem one_layer_residual_start_pair_count (t r : ℕ) (ht : 1≤t) :
    ((oldStartPairs ((t:ℤ)+1) r).card:ℤ) -
      (if 2≤r then ((openingStartPairs (2*t) (r-2)).card:ℤ) else 0) =
    if r<2*(6*t+4)+1 ∧ r%3=0 then 1 else 0 := by
  have ho := old_count_eq_pair_card ((t:ℤ)+1) ((r:ℤ)+4) 0 (by omega)
  simp only [Int.sub_zero, Int.add_sub_cancel] at ho
  rw [←ho, ←shifted_next_count t r ht]
  let n : ℤ := 6*(t:ℤ)+4
  have hwidth : 6*((t:ℤ)+1)+2=n+4 := by dsimp [n]; omega
  have hsource : 6*(t:ℤ)+2=n-2 := by dsimp [n]; omega
  rw [hwidth, hsource]
  unfold oldPortCount nextStartNumeratorCount
  simp only [Int.sub_zero, Int.add_sub_cancel]
  have h₁ : (r:ℤ)+4-(n+4)-2=(r:ℤ)-2-(n-2)-2 := by omega
  have h₂ : (r:ℤ)+4-(n+4)-1=(r:ℤ)-2-(n-2)-1 := by omega
  have h₃ : (r:ℤ)+4-2*(n+4)+1=(r:ℤ)-(2*n+1)-2 := by omega
  have h₄ : (r:ℤ)-2-2*(n-2)-3=(r:ℤ)-(2*n+1) := by omega
  rw [h₁,h₂,h₃,h₄]
  rw [show
      unrestricted (r:ℤ) - unrestricted ((r:ℤ)-2-(n-2)-2) -
        unrestricted ((r:ℤ)-2-(n-2)-1) + unrestricted ((r:ℤ)-(2*n+1)-2) -
        (unrestricted ((r:ℤ)-2) - unrestricted ((r:ℤ)-2-(n-2)-1) -
          unrestricted ((r:ℤ)-2-(n-2)-2) + unrestricted ((r:ℤ)-(2*n+1))) =
      (unrestricted (r:ℤ)-unrestricted ((r:ℤ)-2)) -
        (unrestricted ((r:ℤ)-(2*n+1))-unrestricted ((r:ℤ)-(2*n+1)-2)) by omega]
  rw [unrestricted_difference_two, unrestricted_difference_two]
  have hmod : ((r:ℤ)-(2*n+1))%3=(r:ℤ)%3 := by dsimp [n]; omega
  rw [hmod]
  dsimp [n]
  repeat' split
  all_goals omega

end ArmstrongInnerShell.Interface

end

section

-- OneLayerPortCount
namespace ArmstrongInnerShell.Interface

theorem one_layer_residual_port_count (t r : ℕ) (ht : 1≤t) :
    ((oldStartPairs ((t:ℤ)+1) r).card:ℤ) - portCount t r =
      if r<2*(6*t+4)+1 ∧ r%3=0 then 1 else 0 := by
  have he : portCount t r =
      if 2≤r then (openingStartPairs (2*t) (r-2)).card else 0 := by
    split
    · rename_i hr
      have h : r-2+2=r := by omega
      rw [←one_layer_input_port_count t (r-2) ht, h]
    · rename_i hr
      have h : r=0 ∨ r=1 := by omega
      rcases h with h|h <;> subst r <;> simp [portCount]
  have hc : (portCount t r : ℤ) =
      if 2≤r then ((openingStartPairs (2*t) (r-2)).card:ℤ) else 0 := by
    by_cases hr : 2≤r <;> simp [hr, he]
  rw [hc]
  exact one_layer_residual_start_pair_count t r ht

end ArmstrongInnerShell.Interface

end

section

-- OneLayerInputSwap
namespace ArmstrongInnerShell.Interface

theorem one_layer_input_swap_iff (t : ℕ) (ht : 1≤t) (p : Triple) :
    swappedStart t (2*t) p ↔ newSwappedStart t p := by
  have hstart : squareStart t (2*t) = freshRemoved (shellWidth t) := by
    simp only [squareStart, freshRemoved, shellWidth, Triple.mk.injEq, true_and]
    constructor <;> omega
  have hdetour : squareDetour t (2*t) = freshInserted (shellWidth t) := by
    simp only [squareDetour, freshInserted, shellWidth, Triple.mk.injEq, true_and]
    constructor <;> omega
  rw [swappedStart, newSwappedStart, hstart, hdetour, one_layer_input_start_iff t ht]

theorem one_layer_input_end_iff (t : ℕ) (ht : 1≤t) (p : Triple) :
    prescribedEnd t p ↔
      fits (shellWidth t) p ∧ newCanonicalStart t (reflected (shellWidth t) p) := by
  have hw : width t-2=shellWidth t := by
    unfold width shellWidth
    omega
  rw [prescribedEnd, hw, one_layer_input_start_iff t ht]

end ArmstrongInnerShell.Interface

end

section

-- CarriedOneLayer
namespace ArmstrongInnerShell.Interface

private theorem input_width (t : ℕ) : width t-2=shellWidth t := by unfold width shellWidth; omega

private theorem target_width (t : ℕ) : oldWidth (t+1)=width t := by unfold oldWidth width; omega

private theorem one_layer_bound (t : ℕ) : 2*width t-2=3*(ribbonCount t-1) := by
  unfold width ribbonCount
  omega

abbrev oneLayerBirthRank (t r : ℕ) : Prop := r<2*width t+1 ∧ r%3=0

private theorem shell_start_member (t : ℕ) (j : Fin (ribbonCount t)) :
    fits (width t) (tripleAt t j 0) := by
  have h := tripleAt_mem t j 0 j.isLt (by omega)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem shell_end_member (t : ℕ) (j : Fin (ribbonCount t)) :
    fits (width t) (tripleAt t j (width t+2)) := by
  have h := tripleAt_mem t j (width t+2) j.isLt (by omega)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem one_layer_shell_start_key (t : ℕ) (j : Fin (ribbonCount t)) :
    (tripleAt t j 0).rank=3*j ∧ (tripleAt t j 0).x=0 ∧
      (tripleAt t j 0).y=upperShell t (3*j) := by
  refine ⟨by simpa only [Nat.add_zero] using tripleAt_rank t j 0 j.isLt (by omega),
    (tripleAt_ends t j j.isLt).1,?_⟩
  have h : 3*(j:ℕ)/3=j := by omega
  have h' : (j:ℕ)≤ribbonCount t-1 := by have := j.isLt; omega
  simp [tripleAt,upperShell,h,min_eq_right h',Nat.add_comm]

theorem one_layer_shell_starts_iff (t : ℕ) (p : Triple) :
    (∃ j : Fin (ribbonCount t), tripleAt t j 0=p) ↔
      fits (width t) p ∧ p.x=0 ∧ oneLayerBirthRank t p.rank ∧ p.y=upperShell t p.rank := by
  have hR (r : ℕ) : oneLayerBirthRank t r ↔ r%3=0 ∧ r/3<ribbonCount t := by
    change (r<2*(6*t+4)+1 ∧ r%3=0) ↔ r%3=0 ∧ r/3<4*t+3
    omega
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨hr,hx,hy⟩ := one_layer_shell_start_key t j
    refine ⟨shell_start_member t j,hx,?_,by rw [hr]; exact hy⟩
    rw [hR,hr]
    have := j.isLt
    constructor
    · omega
    · simp
  · rintro ⟨_,hx,hr,hy⟩
    obtain ⟨hmod,hj⟩ := (hR p.rank).mp hr
    let j : Fin (ribbonCount t) := ⟨p.rank/3,hj⟩
    obtain ⟨hr',hx',hy'⟩ := one_layer_shell_start_key t j
    have he : 3*(j:ℕ)=p.rank := by dsimp [j]; omega
    rw [he] at hr' hy'
    refine ⟨j,?_⟩
    rcases p with ⟨x,y,z⟩
    cases hq : tripleAt t j 0 with
    | mk a b c =>
      rw [hq] at hr' hx' hy'
      simp only [Triple.rank,Triple.mk.injEq] at hr' hx' hy' hx hy ⊢
      omega

private theorem low_face_upper (t : ℕ) (p : Triple) (hp : fits (width t) p) (hx : p.x=0) :
    inShell t p ↔ p.y≤upperShell t p.rank := by
  constructor
  · intro h
    exact h.2.2.2.2.2
  · intro h
    exact ⟨hp.1,hp.2.1,hp.2.2,Or.inl hx,lowerShell_le_of_low t p hp hx,h⟩

private theorem low_face_upper_cap (t : ℕ) (p : Triple) (hp : fits (width t) p) (hx : p.x=0) :
    upperShell t p.rank=p.rank/2-portCount t p.rank := by
  have h : p.rank/2≤width t := by
    unfold Triple.rank
    have := hp.2.1
    have := hp.2.2
    omega
  rw [upperShell_eq,min_eq_right h]

private theorem corner_below_upper (t : ℕ) (p : Triple) (hp : fits (width t) p)
    (hx : p.x=0) (hz : p.z=width t) : p.y≤upperShell t p.rank := by
  have hr : p.rank=p.y+width t := by simp [Triple.rank,hx,hz]
  have hy : p.y≤width t := by have := hp.2.1; omega
  have hb := one_layer_bound t
  unfold upperShell offset
  split
  · rename_i h
    have hh : p.rank/3≤ribbonCount t-1 := by omega
    rw [min_eq_right hh]
    omega
  · rename_i h
    have hh : ribbonCount t-1≤p.rank/3 := by omega
    have hc : p.rank/2≤width t := by omega
    rw [min_eq_left hh,min_eq_right hc]
    have h' : ribbonCount t-1≤p.rank/2 := by omega
    omega

private theorem portCount_le_half (t r : ℕ) : portCount t r≤r/2 := by
  simp only [portCount,Nat.min_def]
  split <;> omega

theorem one_layer_low_iff (t : ℕ) (p : Triple) (hp : fits (width t) p) (hx : p.x=0) :
    (∃ q, prescribedStart t q ∧ low q=p) ↔ p.rank/2<p.y+portCount t p.rank := by
  have hu := low_face_upper_cap t p hp hx
  have h := (portCount_le_half t p.rank)
  by_cases hz : p.z<width t
  · rw [←low_hole_iff t p hp hx hz,low_face_upper t p hp hx,hu]
    omega
  · have he : p.z=width t := by have := hp.2.2; omega
    have hy := corner_below_upper t p hp hx he
    rw [hu] at hy
    constructor
    · rintro ⟨q,hq,he'⟩
      have hqz := hq.1.2.2
      have hfit : 2≤width t := by unfold width; omega
      have hn := congrArg Triple.z he'
      change q.z+1=p.z at hn
      omega
    · omega

private theorem low_fits (t : ℕ) (q : Triple) (hq : fits (width t-2) q) :
    fits (width t) (low q) := by
  have hw : 2≤width t := by unfold width; omega
  simp only [fits,low] at hq ⊢
  omega

private theorem low_injective_face (p q : Triple) (hx : p.x=0) (hy : q.x=0) (h : low p=low q) :
    p=q := by
  cases p
  cases q
  simp only [low,Triple.mk.injEq] at h ⊢
  dsimp only at hx hy
  omega

theorem one_layer_canonical_split (t : ℕ)
    (hcount : ∀ r : ℕ, ((oldStartPairs (t+1:ℕ) r).card:ℤ)-(portCount t r:ℤ)=
      if oneLayerBirthRank t r then 1 else 0) (p : Triple) :
    oldCanonicalStart (t+1) p ↔
      (∃ q, prescribedStart t q ∧ low q=p) ∨
      (∃ j : Fin (ribbonCount t), tripleAt t j 0=p) := by
  rw [one_layer_shell_starts_iff]
  unfold oldCanonicalStart
  rw [target_width]
  by_cases hp : fits (width t) p ∧ p.x=0
  · rw [one_layer_low_iff t p hp.1 hp.2]
    simp only [hp.1,hp.2,true_and]
    have hh := hcount p.rank
    have hu := low_face_upper_cap t p hp.1 hp.2
    have hc := portCount_le_half t p.rank
    rw [hu]
    by_cases hr : oneLayerBirthRank t p.rank
    · rw [ite_eq_left hr] at hh
      omega
    · rw [ite_eq_right hr] at hh
      omega
  · constructor
    · intro h
      exact (hp ⟨h.1,h.2.1⟩).elim
    · rintro (⟨q,hq,rfl⟩|h)
      · exact (hp ⟨low_fits t q hq.1,rfl⟩).elim
      · exact (hp ⟨h.1,h.2.1⟩).elim

private theorem reflected_rank_local (n : ℕ) (p : Triple) (hp : fits n p) :
    (reflected n p).rank=3*n-p.rank := by
  unfold fits at hp
  simp only [reflected,Triple.rank]
  omega

theorem one_layer_shell_end_reflect (t : ℕ) (j : Fin (ribbonCount t)) :
    reflected (width t) (tripleAt t j (width t+2)) =
      tripleAt t (ribbonCount t-1-j) 0 := by
  have hj' : (ribbonCount t-1-(j:ℕ))<ribbonCount t := by
    have := j.isLt
    omega
  let b : Fin (ribbonCount t) := ⟨ribbonCount t-1-j,hj'⟩
  let p := tripleAt t j (width t+2)
  let q := tripleAt t b 0
  change reflected (width t) p=q
  have hp : fits (width t) p := shell_end_member t j
  have hpr : p.rank=3*(j:ℕ)+(width t+2) := tripleAt_rank t j _ j.isLt (by omega)
  have hpz : p.z=width t := (tripleAt_ends t j j.isLt).2
  have hpy : p.y=lowerShell t p.rank := by
    rw [hpr]
    unfold p tripleAt lowerShell
    dsimp only
    have h : (3*(j:ℕ)+(width t+2)-width t)/3=j := by omega
    rw [h,Nat.add_comm]
  obtain ⟨hqr,hqx,hqy⟩ := one_layer_shell_start_key t b
  change q.rank=3*(b:ℕ) at hqr
  change q.x=0 at hqx
  change q.y=upperShell t (3*(b:ℕ)) at hqy
  have hr : 3*width t-p.rank=q.rank := by
    rw [hpr,hqr]
    have h := one_layer_bound t
    have h' := j.isLt
    dsimp [b]
    omega
  have hyy : width t-p.y=q.y := by
    have H := shell_bounds_reflect t p.rank (by
      unfold fits at hp
      unfold Triple.rank
      omega)
    rw [hr,hqr,←hpy,←hqy] at H
    omega
  have hrr := (reflected_rank_local _ p hp).trans hr
  have hrx : (reflected (width t) p).x=q.x := by simp [reflected,hpz,hqx]
  have hry : (reflected (width t) p).y=q.y := hyy
  cases h₀ : reflected (width t) p with
  | mk x y z =>
    cases h₁ : q with
    | mk a c d =>
      rw [h₀,h₁] at hrr hrx hry
      simp only [Triple.rank,Triple.mk.injEq] at hrr hrx hry ⊢
      omega

theorem one_layer_shell_ends_iff (t : ℕ) (p : Triple) :
    (∃ j : Fin (ribbonCount t), reflected (width t) (tripleAt t j (width t+2))=p) ↔
      (∃ j : Fin (ribbonCount t), tripleAt t j 0=p) := by
  have h (j : Fin (ribbonCount t)) : ribbonCount t-1-(j:ℕ)<ribbonCount t := by
    have := j.isLt
    omega
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨⟨_,h j⟩,(one_layer_shell_end_reflect t j).symm.trans hj⟩
  · rintro ⟨j,hj⟩
    let i : Fin (ribbonCount t) := ⟨_,h j⟩
    have hEq : ribbonCount t-1-(i:ℕ)=j := by
      have := j.isLt
      dsimp [i]
      omega
    exact ⟨i,by rw [one_layer_shell_end_reflect,hEq,hj]⟩

private theorem carried_low_swap (t : ℕ) (p : Triple) :
    (∃ q, swappedStart t (2*t) q ∧ low q=p) ↔
      ((∃ q, prescribedStart t q ∧ low q=p) ∧ p≠oldRemoved (t+1)) ∨
        p=oldInserted (t+1) := by
  have h₁ : low (squareStart t (2*t))=oldRemoved (t+1) := by
    rw [(late_swap_points t).2.2.1]
    simp [oldRemoved,target_width]
  have h₂ : low (squareDetour t (2*t))=oldInserted (t+1) := by
    rw [(late_swap_points t).2.2.2]
    simp [oldInserted,target_width]
  constructor
  · rintro ⟨q,(⟨hs,hn⟩|rfl),he⟩
    · refine Or.inl ⟨⟨q,hs,he⟩,?_⟩
      intro hh
      have heq := low_injective_face q (squareStart t (2*t)) hs.2.1 rfl
        (he.trans (hh.trans h₁.symm))
      exact hn heq
    · exact Or.inr (he.symm.trans h₂)
  · rintro (⟨⟨q,hq,he⟩,hn⟩|he)
    · refine ⟨q,Or.inl ⟨hq,?_⟩,he⟩
      rintro rfl
      exact hn (he.symm.trans h₁)
    · exact ⟨squareDetour t (2*t),Or.inr rfl,h₂.trans he.symm⟩

theorem carried_start_split (t : ℕ) (ht : 1≤t) (p : Triple) :
    oldSwappedStart (t+1) p ↔
      (∃ q, swappedStart t (2*t) q ∧ low q=p) ∨
      (∃ j : Fin (ribbonCount t), tripleAt t j 0=p) := by
  unfold oldSwappedStart
  rw [carried_low_swap,one_layer_canonical_split t (fun r => one_layer_residual_port_count t r ht)]
  have hN : p=oldRemoved (t+1) → ¬(∃ j : Fin (ribbonCount t), tripleAt t j 0=p) := by
    rintro rfl ⟨j,h⟩
    have he := (one_layer_shell_start_key t j).1
    rw [h] at he
    simp only [oldRemoved,oldWidth,Triple.rank] at he
    omega
  constructor
  · rintro (⟨h,hn⟩|hi)
    rcases h with h|h
    · exact Or.inl (Or.inl ⟨h,hn⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr hi)
  · rintro ((⟨h,hn⟩|hi)|h)
    · exact Or.inl ⟨Or.inl h,hn⟩
    · exact Or.inr hi
    · exact Or.inl ⟨Or.inr h,fun he => hN he h⟩

private theorem reflected_high_local (t : ℕ) (q : Triple) (hq : fits (width t-2) q) :
    reflected (width t) (high (width t) q)=low (reflected (width t-2) q) := by
  have hw : 2≤width t := by unfold width; omega
  unfold fits at hq
  simp only [reflected,high,low,Nat.sub_self,Triple.mk.injEq,true_and]
  omega

/-- Transport across equal dimensions without changing any endpoint. -/
private def resizeCover {n l n' l' : ℕ} {I : Type} (C : RibbonCover n l I)
    (hw : n=n') (hl : l=l') : RibbonCover n' l' I where
  atPoint := C.atPoint
  valid := by intro j i hi; subst n'; subst l'; exact C.valid j i hi
  step := by intro j i hi; subst l'; exact C.step j i hi
  unique := by intro j k i b hi hb h; subst l'; exact C.unique hi hb h
  complete := by intro p hp; subst n'; subst l'; exact C.complete p hp

/-- Exact endpoint prescription carried by the width-`6t+2` output. -/
structure FreshPortPrescription {t : ℕ} {I : Type}
    (C : RibbonCover (shellWidth t) (shellWidth t+3) I) : Prop where
  starts : ∀ p, newSwappedStart t p ↔ ∃ j, C.atPoint j 0=p
  ends : ∀ p, (fits (shellWidth t) p ∧ newCanonicalStart t (reflected (shellWidth t) p)) ↔
    ∃ j, C.atPoint j (shellWidth t+2)=p

theorem two_layer_fresh_ports {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (ports : OldPortPrescription old) :
    FreshPortPrescription (extendTwoLayer old ht ports) :=
  ⟨fun p => (extendTwoLayer_starts old ht ports p).symm,
    fun p => (extendTwoLayer_ends old ht ports p).symm⟩

/-- The late square carries both prescribed endpoint sets into the
hypothesis used by the next two-layer step. -/
theorem carried_one_layer {t : ℕ} {I : Type} (C : RibbonCover (shellWidth t) (shellWidth t+3) I)
    (ht : 1≤t) (ports : FreshPortPrescription C) :
    ∃ D : RibbonCover (oldWidth (t+1)) (oldWidth (t+1)+3) (I ⊕ Fin (ribbonCount t)),
      OldPortPrescription D := by
  have hw : shellWidth t=width t-2 := (input_width t).symm
  have hl : shellWidth t+3=width t+1 := by unfold shellWidth width; omega
  let old := resizeCover C hw hl
  have hs : ∀ p, swappedStart t (2*t) p ↔ ∃ j, old.atPoint j 0=p :=
    fun p => (one_layer_input_swap_iff t ht p).trans (ports.starts p)
  have he : ∀ p, prescribedEnd t p ↔ ∃ j, old.atPoint j (width t)=p := by
    intro p
    rw [one_layer_input_end_iff t ht,ports.ends]
    have hn : width t=shellWidth t+2 := by unfold width shellWidth; omega
    change (∃ j, C.atPoint j (shellWidth t+2)=p) ↔ (∃ j, C.atPoint j (width t)=p)
    rw [hn]
  obtain ⟨D,hlo,hhi⟩ := extend_swapped_start t (2*t) (by omega) old hs he
  have hwidth : width t=oldWidth (t+1) := (target_width t).symm
  refine ⟨resizeCover D hwidth (congrArg (fun u => u+3) hwidth),⟨?_,?_⟩⟩
  · intro p
    change oldSwappedStart (t+1) p ↔ ∃ j, D.atPoint j 0=p
    rw [carried_start_split t ht p]
    constructor
    · rintro (⟨q,hq,h⟩|⟨j,h⟩)
      · obtain ⟨i,hi⟩ := (hs q).mp hq
        exact ⟨Sum.inl i,(hlo i).1.trans (hi ▸ h)⟩
      · exact ⟨Sum.inr j,(hhi j).1.trans h⟩
    · rintro ⟨j,h⟩
      rcases j with i|j
      · exact Or.inl ⟨old.atPoint i 0,(hs _).mpr ⟨i,rfl⟩,(hlo i).1.symm.trans h⟩
      · exact Or.inr ⟨j,(hhi j).1.symm.trans h⟩
  · intro p
    change oldCanonicalStart (t+1) p ↔ ∃ j, reflected (oldWidth (t+1)) (D.atPoint j (oldWidth (t+1)+2))=p
    rw [←hwidth,one_layer_canonical_split t (fun r => one_layer_residual_port_count t r ht),
      ←one_layer_shell_ends_iff t p]
    constructor
    · rintro (⟨q,hq,h⟩|⟨j,h⟩)
      · let e := reflected (width t-2) q
        have hf : fits (width t-2) e := by
          have := hq.1
          simp only [e,reflected,fits] at this ⊢
          omega
        have htwice : reflected (width t-2) e=q := by
          have := hq.1
          unfold fits at this
          cases q
          simp only [e,reflected,Triple.mk.injEq] at *
          omega
        have hep : prescribedEnd t e := ⟨hf,htwice ▸ hq⟩
        obtain ⟨i,hi⟩ := (he e).mp hep
        refine ⟨Sum.inl i,?_⟩
        rw [(hlo i).2,hi,reflected_high_local t e hf,htwice,h]
      · exact ⟨Sum.inr j,(congrArg (reflected (width t)) (hhi j).2).trans h⟩
    · rintro ⟨j,h⟩
      rcases j with i|j
      · have hp := (he _).mpr ⟨i,rfl⟩
        rw [(hlo i).2,reflected_high_local _ _ hp.1] at h
        exact Or.inl ⟨_,hp.2,h⟩
      · rw [(hhi j).2] at h
        exact Or.inr ⟨j,h⟩

theorem prescribed_six_step {t : ℕ} {I : Type} (C : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (ports : OldPortPrescription C) :
    ∃ (J : Type) (D : RibbonCover (oldWidth (t+1)) (oldWidth (t+1)+3) J), OldPortPrescription D := by
  obtain ⟨D,hD⟩ := carried_one_layer (extendTwoLayer C ht ports) (by omega) (two_layer_fresh_ports C ht ports)
  exact ⟨_,D,hD⟩

/-- A width-28 cover with the exact ports seeds both residue classes. -/
theorem prescribed_covers_above
    (base : ∃ (I : Type) (C : RibbonCover (oldWidth 5) (oldWidth 5+3) I), OldPortPrescription C)
    (t : ℕ) (ht : 5≤t) :
    (∃ (I : Type) (C : RibbonCover (oldWidth t) (oldWidth t+3) I), OldPortPrescription C) ∧
    (∃ (J : Type) (D : RibbonCover (shellWidth t) (shellWidth t+3) J), FreshPortPrescription D) := by
  have h : ∃ (I : Type) (C : RibbonCover (oldWidth t) (oldWidth t+3) I), OldPortPrescription C := by
    induction t, ht using Nat.le_induction with
    | base => exact base
    | succ u hu ih =>
      obtain ⟨I,C,hC⟩ := ih
      exact prescribed_six_step C hu hC
  obtain ⟨I,C,hC⟩ := h
  exact ⟨⟨I,C,hC⟩,⟨_,extendTwoLayer C ht hC,two_layer_fresh_ports C ht hC⟩⟩

end ArmstrongInnerShell.Interface

end
