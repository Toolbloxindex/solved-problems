import RibbonLabels
import RibbonBoundary

section

-- SchedulePrefix
namespace ArmstrongInnerShell.Interface

def geometricRow (k r : ℕ) (p : Position) : Prop :=
  inRow (rowBounds (3*(k:ℤ)+2) (r:ℤ)) p

def openingFrame (k r : ℕ) : RowFrame :=
  ⟨geometricRow k r,openingLabel r,openingBirth r,fun _ => False⟩

def seamFrame (k i : ℕ) : RowFrame :=
  ⟨geometricRow k (3*k+2-1+i),seamLabel k i,seamBirth k i,seamEnd i⟩

def earlyFrame (k i : ℕ) : RowFrame :=
  ⟨geometricRow k (3*k+2+3+i),fun p => (earlyLabel k i p).getD 0,
    if i=0 then seamBirth k 4 else earlyBirth k i,earlyEnd i⟩

theorem opening_seam_frame (k : ℕ) :
    (openingFrame k (3*k+2-1)).Agrees (seamFrame k 0) := by
  constructor
  · intro p
    simp [openingFrame,seamFrame]
  · intro p _
    exact (seam_opening_join k p).symm
  · intro p _
    simp [openingFrame,seamFrame,openingBirth,seamBirth]
  · intro p _
    simp [openingFrame,seamFrame,seamEnd]

theorem seam_early_frame (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    (seamFrame k 4).Agrees (earlyFrame k 0) := by
  constructor
  · intro p
    simp [seamFrame,earlyFrame]
  · intro p hp
    have hs := (seam_row_model k 4 hk hn (by omega) p).mp
      (by simpa only [seamFrame,geometricRow,
        show ((3*k+2-1+4:ℕ):ℤ)=3*(k:ℤ)+2-1+↑(4:ℕ) by omega] using hp)
    simp [seamFrame,earlyFrame,early_seam_join k hn p hs]
  · intro p _
    simp [seamFrame,earlyFrame]
  · intro p _
    simp [seamFrame,earlyFrame,seamEnd,earlyEnd]

def openingLink (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r+1<3*k+2) :
    RowLink (3*k+2) r (openingFrame k r) (openingFrame k (r+1)) where
  next := openingNext r
  back := openingBack r
  push := by
    intro p hp _
    obtain ⟨hq,hborn,_,hlabel,hstep⟩ := (opening_literal_step k r hk hn hr).1 p hp
    exact ⟨hq,hborn,hlabel,hstep⟩
  pull := by
    intro q hq hborn
    obtain ⟨hp,hnext⟩ := (opening_literal_step k r hk hn hr).2 q hq hborn
    exact ⟨hp,id,hnext⟩

def seamLink (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i<4) :
    RowLink (3*k+2) (3*k+2-1+i) (seamFrame k i) (seamFrame k (i+1)) where
  next := seamNext i
  back := seamBack i
  push := by
    intro p hp he
    have hc : ((3*k+2-1+i:ℕ):ℤ)=3*(k:ℤ)+2-1+(i:ℤ) := by omega
    have hd : ((3*k+2-1+(i+1):ℕ):ℤ)=3*(k:ℤ)+2-1+(i:ℤ)+1 := by omega
    unfold seamFrame geometricRow at hp ⊢
    rw [hc] at hp
    obtain ⟨hq,hb,_,hl,hs⟩ := (seam_literal_step k i hk hn hi).1 p hp he
    rw [hd]
    exact ⟨hq,hb,hl,hs⟩
  pull := by
    intro q hq hb
    have hc : ((3*k+2-1+i:ℕ):ℤ)=3*(k:ℤ)+2-1+(i:ℤ) := by omega
    have hd : ((3*k+2-1+(i+1):ℕ):ℤ)=3*(k:ℤ)+2-1+(i:ℤ)+1 := by omega
    unfold seamFrame geometricRow at hq ⊢
    rw [hd] at hq
    rw [hc]
    exact (seam_literal_step k i hk hn hi).2 q hq hb

def earlyLink (k i : ℕ) (hn : 10≤k) (hi : i<6) :
    RowLink (3*k+2) (3*k+2+3+i) (earlyFrame k i) (earlyFrame k (i+1)) where
  next := earlyNext k i
  back := earlyBack k i
  push := by
    intro p hp he
    have h := (early_literal_step k i hn hi).1 p (by simpa [earlyFrame,geometricRow,Int.add_assoc] using hp) he
    obtain ⟨hq,hb,_,hs⟩ := h
    have hl := (early_labelled_step k i hn hi p (by simpa [earlyFrame,geometricRow,Int.add_assoc] using hp) he).1
    exact ⟨by simpa [earlyFrame,geometricRow,Int.add_assoc] using hq,by simpa [earlyFrame] using hb,
      congrArg (fun a => a.getD 0) hl,hs⟩
  pull := by
    intro q hq hb
    have H := (early_literal_step k i hn hi).2 q
      (by simpa [earlyFrame,geometricRow,Int.add_assoc] using hq) (by simpa [earlyFrame] using hb)
    exact ⟨by simpa [earlyFrame,geometricRow,Int.add_assoc] using H.1,H.2⟩

def prefixFrame (k r : ℕ) : RowFrame :=
  if r<3*k+2-1 then openingFrame k r
  else if r<3*k+2+3 then seamFrame k (r-(3*k+2-1))
  else earlyFrame k (r-(3*k+2+3))

/-- The checked schedule has linked frames from rank zero to rank n + 9.
The two boundary joins compare labels on their common row. -/
def prefixLink (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2+9) :
    RowLink (3*k+2) r (prefixFrame k r) (prefixFrame k (r+1)) := by
  by_cases h₀ : r<3*k+2-1
  · let s := openingLink k r hk hn (by omega)
    have hsrc : prefixFrame k r=openingFrame k r := by rw [prefixFrame,ite_eq_left h₀]
    by_cases h₁ : r+1<3*k+2-1
    · simpa only [prefixFrame,ite_eq_left h₀,ite_eq_left h₁] using s
    · have he : r+1=3*k+2-1 := by omega
      have htar : prefixFrame k (r+1)=seamFrame k 0 := by
        rw [he]
        simp [prefixFrame]
      rw [hsrc,htar]
      exact s.reframe (RowFrame.Agrees.refl _) (by simpa only [he] using opening_seam_frame k)
  · by_cases h₁ : r<3*k+2+3
    · let i := r-(3*k+2-1)
      have hsrc : prefixFrame k r=seamFrame k i := by rw [prefixFrame,ite_eq_right h₀,ite_eq_left h₁]
      have he : 3*k+2-1+i=r := by dsimp [i]; omega
      have hi : i<4 := by dsimp [i]; omega
      have hnext : r+1-(3*k+2-1)=i+1 := by dsimp [i]; omega
      have h₂ : ¬r+1<3*k+2-1 := by omega
      let s := seamLink k i hk hn hi
      by_cases h₃ : r+1<3*k+2+3
      · have htar : prefixFrame k (r+1)=seamFrame k (i+1) := by
          rw [prefixFrame,ite_eq_right h₂,ite_eq_left h₃,hnext]
        rw [hsrc,htar]
        simpa only [he] using s
      · have hi' : i+1=4 := by omega
        have hzero : r+1-(3*k+2+3)=0 := by omega
        have s' : RowLink (3*k+2) r (seamFrame k i) (seamFrame k 4) := by
          simpa only [he,hi'] using s
        simp only [prefixFrame,h₀,h₁,h₂,h₃,ite_false,ite_true,hzero]
        exact s'.reframe (RowFrame.Agrees.refl _) (seam_early_frame k hk hn)
    · let i := r-(3*k+2+3)
      have hsrc : prefixFrame k r=earlyFrame k i := by rw [prefixFrame,ite_eq_right h₀,ite_eq_right h₁]
      have he : 3*k+2+3+i=r := by dsimp [i]; omega
      have hi : i<6 := by dsimp [i]; omega
      have hnext : r+1-(3*k+2+3)=i+1 := by dsimp [i]; omega
      have h₂ : ¬r+1<3*k+2-1 := by omega
      have h₃ : ¬r+1<3*k+2+3 := by omega
      have htar : prefixFrame k (r+1)=earlyFrame k (i+1) := by
        rw [prefixFrame,ite_eq_right h₂,ite_eq_right h₃,hnext]
      rw [hsrc,htar]
      simpa only [he] using earlyLink k i hn hi

end ArmstrongInnerShell.Interface

end

section

-- ScheduleRegular
namespace ArmstrongInnerShell.Interface

private def regularLabel (k j i : ℕ) (p : Position) : ℕ :=
  match i with
  | 0 => (phaseZeroSourceLabel k j p).getD 0
  | 1 => if p=(false,2*j) then 3*(j-1)+2 else (phaseOneSourceLabel k j p).getD 0
  | _ => (phaseTwoLabel k j p).getD 0

private def regularBorn (k j i : ℕ) (p : Position) : Prop :=
  (i=0 ∧ p=(false,k+1+2*j)) ∨ (i=1 ∧ p=(false,k+2+2*j))

private def regularEnded (j i : ℕ) (p : Position) : Prop :=
  (i=1 ∧ p=(false,2*j)) ∨ (i=2 ∧ p=(false,2*j+1))

def regularFrame (k j i : ℕ) : RowFrame :=
  ⟨geometricRow k (3*k+2+3*j+i),regularLabel k j i,regularBorn k j i,regularEnded j i⟩

theorem prefix_regular_frame (k : ℕ) (hn : 10≤k) :
    (prefixFrame k (3*k+2+9)).Agrees (regularFrame k 3 0) := by
  have he : prefixFrame k (3*k+2+9)=earlyFrame k 6 := by
    simp [prefixFrame,show ¬3*k+2+9<3*k+2+3 by omega]
  rw [he]
  constructor
  · intro p
    simp [earlyFrame,regularFrame]
  · intro p _
    simp [earlyFrame,regularFrame,regularLabel,early_regular_join k hn]
  · intro p _
    simp [earlyFrame,regularFrame,earlyBirth,regularBorn,earlyOuterHigh,
      show k+1+2*3=k+7 by omega]
  · intro p _
    simp [earlyFrame,regularFrame,earlyEnd,regularEnded]

/-- First regular link, including the B end that has just arrived at the
outer minimum of the next row. -/
def regularZeroLink (k j : ℕ) (hj : 3≤j) (hr : j+4≤k) :
    RowLink (3*k+2) (3*k+2+3*j) (regularFrame k j 0) (regularFrame k j 1) where
  next := exchange (2*j) (phaseZeroIncoming k j)
  back := undoExchange (2*j) (phaseZeroIncoming k j)
  push := by
    intro p hp _
    have hm z := phase_zero_row_membership k j (by omega) (by omega) z
    have hs := (hm p).1.mp (by simpa [regularFrame,geometricRow] using hp)
    obtain ⟨hq,hi,he⟩ := (phase_zero_edges k j (by omega) hr).1 p hs
    obtain ⟨ht,hb⟩ := (hm _).2.mpr hq
    refine ⟨by simpa [regularFrame,geometricRow,Int.add_assoc] using ht,
      by simpa [regularFrame,regularBorn] using hb,?_,he⟩
    let q := exchange (2*j) (phaseZeroIncoming k j) p
    by_cases h : q=(false,2*j)
    · change q=(false,2*j) at h
      change undoExchange (2*j) (phaseZeroIncoming k j) q=p at hi
      rw [h] at hi
      have hp' : p=(true,2*j) := by simpa [undoExchange] using hi.symm
      have hl : phaseZeroSourceLabel k j (true,2*j)=some (3*(j-1)+2) := by
        simpa [undoExchange] using phase_zero_end_label k j
      change regularLabel k j 1 q=regularLabel k j 0 p
      simp [regularLabel,h,hp',hl]
    · have ht' := phase_zero_transport k j hj hr q hq h
      change regularLabel k j 1 q=regularLabel k j 0 p
      rw [show undoExchange (2*j) (phaseZeroIncoming k j) q=p from hi] at ht'
      simp [regularLabel,h,ht']
  pull := by
    intro q hq hb
    have hm z := phase_zero_row_membership k j (by omega) (by omega) z
    have ht := (hm q).2.mp ⟨by simpa [regularFrame,geometricRow,Int.add_assoc] using hq,
      by simpa [regularFrame,regularBorn] using hb⟩
    obtain ⟨hp,he⟩ := (phase_zero_edges k j (by omega) hr).2 q ht
    refine ⟨by simpa [regularFrame,geometricRow] using (hm _).1.mpr hp,?_,he⟩
    simp [regularFrame,regularEnded]

private def secondNext (k j : ℕ) (p : Position) :=
  if 2*j<k+4 then preSwapNext p else exchange (3*j+1) (3*j+2) p

private theorem second_next_inverse (k j : ℕ) (hr : j+4≤k) :
    (∀ p, source (2*j+1) (k+2+2*j) p →
      target (2*j+1) (k+2+2*j) (secondNext k j p) ∧ phaseOneBack k j (secondNext k j p)=p) ∧
    (∀ q, target (2*j+1) (k+2+2*j) q → secondNext k j (phaseOneBack k j q)=q) := by
  by_cases h : 2*j<k+4
  · constructor
    · rintro ⟨b,y⟩ hp
      cases b <;> simp [source,secondNext,phaseOneBack,preSwapNext,phaseOneStraightBack,target,h] at hp ⊢ <;> omega
    · rintro ⟨b,y⟩ hq
      cases b <;> simp [target,secondNext,phaseOneBack,preSwapNext,phaseOneStraightBack,h] at hq ⊢
      omega
  · obtain ⟨hf,hb⟩ := phase_one_edges k j (by omega)
    constructor
    · intro p hp
      obtain ⟨hq,hi,_⟩ := hf p hp
      simpa [secondNext,phaseOneBack,h] using And.intro hq hi
    · intro q hq
      simpa [secondNext,phaseOneBack,h] using (hb q hq).2

def regularOneLink (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k) :
    RowLink (3*k+2) (3*k+2+3*j+1) (regularFrame k j 1) (regularFrame k j 2) where
  next := secondNext k j
  back := phaseOneBack k j
  push := by
    intro p hp he
    have hm z := phase_one_row_membership k j (by omega) (by omega) z
    have hn : p≠(false,2*j) := by simpa [regularFrame,regularEnded] using he
    have hsrc := (hm p).1.mp ⟨by simpa [regularFrame,geometricRow,Int.add_assoc] using hp,hn⟩
    obtain ⟨hq,hi⟩ := (second_next_inverse k j hr).1 p hsrc
    obtain ⟨_,hs,hl⟩ := phase_one_complete k j hk hj hr _ hq
    change phaseOneBack k j (secondNext k j p)=p at hi
    rw [hi] at hs hl
    refine ⟨by simpa [regularFrame,geometricRow,Int.add_assoc] using (hm _).2.mpr hq,
      by simp [regularFrame,regularBorn],?_,hs⟩
    change regularLabel k j 2 (secondNext k j p)=regularLabel k j 1 p
    simp [regularLabel,hn,hl]
  pull := by
    intro q hq _
    have hm z := phase_one_row_membership k j (by omega) (by omega) z
    have ht := (hm q).2.mp (by simpa [regularFrame,geometricRow,Int.add_assoc] using hq)
    obtain ⟨hs,_,_⟩ := phase_one_complete k j hk hj hr q ht
    obtain ⟨hp,hn⟩ := (hm _).1.mpr hs
    exact ⟨by simpa [regularFrame,geometricRow,Int.add_assoc] using hp,
      by simpa [regularFrame,regularEnded] using hn,(second_next_inverse k j hr).2 _ ht⟩

def regularTwoLink (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k) :
    RowLink (3*k+2) (3*k+2+3*j+2) (regularFrame k j 2) (regularFrame k (j+1) 0) where
  next := id
  back := id
  push := by
    intro p hp he
    have hm := phase_two_row_membership k j (by omega) (by omega) p
    have hn : p≠(false,2*j+1) := by simpa [regularFrame,regularEnded] using he
    obtain ⟨hl,hh⟩ := hm.1.mp ⟨by simpa [regularFrame,geometricRow,Int.add_assoc] using hp,hn⟩
    obtain ⟨hq,hb⟩ := hm.2.mpr ⟨hl,hh⟩
    have hN : 3*(k:ℤ)+2+3*((j:ℤ)+1)=3*(k:ℤ)+2+3*(j:ℤ)+3 := by omega
    have hg : k+1+2*(j+1)=k+3+2*j := by omega
    exact ⟨by simpa [regularFrame,geometricRow,hN] using hq,
      by simpa [regularFrame,regularBorn,hg] using hb,
      congrArg (fun a => a.getD 0) ((phase_two_transport k j hk hj hr).1 p hl hh),
      phase_two_straight_edge k j (by omega) p hl hh⟩
  pull := by
    intro q hq hb
    have hm := phase_two_row_membership k j (by omega) (by omega) q
    have hN : 3*(k:ℤ)+2+3*((j:ℤ)+1)=3*(k:ℤ)+2+3*(j:ℤ)+3 := by omega
    have hg : k+1+2*(j+1)=k+3+2*j := by omega
    have H := hm.1.mpr (hm.2.mp ⟨by simpa [regularFrame,geometricRow,hN] using hq,
      by simpa [regularFrame,regularBorn,hg] using hb⟩)
    exact ⟨by simpa [regularFrame,geometricRow,Int.add_assoc] using H.1,
      by simpa [regularFrame,regularEnded] using H.2,rfl⟩

def throughRegularFrame (k r : ℕ) : RowFrame :=
  if r<3*k+2+9 then prefixFrame k r
  else regularFrame k ((r-(3*k+2))/3) ((r-(3*k+2))%3)

def throughRegularLink (k r : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hr : r<2*(3*k+2)-11) :
    RowLink (3*k+2) r (throughRegularFrame k r) (throughRegularFrame k (r+1)) := by
  by_cases h : r<3*k+2+9
  · have hp := prefixLink k r hk hn h
    rw [throughRegularFrame,ite_eq_left h]
    by_cases h' : r+1<3*k+2+9
    · rw [throughRegularFrame,ite_eq_left h']
      exact hp
    · rw [throughRegularFrame,ite_eq_right h']
      have he : r+1=3*k+2+9 := by omega
      apply hp.reframe (RowFrame.Agrees.refl _)
      rw [he,show 3*k+2+9-(3*k+2)=9 by omega]
      exact prefix_regular_frame k hn
  · have h' : ¬r+1<3*k+2+9 := by omega
    rw [throughRegularFrame,ite_eq_right h,throughRegularFrame,ite_eq_right h']
    let j := (r-(3*k+2))/3
    let i := (r-(3*k+2))%3
    have hj : 3≤j := by dsimp [j]; omega
    have hk' : j+4≤k := by dsimp [j]; omega
    have he : 3*k+2+3*j+i=r := by dsimp [j,i]; omega
    change RowLink (3*k+2) r (regularFrame k j i) _
    by_cases hi : i=0
    · rw [hi,show (r+1-(3*k+2))/3=j by omega,show (r+1-(3*k+2))%3=1 by omega]
      rw [hi,Nat.add_zero] at he
      simpa only [he] using regularZeroLink k j hj hk'
    · by_cases hm : i=1
      · rw [hm,show (r+1-(3*k+2))/3=j by omega,show (r+1-(3*k+2))%3=2 by omega]
        rw [hm] at he
        simpa only [he] using regularOneLink k j hk hj hk'
      · have hi₂ : i=2 := by dsimp [i] at *; omega
        rw [hi₂,show (r+1-(3*k+2))/3=j+1 by omega,show (r+1-(3*k+2))%3=0 by omega]
        rw [hi₂] at he
        simpa only [he] using regularTwoLink k j hk hj hk'

theorem regular_terminal_frame (k : ℕ) (hn : 10≤k) :
    throughRegularFrame k (2*(3*k+2)-11)=regularFrame k (k-3) 0 := by
  rw [throughRegularFrame,ite_eq_right (show ¬2*(3*k+2)-11<3*k+2+9 by omega)]
  rw [show (2*(3*k+2)-11-(3*k+2))/3=k-3 by omega,
      show (2*(3*k+2)-11-(3*k+2))%3=0 by omega]

end ArmstrongInnerShell.Interface

end

section

-- ScheduleSuffix
namespace ArmstrongInnerShell.Interface

def suffixFrame (k r : ℕ) : RowFrame :=
  let n := 3*k+2
  ⟨geometricRow k r,closingLabel n (3*n-r),fun _ => False,closingEnd n (3*n-r)⟩

theorem suffix_frame_entry (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : (suffixFrame k (2*(3*k+2)+1)).row p) :
    suffixEntryLabel k p=some ((suffixFrame k (2*(3*k+2)+1)).label p) := by
  have h := closing_join k hk hn p (by simpa [suffixFrame,geometricRow] using hp)
  simpa only [suffixFrame,show 3*(3*k+2)-(2*(3*k+2)+1)=3*k+2-1 by omega] using h

theorem suffix_frame_end (k r : ℕ) (hr : 2*(3*k+2)+1≤r) (hT : r≤3*(3*k+2))
    (p : Position) (hp : (suffixFrame k r).ended p) :
    r=(suffixFrame k r).label p+(3*k+2)+2 := by
  have he := closing_end_rank (3*k+2) (3*(3*k+2)-r) (by omega) p hp
  change 3*(3*k+2)-(3*(3*k+2)-r)=_ at he
  unfold suffixFrame
  dsimp only
  omega

theorem suffix_last_frame (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : (suffixFrame k (3*(3*k+2))).row p) :
    (suffixFrame k (3*(3*k+2))).ended p := by
  have hr := (closing_row_model k 0 hk hn (by omega) p).mp
    (by simpa [suffixFrame,geometricRow] using hp)
  have hb : openingBirth 0 (reflectPosition (3*k+2) p) := by
    generalize h : reflectPosition (3*k+2) p=q at hr ⊢
    rcases q with ⟨a,y⟩
    cases a <;> simp [openingRow] at hr
    · simp [openingBirth,hr.2]
    · omega
  simpa [suffixFrame,closingEnd] using hb

def suffixLink (k r : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hl : 2*(3*k+2)+1≤r) (hh : r<3*(3*k+2)) :
    RowLink (3*k+2) r (suffixFrame k r) (suffixFrame k (r+1)) := by
  let i := 3*(3*k+2)-(r+1)
  have hi : i+1<3*k+2 := by dsimp [i]; omega
  have hr : 3*(3*k+2)-(i+1)=r := by dsimp [i]; omega
  have hs : 3*(3*k+2)-i=r+1 := by dsimp [i]; omega
  have hz : 3*(3*(k:ℤ)+2)-((i+1:ℕ):ℤ)=(r:ℤ) := by omega
  have hw : 3*(3*(k:ℤ)+2)-(i:ℤ)=((r+1:ℕ):ℤ) := by omega
  have ht : 3*(3*k+2)-r=i+1 := by omega
  have h := closing_literal_step k i hk hn hi
  dsimp only at h
  rw [hr,hz,hw] at h
  refine ⟨closingNext (3*k+2) i,closingBack (3*k+2) i,?_,?_⟩
  · intro p hp he
    have hend : ¬closingEnd (3*k+2) (i+1) p := by simpa only [suffixFrame,ht] using he
    obtain ⟨hq,_,hlab,hstep⟩ := h.1 p hp hend
    exact ⟨hq,id,by simpa only [suffixFrame,ht,suffixFrame, i] using hlab,hstep⟩
  · intro q hq _
    obtain ⟨hp,he,hn'⟩ := h.2 q hq
    exact ⟨hp,by simpa only [suffixFrame,ht] using he,hn'⟩

end ArmstrongInnerShell.Interface

end

section

-- ScheduleTerminal
namespace ArmstrongInnerShell.Interface

def terminalRank (k i : ℕ) : ℕ := 2*(3*k+2)-11+i

private def terminalGeometric (k i : ℕ) (p : Position) : Prop :=
  let n : ℤ := 3*(k:ℤ)+2
  inRow (rowBounds n (2*n-11+(i:ℤ))) p

private def port (x : Position) : Position → Prop := fun p => p=x
private def noPort : Position → Prop := fun _ => False

private def labelledFrame (row : Position → Prop) (label : Position → Option ℕ)
    (born ended : Position → Prop) : RowFrame :=
  ⟨row,fun p => (label p).getD 0,born,ended⟩

/-- Complete rows, before reserving the indicated births and ends for each link. -/
def terminalFrame (k : ℕ) : ℕ → RowFrame
  | 0 => regularFrame k (k-3) 0
  | 1 => labelledFrame (terminalGeometric k 1)
      (fun p => if p=(false,2*(k-3)) then some (3*(k-4)+2) else terminalOneLabel k p)
      (port (false,k+2+2*(k-3))) (port (false,2*(k-3)))
  | 2 => labelledFrame (terminalGeometric k 2) (terminalTwoLabel k)
      noPort (port (false,2*(k-3)+1))
  | 3 => labelledFrame (terminalDefectPosition k) (terminalDefectLabel k)
      (port (false,3*k-2)) noPort
  | 4 => labelledFrame (defectMiddlePosition k) (defectOneLabel k)
      (port (false,defectHigh k)) (port (false,defectLow k))
  | 5 => labelledFrame (terminalGeometric k 5) (defectTwoLabel k)
      noPort (port (false,2*(k-1)-1))
  | 6 => labelledFrame (terminalGeometric k 6) (postDefectFlatLabel k)
      (port (false,k+1+2*(k-1))) noPort
  | 7 => labelledFrame (terminalGeometric k 7) (postDefectLabel k)
      (port (false,k+1+2*(k-1)+1)) (port (false,2*k-2))
  | 8 => labelledFrame (terminalGeometric k 8) (preSwapLabel k)
      noPort (port (false,2*k-1))
  | 9 => labelledFrame (terminalGeometric k 9) (freshSwapLabel k)
      (port (false,3*k)) noPort
  | 10 => labelledFrame (terminalGeometric k 10) (beforeExitLabel k)
      noPort (port (false,2*k))
  | 11 => labelledFrame (terminalGeometric k 11) (afterExitLabel k)
      noPort (port (false,2*k+1))
  | _ => labelledFrame (terminalGeometric k 12) (suffixEntryLabel k) noPort noPort

/-- Lift a literal matching with optional labels into the row link interface. -/
private def optionLink {n r : ℕ} {left right a b : Position → Prop}
    {labelL labelR : Position → Option ℕ} (next back : Position → Position)
    (push : ∀ p, left p → ¬a p →
      let q := next p
      right q ∧ ¬b q ∧ labelR q=labelL p ∧
        unitStep (rowPoint n r p) (rowPoint n (r+1) q))
    (pull : ∀ q, right q → ¬b q →
      let p := back q
      left p ∧ ¬a p ∧ next p=q)
    {birthL endR : Position → Prop} :
    RowLink n r (labelledFrame left labelL birthL a) (labelledFrame right labelR b endR) where
  next := next
  back := back
  push := by
    intro p hp he
    obtain ⟨hq,hb,hl,hs⟩ := push p hp he
    exact ⟨hq,hb,congrArg (fun o => o.getD 0) hl,hs⟩
  pull := pull

private theorem terminal_cast (k i : ℕ) (hn : 10≤k) :
    ((terminalRank k i:ℕ):ℤ)=2*(3*(k:ℤ)+2)-11+(i:ℤ) := by
  unfold terminalRank
  omega

theorem terminal_prefix_join (k : ℕ) (hn : 10≤k) :
    throughRegularFrame k (terminalRank k 0)=terminalFrame k 0 := by
  simpa [terminalRank,terminalFrame] using regular_terminal_frame k hn

theorem terminal_suffix_join (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    (terminalFrame k 12).Agrees (suffixFrame k (terminalRank k 12)) := by
  have hr : terminalRank k 12=2*(3*k+2)+1 := by unfold terminalRank; omega
  have hrow p : (terminalFrame k 12).row p ↔ (suffixFrame k (terminalRank k 12)).row p := by
    simp only [terminalFrame,labelledFrame,terminalGeometric,suffixFrame,geometricRow,terminal_cast k 12 hn]
  refine ⟨hrow,?_,?_,?_⟩
  · intro p hp
    obtain h := suffix_frame_entry k hk hn p (by simpa only [hr] using (hrow p).mp hp)
    have he := congrArg (fun a : Option ℕ => a.getD 0) h
    simpa only [hr,terminalFrame,labelledFrame,Option.getD_some] using he
  · intro p _
    simp [terminalFrame,labelledFrame,noPort,suffixFrame]
  · intro p _
    have he : 3*(3*k+2)-terminalRank k 12=3*k+1 := by omega
    simp [terminalFrame,labelledFrame,noPort,suffixFrame,closingEnd,openingBirth,he]

private def terminalLink0 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 0) (terminalFrame k 0) (terminalFrame k 1) where
  next := exchange (2*(k-3)) (k+2*(k-3))
  back := undoExchange (2*(k-3)) (k+2*(k-3))
  push := by
    intro p hp _
    have hr : 3*k+2+3*(k-3)+0=terminalRank k 0 := by unfold terminalRank; omega
    have hr' : 2*(3*k+2)-11+1=2*(3*k+2)-10 := by omega
    have hrz : 2*(3*(k:ℤ)+2)-11+↑(1:ℕ)=2*(3*(k:ℤ)+2)-10 := by omega
    have hp' := (terminal_pair_rows k hn p).1.mp (by
      simpa only [terminalFrame,regularFrame,geometricRow,hr,terminal_cast k 0 hn,
        Int.natCast_zero,Int.add_zero] using hp)
    obtain ⟨ht,hi,he⟩ := (terminal_first_edges k hn).1 p hp'
    let q := exchange (2*(k-3)) (k+2*(k-3)) p
    have hm := (terminal_pair_rows k hn q).2.1.mpr ht
    refine ⟨by simpa only [terminalFrame,labelledFrame,terminalGeometric,hrz] using hm.1,
      hm.2,?_,by simpa only [terminalRank,Nat.add_zero,hr'] using he⟩
    change (if q=(false,2*(k-3)) then some (3*(k-4)+2)
      else terminalOneLabel k q).getD 0 = (phaseZeroSourceLabel k (k-3) p).getD 0
    change undoExchange (2*(k-3)) (k+2*(k-3)) q=p at hi
    by_cases h : q=(false,2*(k-3))
    · have hl := (terminal_first_end k hn).1
      rw [←h,hi] at hl
      simp [h,hl]
    · have hl := terminal_first_transport k hk hn q ht h
      rw [hi] at hl
      simp [h,hl]
  pull := by
    intro q hq hb
    have hr : 3*k+2+3*(k-3)+0=terminalRank k 0 := by unfold terminalRank; omega
    have hrz : 2*(3*(k:ℤ)+2)-11+↑(1:ℕ)=2*(3*(k:ℤ)+2)-10 := by omega
    have hq' := (terminal_pair_rows k hn q).2.1.mp
      ⟨by simpa only [terminalFrame,labelledFrame,terminalGeometric,hrz] using hq,hb⟩
    obtain ⟨hp,he⟩ := (terminal_first_edges k hn).2 q hq'
    have hm := (terminal_pair_rows k hn _).1.mpr hp
    exact ⟨by simpa only [terminalFrame,regularFrame,geometricRow,hr,terminal_cast k 0 hn,
      Int.natCast_zero,Int.add_zero] using hm,by change ¬ (0=1 ∧ _ ∨ 0=2 ∧ _); simp,he⟩

private def terminalLink1 (k : ℕ) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 1) (terminalFrame k 1) (terminalFrame k 2) := by
  have hr : terminalRank k 1=2*(3*k+2)-10 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-10+1=2*(3*k+2)-9 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(1:ℕ)=2*(3*(k:ℤ)+2)-10 := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(2:ℕ)=2*(3*(k:ℤ)+2)-9 := by omega
  rw [hr]
  refine optionLink (exchange (3*(k-3)+1) (3*(k-3)+2))
    (undoExchange (3*(k-3)+1) (3*(k-3)+2)) ?_ ?_
  · intro p hp he
    have hsrc := (terminal_pair_rows k hn p).2.2.1.mp
      ⟨by simpa only [terminalGeometric,hz] using hp,he⟩
    obtain ⟨hq,hi,hs⟩ := (terminal_second_edges k hn).1 p hsrc
    have hl := terminal_second_transport k hn _ hq
    rw [hi] at hl
    exact ⟨by simpa only [terminalGeometric,hz'] using (terminal_pair_rows k hn _).2.2.2.mpr hq,
      id,by rw [ite_eq_right (show p≠(false,2*(k-3)) from he)]; exact hl,by simpa only [hr'] using hs⟩
  · intro q hq _
    have hq' := (terminal_pair_rows k hn q).2.2.2.mp
      (by simpa only [terminalGeometric,hz'] using hq)
    obtain ⟨hp,he⟩ := (terminal_second_edges k hn).2 q hq'
    obtain ⟨hm,hend⟩ := (terminal_pair_rows k hn _).2.2.1.mpr hp
    exact ⟨by simpa only [terminalGeometric,hz] using hm,hend,he⟩

private def terminalLink2 (k : ℕ) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 2) (terminalFrame k 2) (terminalFrame k 3) := by
  have hr : terminalRank k 2=2*(3*k+2)-9 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-9+1=2*(3*k+2)-8 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(2:ℕ)=2*(3*(k:ℤ)+2)-9 := by omega
  rw [hr]
  refine optionLink id id ?_ ?_
  · intro p hp he
    have hi := (terminal_third_rows k hn p).1.mp
      ⟨by simpa only [terminalGeometric,hz] using hp,he⟩
    obtain ⟨hq,hb⟩ := (terminal_third_rows k hn p).2.mpr hi
    obtain ⟨hl,hs⟩ := (terminal_third_transport k hn).1 p hi.1 hi.2
    exact ⟨hq,hb,hl,by simpa only [hr',id_eq] using hs⟩
  · intro q hq hb
    have hi := (terminal_third_rows k hn q).2.mp ⟨hq,hb⟩
    obtain ⟨hp,he⟩ := (terminal_third_rows k hn q).1.mpr hi
    exact ⟨by simpa only [terminalGeometric,hz,id_eq] using hp,he,rfl⟩

private def terminalLink3 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 3) (terminalFrame k 3) (terminalFrame k 4) := by
  have hr : terminalRank k 3=2*(3*k+2)-8 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-8+1=2*(3*k+2)-7 := by omega
  rw [hr]
  refine optionLink (defectFirst (defectLow k) (defectHigh k))
    (defectFirstBack (defectLow k) (defectHigh k)) ?_ ?_
  · intro p hp _
    simpa only [hr',port] using (defect_literal_rows k hk hn).1 p hp
  · intro q hq hb
    obtain ⟨hp,he⟩ := (defect_first_edges k hn).2 q ((defect_row_models k hk hn q).2.1.mp hq) hb
    exact ⟨(defect_row_models k hk hn _).1.mpr hp,id,he⟩

private def terminalLink4 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 4) (terminalFrame k 4) (terminalFrame k 5) := by
  have hr : terminalRank k 4=2*(3*k+2)-7 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-7+1=2*(3*k+2)-6 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(5:ℕ)=2*(3*(k:ℤ)+2)-6 := by omega
  rw [hr]
  refine optionLink (defectSecond (defectHigh k) (defectOut k))
    (defectSecondBack (defectHigh k) (defectOut k)) ?_ ?_
  · intro p hp he
    obtain ⟨hq,hl,hs⟩ := (defect_literal_rows k hk hn).2.2.1 p hp he
    exact ⟨by simpa only [terminalGeometric,hz] using hq,id,hl,by simpa only [hr'] using hs⟩
  · intro q hq _
    have hq' := (defect_row_models k hk hn q).2.2.mp
      (by simpa only [terminalGeometric,hz] using hq)
    obtain ⟨hp,he,hm⟩ := (defect_second_edges k hn).2 q hq'
    exact ⟨(defect_row_models k hk hn _).2.1.mpr hp,he,hm⟩

private def terminalLink5 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 5) (terminalFrame k 5) (terminalFrame k 6) := by
  have hr : terminalRank k 5=2*(3*k+2)-6 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-6+1=2*(3*k+2)-5 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(5:ℕ)=2*(3*(k:ℤ)+2)-6 := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(6:ℕ)=2*(3*(k:ℤ)+2)-5 := by omega
  rw [hr]
  refine optionLink id id ?_ ?_
  · intro p hp he
    have hp' : inRow (rowBounds (3*(k:ℤ)+2) (2*(3*(k:ℤ)+2)-6)) p := by
      simpa only [terminalGeometric,hz] using hp
    obtain ⟨hq,hb⟩ := ((post_defect_literal_rows k hk hn).1 p).1.mp ⟨hp',he⟩
    obtain ⟨hl,hs⟩ := ((post_defect_literal_rows k hk hn).1 p).2 hp' he
    exact ⟨by simpa only [id_eq,terminalGeometric,hz'] using hq,hb,hl,
      by simpa only [id_eq,hr'] using hs⟩
  · intro q hq hb
    have hq' : inRow (rowBounds (3*(k:ℤ)+2) (2*(3*(k:ℤ)+2)-5)) q := by
      simpa only [terminalGeometric,hz'] using hq
    obtain ⟨hp,he⟩ := ((post_defect_literal_rows k hk hn).1 q).1.mpr ⟨hq',hb⟩
    exact ⟨by simpa only [id_eq,terminalGeometric,hz] using hp,he,rfl⟩

private def terminalLink6 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 6) (terminalFrame k 6) (terminalFrame k 7) := by
  have hr : terminalRank k 6=2*(3*k+2)-5 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-5+1=2*(3*k+2)-4 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(6:ℕ)=2*(3*(k:ℤ)+2)-5 := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(7:ℕ)=2*(3*(k:ℤ)+2)-4 := by omega
  rw [hr]
  refine optionLink (exchange (2*(k-1)) (k+2*(k-1)))
    (undoExchange (2*(k-1)) (k+2*(k-1))) ?_ ?_
  · intro p hp _
    obtain ⟨hq,hb,hl,hs⟩ := (post_defect_literal_rows k hk hn).2.1 p
      (by simpa only [terminalGeometric,hz] using hp)
    exact ⟨by simpa only [terminalGeometric,hz'] using hq,hb,hl,
      by simpa only [hr'] using hs⟩
  · intro q hq hb
    have ht := (post_defect_exchange_rows k hk hn q).2.mp
      ⟨by simpa only [terminalGeometric,hz'] using hq,hb⟩
    obtain ⟨hp,he⟩ := (post_defect_exchange_edges k hn).2 q ht
    have hm := (post_defect_exchange_rows k hk hn _).1.mpr hp
    exact ⟨by simpa only [terminalGeometric,hz] using hm,id,he⟩

private def terminalLink7 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 7) (terminalFrame k 7) (terminalFrame k 8) := by
  have hr : terminalRank k 7=2*(3*k+2)-4 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-4+1=2*(3*k+2)-3 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(7:ℕ)=2*(3*(k:ℤ)+2)-4 := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(8:ℕ)=2*(3*(k:ℤ)+2)-3 := by omega
  rw [hr]
  refine optionLink preSwapNext phaseOneStraightBack ?_ ?_
  · intro p hp he
    obtain ⟨hq,_,hl,hs⟩ := (pre_swap_step k hk hn).1 p
      (by simpa only [terminalGeometric,hz] using hp) he
    exact ⟨by simpa only [terminalGeometric,hz'] using hq,id,hl,by simpa only [hr'] using hs⟩
  · intro q hq _
    obtain ⟨hp,he,hm⟩ := (pre_swap_step k hk hn).2 q
      (by simpa only [terminalGeometric,hz'] using hq)
    exact ⟨by simpa only [terminalGeometric,hz] using hp,he,hm⟩

private def terminalLink8 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 8) (terminalFrame k 8) (terminalFrame k 9) := by
  have hr : terminalRank k 8=2*(3*k+2)-3 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-3+1=2*(3*k+2)-2 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(8:ℕ)=2*(3*(k:ℤ)+2)-3 := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(9:ℕ)=2*(3*(k:ℤ)+2)-2 := by omega
  rw [hr]
  refine optionLink (freshSwapNext k) (freshSwapBack k) ?_ ?_
  · intro p hp he
    obtain ⟨hq,hb,_,hl,hs⟩ := (fresh_swap_step k hk hn).1 p
      (by simpa only [terminalGeometric,hz] using hp) he
    exact ⟨by simpa only [terminalGeometric,hz'] using hq,hb,hl,by simpa only [hr'] using hs⟩
  · intro q hq hb
    obtain ⟨hp,he,hm⟩ := (fresh_swap_step k hk hn).2 q
      (by simpa only [terminalGeometric,hz'] using hq) hb
    exact ⟨by simpa only [terminalGeometric,hz] using hp,he,hm⟩

private def terminalLink9 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 9) (terminalFrame k 9) (terminalFrame k 10) := by
  have hr : terminalRank k 9=2*(3*k+2)-2 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-2+1=2*(3*k+2)-1 := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(9:ℕ)=2*(3*(k:ℤ)+2)-2 := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(10:ℕ)=2*(3*(k:ℤ)+2)-1 := by omega
  rw [hr]
  refine optionLink (exchange (3*k-3) (3*k+1)) (undoExchange (3*k-3) (3*k+1)) ?_ ?_
  · intro p hp _
    obtain ⟨hq,_,hl,hs⟩ := (late_exchange_step k hk hn).1 p
      (by simpa only [terminalGeometric,hz] using hp)
    exact ⟨by simpa only [terminalGeometric,hz'] using hq,id,hl,by simpa only [hr'] using hs⟩
  · intro q hq _
    obtain ⟨hp,he⟩ := (late_exchange_step k hk hn).2 q
      (by simpa only [terminalGeometric,hz'] using hq)
    exact ⟨by simpa only [terminalGeometric,hz] using hp,id,he⟩

private def terminalLink10 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 10) (terminalFrame k 10) (terminalFrame k 11) := by
  have hr : terminalRank k 10=2*(3*k+2)-1 := by unfold terminalRank; omega
  have hr' : 2*(3*k+2)-1+1=2*(3*k+2) := by omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(10:ℕ)=2*(3*(k:ℤ)+2)-1 := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(11:ℕ)=2*(3*(k:ℤ)+2) := by omega
  rw [hr]
  refine optionLink (exchange (3*k) (3*k+2)) (undoExchange (3*k) (3*k+2)) ?_ ?_
  · intro p hp he
    obtain ⟨hq,_,hl,hs⟩ := (exit_step k hk hn).1 p
      (by simpa only [terminalGeometric,hz] using hp) he
    exact ⟨by simpa only [terminalGeometric,hz'] using hq,id,hl,by simpa only [hr'] using hs⟩
  · intro q hq _
    obtain ⟨hp,he,hm⟩ := (exit_step k hk hn).2 q
      (by simpa only [terminalGeometric,hz'] using hq)
    exact ⟨by simpa only [terminalGeometric,hz] using hp,he,hm⟩

private def terminalLink11 (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowLink (3*k+2) (terminalRank k 11) (terminalFrame k 11) (terminalFrame k 12) := by
  have hr : terminalRank k 11=2*(3*k+2) := by unfold terminalRank; omega
  have hz : 2*(3*(k:ℤ)+2)-11+↑(11:ℕ)=2*(3*(k:ℤ)+2) := by omega
  have hz' : 2*(3*(k:ℤ)+2)-11+↑(12:ℕ)=2*(3*(k:ℤ)+2)+1 := by omega
  rw [hr]
  refine optionLink id id ?_ ?_
  · intro p hp he
    have hq := (suffix_entry_step k hk hn p).1.mp ⟨by simpa only [terminalGeometric,hz] using hp,he⟩
    obtain ⟨hl,hs⟩ := (suffix_entry_step k hk hn p).2 hq
    exact ⟨by simpa only [terminalGeometric,hz',id_eq] using hq,id,hl,hs⟩
  · intro q hq _
    obtain ⟨hp,he⟩ := (suffix_entry_step k hk hn q).1.mpr
      (by simpa only [terminalGeometric,hz',id_eq] using hq)
    exact ⟨by simpa only [terminalGeometric,hz,id_eq] using hp,he,rfl⟩

/-- Departures from the twelve rows between the regular and reflected portions. -/
def terminalLink (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i<12) :
    RowLink (3*k+2) (terminalRank k i) (terminalFrame k i) (terminalFrame k (i+1)) :=
  match i with
  | 0 => terminalLink0 k hk hn
  | 1 => terminalLink1 k hn
  | 2 => terminalLink2 k hn
  | 3 => terminalLink3 k hk hn
  | 4 => terminalLink4 k hk hn
  | 5 => terminalLink5 k hk hn
  | 6 => terminalLink6 k hk hn
  | 7 => terminalLink7 k hk hn
  | 8 => terminalLink8 k hk hn
  | 9 => terminalLink9 k hk hn
  | 10 => terminalLink10 k hk hn
  | 11 => terminalLink11 k hk hn
  | i+12 => False.elim (by omega)

/-- The final birth occupies the smaller ordinate, while the continuation
at the previous high ordinate moves up. -/
theorem terminal_fresh_port (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hb : (terminalFrame k 9).born p) :
    (terminalFrame k 9).row p ∧ (terminalFrame k 9).label p=terminalRank k 9 ∧
      rowPoint (3*k+2) (terminalRank k 9) p=⟨0,3*k+2-2,3*k+2⟩ := by
  change p=(false,3*k) at hb
  subst p
  have hr : terminalRank k 9=2*(3*k+2)-2 := by unfold terminalRank; omega
  obtain ⟨hl,hp,he⟩ := fresh_swap_birth k hn
  refine ⟨?_,?_,hr ▸ ?_⟩
  · have hz := tail_rows_even k hk hn (-2) (by omega) (by omega)
    have ha : 2*(3*(k:ℤ)+2)-11+↑(9:ℕ)=2*(3*(k:ℤ)+2)+(-2) := by omega
    simp only [terminalFrame,labelledFrame,terminalGeometric,ha,hz]
    simp [inRow,tailOffsets]
    omega
  · simp only [terminalFrame,labelledFrame,hl,Option.getD_some,hr,he]
  · simpa only [hr] using hp

theorem terminal_end_age (k i : ℕ) (hn : 10≤k) (hi : i≤12) (p : Position)
    (he : (terminalFrame k i).ended p) :
    terminalRank k i=(terminalFrame k i).label p+(3*k+2)+2 := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
      i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0=1 ∧ _ ∨ 0=2 ∧ _ at he
    omega
  all_goals simp only [terminalFrame,labelledFrame,port,noPort] at he
  · subst p
    simp only [terminalRank,terminalFrame,labelledFrame,ite_true,Option.getD_some]
    omega
  · subst p
    simp only [terminalRank,terminalFrame,labelledFrame,terminal_second_end,Option.getD_some]
    omega
  · subst p
    simp only [terminalRank,terminalFrame,labelledFrame,(defect_first_ports k hn).2.2.2.2.2.1,
      Option.getD_some]
    omega
  · subst p
    simp only [terminalRank,terminalFrame,labelledFrame,(post_defect_flat_ports k hn).1,Option.getD_some]
    omega
  · subst p
    have h : (false,2*k-2)=(false,2*(k-1)) := by congr 1; omega
    simp only [terminalRank,terminalFrame,labelledFrame,h,(post_defect_exchange_ports k hn).2.2.1,
      Option.getD_some]
    omega
  · subst p
    simp only [terminalRank,terminalFrame,labelledFrame,(pre_swap_endpoints k hn).1,Option.getD_some]
    omega
  · subst p
    simp only [terminalRank,terminalFrame,labelledFrame,(suffix_entry_ends k hn).1,Option.getD_some]
    omega
  · subst p
    simp only [terminalRank,terminalFrame,labelledFrame,(suffix_entry_ends k hn).2.2.1,Option.getD_some]
    omega

/-- The entire linked sequence. Outside its finite horizon its domain is empty. -/
def linkedFrame (k r : ℕ) : RowFrame :=
  if r<terminalRank k 0 then throughRegularFrame k r
  else if r<terminalRank k 12 then terminalFrame k (r-terminalRank k 0)
  else if r≤3*(3*k+2) then suffixFrame k r
  else ⟨fun _ => False,fun _ => 0,fun _ => False,fun _ => False⟩

def linkedStep (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*(3*k+2)) :
    RowLink (3*k+2) r (linkedFrame k r) (linkedFrame k (r+1)) := by
  have hsep : terminalRank k 0<terminalRank k 12 := by unfold terminalRank; omega
  have hlast : r+1≤3*(3*k+2) := by omega
  by_cases ha : r<terminalRank k 0
  · have hs := throughRegularLink k r hk hn (by simpa [terminalRank] using ha)
    have h0 : linkedFrame k r=throughRegularFrame k r := by simp [linkedFrame,ha]
    rw [h0]
    by_cases hb : r+1<terminalRank k 0
    · simpa only [linkedFrame,hb,ite_true] using hs
    · have he : r+1=terminalRank k 0 := by omega
      have ht : linkedFrame k (r+1)=terminalFrame k 0 := by
        rw [he]
        simp [linkedFrame,hsep]
      rw [ht]
      rwa [he,terminal_prefix_join k hn] at hs
  · by_cases hb : r<terminalRank k 12
    · let i := r-terminalRank k 0
      have hi : i<12 := by dsimp [i]; unfold terminalRank at *; omega
      have he : terminalRank k i=r := by dsimp [i]; unfold terminalRank at ha ⊢; omega
      have ht : r+1-terminalRank k 0=i+1 := by dsimp [i]; omega
      have h1 : ¬r+1<terminalRank k 0 := by omega
      have h0 : linkedFrame k r=terminalFrame k i := by simp [linkedFrame,ha,hb,i]
      rw [h0]
      have hs := terminalLink k i hk hn hi
      rw [he] at hs
      by_cases hc : r+1<terminalRank k 12
      · simpa only [linkedFrame,h1,hc,ite_false,ite_true,ht] using hs
      · have hj : i+1=12 := by dsimp [i]; unfold terminalRank at *; omega
        have he' : r+1=terminalRank k 12 := by omega
        have hF : linkedFrame k (r+1)=suffixFrame k (terminalRank k 12) := by
          rw [linkedFrame,ite_eq_right h1,ite_eq_right hc,ite_eq_left hlast,he']
        rw [hj] at hs
        rw [hF]
        exact hs.reframe (RowFrame.Agrees.refl _) (terminal_suffix_join k hk hn)
    · have hc : ¬r+1<terminalRank k 12 := by omega
      have hd : ¬r+1<terminalRank k 0 := by omega
      have hh : r≤3*(3*k+2) := by omega
      rw [linkedFrame,ite_eq_right ha,ite_eq_right hb,ite_eq_left hh,
        linkedFrame,ite_eq_right hd,ite_eq_right hc,ite_eq_left hlast]
      exact suffixLink k r hk hn (by unfold terminalRank at hb; omega) hr

theorem linked_bound (k r : ℕ) (hn : 10≤k) (p : Position) (hp : (linkedFrame k r).row p) :
    r≤3*(3*k+2) := by
  by_contra! h
  have h₀ : ¬r<terminalRank k 0 := by unfold terminalRank; omega
  have h₁ : ¬r<terminalRank k 12 := by unfold terminalRank; omega
  simp only [linkedFrame,h₀,h₁,not_le.mpr h,ite_false] at hp

theorem terminal_row (k i : ℕ) (hn : 10≤k) (hi : i≤12) (p : Position) :
    (terminalFrame k i).row p ↔
      if i=3 then terminalDefectPosition k p else
      if i=4 then defectMiddlePosition k p else geometricRow k (terminalRank k i) p := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
      i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hr : 3*k+2+3*(k-3)+0=terminalRank k 0 := by unfold terminalRank; omega
    simp [terminalFrame,regularFrame,hr]
  all_goals simp [terminalFrame,labelledFrame,terminalGeometric,geometricRow,terminal_cast _ _ hn]

theorem terminal_birth_unique (k i : ℕ) (hi : i≤12) (p q : Position)
    (hp : (terminalFrame k i).born p) (hq : (terminalFrame k i).born q) : p=q := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
      i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (0=0 ∧ p=(false,k+1+2*(k-3))) ∨ (0=1 ∧ p=(false,k+2+2*(k-3))) at hp
    change (0=0 ∧ q=(false,k+1+2*(k-3))) ∨ (0=1 ∧ q=(false,k+2+2*(k-3))) at hq
    simp at hp hq
    exact hp.trans hq.symm
  all_goals
    simp only [terminalFrame,labelledFrame,port,noPort] at hp hq
  all_goals exact hp.trans hq.symm

theorem terminal_birth_after_entry (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : 0<i) (hj : i≤12)
    (p : Position) (hb : (terminalFrame k i).born p) :
    (terminalFrame k i).row p ∧ (terminalFrame k i).label p=terminalRank k i := by
  have hs : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [terminalFrame,labelledFrame,port,noPort] at hb
  · subst p
    have hr : 2*(3*(k:ℤ)+2)-11+↑(1:ℕ)=3*(k:ℤ)+2+3*↑(k-3)+1 := by omega
    have hf := (regular_row_formula (k:ℤ) (↑(k-3)) (by omega) (by omega)).2.1
    refine ⟨?_,?_⟩
    · change terminalGeometric k 1 (false,k+2+2*(k-3))
      unfold terminalGeometric
      dsimp only
      rw [hr,hf]
      simp [inRow]; omega
    · have he : (false, k+2+2*(k-3)) ≠ (false,2*(k-3)) := by simp
      simp only [terminalFrame,labelledFrame,ite_eq_right he,terminal_first_birth k hn,Option.getD_some,
        terminalD,terminalC,terminalRank]
      omega
  · subst p
    refine ⟨Or.inr rfl,?_⟩
    simp only [terminalFrame,labelledFrame,(terminal_third_transport k hn).2.1,
      Option.getD_some,terminalC,terminalRank]
    omega
  · subst p
    obtain ⟨_,_,_,_,_,_,_,hl,hr⟩ := defect_first_ports k hn
    refine ⟨?_,?_⟩
    · have hz := tail_rows_even k hk hn (-7) (by omega) (by omega)
      change (inRow (rowBounds (3*(k:ℤ)+2) (2*(3*(k:ℤ)+2)-7)) (false,defectHigh k) ∧ _) ∨ _
      apply Or.inl
      rw [show 2*(3*(k:ℤ)+2)-7=2*(3*(k:ℤ)+2)+(-7) by omega,hz]
      simp [inRow,tailOffsets,defectHigh]
      omega
    · simp only [terminalFrame,labelledFrame,hl,Option.getD_some,terminalRank,terminalD,terminalC]
      omega
  · subst p
    obtain ⟨_,_,hl,hr⟩ := post_defect_flat_ports k hn
    refine ⟨?_,?_⟩
    · have hz := tail_rows_even k hk hn (-5) (by omega) (by omega)
      have hh : 2*(3*(k:ℤ)+2)-11+↑(6:ℕ)=2*(3*(k:ℤ)+2)+(-5) := by omega
      change terminalGeometric k 6 (false,k+1+2*(k-1))
      unfold terminalGeometric
      dsimp only
      rw [hh,hz]
      simp [inRow,tailOffsets]; omega
    · simp only [terminalFrame,labelledFrame,hl,Option.getD_some,terminalRank,terminalC]
      omega
  · subst p
    obtain ⟨_,_,_,_,_,_,_,_,hl,hr⟩ := post_defect_exchange_ports k hn
    refine ⟨?_,?_⟩
    · have hz := tail_rows_even k hk hn (-4) (by omega) (by omega)
      have hh : 2*(3*(k:ℤ)+2)-11+↑(7:ℕ)=2*(3*(k:ℤ)+2)+(-4) := by omega
      change terminalGeometric k 7 (false,k+1+2*(k-1)+1)
      unfold terminalGeometric
      dsimp only
      rw [hh,hz]
      simp [inRow,tailOffsets]; omega
    · simp only [terminalFrame,labelledFrame,hl,Option.getD_some,terminalRank,terminalD,terminalC]
      omega
  · exact ⟨(terminal_fresh_port k hk hn _ hb).1,(terminal_fresh_port k hk hn _ hb).2.1⟩

end ArmstrongInnerShell.Interface

end

section

-- ScheduleDomain
namespace ArmstrongInnerShell.Interface

private theorem unrestricted_nonneg (s : ℤ) : 0≤unrestricted s := by
  unfold unrestricted
  split <;> omega

/-- Subtracting a full progression of step six clips the unrestricted
coefficient at its length. -/
private theorem unrestricted_clip (s t : ℤ) (ht : 0≤t) :
    unrestricted s-unrestricted (s-6*t)=min t (unrestricted s) := by
  by_cases hs : s<0
  · simp [unrestricted,hs,show s-6*t<0 by omega,Int.min_eq_right ht]
  · by_cases hl : s-6*t<0
    · have hle : unrestricted s≤t := by
        simp only [unrestricted,hs,ite_false]
        omega
      rw [Int.min_eq_right hle, show unrestricted (s-6*t)=0 by simp [unrestricted,hl], Int.sub_zero]
    · have hshift₂ : (s-6*t+2)/2=(s+2)/2-3*t := by omega
      have hshift₃ : (s-6*t+2)/3=(s+2)/3-2*t := by omega
      have hge : t≤unrestricted s := by
        have h := unrestricted_nonneg (s-6*t)
        simp only [unrestricted,hs,hl,ite_false,hshift₂,hshift₃] at h ⊢
        omega
      rw [Int.min_eq_left hge]
      simp only [unrestricted,hs,hl,ite_false,hshift₂,hshift₃]
      omega

private theorem unrestricted_le_gap (a b : ℤ) (h : a+6≤b) :
    unrestricted a≤unrestricted b := by
  unfold unrestricted
  split <;> split <;> omega

/-- The interval truncation removes a nonnegative count at both ends. -/
theorem oldPortCount_nonneg (t r d : ℤ) (ht : 5≤t) :
    0≤oldPortCount (6*t+2) r d := by
  let a := r-d-4
  let b := r-d-(6*t+2)-1
  have hb : r-d-(6*t+2)-2=a-6*t := by dsimp [a]; omega
  have hc : r-d-2*(6*t+2)+1=b-6*t := by dsimp [b]; omega
  have hgap : b+6≤a := by dsimp [a,b]; omega
  have h₁ := unrestricted_clip a t (by omega)
  have h₂ := unrestricted_clip b t (by omega)
  have h := min_le_min_left t (unrestricted_le_gap b a hgap)
  unfold oldPortCount
  dsimp only
  rw [hb,hc]
  change 0≤unrestricted a-unrestricted (a-6*t)-unrestricted b+unrestricted (b-6*t)
  omega

private theorem upper_le_caps (k : ℕ) (hk : k%2=0) (hn : 10≤k) (r d : ℤ) :
    let n : ℤ := 3*(k:ℤ)+2
    upperRow n r d≤(r-d)/2 ∧ upperRow n r d≤n-d := by
  have h := oldPortCount_nonneg ((k:ℤ)/2) r d (by omega)
  rw [show 6*((k:ℤ)/2)+2=3*(k:ℤ)+2 by omega] at h
  unfold upperRow
  dsimp only
  split <;> omega

theorem geometric_row_decode (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : geometricRow k r p) :
    fits (3*k+2) (rowPoint (3*k+2) r p) ∧ (rowPoint (3*k+2) r p).rank=r ∧
      layer (3*k+2) (rowPoint (3*k+2) r p)≤1 ∧ position (3*k+2) (rowPoint (3*k+2) r p)=p := by
  rcases p with ⟨a,y⟩
  cases a
  · have hf := upper_le_caps k hk hn (r:ℤ) 0
    have hi := upper_le_caps k hk hn (3*(3*(k:ℤ)+2)-(r:ℤ)) 0
    simp only [geometricRow,rowBounds,inRow,Bool.false_eq_true,ite_false,lowerRow] at hp
    apply rowPoint_fits <;> simp only [Bool.false_eq_true, ite_false] <;> omega
  · have hf := upper_le_caps k hk hn (r:ℤ) 1
    have hi := upper_le_caps k hk hn (3*(3*(k:ℤ)+2)-(r:ℤ)) 1
    simp only [geometricRow,rowBounds,inRow,ite_true,lowerRow] at hp
    apply rowPoint_fits <;> simp only [ite_true] <;> omega

theorem through_regular_row (k r : ℕ) (p : Position) :
    (throughRegularFrame k r).row p ↔ geometricRow k r p := by
  unfold throughRegularFrame
  split
  · unfold prefixFrame
    split
    · rfl
    · rename_i h
      split
      · have he : 3*k+2-1+(r-(3*k+2-1))=r := by omega
        simp only [seamFrame,he]
      · rename_i h'
        have he : 3*k+2+3+(r-(3*k+2+3))=r := by omega
        simp only [earlyFrame,he]
  · rename_i h
    have he : 3*k+2+3*((r-(3*k+2))/3)+(r-(3*k+2))%3=r := by omega
    simp only [regularFrame,he]

/-- The joined schedule uses the geometric rows except at the two
consecutive rows displaced by the inherited swap. -/
theorem linked_row (k r : ℕ) (hn : 10≤k) (hr : r≤3*(3*k+2)) (p : Position) :
    (linkedFrame k r).row p ↔
    if r=terminalRank k 3 then terminalDefectPosition k p else
    if r=terminalRank k 4 then defectMiddlePosition k p else geometricRow k r p := by
  unfold linkedFrame
  split
  · rename_i h
    have h3 : r≠terminalRank k 3 := by unfold terminalRank at h ⊢; omega
    have h4 : r≠terminalRank k 4 := by unfold terminalRank at h ⊢; omega
    simp only [h3,h4,ite_false,through_regular_row k r]
  · rename_i hl
    split
    · rename_i hh
      let i := r-terminalRank k 0
      change (terminalFrame k i).row p ↔ _
      have hi : i≤12 := by dsimp [i]; unfold terminalRank at *; omega
      have he : terminalRank k i=r := by dsimp [i]; unfold terminalRank at hl ⊢; omega
      have h3 : i=3 ↔ r=terminalRank k 3 := by dsimp [i]; unfold terminalRank at *; omega
      have h4 : i=4 ↔ r=terminalRank k 4 := by dsimp [i]; unfold terminalRank at *; omega
      simp only [terminal_row k i hn hi p,he,h3,h4]
    · rename_i hh
      have h3 : r≠terminalRank k 3 := by unfold terminalRank at hh ⊢; omega
      have h4 : r≠terminalRank k 4 := by unfold terminalRank at hh ⊢; omega
      simp only [h3,h4,ite_false,suffixFrame]

theorem linked_decode (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : (linkedFrame k r).row p) :
    fits (3*k+2) (rowPoint (3*k+2) r p) ∧ (rowPoint (3*k+2) r p).rank=r ∧
      layer (3*k+2) (rowPoint (3*k+2) r p)≤1 ∧ position (3*k+2) (rowPoint (3*k+2) r p)=p := by
  have hr := linked_bound k r hn p hp
  have h := (linked_row k r hn hr p).mp hp
  by_cases h3 : r=terminalRank k 3
  · subst r
    have hp' := (defect_row_models k hk hn p).1.mp (by simpa only [ite_eq_left rfl,ite_true] using h)
    rcases p with ⟨a,y⟩
    cases a <;>
      simp [defectStart,defectLow,defectHigh] at hp' <;>
      apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true,terminalRank] <;> omega
  · by_cases h4 : r=terminalRank k 4
    · subst r
      have hp' := (defect_row_models k hk hn p).2.1.mp
        (by simpa only [ite_eq_right h3,ite_eq_left rfl,ite_true] using h)
      rcases p with ⟨a,y⟩
      cases a <;>
        simp [defectMiddle,defectLow,defectHigh] at hp' <;>
        apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true,terminalRank] <;> omega
    · exact geometric_row_decode k r hk hn p (by simpa only [h3,h4,ite_false] using h)

end ArmstrongInnerShell.Interface

end

section

-- OldPortCoefficient
namespace ArmstrongInnerShell.Interface

private theorem unrestricted_parity (s : ℤ) :
    unrestricted s=max 0 ((s-3*(s%2))/6+1) := by
  unfold unrestricted
  rcases (show s%6=0 ∨ s%6=1 ∨ s%6=2 ∨ s%6=3 ∨ s%6=4 ∨ s%6=5 by omega) with
    h|h|h|h|h|h <;>
    simp only [max_def] <;> split <;> split <;> omega

private def clip (t x : ℤ) : ℤ := min t (max 0 x)

private theorem clip_unrestricted (s t : ℤ) (ht : 0≤t) :
    unrestricted s-unrestricted (s-6*t)=clip t ((s-3*(s%2))/6+1) := by
  rw [unrestricted_parity,unrestricted_parity]
  have hmod : (s-6*t)%2=s%2 := by omega
  rw [hmod,show (s-6*t-3*(s%2))/6=(s-3*(s%2))/6-t by omega]
  unfold clip
  rw [show (s-3*(s%2))/6-t+1=(s-3*(s%2))/6+1-t by omega]
  generalize (s-3*(s%2))/6+1=x
  simp only [min_def,max_def]
  repeat' split
  all_goals omega

/-- Parity picks exactly one of the two positive progressions. -/
def oldOffset (s : ℤ) : ℤ := 3*(s%2)

def oldStepTwoMax (t s : ℤ) : ℤ := 3*t-oldOffset s

def oldIndexLow (t s : ℤ) : ℤ := max 0 ((s-oldOffset s-2*oldStepTwoMax t s+5)/6)

def oldIndexHigh (t s : ℤ) : ℤ := min (t-1) ((s-oldOffset s)/6)

def oldIndexWindow (t s : ℤ) : Finset ℤ :=
  (Finset.range (oldIndexHigh t s-oldIndexLow t s+1).toNat).image
    (fun i : ℕ => oldIndexLow t s+(i:ℤ))

theorem mem_old_window (t s j : ℤ) :
    j∈oldIndexWindow t s ↔ oldIndexLow t s≤j ∧ j≤oldIndexHigh t s := by
  simp only [oldIndexWindow,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨(j-oldIndexLow t s).toNat,by omega,by omega⟩

private theorem clip_sub_clip (t u l : ℤ) (ht : 0≤t) (hl : l≤u) :
    clip t u-clip t l=max 0 (min (t-1) (u-1)-max 0 l+1) := by
  unfold clip
  simp only [min_def,max_def]
  repeat' split
  all_goals omega

theorem old_count_eq_window_length (t r d : ℤ) (ht : 1≤t) :
    let s := r-d-4
    oldPortCount (6*t+2) r d = max 0 (oldIndexHigh t s-oldIndexLow t s+1) := by
  let s := r-d-4
  let b := s-(6*t-1)
  have h₀ : r-d-(6*t+2)-2=s-6*t := by dsimp [s]; omega
  have h₁ : r-d-(6*t+2)-1=b := by dsimp [s,b]; omega
  have h₂ : r-d-2*(6*t+2)+1=b-6*t := by dsimp [s,b]; omega
  have h₃ : (b-3*(b%2))/6+1=(s-oldOffset s-2*oldStepTwoMax t s+5)/6 := by
    have hs : s%2=0 ∨ s%2=1 := by omega
    rcases hs with h|h
    · have hb : b%2=1 := by dsimp [b]; omega
      unfold oldStepTwoMax oldOffset
      rw [h,hb]
      dsimp [b]
      omega
    · have hb : b%2=0 := by dsimp [b]; omega
      unfold oldStepTwoMax oldOffset
      rw [h,hb]
      dsimp [b]
      omega
  have h₄ : (s-oldOffset s-2*oldStepTwoMax t s+5)/6≤(s-oldOffset s)/6+1 := by
    unfold oldStepTwoMax oldOffset
    omega
  unfold oldPortCount
  dsimp only
  rw [h₀,h₁,h₂]
  change unrestricted s-unrestricted (s-6*t)-unrestricted b+unrestricted (b-6*t)=_
  rw [show unrestricted s-unrestricted (s-6*t)-unrestricted b+unrestricted (b-6*t)=
      (unrestricted s-unrestricted (s-6*t))-(unrestricted b-unrestricted (b-6*t)) by omega]
  rw [clip_unrestricted s t (by omega),clip_unrestricted b t (by omega),h₃]
  change clip t ((s-oldOffset s)/6+1)-clip t _=_
  simpa only [Int.add_sub_cancel,oldIndexHigh,oldIndexLow] using
    clip_sub_clip t ((s-oldOffset s)/6+1) ((s-oldOffset s-2*oldStepTwoMax t s+5)/6) (by omega) h₄

theorem old_count_eq_window_card (t r d : ℤ) (ht : 1≤t) :
    oldPortCount (6*t+2) r d = ((oldIndexWindow t (r-d-4)).card:ℤ) := by
  rw [old_count_eq_window_length t r d ht,oldIndexWindow,Finset.card_image_of_injective,
    Finset.card_range]
  · omega
  · intro a b he
    change oldIndexLow t (r-d-4)+(a:ℤ)=oldIndexLow t (r-d-4)+(b:ℤ) at he
    omega

/-- Each surviving index has exactly one step-two coordinate. -/
theorem old_window_iff (t s j : ℤ) :
    j∈oldIndexWindow t s ↔
    0≤j ∧ j<t ∧ ∃! i : ℤ, 0≤i ∧ i≤oldStepTwoMax t s ∧ 6*j+oldOffset s+2*i=s := by
  have hp : (s-oldOffset s-6*j)%2=0 := by unfold oldOffset; omega
  simp only [mem_old_window,oldIndexLow,oldIndexHigh,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩
    refine ⟨h₀,by omega,(s-oldOffset s-6*j)/2,⟨by omega,by omega,by omega⟩,?_⟩
    intro i hi
    omega
  · rintro ⟨h₀,h₁,i,hi,_⟩
    exact ⟨⟨h₀,by omega⟩,by omega,by omega⟩

/-- The finite pairs in the positive progression formula for old width
`6*t-2`, with the parity shift `oldOffset s` read from the rank. -/
def oldStartPairs (t s : ℤ) : Finset (ℤ × ℤ) :=
  let pairs := Finset.range (oldStepTwoMax t s+1).toNat ×ˢ Finset.range t.toNat
  (pairs.image (fun (p : ℕ × ℕ) => ((p.1:ℤ),(p.2:ℤ)))).filter
    (fun p => 2*p.1+6*p.2+oldOffset s=s)

theorem mem_old_start_pairs (t s i j : ℤ) :
    (i,j)∈oldStartPairs t s ↔
      0≤i ∧ i≤oldStepTwoMax t s ∧ 0≤j ∧ j<t ∧ 2*i+6*j+oldOffset s=s := by
  simp only [oldStartPairs,Finset.mem_filter,Finset.mem_image,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨ha,hb⟩,hp⟩,h⟩
    simp only [Prod.mk.injEq] at hp
    exact ⟨by omega,by omega,by omega,by omega,h⟩
  · rintro ⟨hi,hi',hj,hj',h⟩
    refine ⟨⟨(i.toNat,j.toNat),⟨by omega,by omega⟩,?_⟩,h⟩
    simp only [Prod.mk.injEq]
    omega

theorem old_start_pairs_card (t s : ℤ) :
    (oldStartPairs t s).card=(oldIndexWindow t s).card := by
  let f j := ((s-oldOffset s-6*j)/2,j)
  have himage : (oldIndexWindow t s).image f=oldStartPairs t s := by
    ext ⟨i,j⟩
    rw [Finset.mem_image,mem_old_start_pairs]
    constructor
    · rintro ⟨b,hb,hp⟩
      have h := (old_window_iff t s b).mp hb
      obtain ⟨hl,hh,c,⟨hc₀,hc₁,hc₂⟩,_⟩ := h
      change ((s-oldOffset s-6*b)/2,b)=(i,j) at hp
      simp only [Prod.mk.injEq] at hp
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    · rintro ⟨hi,hi',hj,hj',h⟩
      have hm : j∈oldIndexWindow t s :=
        (old_window_iff t s j).mpr ⟨hj,hj',i,⟨hi,hi',by omega⟩,by intro a ha; omega⟩
      refine ⟨j,hm,?_⟩
      simp only [f,Prod.mk.injEq,and_true]
      omega
  rw [←himage,Finset.card_image_of_injective]
  intro a b h
  exact congrArg Prod.snd h

theorem old_count_eq_pair_card (t r d : ℤ) (ht : 1≤t) :
    oldPortCount (6*t+2) r d = ((oldStartPairs t (r-d-4)).card:ℤ) := by
  rw [old_start_pairs_card,old_count_eq_window_card t r d ht]

/-- The support of the old start polynomial. -/
theorem old_index_support (t s j : ℤ) (hj : j∈oldIndexWindow t s) :
    0≤s ∧ s≤12*t-6 := by
  obtain ⟨hl,hh,i,⟨hi,hi',he⟩,_⟩ := (old_window_iff t s j).mp hj
  have hz : 0≤oldOffset s := by unfold oldOffset; omega
  unfold oldStepTwoMax at hi'
  omega

/-- Signed bounds for the coefficient on its support. -/
theorem positive_old_count_bounds (t r d : ℤ) (ht : 1≤t) (hp : 0<oldPortCount (6*t+2) r d) :
    let s := r-d-4
    0≤s ∧ s≤12*t-6 ∧
      oldPortCount (6*t+2) r d≤s/2+1 ∧
      oldPortCount (6*t+2) r d≤(12*t-6-s)/2+1 := by
  let s := r-d-4
  have h := old_count_eq_window_length t r d ht
  dsimp only at h
  change oldPortCount (6*t+2) r d=max 0 (oldIndexHigh t s-oldIndexLow t s+1) at h
  have hle : oldIndexLow t s≤oldIndexHigh t s := by omega
  have hm : oldIndexLow t s∈oldIndexWindow t s :=
    (mem_old_window t s _).mpr ⟨le_rfl,hle⟩
  obtain ⟨hs,hs'⟩ := old_index_support t s _ hm
  refine ⟨hs,hs',?_,?_⟩
  · have hl : 0≤oldIndexLow t s := le_max_left _ _
    have hh : oldIndexHigh t s≤(s-oldOffset s)/6 := min_le_right _ _
    have ho : 0≤oldOffset s := by unfold oldOffset; omega
    omega
  · have hl : (s-oldOffset s-2*oldStepTwoMax t s+5)/6≤oldIndexLow t s :=
      le_max_right _ _
    have hh : oldIndexHigh t s≤t-1 := min_le_left _ _
    have ho : 0≤oldOffset s := by unfold oldOffset; omega
    unfold oldStepTwoMax at hl
    omega

/-- Inclusion and exclusion for the prospective width-`n` start count. -/
def nextStartNumeratorCount (n r : ℤ) : ℤ :=
  unrestricted r-unrestricted (r-n-1)-unrestricted (r-n-2)+unrestricted (r-2*n-3)

private theorem unrestricted_difference_four (s : ℤ) :
    unrestricted s-unrestricted (s-4)=(if 0≤s ∧ s%3≠1 then 1 else 0) := by
  have h : s%6=0 ∨ s%6=1 ∨ s%6=2 ∨ s%6=3 ∨ s%6=4 ∨ s%6=5 := by omega
  unfold unrestricted
  rcases h with h|h|h|h|h|h <;>
    (repeat' split) <;> omega

/-- The difference of the two inclusion-exclusion formulas leaves one
new port at each of the two listed residues up to rank `2*n-2`. -/
theorem residual_start_numerator_count (t r : ℤ) (ht : 1≤t) :
    let n := 6*t+2
    nextStartNumeratorCount n r-oldPortCount n r 0=
      if 0≤r ∧ r<2*n-1 ∧ r%3≠1 then 1 else 0 := by
  let n := 6*t+2
  have hn : 0<2*n-1 := by dsimp [n]; omega
  have hr : (r-(2*n-1))%3=r%3 := by dsimp [n]; omega
  change nextStartNumeratorCount n r-oldPortCount n r 0=_
  unfold nextStartNumeratorCount oldPortCount
  dsimp only
  rw [show unrestricted r-unrestricted (r-n-1)-unrestricted (r-n-2)+unrestricted (r-2*n-3)-
      (unrestricted (r-0-4)-unrestricted (r-0-n-2)-unrestricted (r-0-n-1)+
        unrestricted (r-0-2*n+1))=
        (unrestricted r-unrestricted (r-4))-
          (unrestricted (r-(2*n-1))-unrestricted ((r-(2*n-1))-4)) by
        simp only [Int.sub_zero]
        rw [show r-2*n+1=r-(2*n-1) by omega,
          show r-2*n-3=(r-(2*n-1))-4 by omega]
        omega]
  rw [unrestricted_difference_four,unrestricted_difference_four,hr]
  repeat' split
  all_goals omega

/-- The quotient parametrization of the step-three index at the next
width. Subtraction by the even exponent affects only the lower bound. -/
theorem next_count_eq_window_length (t r : ℤ) (ht : 1≤t) :
    let a := 3*(r%2)
    let lo := max 0 ((r-a-(6*t+2)+5)/6)
    let hi := min (t-r%2) ((r-a)/6)
    nextStartNumeratorCount (6*t+2) r=max 0 (hi-lo+1) := by
  let a := 3*(r%2)
  let cap := t+1-r%2
  let u := (r-a)/6+1
  let l := (r-a-(6*t+2)+5)/6
  let b := r-(6*t+2)-2
  have cap0 : 0≤cap := by dsimp [cap]; omega
  have shift_odd (s : ℤ) (hs : s%2=r%2) :
      (s-(6*t+2)-1-3*((s-(6*t+2)-1)%2))/6+1=(s-a)/6+1-cap := by
    have hmod : s%2=0 ∨ s%2=1 := by omega
    unfold a cap
    rcases hmod with h|h <;> omega
  have hb : b%2=r%2 := by dsimp [b]; omega
  have hbl : (b-a)/6+1=l := by dsimp [b,l,a]; omega
  have hu : unrestricted r=max 0 u := unrestricted_parity r
  have hu' : unrestricted (r-(6*t+2)-1)=max 0 (u-cap) := by
    rw [unrestricted_parity,shift_odd r rfl]
  have hl : unrestricted b=max 0 l := by rw [unrestricted_parity,hb]; exact congrArg (max 0) hbl
  have hl' : unrestricted (r-2*(6*t+2)-3)=max 0 (l-cap) := by
    rw [show r-2*(6*t+2)-3=b-(6*t+2)-1 by dsimp [b]; omega,
       unrestricted_parity,shift_odd b hb,hbl]
  have hc (x : ℤ) : max 0 x-max 0 (x-cap)=clip cap x := by
    unfold clip
    simp only [min_def,max_def]
    repeat' split
    all_goals omega
  have hle : l≤u := by dsimp [l,u]; omega
  have H := clip_sub_clip cap u l cap0 hle
  change nextStartNumeratorCount (6*t+2) r=
    max 0 (min (t-r%2) ((r-a)/6)-max 0 l+1)
  unfold nextStartNumeratorCount
  rw [hu,hu',show r-(6*t+2)-2=b from rfl,hl,hl']
  rw [show max 0 u-max 0 (u-cap)-max 0 l+max 0 (l-cap)=clip cap u-clip cap l by
    rw [←hc u,←hc l]; omega]
  simpa only [show cap-1=t-r%2 by dsimp [cap]; omega,
    show u-1=(r-a)/6 by dsimp [u]; omega] using H

theorem next_count_eq_pair_card (t r : ℕ) (ht : 1≤t) :
    nextStartNumeratorCount (6*(t:ℤ)+2) r=((openingStartPairs (2*t) r).card:ℤ) := by
  let s : ℤ := r
  let a := 3*(s%2)
  let lo := max 0 ((s-a-(6*(t:ℤ)+2)+5)/6)
  let hi := min ((t:ℤ)-s%2) ((s-a)/6)
  let window := Finset.range (hi-lo+1).toNat
  let f (i : ℕ) : ℕ × ℕ :=
    let j := 2*(lo+(i:ℤ))+s%2
    (((s-3*j)/2).toNat,j.toNat)
  have hf : (window.image f)=openingStartPairs (2*t) r := by
    ext ⟨u,v⟩
    simp only [Finset.mem_image,window,Finset.mem_range,openingStartPairs,
      Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨i,hi',he⟩
      change (((s-3*(2*(lo+(i:ℤ))+s%2))/2).toNat,
        (2*(lo+(i:ℤ))+s%2).toNat)=(u,v) at he
      simp only [Prod.mk.injEq] at he
      dsimp [hi,lo,a,s] at hi' he
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨⟨hx,hy⟩,he⟩
      have hpar : (v:ℤ)%2=s%2 := by dsimp [s]; omega
      let index : ℤ := (v:ℤ)/2
      have hi₀ : lo≤index := by dsimp [lo,index,a,s]; omega
      have hi₁ : index≤hi := by dsimp [hi,index,a,s]; omega
      refine ⟨(index-lo).toNat,by omega,?_⟩
      simp only [f,Prod.mk.injEq]
      dsimp [s,index] at *
      omega
  rw [next_count_eq_window_length (t:ℤ) (r:ℤ) (by omega),←hf]
  rw [Finset.card_image_of_injOn]
  · simp only [window,Finset.card_range]
    change max 0 (hi-lo+1)=_
    omega
  · intro i hi' j hj he
    simp only [window] at hi' hj
    have h := congrArg Prod.snd he
    dsimp only [f] at h
    have hlo : 0≤lo := le_max_left _ _
    omega

/-- The literal new and old finite coefficients differ by exactly the
canonical shell birth multiplicity. -/
theorem residual_start_pair_count (t r : ℕ) (ht : 1≤t) :
    ((openingStartPairs (2*t) r).card:ℤ)-((oldStartPairs t ((r:ℤ)-4)).card:ℤ)=
      if r<2*(6*t+2)-1 ∧ r%3≠1 then 1 else 0 := by
  have hn := next_count_eq_pair_card t r ht
  have ho := old_count_eq_pair_card (t:ℤ) (r:ℤ) 0 (by omega)
  simp only [Int.sub_zero] at ho
  rw [←hn,←ho]
  have h := residual_start_numerator_count (t:ℤ) (r:ℤ) (by omega)
  dsimp only at h
  have he : (0≤(r:ℤ) ∧ (r:ℤ)<2*(6*(t:ℤ)+2)-1 ∧ (r:ℤ)%3≠1) ↔
      r<2*(6*t+2)-1 ∧ r%3≠1 := by omega
  simpa only [he] using h

end ArmstrongInnerShell.Interface

end

section

-- ScheduleEndpoints
namespace ArmstrongInnerShell.Interface

private structure FramePorts (n r : ℕ) (f : RowFrame) : Prop where
  birth : ∀ p, f.born p → f.row p ∧ f.label p=r
  unique : ∀ p q, f.born p → f.born q → p=q
  endAge : ∀ p, f.ended p → r=f.label p+n+2

private theorem opening_ports (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2) :
    FramePorts (3*k+2) r (openingFrame k r) := by
  constructor
  · intro p hb
    obtain ⟨hp,hl⟩ := opening_birth_rank r p hb
    exact ⟨(opening_row_model k r hk hn hr p).mpr hp,hl⟩
  · intro p q hp hq
    exact hp.2.trans hq.2.symm
  · intro p h
    exact h.elim

private theorem seam_ports (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i≤4) :
    FramePorts (3*k+2) (3*k+2-1+i) (seamFrame k i) := by
  constructor
  · intro p hb
    obtain ⟨hp,hl⟩ := seam_birth_label k i p hb
    have he : ((3*k+2-1+i:ℕ):ℤ)=3*(k:ℤ)+2-1+(i:ℤ) := by omega
    exact ⟨by simpa only [seamFrame,geometricRow,he] using (seam_row_model k i hk hn hi p).mpr hp,hl⟩
  · intro p q hp hq
    change seamBirth k i p at hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> symm
    all_goals simpa [seamFrame,seamBirth] using hq
  · intro p he
    exact (seam_end_label k i hn p he).2.2

private theorem early_ports_pos (k i : ℕ) (hn : 10≤k) (hpos : 0<i) (hi : i≤6) :
    FramePorts (3*k+2) (3*k+2+3+i) (earlyFrame k i) := by
  have hb p : (earlyFrame k i).born p ↔ earlyBirth k i p := by
    simp [earlyFrame,show i≠0 by omega]
  constructor
  · intro p hp
    have hb' := (hb p).mp hp
    have hl := early_birth_label k i hn p hb'
    have hm : earlyRow k i p := by
      obtain ⟨h,rfl⟩ := hb'
      rcases h with rfl|rfl|rfl|rfl <;> simp [earlyRow,earlyOuterLow,earlyOuterHigh]
    refine ⟨?_,?_⟩
    · have he : ((3*k+2+3+i:ℕ):ℤ)=3*(k:ℤ)+2+3+(i:ℤ) := by omega
      simpa only [earlyFrame,geometricRow,he] using (early_row_model k i hn hi p).mpr hm
    · simp only [earlyFrame,hl,Option.getD_some]
  · intro p q hp hq
    exact ((hb p).mp hp).2.trans ((hb q).mp hq).2.symm
  · intro p he
    have hl := early_end_label k i p he
    simp only [earlyFrame,hl,Option.getD_some]
    omega

private theorem early_ports_zero (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    FramePorts (3*k+2) (3*k+2+3+0) (earlyFrame k 0) := by
  have hs := seam_ports k 4 hk hn (by omega)
  have hj := seam_early_frame k hk hn
  constructor
  · intro p hb
    have he : seamBirth k 4 p := hb
    obtain ⟨hp,hl⟩ := hs.birth p he
    have h := hj.label p hp
    exact ⟨(hj.row p).mp hp,by omega⟩
  · exact hs.unique
  · intro p he
    simp [earlyFrame,earlyEnd] at he

private theorem regular_ports (k j i : ℕ) (hk : k%2=0) (hn : 10≤k) (hj : 3≤j)
    (hr : j+3≤k) (hi : i<3) (hr' : i≠0 → j+4≤k) :
    FramePorts (3*k+2) (3*k+2+3*j+i) (regularFrame k j i) := by
  have hrow :=
    regular_row_formula (k:ℤ) (j:ℤ) (by omega) (by omega)
  constructor
  · intro p hb
    change (i=0 ∧ p=(false,k+1+2*j)) ∨ (i=1 ∧ p=(false,k+2+2*j)) at hb
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hp : (regularFrame k j 0).row (false,k+1+2*j) := by
        have he : ((3*k+2+3*j+0:ℕ):ℤ)=3*(k:ℤ)+2+3*(j:ℤ) := by omega
        simp only [regularFrame,geometricRow,he]
        rw [hrow.1]
        simp [inRow]; omega
      refine ⟨hp,?_⟩
      by_cases he : j=3
      · subst j
        have hf := prefix_regular_frame k hn
        have hp' := (hf.row _).mpr hp
        have hl := hf.label _ hp'
        have hs : prefixFrame k (3*k+2+9)=earlyFrame k 6 := by
          simp [prefixFrame,show ¬3*k+2+9<3*k+2+3 by omega]
        have hbirth : (earlyFrame k 6).born (false,k+1+2*3) := by
          simp [earlyFrame,earlyBirth,earlyOuterHigh]
        rw [hs] at hl
        have he := (early_ports_pos k 6 hn (by omega) (by omega)).birth _ hbirth
        omega
      · have h := (phase_two_transport k (j-1) hk (by omega) (by omega)).2
        rw [show j-1+1=j by omega,show k+3+2*(j-1)=k+1+2*j by omega] at h
        change (phaseZeroSourceLabel k j (false,k+1+2*j)).getD 0=_
        simp only [h,Option.getD_some,Nat.add_zero]
    · have hp : (regularFrame k j 1).row (false,k+2+2*j) := by
        have he : ((3*k+2+3*j+1:ℕ):ℤ)=3*(k:ℤ)+2+3*(j:ℤ)+1 := by omega
        simp only [regularFrame,geometricRow,he]
        rw [hrow.2.1]
        simp [inRow]; omega
      refine ⟨hp,?_⟩
      have h := phase_zero_birth_label k j hj (hr' (by decide))
      have he : (false,k+2+2*j)≠(false,2*j) := by simp
      change (if (false,k+2+2*j)=(false,2*j) then 3*(j-1)+2
        else (phaseOneSourceLabel k j (false,k+2+2*j)).getD 0)=_
      simp only [ite_eq_right he,h,Option.getD_some]
  · intro p q hp hq
    change (i=0 ∧ p=(false,k+1+2*j)) ∨ (i=1 ∧ p=(false,k+2+2*j)) at hp
    change (i=0 ∧ q=(false,k+1+2*j)) ∨ (i=1 ∧ q=(false,k+2+2*j)) at hq
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hq <;> exact hq.symm
  · intro p he
    change (i=1 ∧ p=(false,2*j)) ∨ (i=2 ∧ p=(false,2*j+1)) at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change _=(if (false,2*j)=(false,2*j) then 3*(j-1)+2
        else (phaseOneSourceLabel k j (false,2*j)).getD 0)+(3*k+2)+2
      simp
      omega
    · change _=(phaseTwoLabel k j (false,2*j+1)).getD 0+(3*k+2)+2
      simp only [phase_two_end_label k j (hr' (by decide)),Option.getD_some]
      omega

private theorem terminal_ports (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i≤12) :
    FramePorts (3*k+2) (terminalRank k i) (terminalFrame k i) := by
  by_cases hz : i=0
  · subst i
    have he : 3*k+2+3*(k-3)+0=terminalRank k 0 := by unfold terminalRank; omega
    simpa only [terminalFrame,he] using
      regular_ports k (k-3) 0 hk hn (by omega) (by omega) (by decide) (fun h => (h rfl).elim)
  · exact ⟨terminal_birth_after_entry k i hk hn (by omega) hi,
      terminal_birth_unique k i hi,terminal_end_age k i hn hi⟩

private theorem prefix_ports (k r : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hr : r<3*k+2+9) : FramePorts (3*k+2) r (prefixFrame k r) := by
  unfold prefixFrame
  split
  · exact opening_ports k r hk hn (by omega)
  · split
    · let i := r-(3*k+2-1)
      have hi : i≤4 := by dsimp [i]; omega
      have he : 3*k+2-1+i=r := by dsimp [i]; omega
      simpa only [he] using seam_ports k i hk hn hi
    · let i := r-(3*k+2+3)
      have hi : i≤6 := by dsimp [i]; omega
      have he : 3*k+2+3+i=r := by dsimp [i]; omega
      by_cases hz : i=0
      · simp only [show r-(3*k+2+3)=0 from hz]
        have he' : 3*k+2+3+0=r := by rw [←hz]; exact he
        simpa only [Nat.add_zero,he'] using early_ports_zero k hk hn
      · simpa only [he] using early_ports_pos k i hn (by omega) hi

private theorem through_regular_ports (k r : ℕ) (hk : k%2=0) (hn : 10≤k)
    (hr : r<terminalRank k 0) : FramePorts (3*k+2) r (throughRegularFrame k r) := by
  unfold throughRegularFrame
  split
  · rename_i h
    exact prefix_ports k r hk hn h
  · let j := (r-(3*k+2))/3
    let i := (r-(3*k+2))%3
    have he : 3*k+2+3*j+i=r := by dsimp [i,j]; omega
    have hj : 3≤j := by dsimp [j]; omega
    have hi : i<3 := by dsimp [i]; omega
    have hh : j+4≤k := by dsimp [j]; unfold terminalRank at hr; omega
    simpa only [he] using regular_ports k j i hk hn hj (by omega) hi (fun _ => hh)

private theorem linked_ports (k r : ℕ) (hk : k%2=0) (hn : 10≤k) :
    FramePorts (3*k+2) r (linkedFrame k r) := by
  unfold linkedFrame
  split
  · rename_i h
    exact through_regular_ports k r hk hn h
  · rename_i h₀
    split
    · rename_i h₁
      let i := r-terminalRank k 0
      have hi : i≤12 := by dsimp [i]; unfold terminalRank at *; omega
      have he : terminalRank k i=r := by dsimp [i]; unfold terminalRank at h₀ ⊢; omega
      simpa only [he] using terminal_ports k i hk hn hi
    · rename_i h₁
      split
      · rename_i ht
        have hr : 2*(3*k+2)+1≤r := by unfold terminalRank at h₁; omega
        exact ⟨fun _ h => h.elim,fun _ _ h _ => h.elim,suffix_frame_end k r hr ht⟩
      · exact ⟨fun _ h => h.elim,fun _ _ h _ => h.elim,fun _ h => h.elim⟩

private theorem linked_first (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : (linkedFrame k 0).row p) : (linkedFrame k 0).born p := by
  have h : linkedFrame k 0=openingFrame k 0 := by
    have h0 : 0<terminalRank k 0 := by unfold terminalRank; omega
    simp [linkedFrame,h0,throughRegularFrame,prefixFrame]
  rw [h] at hp ⊢
  have hp' := (opening_row_model k 0 hk hn (by omega) p).mp hp
  rcases p with ⟨b,y⟩
  cases b
  · simp [openingRow] at hp'
    simp [openingFrame,openingBirth,hp']
  · simp [openingRow] at hp'
    omega

private theorem linked_last (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : (linkedFrame k (3*(3*k+2))).row p) : (linkedFrame k (3*(3*k+2))).ended p := by
  have h : linkedFrame k (3*(3*k+2))=suffixFrame k (3*(3*k+2)) := by
    have h₀ : ¬3*(3*k+2)<terminalRank k 0 := by unfold terminalRank; omega
    have h₁ : ¬3*(3*k+2)<terminalRank k 12 := by unfold terminalRank; omega
    simp [linkedFrame,h₀,h₁]
  rw [h] at hp ⊢
  exact suffix_last_frame k hk hn p hp

/-- A complete finite schedule on the analytic two-layer rows. -/
def analyticSchedule (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    RowSchedule (3*k+2) (3*(3*k+2)) (3*k+2+2) :=
  scheduleOfLinks _ _ _ (linkedFrame k) (fun r hr => linkedStep k r hk hn hr)
    (fun r p h => linked_bound k r hn p h)
    (fun r p h =>
      let ⟨hf,hr,_,hp⟩ := linked_decode k r hk hn p h
      ⟨hf,hr,hp⟩)
    (linked_first k hk hn) (linked_last k hk hn)
    (fun r => (linked_ports k r hk hn).birth)
    (fun r => (linked_ports k r hk hn).unique)
    (fun r p h => by have he := (linked_ports k r hk hn).endAge p h; omega)

/-- Literal triples decoded from the analytic shell rows have one path
location, with offsets 0 through n + 2 from their birth. -/
theorem analytic_row_partition (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Triple)
    (hp : (analyticSchedule k hk hn).contains p) :
    ∃! bi : (analyticSchedule k hk hn).Birth × ℕ,
      bi.2<3*k+2+3 ∧ (analyticSchedule k hk hn).point bi.1 bi.2=p := by
  exact (analyticSchedule k hk hn).path_partition p hp

/-- The two analytic row displacements do not change the coordinate
description of the ambient triples. -/
def analyticShell (k : ℕ) (p : Triple) : Prop :=
  fits (3*k+2) p ∧ layer (3*k+2) p≤1 ∧
    (if p.rank=terminalRank k 3 then terminalDefectPosition k (position (3*k+2) p)
     else if p.rank=terminalRank k 4 then defectMiddlePosition k (position (3*k+2) p)
     else geometricRow k p.rank (position (3*k+2) p))

theorem analytic_shell_iff (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Triple) :
    (analyticSchedule k hk hn).contains p ↔ analyticShell k p := by
  change ((linkedFrame k p.rank).row (position (3*k+2) p) ∧ _=p) ↔ _
  constructor
  · rintro ⟨hp,he⟩
    have hc := linked_bound k p.rank hn _ hp
    obtain ⟨hf,_,hl,_⟩ := linked_decode k p.rank hk hn _ hp
    rw [he] at hf hl
    exact ⟨hf,hl,(linked_row k p.rank hn hc _).mp hp⟩
  · rintro ⟨hf,hl,hr⟩
    have hc : p.rank≤3*(3*k+2) := by
      rcases p with ⟨x,y,z⟩
      simp only [fits] at hf
      simp only [Triple.rank]
      omega
    exact ⟨(linked_row k p.rank hn hc _).mpr hr,rowPoint_inverse _ p hf hl⟩

theorem analytic_shell_partition (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Triple)
    (hp : analyticShell k p) :
    ∃! bi : (analyticSchedule k hk hn).Birth × ℕ,
      bi.2<3*k+2+3 ∧ (analyticSchedule k hk hn).point bi.1 bi.2=p :=
  analytic_row_partition k hk hn p ((analytic_shell_iff k hk hn p).mpr hp)

end ArmstrongInnerShell.Interface

end
