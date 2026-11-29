import RibbonTransitions

section

-- RowPathCover
namespace ArmstrongInnerShell.Interface

/-- Local data for a finite sequence of labelled rows. A recorded end
has the prescribed age; the converse follows from the finite horizon. -/
structure RowSchedule (n top span : ℕ) where
  row : ℕ → Position → Prop
  label : ℕ → Position → ℕ
  born : ℕ → Position → Prop
  ended : ℕ → Position → Prop
  next : ℕ → Position → Position
  back : ℕ → Position → Position
  bound : ∀ r p, row r p → r≤top
  decode : ∀ r p, row r p →
    fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧ position n (rowPoint n r p)=p
  first : ∀ p, row 0 p → born 0 p
  last : ∀ p, row top p → ended top p
  birth : ∀ r p, born r p → row r p ∧ label r p=r
  birth_unique : ∀ r p q, born r p → born r q → p=q
  end_rank : ∀ r p, ended r p → r=label r p+span
  push : ∀ r p, row r p → ¬ended r p →
    let q := next r p
    row (r+1) q ∧ ¬born (r+1) q ∧ label (r+1) q=label r p ∧
      unitStep (rowPoint n r p) (rowPoint n (r+1) q)
  pull : ∀ r q, row (r+1) q → ¬born (r+1) q →
    let p := back r q
    row r p ∧ ¬ended r p ∧ next r p=q

namespace RowSchedule

variable {n top span : ℕ} (s : RowSchedule n top span)

def Birth := {b : ℕ // ∃ p, s.born b p}

def contains (p : Triple) : Prop :=
  s.row p.rank (position n p) ∧ rowPoint n p.rank (position n p)=p

theorem has_origin (r : ℕ) (p : Position) (hp : s.row r p) :
    s.label r p≤r ∧ ∃ q, s.born (s.label r p) q := by
  induction r generalizing p with
  | zero =>
    have h := s.first _ hp
    rw [(s.birth _ _ h).2]
    exact ⟨le_rfl,⟨p,h⟩⟩
  | succ r ih =>
    by_cases h : s.born (r+1) p
    · rw [(s.birth _ _ h).2]
      exact ⟨le_rfl,⟨p,h⟩⟩
    · obtain ⟨hq,hcont,hnext⟩ := s.pull _ _ hp h
      have hlabel := (s.push _ _ hq hcont).2.2.1
      rw [hnext] at hlabel
      obtain ⟨hlo,hex⟩ := ih _ hq
      rw [hlabel]
      exact ⟨by omega,hex⟩

theorem label_unique (r : ℕ) (p q : Position) (hp : s.row r p) (hq : s.row r q)
    (he : s.label r p=s.label r q) : p=q := by
  induction r generalizing p q with
  | zero => exact s.birth_unique _ _ _ (s.first _ hp) (s.first _ hq)
  | succ r ih =>
    by_cases ha : s.born (r+1) p
    · by_cases hb : s.born (r+1) q
      · exact s.birth_unique _ _ _ ha hb
      · obtain ⟨hq',hcont,hnext⟩ := s.pull _ _ hq hb
        have hl := (s.push _ _ hq' hcont).2.2.1
        rw [hnext] at hl
        have hle := (s.has_origin _ _ hq').1
        have hf := (s.birth _ _ ha).2
        omega
    · obtain ⟨hp',hcont,hnext⟩ := s.pull _ _ hp ha
      have hl := (s.push _ _ hp' hcont).2.2.1
      rw [hnext] at hl
      by_cases hb : s.born (r+1) q
      · have hle := (s.has_origin _ _ hp').1
        have hf := (s.birth _ _ hb).2
        omega
      · obtain ⟨hq',hcont',hnext'⟩ := s.pull _ _ hq hb
        have hl' := (s.push _ _ hq' hcont').2.2.1
        rw [hnext'] at hl'
        have h := ih _ _ hp' hq' (hl.symm.trans (he.trans hl'))
        rw [←hnext,←hnext',h]

/-- Follow the continuation until an end, bounded by the number of ranks.
The upper age bound follows without assuming every nominal end is present. -/
theorem not_past_end (r : ℕ) (p : Position) (hp : s.row r p) :
    r≤s.label r p+span := by
  have h (t : ℕ) : ∀ r p, top-r=t → s.row r p → r≤s.label r p+span := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro r p hr hp
      by_cases he : s.ended r p
      · have hh := s.end_rank _ _ he; omega
      · have ht : r<top := by
          have hb := s.bound _ _ hp
          by_contra! hn
          have heq : r=top := by omega
          subst r
          exact he (s.last _ hp)
        obtain ⟨hq,_,hlabel,_⟩ := s.push _ _ hp he
        have hb := ih (top-(r+1)) (by omega) (r+1) _ rfl hq
        omega
  exact h (top-r) r p rfl hp

theorem ended_iff (r : ℕ) (p : Position) (hp : s.row r p) :
    s.ended r p ↔ r=s.label r p+span := by
  refine ⟨s.end_rank _ _,?_⟩
  intro hr
  by_contra he
  obtain ⟨hq,_,hl,_⟩ := s.push _ _ hp he
  have h := s.not_past_end _ _ hq
  omega

theorem vertex_exists (b : s.Birth) (i : ℕ) (hi : i≤span) :
    ∃ p, s.row (b.val+i) p ∧ s.label (b.val+i) p=b.val := by
  induction i with
  | zero =>
    obtain ⟨p,hp⟩ := b.property
    exact ⟨p,s.birth _ _ hp⟩
  | succ i ih =>
    obtain ⟨p,hp,hl⟩ := ih (by omega)
    have he : ¬s.ended (b.val+i) p := by
      intro he
      have hh := s.end_rank _ _ he
      omega
    obtain ⟨hq,_,heq,_⟩ := s.push _ _ hp he
    exact ⟨_,hq,heq.trans hl⟩

noncomputable def slot (b : s.Birth) (i : ℕ) : Position :=
  if hi : i≤span then Classical.choose (s.vertex_exists b i hi) else (false,0)

theorem slot_spec (b : s.Birth) (i : ℕ) (hi : i≤span) :
    s.row (b.val+i) (s.slot b i) ∧ s.label (b.val+i) (s.slot b i)=b.val := by
  unfold slot
  rw [dite_eq_left hi]
  exact Classical.choose_spec (s.vertex_exists b i hi)

noncomputable def point (b : s.Birth) (i : ℕ) : Triple :=
  rowPoint n (b.val+i) (s.slot b i)

theorem point_spec (b : s.Birth) (i : ℕ) (hi : i≤span) :
    fits n (s.point b i) ∧ (s.point b i).rank=b.val+i ∧
      position n (s.point b i)=s.slot b i :=
  s.decode _ _ (s.slot_spec b i hi).1

theorem point_mem (b : s.Birth) (i : ℕ) (hi : i≤span) : s.contains (s.point b i) := by
  obtain ⟨_,hr,hp⟩ := s.point_spec b i hi
  unfold contains
  rw [hr,hp]
  exact ⟨(s.slot_spec b i hi).1,rfl⟩

theorem point_step (b : s.Birth) (i : ℕ) (hi : i<span) :
    unitStep (s.point b i) (s.point b (i+1)) := by
  obtain ⟨hp,hl⟩ := s.slot_spec b i (by omega)
  obtain ⟨hq,hql⟩ := s.slot_spec b (i+1) (by omega)
  have he : ¬s.ended (b.val+i) (s.slot b i) := by
    intro he
    have hh := s.end_rank _ _ he
    omega
  obtain ⟨hn,_,hnl,hs⟩ := s.push _ _ hp he
  have heq := s.label_unique (b.val+i+1) _ _ hn hq (hnl.trans (hl.trans hql.symm))
  rw [heq] at hs
  exact hs

theorem point_unique {b c : s.Birth} {i j : ℕ} (hi : i≤span) (hj : j≤span)
    (h : s.point b i=s.point c j) : b=c ∧ i=j := by
  obtain ⟨_,hr,hp⟩ := s.point_spec b i hi
  obtain ⟨_,hs,hq⟩ := s.point_spec c j hj
  have hsum : b.val+i=c.val+j := hr.symm.trans ((congrArg Triple.rank h).trans hs)
  have hslot := hp.symm.trans ((congrArg (position n) h).trans hq)
  have hlabel := (s.slot_spec b i hi).2
  rw [hsum,hslot,(s.slot_spec c j hj).2] at hlabel
  exact ⟨Subtype.ext hlabel.symm,by omega⟩

theorem point_complete (p : Triple) (hp : s.contains p) :
    ∃ b i, i≤span ∧ s.point b i=p := by
  obtain ⟨hrow,hdecode⟩ := hp
  obtain ⟨hlow,hborn⟩ := s.has_origin _ _ hrow
  have hhigh := s.not_past_end _ _ hrow
  let b : s.Birth := ⟨s.label p.rank (position n p),hborn⟩
  let i := p.rank-b.val
  have heq : b.val+i=p.rank := by dsimp [i,b]; omega
  have hi : i≤span := by dsimp [i,b]; omega
  obtain ⟨hs,hlab⟩ := s.slot_spec b i hi
  rw [heq] at hs hlab
  have hslot := s.label_unique p.rank _ _ hs hrow hlab
  refine ⟨b,i,hi,?_⟩
  unfold point
  rwa [heq,hslot]

theorem point_endpoints (b : s.Birth) :
    s.born b.val (s.slot b 0) ∧ s.ended (b.val+span) (s.slot b span) := by
  obtain ⟨p,hp⟩ := b.property
  have hs := s.slot_spec b 0 (Nat.zero_le _)
  simp only [Nat.add_zero] at hs
  have h := s.label_unique b.val _ _ hs.1 (s.birth _ _ hp).1
    (hs.2.trans (s.birth _ _ hp).2.symm)
  refine ⟨h ▸ hp,?_⟩
  obtain ⟨he,hl⟩ := s.slot_spec b span le_rfl
  exact (s.ended_iff _ _ he).mpr (by rw [hl])

/-- Exactly span + 1 vertices, with one path location for every triple in
the row domain. The label is the birth rank of the path. -/
theorem path_partition (p : Triple) (hp : s.contains p) :
    ∃! bi : s.Birth × ℕ, bi.2<span+1 ∧ s.point bi.1 bi.2=p := by
  obtain ⟨b,i,hi,he⟩ := s.point_complete p hp
  refine ⟨(b,i),⟨Nat.lt_succ_of_le hi,he⟩,?_⟩
  rintro ⟨c,j⟩ ⟨hj,hj'⟩
  obtain ⟨hc,hij⟩ := s.point_unique (Nat.le_of_lt_succ hj) hi (hj'.trans he.symm)
  exact Prod.ext hc hij

end RowSchedule
end ArmstrongInnerShell.Interface

end

section

-- RowLinks
namespace ArmstrongInnerShell.Interface

structure RowFrame where
  row : Position → Prop
  label : Position → ℕ
  born : Position → Prop
  ended : Position → Prop

/-- One link between successive frames. Branch-local proofs can be joined
by equality of the frames at their shared rank. -/
structure RowLink (n r : ℕ) (left right : RowFrame) where
  next : Position → Position
  back : Position → Position
  push : ∀ p, left.row p → ¬left.ended p →
    let q := next p
    right.row q ∧ ¬right.born q ∧ right.label q=left.label p ∧
      unitStep (rowPoint n r p) (rowPoint n (r+1) q)
  pull : ∀ q, right.row q → ¬right.born q →
    let p := back q
    left.row p ∧ ¬left.ended p ∧ next p=q

structure RowFrame.Agrees (a b : RowFrame) : Prop where
  row : ∀ p, a.row p ↔ b.row p
  label : ∀ p, a.row p → a.label p=b.label p
  born : ∀ p, a.row p → (a.born p ↔ b.born p)
  ended : ∀ p, a.row p → (a.ended p ↔ b.ended p)

theorem RowFrame.Agrees.refl (a : RowFrame) : a.Agrees a :=
  ⟨fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

def RowLink.reframe {n r : ℕ} {a b a' b' : RowFrame} (s : RowLink n r a b)
    (ha : a.Agrees a') (hb : b.Agrees b') : RowLink n r a' b' where
  next := s.next
  back := s.back
  push := by
    intro p hp hend
    have hp' := (ha.row p).mpr hp
    obtain ⟨hq,hborn,hlabel,hstep⟩ := s.push p hp'
      (fun h => hend ((ha.ended p hp').mp h))
    exact ⟨(hb.row _).mp hq,fun h => hborn ((hb.born _ hq).mpr h),
      (hb.label _ hq).symm.trans (hlabel.trans (ha.label _ hp')),hstep⟩
  pull := by
    intro q hq hborn
    have hq' := (hb.row q).mpr hq
    obtain ⟨hp,hend,hnext⟩ := s.pull q hq' (fun h => hborn ((hb.born q hq').mp h))
    exact ⟨(ha.row _).mp hp,fun h => hend ((ha.ended _ hp).mpr h),hnext⟩

/-- The finite horizon supplies the last outgoing and first incoming
boundaries. No links are needed from the last rank onwards. -/
def scheduleOfLinks (n top span : ℕ) (frame : ℕ → RowFrame)
    (link : ∀ r, r<top → RowLink n r (frame r) (frame (r+1)))
    (hbound : ∀ r p, (frame r).row p → r≤top)
    (hdecode : ∀ r p, (frame r).row p →
      fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧ position n (rowPoint n r p)=p)
    (hfirst : ∀ p, (frame 0).row p → (frame 0).born p)
    (hlast : ∀ p, (frame top).row p → (frame top).ended p)
    (hbirth : ∀ r p, (frame r).born p → (frame r).row p ∧ (frame r).label p=r)
    (hunique : ∀ r p q, (frame r).born p → (frame r).born q → p=q)
    (hend : ∀ r p, (frame r).ended p → r=(frame r).label p+span) :
    RowSchedule n top span where
  row := fun r => (frame r).row
  label := fun r => (frame r).label
  born := fun r => (frame r).born
  ended := fun r => (frame r).ended
  next := fun r p => if h : r<top then (link r h).next p else p
  back := fun r q => if h : r<top then (link r h).back q else q
  bound := hbound
  decode := hdecode
  first := hfirst
  last := hlast
  birth := hbirth
  birth_unique := hunique
  end_rank := hend
  push := by
    intro r p hp he
    have hr : r<top := by
      have h := hbound _ _ hp
      by_contra hn
      have heq : r=top := by omega
      subst r
      exact he (hlast _ hp)
    simpa only [dite_eq_left hr] using (link r hr).push p hp he
  pull := by
    intro r q hq hb
    have hr : r<top := Nat.lt_of_succ_le (hbound _ _ hq)
    simpa only [dite_eq_left hr] using (link r hr).pull q hq hb

end ArmstrongInnerShell.Interface

end

section

-- RegularAdvanceLabels
namespace ArmstrongInnerShell.Interface

/-- Labels at phase two before the end of A_j is removed. -/
def phaseTwoLabel (k j : ℕ) (p : Position) : Option ℕ :=
  (if p.1 then phaseTwoInner k j else phaseTwoOuter k j)[p.2-(2*j+1+(if p.1 then 1 else 0))]?

private theorem lookup_middle {pre mid post : List ℕ} {i : ℕ} (h : i<mid.length) :
    (pre++mid++post)[pre.length+i]?=mid[i]? := by
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega),show pre.length+i-pre.length=i by omega,
    List.getElem?_append_left h]

private theorem lookup_unchanged (pre old new post : List ℕ) (i : ℕ)
    (hs : old.length=new.length) (hi : i<pre.length ∨ pre.length+old.length≤i) :
    (pre++new++post)[i]?=(pre++old++post)[i]? := by
  rcases hi with hi|hi
  · simp only [List.append_assoc]
    rw [List.getElem?_append_left hi,List.getElem?_append_left hi]
  · have hn : (pre++new).length≤i := by simp; omega
    have ho : (pre++old).length≤i := by simp; omega
    rw [List.getElem?_append_right hn,List.getElem?_append_right ho]
    simp only [List.length_append,hs]

/-- The conditional no-crossing match carries every label to its preserved slot. -/
theorem phase_one_straight_transport (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hm : 2*j<k+4) (q : Position) :
    phaseTwoLabel k j q=phaseOneSourceLabel k j (phaseOneStraightBack q) := by
  obtain ⟨hi,ho⟩ := phase_one_inactive_lists k j hk hj hr hm
  rcases q with ⟨z,y⟩
  cases z
  · simp [phaseTwoLabel,phaseOneSourceLabel,phaseOneStraightBack,ho]
  · have he : y-1-(2*j+1)=y-(2*j+1+1) := by omega
    simp [phaseTwoLabel,phaseOneSourceLabel,phaseOneStraightBack,hi,he]

/-- A crossing at consecutive ordinates replaces one inner label and
an adjacent outer pair. The two prefixes each have the cutoff index j. -/
theorem adjacent_exchange_lookup (k j : ℕ) (ip iq op oq : List ℕ)
    (outgoing middle incoming : ℕ) (hil : ip.length=j) (hol : op.length=j)
    (q : Position) (hq : target (2*j+1) (k+2+2*j) q) :
    labelInRows (2*j+2) (2*j+1) (ip++[incoming]++iq) (op++[outgoing,middle]++oq) q =
      labelInRows (2*j+1) (2*j+1) (ip++[outgoing]++iq) (op++[middle,incoming]++oq)
        (undoExchange (3*j+1) (3*j+2) q) := by
  have hij := lookup_middle (pre:=ip) (mid:=[outgoing]) (post:=iq)
    (i:=0) (by simp)
  have hid := lookup_middle (pre:=ip) (mid:=[incoming]) (post:=iq)
    (i:=0) (by simp)
  have hoc := lookup_middle (pre:=op) (mid:=[middle,incoming])
    (post:=oq) (i:=0) (by simp)
  have hod := lookup_middle (pre:=op) (mid:=[middle,incoming])
    (post:=oq) (i:=1) (by simp)
  have hon := lookup_middle (pre:=op) (mid:=[outgoing,middle])
    (post:=oq) (i:=0) (by simp)
  have hop := lookup_middle (pre:=op) (mid:=[outgoing,middle])
    (post:=oq) (i:=1) (by simp)
  simp only [hil,hol, Nat.add_zero, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_zero,List.getElem?_cons_succ]
    at hij hid hoc hod hon hop
  rcases q with ⟨z,y⟩
  cases z
  · have hy : 2*j+1≤y := by simpa [target] using hq.2
    by_cases hu : y=3*j+1
    · subst y
      simp [labelInRows,undoExchange,
        show 3*j+1-(2*j+1)=j by omega,hij,hon]
    · by_cases hv : y=3*j+2
      · subst y
        have hd : 3*j+1<3*j+2 := by omega
        have hv' : 3*j+2-1=3*j+1 := by omega
        simp [labelInRows,undoExchange,hd,hv',
          show 3*j+2-(2*j+1)=j+1 by omega,show 3*j+1-(2*j+1)=j by omega,hoc,hop]
      · have hp : ¬(3*j+1<y ∧ y≤3*j+2) := by omega
        simp only [labelInRows,undoExchange,hu,hp,
          Bool.false_eq_true,ite_false]
        apply lookup_unchanged
        · rfl
        · simp [hol]
          omega
  · have hy : 2*j+2≤y := by
      have hi : 2*j+1<y := by simpa [target] using hq.2
      omega
    by_cases hv : y=3*j+2
    · subst y
      simp [labelInRows,undoExchange,
        show 3*j+2-(2*j+2)=j by omega,show 3*j+2-(2*j+1)=j+1 by omega,hid,hod]
    · have hp : y≤3*j+1 ∨ 3*j+2<y := by omega
      have hn : y-1-(2*j+1)=y-(2*j+2) := by omega
      simp only [labelInRows,undoExchange,hv,hp,ite_true,ite_false,
        hn]
      apply lookup_unchanged
      · rfl
      · simp [hil]
        omega

/-- Every target label of the renewal comes from its inverse exchange
position. The inside replacement and outside adjacent pair are checked separately. -/
theorem phase_one_active_transport (k j s : ℕ) (hk : k%2=0) (hj : 3≤j)
    (hr : j+4≤k) (hs : 2*j=k+s+1) (hm : 3≤s) (q : Position)
    (hq : target (2*j+1) (k+2+2*j) q) :
    phaseTwoLabel k j q=phaseOneSourceLabel k j (undoExchange (3*j+1) (3*j+2) q) := by
  obtain ⟨⟨ip,iq,hil,hi₀,hi₁⟩,⟨op,oq,hol,ho₀,ho₁⟩⟩ :=
    phase_one_active_lists k j s hk hj hr hs hm
  unfold phaseTwoLabel phaseOneSourceLabel
  rw [hi₀,hi₁,ho₀,ho₁]
  have h := adjacent_exchange_lookup k j ip iq op oq (3*k+2+3*s) (3*k+2+3*(s+1))
    (3*k+2+3*(s+1)+1) hil hol q hq
  rcases q with ⟨lane,ordinate⟩
  cases lane <;> simpa [labelInRows,show 2*j+1+1=2*j+2 by omega] using h

/-- The predecessor used by the second step of the regular block. -/
def phaseOneBack (k j : ℕ) (q : Position) : Position :=
  if 2*j<k+4 then phaseOneStraightBack q else undoExchange (3*j+1) (3*j+2) q

/-- The second matching realizes the stated phase-two label at every point. -/
theorem phase_one_complete (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (q : Position) (hq : target (2*j+1) (k+2+2*j) q) :
    let n := 3*k+2
    let r := n+3*j+1
    source (2*j+1) (k+2+2*j) (phaseOneBack k j q) ∧
      unitStep (rowPoint n r (phaseOneBack k j q)) (rowPoint n (r+1) q) ∧
      phaseTwoLabel k j q=phaseOneSourceLabel k j (phaseOneBack k j q) := by
  dsimp only
  by_cases hm : 2*j<k+4
  · obtain ⟨hs,hu⟩ := phase_one_straight_edge k j hr q hq
    simpa [phaseOneBack,hm] using
      And.intro hs (And.intro hu (phase_one_straight_transport k j hk hj hr hm q))
  · have hh := phase_one_edges k j (by omega)
    obtain ⟨hp,hback⟩ := hh.2 q hq
    have he := (hh.1 _ hp).2.2
    rw [hback] at he
    have hl := phase_one_active_transport k j (2*j-k-1) hk hj hr (by omega) (by omega) q hq
    simpa [phaseOneBack,hm] using And.intro hp (And.intro he hl)

/-- Every continuing source has a unique image in the second matching. -/
theorem phase_one_match_bijection (k j : ℕ) (hr : j+4≤k) :
    (∀ p, source (2*j+1) (k+2+2*j) p →
      ∃ q, target (2*j+1) (k+2+2*j) q ∧ phaseOneBack k j q=p) ∧
    (∀ q q', target (2*j+1) (k+2+2*j) q → target (2*j+1) (k+2+2*j) q' →
      phaseOneBack k j q=phaseOneBack k j q' → q=q') := by
  by_cases hm : 2*j<k+4
  · constructor
    · rintro ⟨z,y⟩ hp
      refine ⟨(z,y+(if z then 1 else 0)),?_,?_⟩
      · cases z <;> simp [source,target] at hp ⊢ <;> omega
      · cases z <;> simp [phaseOneBack,hm,phaseOneStraightBack]
    · rintro ⟨z,y⟩ ⟨z',y'⟩ hq hq' he
      have hz : z=z' := by
        simpa [phaseOneBack,hm,phaseOneStraightBack] using congrArg Prod.fst he
      subst z'
      cases z <;> simp [target] at hq hq' <;>
        simp [phaseOneBack,hm,phaseOneStraightBack] at he ⊢ <;> omega
  · obtain ⟨hf,hrv⟩ := phase_one_edges k j (by omega)
    constructor
    · intro p hp
      obtain ⟨hq,he,_⟩ := hf p hp
      exact ⟨_,hq,by simpa [phaseOneBack,hm] using he⟩
    · intro q q' hq hq' he
      have hh := congrArg (exchange (3*j+1) (3*j+2)) he
      simpa only [phaseOneBack,hm,ite_false,(hrv q hq).2,(hrv q' hq').2] using hh

private theorem phase_one_outer_length (k j : ℕ) (hj : 3≤j) (hr : j+4≤k) :
    (phaseOneOuter k j).length=k+2 := by
  have hh := (phase_zero_row_lengths k j hj hr).2
  by_cases he : j%2=0
  · obtain ⟨_,_,_,h₀,_,h₁⟩ := phase_zero_even_lists k j hj hr he
    simp only [h₀,h₁,List.length_append,List.length_cons,List.length_nil] at hh ⊢
    exact hh
  · obtain ⟨_,_,_,h₀,_,h₁⟩ := phase_zero_odd_lists k j hj (by omega)
    simp only [h₀,h₁,List.length_append,List.length_cons,List.length_nil] at hh ⊢
    exact hh

private theorem phase_two_outer_length (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k) :
    (phaseTwoOuter k j).length=k+2 := by
  have hh := phase_one_outer_length k j hj hr
  by_cases hm : 2*j<k+4
  · rw [(phase_one_inactive_lists k j hk hj hr hm).2,hh]
  · obtain ⟨_,pre,post,_,h₀,h₁⟩ := phase_one_active_lists k j (2*j-k-1)
      hk hj hr (by omega) (by omega)
    simp only [h₀,h₁,List.length_append,List.length_cons,List.length_nil] at hh ⊢
    exact hh

/-- The end of A_j is the outer minimum at phase two. -/
theorem phase_two_end_label (k j : ℕ) (hr : j+4≤k) :
    phaseTwoLabel k j (false,2*j+1)=some (3*j) := by
  simpa [phaseTwoLabel,List.head?_eq_getElem?] using (phase_two_next_lists k j hr).2.1

/-- The flat step carries the remaining lists to the next block, and the
reserved outer maximum receives the new birth label. -/
theorem phase_two_transport (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k) :
    (∀ p : Position, 2*j+2≤p.2 → p.2≤k+2+2*j →
      phaseZeroSourceLabel k (j+1) p=phaseTwoLabel k j p) ∧
    phaseZeroSourceLabel k (j+1) (false,k+3+2*j)=some (3*k+2+3*(j+1)) := by
  obtain ⟨hi,_,ho⟩ := phase_two_next_lists k j hr
  have hh := phase_two_outer_length k j hk hj hr
  have ht : (phaseTwoOuter k j).tail.length=k+1 := by simp [hh]
  constructor
  · rintro ⟨z,y⟩ hl hu
    cases z
    · have h₀ : y-2*(j+1)<(phaseTwoOuter k j).tail.length := by omega
      have h₁ : y-(2*j+1)=y-2*(j+1)+1 := by omega
      simp only [phaseZeroSourceLabel,phaseTwoLabel,Bool.false_eq_true,ite_false, Nat.add_zero,
        ←ho,h₁,List.getElem?_append_left h₀]
      simp
    · simp [phaseZeroSourceLabel,phaseTwoLabel,hi,show 2*(j+1)=2*j+1+1 by omega]
  · have h₀ : k+3+2*j-2*(j+1)=k+1 := by omega
    simp only [phaseZeroSourceLabel,Bool.false_eq_true,ite_false,←ho,h₀]
    rw [List.getElem?_append_right (by omega)]
    simp [ht]

/-- An ordinary position in the next entrance gets its label from the
old entrance, or from the reserved D_j birth if that was its predecessor. -/
theorem regular_block_next_label (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (p : Position) (hl : 2*j+2≤p.2) (hh : p.2≤k+2+2*j) :
    let q := phaseOneBack k j p
    phaseZeroSourceLabel k (j+1) p =
      if q=(false,k+2+2*j) then some (3*k+2+3*j+1)
      else phaseZeroSourceLabel k j (undoExchange (2*j) (phaseZeroIncoming k j) q) := by
  dsimp only
  have hp : target (2*j+1) (k+2+2*j) p := by
    rcases p with ⟨z,y⟩
    cases z <;> simp [target] <;> omega
  obtain ⟨hq,_,he⟩ := phase_one_complete k j hk hj hr p hp
  rw [(phase_two_transport k j hk hj hr).1 p hl hh,he]
  split
  next hb =>
    rw [hb]
    exact phase_zero_birth_label k j hj hr
  next hb =>
    have htarget : target (2*j) (k+1+2*j) (phaseOneBack k j p) := by
      generalize h : phaseOneBack k j p = q at hq hb ⊢
      rcases q with ⟨z,y⟩
      cases z <;> simp [source,target] at hq hb ⊢ <;> omega
    have hs : (phaseOneBack k j p)≠(false,2*j) := by
      intro h
      rw [h] at hq
      simp [source] at hq
      omega
    exact phase_zero_transport k j hj hr _ htarget hs

end ArmstrongInnerShell.Interface

end

section

-- TerminalEntrance
namespace ArmstrongInnerShell.Interface

/-- Continuing rows at rank 2n-10, after the end of B_{k-4}. -/
def terminalOneInner (k : ℕ) : List ℕ :=
  terminalInnerPrefix k ++ [terminalC k (k-7),terminalD k (k-5),terminalD k (k-4),terminalC k (k-5)]

def terminalOneOuter (k : ℕ) : List ℕ :=
  terminalOuterPrefix k ++ [terminalC k (k-6),terminalD k (k-6),terminalC k (k-4),
    terminalC k (k-3),terminalD k (k-3)]

/-- The next rows are written before the end of A_{k-3} is removed. -/
def terminalTwoInner (k : ℕ) : List ℕ :=
  terminalInnerPrefix k ++ [terminalD k (k-6),terminalD k (k-5),terminalD k (k-4),terminalC k (k-5)]

def terminalTwoOuter (k : ℕ) : List ℕ :=
  terminalOuterPrefix k ++ [terminalC k (k-7),terminalC k (k-6),terminalC k (k-4),
    terminalC k (k-3),terminalD k (k-3)]

def terminalOneLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*(k-3)+1) (2*(k-3)+1) (terminalOneInner k) (terminalOneOuter k) p

def terminalTwoLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*(k-3)+2) (2*(k-3)+1) (terminalTwoInner k) (terminalTwoOuter k) p

private theorem terminal_prefix_lengths (k : ℕ) (hn : 10≤k) :
    (terminalInnerPrefix k).length=k-3 ∧ (terminalOuterPrefix k).length=k-3 := by
  simp only [terminalInnerPrefix,terminalOuterPrefix,List.length_append,List.length_map,
    List.length_range',List.length_range,List.length_cons,List.length_nil]
  omega


/-- Endpoint-adjusted interval descriptions at the first two terminal steps. -/
theorem terminal_pair_rows (k : ℕ) (hn : 10≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    let j := k-3
    (inRow (rowBounds n (2*n-11)) p ↔ source (2*j) (k+1+2*j) p) ∧
    (inRow (rowBounds n (2*n-10)) p ∧ p≠(false,k+2+2*j) ↔
      target (2*j) (k+1+2*j) p) ∧
    (inRow (rowBounds n (2*n-10)) p ∧ p≠(false,2*j) ↔
      source (2*j+1) (k+2+2*j) p) ∧
    (inRow (rowBounds n (2*n-9)) p ↔ target (2*j+1) (k+2+2*j) p) := by
  dsimp only
  obtain ⟨h₀,h₁⟩ := phase_zero_row_membership k (k-3) (by omega) (by omega) p
  obtain ⟨h₂,h₃⟩ := phase_one_row_membership k (k-3) (by omega) (by omega) p
  have hr₀ : 3*(k:ℤ)+2+3*(↑(k-3):ℤ)=2*(3*(k:ℤ)+2)-11 := by omega
  have hr₁ : 2*(3*(k:ℤ)+2)-11+1=2*(3*(k:ℤ)+2)-10 := by omega
  have hr₂ : 2*(3*(k:ℤ)+2)-11+2=2*(3*(k:ℤ)+2)-9 := by omega
  exact ⟨by simpa only [hr₀] using h₀,by simpa only [hr₀,hr₁] using h₁,
    by simpa only [hr₀,hr₁] using h₂,by simpa only [hr₀,hr₂] using h₃⟩

/-- At rank 2n-11 reserve the new outer maximum and use the
penultimate outer ordinate for the incoming label. -/
theorem terminal_first_edges (k : ℕ) (hn : 10≤k) :
    let j := k-3
    let n := 3*k+2
    let l := 2*j
    let h := k+1+2*j
    let v := k+2*j
    (∀ p, source l h p →
      target l h (exchange l v p) ∧ undoExchange l v (exchange l v p)=p ∧
      unitStep (rowPoint n (2*n-11) p) (rowPoint n (2*n-10) (exchange l v p))) ∧
    (∀ q, target l h q →
      source l h (undoExchange l v q) ∧ exchange l v (undoExchange l v q)=q) := by
  dsimp only
  have h := phase_zero_edges_at k (k-3) (k+2*(k-3)) (by omega) (by omega) (by omega)
  have hr : 3*k+2+3*(k-3)=2*(3*k+2)-11 := by omega
  have hs : 2*(3*k+2)-11+1=2*(3*k+2)-10 := by omega
  simpa only [hr,hs] using h

/-- The entrance pair is read at the inner minimum and penultimate outside ordinate. -/
theorem terminal_first_incoming_label (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let j := k-3
    phaseZeroSourceLabel k j (false,k+2*j)=some (terminalD k (k-4)) ∧
    terminalOneLabel k (true,k+2*j)=some (terminalD k (k-4)) := by
  obtain ⟨_,ho⟩ := terminal_closed_entrance k hk hn
  obtain ⟨hil,hol⟩ := terminal_prefix_lengths k hn
  dsimp only
  constructor
  · simp only [phaseZeroSourceLabel,Bool.false_eq_true,ite_false,ho,
      show k+2*(k-3)-2*(k-3)=k by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [hol,show k-(k-3)=3 by omega]
  · simp only [terminalOneLabel,labelInRows,ite_true,terminalOneInner,
      show k+2*(k-3)-(2*(k-3)+1)=k-1 by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [hil,show k-1-(k-3)=2 by omega]

/-- After deleting the forced end, every previously occupied label at
rank 2n-10 is pulled from the closed entrance by the first exchange. -/
theorem terminal_first_transport (k : ℕ) (hk : k%2=0) (hn : 10≤k) (q : Position)
    (hq : target (2*(k-3)) (k+1+2*(k-3)) q) (he : q≠(false,2*(k-3))) :
    terminalOneLabel k q = phaseZeroSourceLabel k (k-3)
      (undoExchange (2*(k-3)) (k+2*(k-3)) q) := by
  rcases q with ⟨z,y⟩
  have hl : 2*(k-3)+1≤y := by
    cases z
    · have hne : y≠2*(k-3) := fun h => he (by simp [h])
      simp [target] at hq
      omega
    · simp [target] at hq
      omega
  let i := y-(2*(k-3)+1)
  have hi : i≤k := by have := hq.1; omega
  have hy : y=2*(k-3)+1+i := by omega
  rw [hy]
  obtain ⟨hi₀,ho₀⟩ := terminal_closed_entrance k hk hn
  obtain ⟨hil,hol⟩ := terminal_prefix_lengths k hn
  let ip := terminalInnerPrefix k++[terminalC k (k-7),terminalD k (k-5)]
  let op := terminalOuterPrefix k++[terminalC k (k-6),terminalD k (k-6),terminalC k (k-4)]
  have hI : ip.length=k-1 := by simp [ip,hil]; omega
  have hO : op.length=k := by simp [op,hol]; omega
  have h := penultimate_exchange_lookup k (k-3) ip op (3*(k-4)+2) (terminalD k (k-4))
    (terminalC k (k-5)) (terminalC k (k-3)) (terminalD k (k-3)) hI hO z i hi (by omega)
  simpa [terminalOneLabel,phaseZeroSourceLabel,labelInRows,terminalOneInner,terminalOneOuter,
    hi₀,ho₀,ip,op,List.append_assoc] using h

/-- The inner minimum reaches the required first terminal end at rank 2n-10. -/
theorem terminal_first_end (k : ℕ) (hn : 10≤k) :
    phaseZeroSourceLabel k (k-3) (undoExchange (2*(k-3)) (k+2*(k-3)) (false,2*(k-3))) =
      some (3*(k-4)+2) ∧
    2*(3*k+2)-10=(3*(k-4)+2)+(3*k+2+2) := by
  refine ⟨?_,by omega⟩
  simp [undoExchange,phaseZeroSourceLabel,phaseZeroInner,show k-3-1=k-4 by omega]


theorem terminal_first_birth (k : ℕ) (hn : 10≤k) :
    terminalOneLabel k (false,k+2+2*(k-3))=some (terminalD k (k-3)) := by
  have hol := (terminal_prefix_lengths k hn).2
  simp only [terminalOneLabel,labelInRows,Bool.false_eq_true,ite_false,terminalOneOuter,
    show k+2+2*(k-3)-(2*(k-3)+1)=k+1 by omega]
  rw [List.getElem?_append_right (by omega)]
  simp [hol,show k+1-(k-3)=4 by omega]

/-- The second exchange is the adjacent-ordinate renewal, now at rank 2n-10. -/
theorem terminal_second_edges (k : ℕ) (hn : 10≤k) :
    let j := k-3
    let n := 3*k+2
    let l := 2*j+1
    let h := k+2+2*j
    let u := 3*j+1
    let v := 3*j+2
    (∀ p, source l h p →
      target l h (exchange u v p) ∧ undoExchange u v (exchange u v p)=p ∧
      unitStep (rowPoint n (2*n-10) p) (rowPoint n (2*n-9) (exchange u v p))) ∧
    (∀ q, target l h q →
      source l h (undoExchange u v q) ∧ exchange u v (undoExchange u v q)=q) := by
  dsimp only
  have h := phase_one_edges k (k-3) (by omega)
  have hr : 3*k+2+3*(k-3)+1=2*(3*k+2)-10 := by omega
  have hs : 2*(3*k+2)-10+1=2*(3*k+2)-9 := by omega
  simpa only [hr,hs] using h

/-- The two common prefixes still have length k-3 after the exceptional
first insertion. The renewal uses exactly the usual adjacent slots. -/
theorem terminal_second_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : target (2*(k-3)+1) (k+2+2*(k-3)) q) :
    terminalTwoLabel k q=terminalOneLabel k (undoExchange (3*(k-3)+1) (3*(k-3)+2) q) := by
  obtain ⟨hi,ho⟩ := terminal_prefix_lengths k hn
  have h := adjacent_exchange_lookup k (k-3) (terminalInnerPrefix k)
    [terminalD k (k-5),terminalD k (k-4),terminalC k (k-5)] (terminalOuterPrefix k)
    [terminalC k (k-4),terminalC k (k-3),terminalD k (k-3)]
    (terminalC k (k-7)) (terminalC k (k-6)) (terminalD k (k-6)) hi ho q hq
  simpa [terminalOneLabel,terminalTwoLabel,terminalOneInner,terminalOneOuter,terminalTwoInner,
    terminalTwoOuter,List.append_assoc] using h

theorem terminal_renewal_labels (k : ℕ) (hn : 10≤k) :
    terminalOneLabel k (true,3*(k-3)+1)=some (terminalC k (k-7)) ∧
    terminalOneLabel k (false,3*(k-3)+2)=some (terminalD k (k-6)) := by
  obtain ⟨hi,ho⟩ := terminal_prefix_lengths k hn
  constructor
  · simp only [terminalOneLabel,labelInRows,ite_true,terminalOneInner,
      show 3*(k-3)+1-(2*(k-3)+1)=k-3 by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [hi]
  · simp only [terminalOneLabel,labelInRows,Bool.false_eq_true,ite_false,terminalOneOuter,
      show 3*(k-3)+2-(2*(k-3)+1)=k-3+1 by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [ho]

theorem terminal_second_end (k : ℕ) :
    terminalTwoLabel k (false,2*(k-3)+1)=some (3*(k-3)) := by
  simp [terminalTwoLabel,labelInRows,terminalTwoOuter,terminalOuterPrefix]

/-- The inherited swap replaces the canonical outer maximum at rank 2n-8. -/
def terminalDefectPosition (k : ℕ) (p : Position) : Prop :=
  let n : ℤ := 3*(k:ℤ)+2
  (inRow (rowBounds n (2*n-8)) p ∧ p≠(false,3*k-3)) ∨ p=(false,3*k-2)

def terminalDefectLabel (k : ℕ) (p : Position) : Option ℕ :=
  if p=(false,3*k-2) then some (terminalC k (k-2))
  else labelInRows (2*(k-3)+2) (2*(k-3)+2) (terminalTwoInner k) (terminalTwoOuter k).tail p

/-- Removing the restored birth gives exactly the usual continuation interval. -/
theorem terminal_third_rows (k : ℕ) (hn : 10≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    (inRow (rowBounds n (2*n-9)) p ∧ p≠(false,2*(k-3)+1) ↔
      2*(k-3)+2≤p.2 ∧ p.2≤k+2+2*(k-3)) ∧
    (terminalDefectPosition k p ∧ p≠(false,3*k-2) ↔
      2*(k-3)+2≤p.2 ∧ p.2≤k+2+2*(k-3)) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := phase_two_row_membership k (k-3) (by omega) (by omega) p
  have hr₁ : 3*(k:ℤ)+2+3*(↑(k-3):ℤ)+2=2*(3*(k:ℤ)+2)-9 := by omega
  have hr₂ : 3*(k:ℤ)+2+3*(↑(k-3):ℤ)+3=2*(3*(k:ℤ)+2)-8 := by omega
  rw [hr₁] at h₁
  rw [hr₂,show k+3+2*(k-3)=3*k-3 by omega] at h₂
  refine ⟨h₁,?_⟩
  simp only [terminalDefectPosition, ne_eq, ←h₂]
  have hd : (false,3*k-2)≠(false,3*k-3) := by simp; omega
  constructor
  · rintro ⟨h|h,hne⟩
    · exact h
    · exact (hne h).elim
  · intro h
    refine ⟨Or.inl h,?_⟩
    intro hp
    have hc : 2*(k-3)+2≤p.2 ∧ p.2≤k+2+2*(k-3) := h₂.mp h
    rw [hp] at hc
    simp at hc
    omega

/-- The straight third matching carries the continuing labels and reserves
the restored outer maximum for C_{k-2}. -/
theorem terminal_third_transport (k : ℕ) (hn : 10≤k) :
    (∀ p : Position, 2*(k-3)+2≤p.2 → p.2≤k+2+2*(k-3) →
      terminalDefectLabel k p=terminalTwoLabel k p ∧
      unitStep (rowPoint (3*k+2) (2*(3*k+2)-9) p) (rowPoint (3*k+2) (2*(3*k+2)-8) p)) ∧
    terminalDefectLabel k (false,3*k-2)=some (terminalC k (k-2)) ∧
    rowPoint (3*k+2) (2*(3*k+2)-8) (false,3*k-2)=⟨0,3*k-2,3*k-2⟩ := by
  constructor
  · intro p hl hh
    have he := phase_two_straight_edge k (k-3) (by omega) p hl hh
    have hr₁ : 3*k+2+3*(k-3)+2=2*(3*k+2)-9 := by omega
    have hr₂ : 3*k+2+3*(k-3)+2+1=2*(3*k+2)-8 := by omega
    dsimp only at he
    rw [hr₁,show 2*(3*k+2)-9+1=2*(3*k+2)-8 by omega] at he
    refine ⟨?_,he⟩
    obtain ⟨z,y⟩ := p
    have hn' : (z,y)≠(false,3*k-2) := by simp; omega
    have hnidx : y-(2*(k-3)+1)=y-(2*(k-3)+2)+1 := by omega
    cases z <;> simp [terminalDefectLabel,terminalTwoLabel,hn',labelInRows,hnidx]
  · refine ⟨by simp [terminalDefectLabel],?_⟩
    simp only [rowPoint,Bool.false_eq_true,ite_false,Nat.sub_zero,Triple.mk.injEq,true_and]
    rw [Nat.min_eq_right (by omega)]
    omega

end ArmstrongInnerShell.Interface

end

section

-- TailRows
namespace ArmstrongInnerShell.Interface

/-- Canonical intervals before the inherited swap. Lower endpoints are
relative to 2k and upper endpoints to n, where n=3k+2. -/
def tailOffsets (s : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match s with
  | -8 => ((-4,-5),(-4,-6))
  | -7 => ((-4,-4),(-3,-5))
  | -6 => ((-3,-4),(-2,-4))
  | -5 => ((-2,-3),(-2,-4))
  | -4 => ((-2,-2),(-1,-3))
  | -3 => ((-1,-2),(0,-2))
  | -2 => ((0,-1),(0,-2))
  | -1 => ((0,-1),(1,-1))
  | 0 => ((1,0),(2,-1))
  | 1 => ((2,0),(2,-1))
  | _ => ((0,0),(0,0))

set_option maxHeartbeats 2000000 in
theorem tail_rows (t s : ℤ) (ht : 3≤t) (hl : -8≤s) (hh : s≤1) :
    let n := 6*t+2
    let R := tailOffsets s
    rowBounds n (2*n+s) =
      ((4*t+R.1.1,n+R.1.2),(4*t+R.2.1,n+R.2.2)) := by
  have hs : s=-8 ∨ s=-7 ∨ s=-6 ∨ s=-5 ∨ s=-4 ∨ s=-3 ∨ s=-2 ∨ s=-1 ∨ s=0 ∨ s=1 := by
    omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [tailOffsets,rowBounds,lowerRow,Prod.mk.injEq]
  all_goals repeat' constructor
  all_goals unfold upperRow oldPortCount unrestricted
  all_goals dsimp only
  all_goals omega

end ArmstrongInnerShell.Interface

end

section

-- DefectEdges
namespace ArmstrongInnerShell.Interface

/-- Row immediately before and after the inherited outer-to-inner gap transfer. -/
def defectStart (l h : ℕ) (p : Position) : Prop :=
  (l≤p.2 ∧ p.2+2≤h) ∨ p=(false,h)

def defectMiddle (l h : ℕ) (p : Position) : Prop :=
  if p.1 then l+1≤p.2 ∧ (p.2+2≤h ∨ p.2=h)
  else l≤p.2 ∧ p.2≤h

/-- The outer interval advances by one, and the inner interior stays fixed. -/
def defectFirst (l h : ℕ) (p : Position) : Position :=
  if p.1 then
    if p.2=l then (false,l) else p
  else
    if p.2=h then (true,h) else (false,p.2+1)

def defectFirstBack (l h : ℕ) (q : Position) : Position :=
  if q.1 then
    if q.2=h then (false,h) else q
  else
    if q.2=l then (true,l) else (false,q.2-1)

theorem defect_first_bijection (l h e : ℕ) (hh : l+3≤h) (he : l≤e) (he' : e<h) :
    (∀ p, defectStart l h p →
      defectMiddle l h (defectFirst l h p) ∧ defectFirst l h p≠(false,h) ∧
      defectFirstBack l h (defectFirst l h p)=p ∧ allowed e p (defectFirst l h p)) ∧
    (∀ q, defectMiddle l h q → q≠(false,h) →
      defectStart l h (defectFirstBack l h q) ∧ defectFirst l h (defectFirstBack l h q)=q) := by
  constructor
  · rintro ⟨z,y⟩ hp
    cases z
    · by_cases heq : y=h
      · subst y
        simp [defectFirst,defectMiddle,defectFirstBack,allowed,he']
        omega
      · simp [defectStart,heq] at hp
        have hb : y+1≠l := by omega
        simp [defectFirst,defectMiddle,defectFirstBack,allowed,heq,hb]
        omega
    · by_cases heq : y=l
      · subst y
        simp [defectFirst,defectMiddle,defectFirstBack,allowed,he,show l≠h by omega]
        omega
      · simp [defectStart] at hp
        simp [defectFirst,defectMiddle,defectFirstBack,allowed,heq,show y≠h by omega]
        omega
  · rintro ⟨z,y⟩ hq hne
    cases z
    · by_cases heq : y=l
      · subst y
        simp [defectFirstBack,defectFirst,defectStart]
        omega
      · simp [defectMiddle] at hq
        have hy : y≠h := fun hy => hne (by simp [hy])
        have hn : y-1≠h := by omega
        simp [defectFirstBack,defectFirst,defectStart,heq,hn]
        omega
    · by_cases heq : y=h
      · subst y
        simp [defectFirstBack,defectFirst,defectStart]
      · simp [defectMiddle,heq] at hq
        simp [defectFirstBack,defectFirst,defectStart,heq,show y≠l by omega]
        omega

/-- Move the isolated inner maximum into the source slot of the ordinary exchange. -/
def defectClose (h : ℕ) (p : Position) : Position :=
  if p=(true,h) then (true,h-1) else p

def defectReopen (h : ℕ) (q : Position) : Position :=
  if q=(true,h-1) then (true,h) else q

def defectSecond (h u : ℕ) (p : Position) : Position :=
  exchange u (h-1) (defectClose h p)

def defectSecondBack (h u : ℕ) (q : Position) : Position :=
  defectReopen h (undoExchange u (h-1) q)

private theorem defect_close_valid (l h : ℕ) (hh : l+3≤h) (p : Position)
    (hp : defectMiddle l h p) (he : p≠(false,l)) :
    source (l+1) h (defectClose h p) ∧ defectReopen h (defectClose h p)=p := by
  rcases p with ⟨z,y⟩
  cases z
  · simp [defectMiddle] at hp
    have hy : y≠l := fun hy => he (by simp [hy])
    simp [source,defectClose,defectReopen]
    omega
  · simp [defectMiddle] at hp
    by_cases hy : y=h
    · subst y
      simp [source,defectClose,defectReopen]
      omega
    · have hy' : y≠h-1 := by omega
      simp [source,defectClose,defectReopen,hy,hy']
      omega

private theorem defect_reopen_valid (l h : ℕ) (hh : l+3≤h) (p : Position)
    (hp : source (l+1) h p) :
    defectMiddle l h (defectReopen h p) ∧ defectReopen h p≠(false,l) ∧
      defectClose h (defectReopen h p)=p := by
  rcases p with ⟨z,y⟩
  cases z
  · simp [source] at hp
    simp [defectMiddle,defectClose,defectReopen]
    omega
  · simp [source] at hp
    by_cases hy : y=h-1
    · subst y
      simp [defectMiddle,defectClose,defectReopen]
      omega
    · have hy' : y≠h := by omega
      simp [defectMiddle,defectClose,defectReopen,hy,hy']
      omega

/-- The ordinary second exchange transfers the gap. Its one repaired
forward edge keeps the isolated inner maximum at the same ordinate. -/
theorem defect_second_bijection (l h e u : ℕ) (hh : l+3≤h) (hu : l+1≤u)
    (he : u≤e) (he' : e<h-1) :
    (∀ p, defectMiddle l h p → p≠(false,l) →
      target (l+1) h (defectSecond h u p) ∧
      defectSecondBack h u (defectSecond h u p)=p ∧ allowed e p (defectSecond h u p)) ∧
    (∀ q, target (l+1) h q →
      defectMiddle l h (defectSecondBack h u q) ∧ defectSecondBack h u q≠(false,l) ∧
      defectSecond h u (defectSecondBack h u q)=q) := by
  obtain ⟨hf,hr⟩ := regular_exchange (l+1) h e u (h-1) hu he he' (by omega)
  constructor
  · intro p hp hne
    obtain ⟨hsrc,hback⟩ := defect_close_valid l h hh p hp hne
    obtain ⟨hq,hi,ha⟩ := hf (defectClose h p) hsrc
    refine ⟨hq,?_,?_⟩
    · simp only [defectSecondBack,defectSecond,hi,hback]
    · by_cases hs : p=(true,h)
      · subst p
        have hn : h-1≠u := by omega
        have h1 : h-1+1=h := by omega
        simp [defectSecond,defectClose,exchange,allowed,hn,h1]
      · simpa [defectSecond,defectClose,hs] using ha
  · intro q hq
    obtain ⟨hp,heq⟩ := hr q hq
    obtain ⟨hm,hn,hi⟩ := defect_reopen_valid l h hh _ hp
    exact ⟨hm,hn,by simp only [defectSecond,defectSecondBack,hi,heq]⟩

def defectLow (k : ℕ) : ℕ := 2*k-4
def defectHigh (k : ℕ) : ℕ := 3*k-2
def defectOut (k : ℕ) : ℕ := 2*k-1

/-- The inherited swap moves the hole from the outer row to the inner row. -/
def defectMiddlePosition (k : ℕ) (p : Position) : Prop :=
  let n : ℤ := 3*(k:ℤ)+2
  (inRow (rowBounds n (2*n-7)) p ∧ p≠(true,defectHigh k-1)) ∨ p=(true,defectHigh k)

private theorem defect_canonical_rows (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let n : ℤ := 3*(k:ℤ)+2
    rowBounds n (2*n-8) = ((2*(k:ℤ)-4,n-5),(2*(k:ℤ)-4,n-6)) ∧
    rowBounds n (2*n-7) = ((2*(k:ℤ)-4,n-4),(2*(k:ℤ)-3,n-5)) ∧
    rowBounds n (2*n-6) = ((2*(k:ℤ)-3,n-4),(2*(k:ℤ)-2,n-4)) := by
  have hn' : 6*((k:ℤ)/2)+2=3*(k:ℤ)+2 := by omega
  have hl : 4*((k:ℤ)/2)=2*(k:ℤ) := by omega
  have h₀ := tail_rows ((k:ℤ)/2) (-8) (by omega) (by omega) (by omega)
  have h₁ := tail_rows ((k:ℤ)/2) (-7) (by omega) (by omega) (by omega)
  have h₂ := tail_rows ((k:ℤ)/2) (-6) (by omega) (by omega) (by omega)
  dsimp only [tailOffsets] at h₀ h₁ h₂
  rw [hn',hl] at h₀ h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

/-- The literal modified row predicates equal the two interval models and
the final regular target interval. -/
theorem defect_row_models (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    let l := defectLow k
    let h := defectHigh k
    (terminalDefectPosition k p ↔ defectStart l h p) ∧
    (defectMiddlePosition k p ↔ defectMiddle l h p) ∧
    (inRow (rowBounds n (2*n-6)) p ↔ target (l+1) h p) := by
  dsimp only
  obtain ⟨h₀,h₁,h₂⟩ := defect_canonical_rows k hk hn
  rcases p with ⟨z,y⟩
  cases z <;> simp [terminalDefectPosition,defectMiddlePosition,defectStart,defectMiddle,
    defectLow,defectHigh,target,inRow,h₀,h₁,h₂] <;> omega

private def decodedAt (n r : ℕ) (p : Position) : Prop :=
  fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧
  layer n (rowPoint n r p)≤1 ∧ position n (rowPoint n r p)=p

private theorem defect_decode_start (k : ℕ) (hn : 10≤k) (p : Position)
    (hp : defectStart (defectLow k) (defectHigh k) p) :
    decodedAt (3*k+2) (2*(3*k+2)-8) p := by
  rcases p with ⟨z,y⟩
  cases z <;> simp [defectStart,defectLow,defectHigh] at hp <;>
    apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem defect_decode_middle (k : ℕ) (hn : 10≤k) (p : Position)
    (hp : defectMiddle (defectLow k) (defectHigh k) p) :
    decodedAt (3*k+2) (2*(3*k+2)-7) p := by
  rcases p with ⟨z,y⟩
  cases z <;> simp [defectMiddle,defectLow,defectHigh] at hp <;>
    apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem defect_decode_end (k : ℕ) (hn : 10≤k) (p : Position)
    (hp : target (defectLow k+1) (defectHigh k) p) :
    decodedAt (3*k+2) (2*(3*k+2)-6) p := by
  rcases p with ⟨z,y⟩
  cases z <;> simp [target,defectLow,defectHigh] at hp <;>
    apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The actual first defect matching is a bijection by literal unit steps. -/
theorem defect_first_edges (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    let l := defectLow k
    let h := defectHigh k
    (∀ p, defectStart l h p →
      defectMiddle l h (defectFirst l h p) ∧ defectFirst l h p≠(false,h) ∧
      defectFirstBack l h (defectFirst l h p)=p ∧
      unitStep (rowPoint n (2*n-8) p) (rowPoint n (2*n-7) (defectFirst l h p))) ∧
    (∀ q, defectMiddle l h q → q≠(false,h) →
      defectStart l h (defectFirstBack l h q) ∧ defectFirst l h (defectFirstBack l h q)=q) := by
  dsimp only
  have h := defect_first_bijection (defectLow k) (defectHigh k) (3*k+2-8)
    (by unfold defectLow defectHigh; omega) (by unfold defectLow; omega) (by unfold defectHigh; omega)
  refine ⟨?_,h.2⟩
  intro p hp
  obtain ⟨hq,hne,hi,ha⟩ := h.1 p hp
  have hr : 2*(3*k+2)-8+1=2*(3*k+2)-7 := by omega
  have hc : 2*(3*k+2)-8-(3*k+2)=3*k+2-8 := by omega
  refine ⟨hq,hne,hi,?_⟩
  have he := literal_step (3*k+2) (2*(3*k+2)-8) p _ (defect_decode_start k hn p hp)
    (by rw [hr]; exact defect_decode_middle k hn _ hq) (by simpa only [hc] using ha)
  rwa [hr] at he

/-- The actual second defect matching fills the inner gap by literal unit steps. -/
theorem defect_second_edges (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    let l := defectLow k
    let h := defectHigh k
    let u := defectOut k
    (∀ p, defectMiddle l h p → p≠(false,l) →
      target (l+1) h (defectSecond h u p) ∧
      defectSecondBack h u (defectSecond h u p)=p ∧
      unitStep (rowPoint n (2*n-7) p) (rowPoint n (2*n-6) (defectSecond h u p))) ∧
    (∀ q, target (l+1) h q →
      defectMiddle l h (defectSecondBack h u q) ∧ defectSecondBack h u q≠(false,l) ∧
      defectSecond h u (defectSecondBack h u q)=q) := by
  dsimp only
  have h := defect_second_bijection (defectLow k) (defectHigh k) (3*k+2-7) (defectOut k)
    (by unfold defectLow defectHigh; omega) (by unfold defectLow defectOut; omega)
    (by unfold defectOut; omega) (by unfold defectHigh; omega)
  refine ⟨?_,h.2⟩
  intro p hp hne
  obtain ⟨hq,hi,ha⟩ := h.1 p hp hne
  have hr : 2*(3*k+2)-7+1=2*(3*k+2)-6 := by omega
  have hc : 2*(3*k+2)-7-(3*k+2)=3*k+2-7 := by omega
  refine ⟨hq,hi,?_⟩
  have he := literal_step (3*k+2) (2*(3*k+2)-7) p _ (defect_decode_middle k hn p hp)
    (by rw [hr]; exact defect_decode_end k hn _ hq) (by simpa only [hc] using ha)
  rwa [hr] at he

end ArmstrongInnerShell.Interface

end

section

-- DefectLabels
namespace ArmstrongInnerShell.Interface

def defectInnerMiddle (k : ℕ) : List ℕ :=
  (List.range' 1 (k-7)).map (terminalD k) ++
    [terminalD k (k-6),terminalD k (k-5),terminalD k (k-4),terminalC k (k-5)]

def defectOuterMiddle (k : ℕ) : List ℕ :=
  (List.range (k-7)).map (terminalC k) ++
    [terminalC k (k-7),terminalC k (k-6),terminalC k (k-4),terminalC k (k-3)]

private theorem defect_middle_lengths (k : ℕ) (hn : 10≤k) :
    (defectInnerMiddle k).length=k-3 ∧ (defectOuterMiddle k).length=k-3 := by
  simp [defectInnerMiddle,defectOuterMiddle,show k-7+4=k-3 by omega]

private theorem defect_entrance_lists (k : ℕ) :
    terminalTwoInner k =
      [3*(k-3)+2,3*(k-2)+2,terminalD k 0,3*(k-1)+2] ++ defectInnerMiddle k ∧
    (terminalTwoOuter k).tail =
      [3*(k-2),3*(k-1),3*k] ++ defectOuterMiddle k ++ [terminalD k (k-3)] := by
  simp [terminalTwoInner,terminalTwoOuter,terminalInnerPrefix,terminalOuterPrefix,
    defectInnerMiddle,defectOuterMiddle,List.append_assoc]

/-- The first defect matching leaves one hole at the top of the inner list. -/
def defectOneLabel (k : ℕ) (p : Position) : Option ℕ :=
  if p=(true,defectHigh k) then some (terminalC k (k-2))
  else labelInRows (defectLow k+1) (defectLow k) (terminalTwoInner k).tail
    ((3*(k-3)+2) :: ((terminalTwoOuter k).tail ++ [terminalD k (k-2)])) p

def defectTwoInner (k : ℕ) : List ℕ :=
  [3*(k-2)+2,terminalD k 0] ++ defectInnerMiddle k ++
    [terminalD k (k-3),terminalC k (k-2)]

def defectTwoOuter (k : ℕ) : List ℕ :=
  [3*(k-2),3*(k-1),3*(k-1)+2,3*k] ++ defectOuterMiddle k ++ [terminalD k (k-2)]

def defectTwoLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (defectLow k+2) (defectLow k+1) (defectTwoInner k) (defectTwoOuter k) p

/-- The first crossing uses the restored birth at the isolated outer maximum.
The lower crossing supplies the required end and the vacant outer maximum
receives the new birth. -/
theorem defect_first_ports (k : ℕ) (hn : 10≤k) :
    let l := defectLow k
    let h := defectHigh k
    defectFirst l h (false,h)=(true,h) ∧
    terminalDefectLabel k (false,h)=some (terminalC k (k-2)) ∧
    defectOneLabel k (true,h)=some (terminalC k (k-2)) ∧
    defectFirst l h (true,l)=(false,l) ∧
    terminalDefectLabel k (true,l)=some (3*(k-3)+2) ∧
    defectOneLabel k (false,l)=some (3*(k-3)+2) ∧
    2*(3*k+2)-7=(3*(k-3)+2)+(3*k+2)+2 ∧
    defectOneLabel k (false,h)=some (terminalD k (k-2)) ∧
    2*(3*k+2)-7=terminalD k (k-2) := by
  obtain ⟨hi,ho⟩ := defect_entrance_lists k
  have hlen := (defect_middle_lengths k hn).2
  dsimp only
  simp only [defectFirst,defectOneLabel,terminalDefectLabel,defectHigh,defectLow,
    show 2*(k-3)+2=2*k-4 by omega, labelInRows, Bool.false_eq_true, Bool.true_eq_false,
    Prod.mk.injEq, true_and, false_and, ↓reduceIte, hi, ho, Nat.sub_self, List.getElem?_cons_zero]
  refine ⟨by rfl,?_⟩
  constructor
  · omega
  constructor
  · simp only [show 3*k-2-(2*k-4)=k+2 by omega,show k+2=k+1+1 by omega,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp [hlen]; omega)]
    simp [hlen,show k-(k-3+3)=0 by omega]
  · unfold terminalD terminalC
    omega

/-- Every continuation at the first crossing retains its label, including
the two lanes' exceptional endpoint moves. -/
theorem defect_first_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : defectMiddle (defectLow k) (defectHigh k) q) (hb : q≠(false,defectHigh k)) :
    defectOneLabel k q =
      terminalDefectLabel k (defectFirstBack (defectLow k) (defectHigh k) q) := by
  obtain ⟨hi,ho⟩ := defect_entrance_lists k
  have hlen := (defect_middle_lengths k hn).2
  rcases q with ⟨z,y⟩
  have hnlo : 2*(k-3)+2=defectLow k := by unfold defectLow; omega
  cases z
  · simp [defectMiddle] at hq
    have hh : y≠defectHigh k := fun hh => hb (by simp [hh])
    by_cases hy : y=defectLow k
    · subst y
      simp [defectOneLabel,terminalDefectLabel,defectFirstBack,labelInRows,hi,hnlo]
    · have hback : y-1≠3*k-2 := by unfold defectHigh at *; omega
      have hindex : y-defectLow k=(y-1-defectLow k)+1 := by omega
      simp only [defectOneLabel,defectFirstBack,terminalDefectLabel,labelInRows,
        Bool.false_eq_true,Prod.mk.injEq,false_and,true_and,↓reduceIte,hy,hback,hnlo,hindex,
        List.getElem?_cons_succ]
      rw [List.getElem?_append_left]
      rw [ho]
      simp only [List.length_append,List.length_cons,List.length_nil,hlen,defectLow] at *
      unfold defectHigh at hq hh
      omega
  · simp [defectMiddle] at hq
    by_cases hy : y=defectHigh k
    · subst y
      simp [defectOneLabel,terminalDefectLabel,defectFirstBack,defectHigh]
    · have hindex : y-defectLow k=(y-(defectLow k+1))+1 := by omega
      simp only [defectOneLabel,defectFirstBack,terminalDefectLabel,labelInRows,
        Bool.true_eq_false,Prod.mk.injEq,false_and,true_and,↓reduceIte,hy,hnlo,hindex,hi]
      cases y-(defectLow k+1) <;> rfl

/-- Lookup consequences of the two closed lists before the second crossing. -/
private theorem defect_one_lookup (k : ℕ) (p : Position) :
    defectOneLabel k p =
      if p=(true,defectHigh k) then some (terminalC k (k-2))
      else labelInRows (defectLow k+1) (defectLow k)
        ([3*(k-2)+2,terminalD k 0,3*(k-1)+2] ++ defectInnerMiddle k)
        ([3*(k-3)+2,3*(k-2),3*(k-1),3*k] ++ defectOuterMiddle k ++
          [terminalD k (k-3),terminalD k (k-2)]) p := by
  obtain ⟨hi,ho⟩ := defect_entrance_lists k
  simp only [defectOneLabel,hi,ho,List.cons_append,List.nil_append,List.tail_cons,
    List.append_assoc]

private theorem defect_second_inner_top (k : ℕ) (hn : 10≤k) :
    defectSecondBack (defectHigh k) (defectOut k) (true,defectHigh k)=
      (true,defectHigh k) := by
  unfold defectSecondBack defectReopen undoExchange
  have hs : defectHigh k-1+1=defectHigh k := by unfold defectHigh; omega
  have hn' : defectHigh k≠defectHigh k-1 := by omega
  simp [hn',show defectHigh k-1<defectHigh k by omega]

/-- The second crossing transports every label by the repaired matching.
Only the required lower outer end has been dropped from its source. -/
theorem defect_second_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : target (defectLow k+1) (defectHigh k) q) :
    defectTwoLabel k q = defectOneLabel k (defectSecondBack (defectHigh k) (defectOut k) q) := by
  obtain ⟨hi,ho⟩ := defect_middle_lengths k hn
  rcases q with ⟨z,y⟩
  cases z
  · simp [target,defectLow,defectHigh] at hq
    by_cases heq : y=2*k-1
    · subst y
      simp [defectTwoLabel,defectTwoOuter,defect_one_lookup,defectSecondBack,defectReopen,
        undoExchange,defectOut,defectHigh,defectLow,labelInRows,
        show 2*k-1≠3*k-2-1 by omega,show 2*k-1≠3*k-2 by omega,
        show 2*k-1-(2*k-4+1)=2 by omega]
    · by_cases hle : y<2*k-1
      · have hy : y=2*k-4+1 ∨ y=2*k-4+2 := by omega
        rcases hy with hy|hy <;> subst y <;>
          simp [defectTwoLabel,defectTwoOuter,defect_one_lookup,defectSecondBack,defectReopen,
            undoExchange,defectOut,defectHigh,defectLow,labelInRows,
            Nat.ne_of_lt hle, not_lt_of_ge (Nat.le_of_lt hle),
            show 2*k-4+2-(2*k-4+1)=1 by omega]
      · have hlt : 2*k-1<y := by omega
        by_cases hv : y≤3*k-2-1
        · have hidx : y-(2*k-4+1)=y-1-(2*k-4) := by omega
          have hsplit : y-(2*k-4+1)=(y-(2*k-4+1)-3)+3 := by omega
          simp only [defectTwoLabel,defectTwoOuter,defect_one_lookup,defectSecondBack,
            defectReopen,undoExchange,defectOut,defectHigh,defectLow,labelInRows,heq,hlt,
            hv,and_self,↓reduceIte,Bool.false_eq_true,Prod.mk.injEq,false_and,hidx.symm]
          rw [hsplit]
          simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ]
          cases h : y-(2*k-4+1)-3 with
          | zero => rfl
          | succ i =>
            simp only [List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
        · have hy : y=3*k-2 := by omega
          subst y
          have hu : 3*k-2≠2*k-1 := by omega
          have hv' : ¬3*k-2≤3*k-2-1 := by omega
          simp only [defectTwoLabel,defectTwoOuter,defect_one_lookup,defectSecondBack,
            defectReopen,undoExchange,defectOut,defectHigh,defectLow,labelInRows,hu,hv',
            and_false,↓reduceIte,Bool.false_eq_true,Prod.mk.injEq,false_and,
            show 3*k-2-(2*k-4+1)=k+1 by omega,show 3*k-2-(2*k-4)=k+2 by omega]
          rw [List.getElem?_append_right (by simp [ho]; omega),
              List.getElem?_append_right (by simp [ho]; omega)]
          simp [ho,show k-(k-3+3)=0 by omega,show k-(k-3+2)=1 by omega]
  · simp [target,defectLow,defectHigh] at hq
    by_cases heq : y=3*k-2
    · have hy : y=defectHigh k := heq
      subst y
      rw [hy,defect_second_inner_top k hn]
      simp only [defectTwoLabel,defectTwoInner,defectOneLabel,labelInRows,
        ite_true,defectLow,defectHigh,show 3*k-2-(2*k-4+2)=k by omega]
      rw [List.getElem?_append_right (by simp [hi]; omega)]
      simp [hi,show k-(k-3+1+1)=1 by omega]
    · by_cases hv : y=3*k-2-1
      · subst y
        simp only [defectTwoLabel,defectTwoInner,defect_one_lookup,defectSecondBack,
          defectReopen,undoExchange,defectHigh,defectLow,labelInRows,
          Bool.false_eq_true,Prod.mk.injEq,false_and,↓reduceIte,
          show 3*k-2-1-(2*k-4+2)=k-1 by omega,show 3*k-2-1-(2*k-4)=k+1 by omega]
        rw [List.getElem?_append_right (by simp [hi]; omega),
            List.getElem?_append_right (by simp [ho]; omega)]
        simp [hi,ho,show k-1-(k-3+1+1)=0 by omega,show k-(k-3+3)=0 by omega]
      · have hv' : y<3*k-2-1 := by omega
        by_cases hu : y≤2*k-1
        · have hy : y=2*k-4+2 ∨ y=2*k-4+3 := by omega
          rcases hy with hy|hy <;> subst y <;>
            simp [defectTwoLabel,defectTwoInner,defect_one_lookup,defectSecondBack,defectReopen,
              undoExchange,defectOut,defectHigh,defectLow,labelInRows,
              show 2*k-4+2≠3*k-2-1 by omega,show 2*k-4+3≠3*k-2-1 by omega,
              show 2*k-4+2≤2*k-1 by omega,show 2*k-4+3≤2*k-1 by omega,
              show 2*k-4+1≠3*k-2-1 by omega,show 2*k-4+2≠3*k-2 by omega,
              show 2*k-4+1≠3*k-2 by omega,show 2*k-4+2-(2*k-4+1)=1 by omega,
              show 2*k-4+3-(2*k-4+2)=1 by omega]
        · have hvn : ¬3*k-2-1<y := by omega
          have hidx : y-(2*k-4+1)=(y-(2*k-4+2)-2)+3 := by omega
          have hsplit : y-(2*k-4+2)=(y-(2*k-4+2)-2)+2 := by omega
          simp only [defectTwoLabel,defectTwoInner,defect_one_lookup,defectSecondBack,
            defectReopen,undoExchange,defectHigh,defectOut,defectLow,labelInRows,hv,
            hu,hvn,or_self,↓reduceIte,Prod.mk.injEq,true_and,heq]
          rw [List.getElem?_append_left (by simp [hi]; omega)]
          rw [hidx,hsplit]
          simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ,Nat.add_sub_cancel]


theorem defect_inner_hole (k : ℕ) (hn : 10≤k) :
    defectOneLabel k (true,defectHigh k-1)=none := by
  have hl := (defect_middle_lengths k hn).1
  rw [defect_one_lookup]
  simp only [Prod.mk.injEq,true_and,defectHigh,defectLow,
    show 3*k-2-1≠3*k-2 by omega,↓reduceIte,labelInRows,
    show 3*k-2-1-(2*k-4+1)=k by omega]
  apply List.getElem?_eq_none
  simp [hl]
  omega

/-- The second crossing fills the inner hole and places B_{k-1} immediately
before A_k in the outer list. The isolated C_{k-2} stays in place. -/
theorem defect_second_ports (k : ℕ) (hn : 10≤k) :
    let h := defectHigh k
    let u := defectOut k
    defectSecond h u (false,h-1)=(true,h-1) ∧
    defectOneLabel k (false,h-1)=some (terminalD k (k-3)) ∧
    defectTwoLabel k (true,h-1)=some (terminalD k (k-3)) ∧
    defectSecond h u (true,u)=(false,u) ∧
    defectOneLabel k (true,u)=some (3*(k-1)+2) ∧
    defectTwoLabel k (false,u)=some (3*(k-1)+2) ∧
    defectTwoLabel k (false,u+1)=some (3*k) ∧
    defectSecond h u (true,h)=(true,h) ∧
    defectTwoLabel k (true,h)=some (terminalC k (k-2)) := by
  obtain ⟨hi,ho⟩ := defect_middle_lengths k hn
  dsimp only
  have hdiff : 3*k-2-1≠2*k-1 := by omega
  have hdiff' : 2*k-1≠3*k-2 := by omega
  have htop : 3*k-2-1+1=3*k-2 := by omega
  simp only [defectSecond,defectClose,exchange,defect_one_lookup,defectTwoLabel,defectTwoInner,
    defectTwoOuter,defectHigh,defectLow,defectOut,Prod.mk.injEq,Bool.false_eq_true,
    false_and,true_and,htop,hdiff,hdiff',Nat.le_refl,or_true,↓reduceIte,
    labelInRows,show 3*k-2-1-(2*k-4)=k+1 by omega,
    show 3*k-2-1-(2*k-4+2)=k-1 by omega,show 3*k-2-(2*k-4+2)=k by omega,
    show 2*k-1-(2*k-4+1)=2 by omega,show 2*k-1+1-(2*k-4+1)=3 by omega]
  rw [List.getElem?_append_right (by simp [ho]; omega),
      List.getElem?_append_right (by simp [hi]; omega)]
  simp [ho,hi,show k-(k-3+3)=0 by omega,show k-1-(k-3+1+1)=0 by omega]
  change ([3*(k-2)+2,terminalD k 0] ++ defectInnerMiddle k ++
    [terminalD k (k-3),terminalC k (k-2)])[k]? = some (terminalC k (k-2))
  rw [List.getElem?_append_right (by simp [hi]; omega)]
  simp [hi,show k-(k-3+1+1)=1 by omega]

/-- Both literal matchings carry their labels across the two displaced rows. -/
theorem defect_literal_rows (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let n := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    let l := defectLow k
    let h := defectHigh k
    let u := defectOut k
    (∀ p, terminalDefectPosition k p →
      let q := defectFirst l h p
      defectMiddlePosition k q ∧ q≠(false,h) ∧ defectOneLabel k q=terminalDefectLabel k p ∧
        unitStep (rowPoint n (2*n-8) p) (rowPoint n (2*n-7) q)) ∧
    (∀ q, defectMiddlePosition k q → q≠(false,h) →
      ∃! p, terminalDefectPosition k p ∧ defectFirst l h p=q) ∧
    (∀ p, defectMiddlePosition k p → p≠(false,l) →
      let q := defectSecond h u p
      inRow (rowBounds nz (2*nz-6)) q ∧ defectTwoLabel k q=defectOneLabel k p ∧
        unitStep (rowPoint n (2*n-7) p) (rowPoint n (2*n-6) q)) ∧
    (∀ q, inRow (rowBounds nz (2*nz-6)) q →
      ∃! p, defectMiddlePosition k p ∧ p≠(false,l) ∧ defectSecond h u p=q) := by
  dsimp only
  obtain ⟨hfirst,hfirstBack⟩ := defect_first_edges k hn
  obtain ⟨hsecond,hsecondBack⟩ := defect_second_edges k hn
  have hrows p := defect_row_models k hk hn p
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hq,hne,hi,he⟩ := hfirst p ((hrows p).1.mp hp)
    refine ⟨(hrows _).2.1.mpr hq,hne,?_,he⟩
    rw [defect_first_transport k hn _ hq hne,hi]
  · intro q hq hb
    obtain ⟨hp,hf⟩ := hfirstBack q ((hrows q).2.1.mp hq) hb
    refine ⟨_,⟨(hrows _).1.mpr hp,hf⟩,?_⟩
    rintro p ⟨hp',rfl⟩
    exact (hfirst p ((hrows p).1.mp hp')).2.2.1.symm
  · intro p hp hb
    obtain ⟨hq,hi,he⟩ := hsecond p ((hrows p).2.1.mp hp) hb
    refine ⟨(hrows _).2.2.mpr hq,?_,he⟩
    rw [defect_second_transport k hn _ hq,hi]
  · intro q hq
    obtain ⟨hp,hb,hf⟩ := hsecondBack q ((hrows q).2.2.mp hq)
    refine ⟨_,⟨(hrows _).2.1.mpr hp,hb,hf⟩,?_⟩
    rintro p ⟨hp',hb',rfl⟩
    exact (hsecond p ((hrows p).2.1.mp hp') hb').2.1.symm

end ArmstrongInnerShell.Interface

end

section

-- PostDefect
namespace ArmstrongInnerShell.Interface

theorem tail_rows_even (k : ℕ) (hk : k%2=0) (hn : 10≤k) (s : ℤ)
    (hl : -8≤s) (hh : s≤1) :
    let n : ℤ := 3*(k:ℤ)+2
    let R := tailOffsets s
    rowBounds n (2*n+s) =
      ((2*(k:ℤ)+R.1.1,n+R.1.2),(2*(k:ℤ)+R.2.1,n+R.2.2)) := by
  have hn' : 6*((k:ℤ)/2)+2=3*(k:ℤ)+2 := by omega
  have hl' : 4*((k:ℤ)/2)=2*(k:ℤ) := by omega
  have h := tail_rows ((k:ℤ)/2) s (by omega) hl hh
  dsimp only at h
  rwa [hn',hl'] at h

def postDefectInside (k : ℕ) : List ℕ :=
  [terminalD k 0] ++ defectInnerMiddle k ++ [terminalD k (k-3)]

def postDefectOutside (k : ℕ) : List ℕ :=
  [3*(k-1),3*(k-1)+2,3*k] ++ defectOuterMiddle k

private theorem post_defect_lengths (k : ℕ) (hn : 10≤k) :
    (postDefectInside k).length=k-1 ∧ (postDefectOutside k).length=k := by
  simp [postDefectInside,postDefectOutside,defectInnerMiddle,defectOuterMiddle]
  omega

/-- Labels after the flat step and the new outer birth. -/
def postDefectFlatLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*(k-1)) (2*(k-1))
    ((3*(k-2)+2) :: (postDefectInside k ++ [terminalC k (k-2)]))
    (postDefectOutside k ++ [terminalD k (k-2),terminalC k (k-1)]) p

def postDefectInner (k : ℕ) : List ℕ :=
  postDefectInside k ++ [terminalD k (k-2),terminalC k (k-2)]

def postDefectOuter (k : ℕ) : List ℕ :=
  (3*(k-2)+2) :: (postDefectOutside k ++ [terminalC k (k-1),terminalD k (k-1)])

def postDefectLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*(k-1)+1) (2*(k-1)) (postDefectInner k) (postDefectOuter k) p

/-- Only the prescribed end and the new birth are excluded from the flat matching. -/
theorem post_defect_flat_rows (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    let l := 2*(k-1)
    let h := k+1+2*(k-1)
    (inRow (rowBounds n (2*n-6)) p ∧ p≠(false,l-1) ↔ l≤p.2 ∧ p.2<h) ∧
    (inRow (rowBounds n (2*n-5)) p ∧ p≠(false,h) ↔ l≤p.2 ∧ p.2<h) := by
  have hs := tail_rows_even k hk hn (-6) (by omega) (by omega)
  have ht := tail_rows_even k hk hn (-5) (by omega) (by omega)
  dsimp only at hs ht ⊢
  rw [show 2*(3*(k:ℤ)+2)-6=2*(3*(k:ℤ)+2)+(-6) by omega,
      show 2*(3*(k:ℤ)+2)-5=2*(3*(k:ℤ)+2)+(-5) by omega,hs,ht]
  rcases p with ⟨z,y⟩
  cases z <;> simp [tailOffsets,inRow] <;> omega

theorem post_defect_flat_step (k : ℕ) (hn : 10≤k) (p : Position)
    (hl : 2*(k-1)≤p.2) (hh : p.2<k+1+2*(k-1)) :
    let n := 3*k+2
    postDefectFlatLabel k p=defectTwoLabel k p ∧
      unitStep (rowPoint n (2*n-6) p) (rowPoint n (2*n-5) p) := by
  dsimp only
  constructor
  · obtain ⟨_,ho⟩ := post_defect_lengths k hn
    rcases p with ⟨z,y⟩
    cases z
    · simp only [postDefectFlatLabel,defectTwoLabel,defectTwoOuter,labelInRows,
        Bool.false_eq_true,ite_false,
        show y-(defectLow k+1)=(y-2*(k-1))+1 by unfold defectLow; omega]
      change (postDefectOutside k ++ [terminalD k (k-2),terminalC k (k-1)])[y-2*(k-1)]? =
        ((3*(k-2)) :: (postDefectOutside k ++ [terminalD k (k-2)]))[y-2*(k-1)+1]?
      rw [List.getElem?_cons_succ]
      rw [show [terminalD k (k-2),terminalC k (k-1)] =
        [terminalD k (k-2)]++[terminalC k (k-1)] from rfl,←List.append_assoc]
      exact List.getElem?_append_left (by simp [ho]; omega)
    · simp [postDefectFlatLabel,defectTwoLabel,defectTwoInner,labelInRows,postDefectInside,
        List.append_assoc,show defectLow k+2=2*(k-1) by unfold defectLow; omega]
  · rw [show 2*(3*k+2)-5=2*(3*k+2)-6+1 by omega]
    apply literal_step
    · rcases p with ⟨z,y⟩
      cases z <;> apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    · rcases p with ⟨z,y⟩
      cases z <;> apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    · simp [allowed]

theorem post_defect_flat_ports (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    let l := 2*(k-1)
    let h := k+1+2*(k-1)
    defectTwoLabel k (false,l-1)=some (3*(k-2)) ∧
    2*n-6=3*(k-2)+(n+2) ∧
    postDefectFlatLabel k (false,h)=some (terminalC k (k-1)) ∧
    2*n-5=terminalC k (k-1) := by
  obtain ⟨_,ho⟩ := post_defect_lengths k hn
  dsimp only
  simp only [defectTwoLabel,defectTwoOuter,postDefectFlatLabel,labelInRows,
    Bool.false_eq_true,ite_false,show 2*(k-1)-1-(defectLow k+1)=0 by unfold defectLow; omega,
    show k+1+2*(k-1)-2*(k-1)=k+1 by omega]
  refine ⟨by rfl,by omega,?_,by unfold terminalC; omega⟩
  rw [List.getElem?_append_right (by omega)]
  simp [ho,show k+1-k=1 by omega]

/-- The next crossing is an ordinary penultimate exchange at j = k - 1. -/
theorem post_defect_exchange_rows (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    let l := 2*(k-1)
    let h := k+1+2*(k-1)
    (inRow (rowBounds n (2*n-5)) p ↔ source l h p) ∧
    (inRow (rowBounds n (2*n-4)) p ∧ p≠(false,h+1) ↔ target l h p) := by
  have hs := tail_rows_even k hk hn (-5) (by omega) (by omega)
  have ht := tail_rows_even k hk hn (-4) (by omega) (by omega)
  dsimp only at hs ht ⊢
  rw [show 2*(3*(k:ℤ)+2)-5=2*(3*(k:ℤ)+2)+(-5) by omega,
      show 2*(3*(k:ℤ)+2)-4=2*(3*(k:ℤ)+2)+(-4) by omega,hs,ht]
  rcases p with ⟨z,y⟩
  cases z <;> simp [tailOffsets,inRow,source,target] <;> omega

theorem post_defect_exchange_edges (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    let l := 2*(k-1)
    let h := k+1+2*(k-1)
    let v := k+2*(k-1)
    (∀ p, source l h p →
      target l h (exchange l v p) ∧ undoExchange l v (exchange l v p)=p ∧
      unitStep (rowPoint n (2*n-5) p) (rowPoint n (2*n-4) (exchange l v p))) ∧
    (∀ q, target l h q →
      source l h (undoExchange l v q) ∧ exchange l v (undoExchange l v q)=q) := by
  have he := phase_zero_edges_at k (k-1) (k+2*(k-1)) (by omega) (by omega) (by omega)
  dsimp only at he ⊢
  rwa [show 3*k+2+3*(k-1)=2*(3*k+2)-5 by omega,
       show 2*(3*k+2)-5+1=2*(3*k+2)-4 by omega] at he

theorem post_defect_exchange_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : target (2*(k-1)) (k+1+2*(k-1)) q) :
    postDefectLabel k q = postDefectFlatLabel k
      (undoExchange (2*(k-1)) (k+2*(k-1)) q) := by
  obtain ⟨hi,ho⟩ := post_defect_lengths k hn
  rcases q with ⟨z,y⟩
  by_cases hl : 2*(k-1)+1≤y
  · let i := y-(2*(k-1)+1)
    have hy : y=2*(k-1)+1+i := by dsimp [i]; omega
    have hib : i≤k := by
      have hu := hq.1
      dsimp [i] at *
      omega
    have h := penultimate_exchange_lookup k (k-1)
      (postDefectInside k) (postDefectOutside k) (3*(k-2)+2)
      (terminalD k (k-2)) (terminalC k (k-2))
      (terminalC k (k-1)) (terminalD k (k-1)) hi ho z i hib (by omega)
    rw [hy]
    cases z <;>
      simpa only [postDefectLabel,postDefectInner,postDefectOuter,postDefectFlatLabel,
        labelInRows,Bool.false_eq_true,ite_false,ite_true,
        show 2*(k-1)+1+i-2*(k-1)=i+1 by omega,
        show 2*(k-1)+1+i-(2*(k-1)+1)=i by omega,List.getElem?_cons_succ] using h
  · cases z
    · have hy : y=2*(k-1) := by simp [target] at hq; omega
      subst y
      simp [postDefectLabel,postDefectOuter,postDefectFlatLabel,undoExchange,labelInRows]
    · simp [target] at hq
      omega

theorem post_defect_exchange_ports (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    let l := 2*(k-1)
    let h := k+1+2*(k-1)
    let v := k+2*(k-1)
    postDefectFlatLabel k (true,l)=some (3*(k-2)+2) ∧
    exchange l v (true,l)=(false,l) ∧
    postDefectLabel k (false,l)=some (3*(k-2)+2) ∧
    2*n-4=3*(k-2)+2+(n+2) ∧
    postDefectFlatLabel k (false,v)=some (terminalD k (k-2)) ∧
    exchange l v (false,v)=(true,v) ∧
    postDefectLabel k (true,v)=some (terminalD k (k-2)) ∧
    postDefectLabel k (true,v+1)=some (terminalC k (k-2)) ∧
    postDefectLabel k (false,h+1)=some (terminalD k (k-1)) ∧
    2*n-4=terminalD k (k-1) := by
  obtain ⟨hi,ho⟩ := post_defect_lengths k hn
  dsimp only
  simp only [postDefectFlatLabel,postDefectLabel,postDefectInner,postDefectOuter,
    labelInRows,exchange,Bool.false_eq_true,Nat.sub_self,↓reduceIte,
    List.getElem?_cons_zero,true_and,show k+2*(k-1)-2*(k-1)=k by omega,
    show k+2*(k-1)-(2*(k-1)+1)=k-1 by omega,
    show k+2*(k-1)+1-(2*(k-1)+1)=k by omega,
    show k+1+2*(k-1)+1-2*(k-1)=k+1+1 by omega,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  simp [hi,ho,show k-(k-1)=1 by omega,show k+1-k=1 by omega]
  unfold terminalD terminalC
  omega

/-- These two literal matchings preserve the label of every continuing position. -/
theorem post_defect_literal_rows (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    let l := 2*(k-1)
    let h := k+1+2*(k-1)
    let v := k+2*(k-1)
    (∀ p,
      (inRow (rowBounds nz (2*nz-6)) p ∧ p≠(false,l-1) ↔
        inRow (rowBounds nz (2*nz-5)) p ∧ p≠(false,h)) ∧
      (inRow (rowBounds nz (2*nz-6)) p → p≠(false,l-1) →
        postDefectFlatLabel k p=defectTwoLabel k p ∧
        unitStep (rowPoint n (2*n-6) p) (rowPoint n (2*n-5) p))) ∧
    (∀ p, inRow (rowBounds nz (2*nz-5)) p →
      let q := exchange l v p
      inRow (rowBounds nz (2*nz-4)) q ∧ q≠(false,h+1) ∧
        postDefectLabel k q=postDefectFlatLabel k p ∧
        unitStep (rowPoint n (2*n-5) p) (rowPoint n (2*n-4) q)) ∧
    (∀ q, inRow (rowBounds nz (2*nz-4)) q → q≠(false,h+1) →
      ∃! p, inRow (rowBounds nz (2*nz-5)) p ∧ exchange l v p=q) := by
  dsimp only
  have hf p := post_defect_flat_rows k hk hn p
  have hx p := post_defect_exchange_rows k hk hn p
  obtain ⟨hfor,hback⟩ := post_defect_exchange_edges k hn
  refine ⟨?_,?_,?_⟩
  · intro p
    refine ⟨(hf p).1.trans (hf p).2.symm,?_⟩
    intro hp hend
    obtain ⟨hl,hh⟩ := (hf p).1.mp ⟨hp,hend⟩
    exact post_defect_flat_step k hn p hl hh
  · intro p hp
    obtain ⟨hq,hi,he⟩ := hfor p ((hx p).1.mp hp)
    obtain ⟨hmem,hbirth⟩ := (hx _).2.mpr hq
    refine ⟨hmem,hbirth,?_,he⟩
    rw [post_defect_exchange_transport k hn _ hq,hi]
  · intro q hq hbirth
    obtain ⟨hp,he⟩ := hback q ((hx q).2.mp ⟨hq,hbirth⟩)
    refine ⟨_,⟨(hx _).1.mpr hp,he⟩,?_⟩
    rintro p ⟨hp',rfl⟩
    exact (hfor p ((hx p).1.mp hp')).2.1.symm

end ArmstrongInnerShell.Interface

end

section

-- FreshSwap
namespace ArmstrongInnerShell.Interface

def preSwapOuter (k : ℕ) : List ℕ :=
  postDefectOutside k ++ [terminalC k (k-1),terminalD k (k-1)]

def preSwapLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*k) (2*k-1) (postDefectInner k) (preSwapOuter k) p

def freshSwapOuter (k : ℕ) : List ℕ :=
  (postDefectOutside k).tail ++ [terminalC k (k-1),terminalC k k,terminalD k (k-1)]

def freshSwapLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*k) (2*k) (postDefectInner k) (freshSwapOuter k) p

def preSwapNext (p : Position) : Position :=
  (p.1,p.2+(if p.1 then 1 else 0))

def freshSwapNext (k : ℕ) (p : Position) : Position :=
  if p=(false,3*k) then (false,3*k+1) else p

def freshSwapBack (k : ℕ) (q : Position) : Position :=
  if q=(false,3*k+1) then (false,3*k) else q

theorem pre_swap_endpoints (k : ℕ) (hn : 10≤k) :
    preSwapLabel k (false,2*k-1)=some (3*(k-1)) ∧
    2*(3*k+2)-3=3*(k-1)+(3*k+2+2) := by
  refine ⟨?_,by omega⟩
  simp [preSwapLabel,preSwapOuter,postDefectOutside,labelInRows]

/-- A newly emptied outer minimum is skipped. Each inner ordinate increases by one. -/
theorem pre_swap_step (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    (∀ p, inRow (rowBounds nz (2*nz-4)) p → p≠(false,2*k-2) →
      let q := preSwapNext p
      inRow (rowBounds nz (2*nz-3)) q ∧ phaseOneStraightBack q=p ∧
        preSwapLabel k q=postDefectLabel k p ∧
        unitStep (rowPoint n (2*n-4) p) (rowPoint n (2*n-3) q)) ∧
    (∀ q, inRow (rowBounds nz (2*nz-3)) q →
      let p := phaseOneStraightBack q
      inRow (rowBounds nz (2*nz-4)) p ∧ p≠(false,2*k-2) ∧ preSwapNext p=q) := by
  dsimp only
  have hs := tail_rows_even k hk hn (-4) (by omega) (by omega)
  have ht := tail_rows_even k hk hn (-3) (by omega) (by omega)
  dsimp only at hs ht
  rw [show 2*(3*(k:ℤ)+2)-4=2*(3*(k:ℤ)+2)+(-4) by omega,
      show 2*(3*(k:ℤ)+2)-3=2*(3*(k:ℤ)+2)+(-3) by omega,hs,ht]
  constructor
  · rintro ⟨z,y⟩ hp hd
    have hr : 2*(3*k+2)-4+1=2*(3*k+2)-3 := by omega
    cases z
    · simp [inRow,tailOffsets] at hp
      have hy : y≠2*k-2 := fun h => hd (by simp [h])
      simp only [preSwapNext,phaseOneStraightBack,Bool.false_eq_true,ite_false,
        Nat.add_zero,Nat.sub_zero,true_and]
      refine ⟨?_,?_,?_⟩
      · simp [inRow,tailOffsets]; omega
      · simp [preSwapLabel,preSwapOuter,postDefectLabel,postDefectOuter,labelInRows,
          show y-2*(k-1)=y-(2*k-1)+1 by omega]
      · rw [←hr]
        apply literal_step
        · apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false] <;> omega
        · apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false] <;> omega
        · simp [allowed]
    · simp [inRow,tailOffsets] at hp
      simp only [preSwapNext,phaseOneStraightBack,ite_true,Nat.add_sub_cancel,true_and]
      refine ⟨?_,?_,?_⟩
      · simp [inRow,tailOffsets]; omega
      · simp [preSwapLabel,postDefectLabel,labelInRows,show y+1-2*k=y-(2*(k-1)+1) by omega]
      · rw [←hr]
        apply literal_step
        · apply rowPoint_fits <;> simp only [ite_true] <;> omega
        · apply rowPoint_fits <;> simp only [ite_true] <;> omega
        · simp [allowed]
  · rintro ⟨z,y⟩ hq
    cases z <;> simp [inRow,tailOffsets,phaseOneStraightBack,preSwapNext] at hq ⊢ <;> omega

/-- The new birth uses the lower of the two top outside slots.
Its previous occupant moves up to the outside maximum. -/
theorem fresh_swap_row_models (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position) :
    let nz : ℤ := 3*(k:ℤ)+2
    (inRow (rowBounds nz (2*nz-3)) p ∧ p≠(false,2*k-1) ↔
      2*k≤p.2 ∧ p.2≤3*k) ∧
    (inRow (rowBounds nz (2*nz-2)) p ∧ p≠(false,3*k) ↔
      2*k≤p.2 ∧ (p.2≤3*k ∨ p=(false,3*k+1)) ∧ p≠(false,3*k)) := by
  dsimp only
  have hs := tail_rows_even k hk hn (-3) (by omega) (by omega)
  have ht := tail_rows_even k hk hn (-2) (by omega) (by omega)
  dsimp only at hs ht
  rw [show 2*(3*(k:ℤ)+2)-3=2*(3*(k:ℤ)+2)+(-3) by omega,
      show 2*(3*(k:ℤ)+2)-2=2*(3*(k:ℤ)+2)+(-2) by omega,hs,ht]
  rcases p with ⟨b,y⟩
  cases b <;> simp [tailOffsets,inRow] <;> omega

private theorem pre_swap_length (k : ℕ) (hn : 10≤k) :
    (postDefectOutside k).tail.length=k-1 := by
  simp [postDefectOutside,defectOuterMiddle]
  omega

/-- Lookup after deleting the lower end and reserving the swapped birth. -/
theorem fresh_swap_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hl : 2*k≤q.2) (hh : q.2≤3*k ∨ q=(false,3*k+1)) (hb : q≠(false,3*k)) :
    freshSwapLabel k q=preSwapLabel k (freshSwapBack k q) := by
  have hlen := pre_swap_length k hn
  rcases q with ⟨z,y⟩
  cases z
  · by_cases hy : y=3*k+1
    · subst y
      simp only [freshSwapLabel,preSwapLabel,freshSwapBack,labelInRows,preSwapOuter,
        Bool.false_eq_true,↓reduceIte,freshSwapOuter,
        show 3*k+1-2*k=k+1 by omega,show 3*k-(2*k-1)=k+1 by omega]
      have ho : (postDefectOutside k).length=k := by
        simp [postDefectOutside,defectOuterMiddle]
        omega
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hlen,ho,show k+1-(k-1)=2 by omega,show k+1-k=1 by omega]
    · simp at hh hb
      have hs : y-2*k<k := by omega
      have hidx : y-(2*k-1)=y-2*k+1 := by omega
      have ho : postDefectOutside k=3*(k-1)::(postDefectOutside k).tail := rfl
      simp only [freshSwapLabel,preSwapLabel,freshSwapBack,labelInRows,preSwapOuter,hy,
        Bool.false_eq_true,Prod.mk.injEq,true_and,↓reduceIte,freshSwapOuter,hidx]
      conv_rhs => rw [ho,List.cons_append,List.getElem?_cons_succ]
      by_cases heq : y-2*k=k-1
      · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        simp [heq,hlen]
      · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  · simp [freshSwapLabel,preSwapLabel,freshSwapBack,labelInRows]

theorem fresh_swap_birth (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    freshSwapLabel k (false,3*k)=some (terminalC k k) ∧
    rowPoint n (2*n-2) (false,3*k)=⟨0,n-2,n⟩ ∧
    2*n-2=terminalC k k := by
  have hlen := pre_swap_length k hn
  dsimp only
  refine ⟨?_,?_,by unfold terminalC; omega⟩
  · simp only [freshSwapLabel,freshSwapOuter,labelInRows,Bool.false_eq_true,ite_false,
      show 3*k-2*k=k by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen,show k-(k-1)=1 by omega]
  · simp only [rowPoint,Bool.false_eq_true,ite_false,Nat.sub_zero]
    rw [Nat.min_eq_left (by omega)]
    simp only [Triple.mk.injEq]
    exact ⟨by omega,by omega,trivial⟩


/-- The actual swapped birth and the ending point are reserved, and the
remaining positions match by the displayed inverse. -/
theorem fresh_swap_step (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    (∀ p, inRow (rowBounds nz (2*nz-3)) p → p≠(false,2*k-1) →
      let q := freshSwapNext k p
      inRow (rowBounds nz (2*nz-2)) q ∧ q≠(false,3*k) ∧
        freshSwapBack k q=p ∧ freshSwapLabel k q=preSwapLabel k p ∧
        unitStep (rowPoint n (2*n-3) p) (rowPoint n (2*n-2) q)) ∧
    (∀ q, inRow (rowBounds nz (2*nz-2)) q → q≠(false,3*k) →
      let p := freshSwapBack k q
      inRow (rowBounds nz (2*nz-3)) p ∧ p≠(false,2*k-1) ∧ freshSwapNext k p=q) := by
  dsimp only
  have hr : 2*(3*k+2)-2=2*(3*k+2)-3+1 := by omega
  have hmodel p := fresh_swap_row_models k hk hn p
  constructor
  · intro p hp hend
    obtain ⟨hl,hh⟩ := (hmodel p).1.mp ⟨hp,hend⟩
    have hshape : 2*k≤(freshSwapNext k p).2 ∧
        ((freshSwapNext k p).2≤3*k ∨ freshSwapNext k p=(false,3*k+1)) ∧
        freshSwapNext k p≠(false,3*k) := by
      by_cases hy : p=(false,3*k)
      · simp [freshSwapNext,hy]; omega
      · simpa [freshSwapNext,hy] using And.intro hl (And.intro (Or.inl hh) hy)
    obtain ⟨hq,hb⟩ := (hmodel _).2.mpr hshape
    have hback : freshSwapBack k (freshSwapNext k p)=p := by
      by_cases hy : p=(false,3*k)
      · simp [freshSwapBack,freshSwapNext,hy]
      · have hn' : p≠(false,3*k+1) := by intro hc; rw [hc] at hh; simp at hh; omega
        simp [freshSwapBack,freshSwapNext,hy,hn']
    refine ⟨hq,hb,hback,?_,?_⟩
    · rw [fresh_swap_transport k hn _ hshape.1 hshape.2.1 hb,hback]
    · rw [hr]
      apply literal_step
      · rcases p with ⟨z,y⟩
        cases z <;> apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      · rcases hq' : freshSwapNext k p with ⟨z,y⟩
        rw [hq'] at hshape
        cases z <;> simp at hshape <;>
          apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      · by_cases hy : p=(false,3*k)
        · simp [freshSwapNext,hy,allowed]
        · simp [freshSwapNext,hy,allowed]
  · intro q hq hb
    obtain ⟨hl,hh,-⟩ := (hmodel q).2.mp ⟨hq,hb⟩
    have hshape : 2*k≤(freshSwapBack k q).2 ∧ (freshSwapBack k q).2≤3*k := by
      by_cases hy : q=(false,3*k+1)
      · simp [freshSwapBack,hy]; omega
      · have hh' := hh.resolve_right hy
        simpa [freshSwapBack,hy] using And.intro hl hh'
    obtain ⟨hp,hend⟩ := (hmodel _).1.mpr hshape
    refine ⟨hp,hend,?_⟩
    by_cases hy : q=(false,3*k+1)
    · simp [freshSwapNext,freshSwapBack,hy]
    · simp [freshSwapNext,freshSwapBack,hy,hb]

end ArmstrongInnerShell.Interface

end

section

-- SuffixEntry
namespace ArmstrongInnerShell.Interface

def lateInnerPrefix (k : ℕ) : List ℕ := (List.range (k-3)).map (terminalD k)
def lateOuterPrefix (k : ℕ) : List ℕ :=
  [3*(k-1)+2,3*k] ++ (List.range (k-5)).map (terminalC k)

def beforeExitInner (k : ℕ) : List ℕ :=
  lateInnerPrefix k ++ [terminalD k (k-3),terminalD k (k-2),terminalC k (k-2),terminalD k (k-1)]

def beforeExitOuter (k : ℕ) : List ℕ :=
  [3*(k-1)+2,3*k] ++ (List.range (k-2)).map (terminalC k) ++
    [terminalC k (k-1),terminalC k k]

def beforeExitLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*k+1) (2*k) (beforeExitInner k) (beforeExitOuter k) p

private theorem late_prefix_lengths (k : ℕ) (hn : 10≤k) :
    (lateInnerPrefix k).length=k-3 ∧ (lateOuterPrefix k).length=k-3 := by
  simp [lateInnerPrefix,lateOuterPrefix,show k-5+2=k-3 by omega]

private theorem late_exchange_lists (k : ℕ) (hn : 10≤k) :
    postDefectInner k = lateInnerPrefix k ++
      [terminalC k (k-5),terminalD k (k-3),terminalD k (k-2),terminalC k (k-2)] ∧
    freshSwapOuter k = lateOuterPrefix k ++
      [terminalC k (k-4),terminalC k (k-3),terminalC k (k-1),terminalC k k,terminalD k (k-1)] ∧
    beforeExitOuter k = lateOuterPrefix k ++
      [terminalC k (k-5),terminalC k (k-4),terminalC k (k-3),terminalC k (k-1),terminalC k k] := by
  have hu : 1+(k-7)+3=k-3 := by omega
  have hi : List.range (1+(k-7)+3) = 0 :: (List.range' 1 (k-7) ++ [k-6,k-5,k-4]) := by
    rw [List.range_eq_range']
    have h := @List.range'_append 1 (k-7) 3 1
    have h' : List.range' (1+1*(k-7)) 3 1 = [k-6,k-5,k-4] := by
      rw [show 1+1*(k-7)=k-6 by omega]
      change [k-6,k-6+1,k-6+1+1]=_
      rw [show k-6+1+1=k-4 by omega,show k-6+1=k-5 by omega]
    rw [h'] at h
    rw [show 1+(k-7)+3=(k-7+3)+1 by omega,List.range'_succ,←h]
  have ho : List.range (k-5) = List.range (k-7) ++ [k-7,k-6] := by
    rw [show k-5=(k-6)+1 by omega,List.range_succ,
        show k-6=(k-7)+1 by omega,List.range_succ]
    simp only [List.append_assoc]
    congr 1
  have ho' : List.range (k-2) = List.range (k-5) ++ [k-5,k-4,k-3] := by
    rw [show k-2=(k-3)+1 by omega,List.range_succ,
        show k-3=(k-4)+1 by omega,List.range_succ,
        show k-4=(k-5)+1 by omega,List.range_succ]
    simp only [List.append_assoc]
    congr 1
  refine ⟨?_,?_,?_⟩
  · simp [postDefectInner,postDefectInside,defectInnerMiddle,lateInnerPrefix,←hu,hi,List.append_assoc]
  · simp [freshSwapOuter,postDefectOutside,lateOuterPrefix,defectOuterMiddle,ho,List.append_assoc]
  · simp [beforeExitOuter,lateOuterPrefix,ho',List.append_assoc]

private theorem late_exchange_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : target (2*k) (3*k+1) q) :
    beforeExitLabel k q=freshSwapLabel k (undoExchange (3*k-3) (3*k+1) q) := by
  obtain ⟨hi,ho⟩ := late_prefix_lengths k hn
  obtain ⟨hI,hO,hO'⟩ := late_exchange_lists k hn
  rcases q with ⟨a,y⟩
  cases a
  · simp [target] at hq
    by_cases hu : y=3*k-3
    · subst y
      simp only [beforeExitLabel,freshSwapLabel,hI,hO',undoExchange,labelInRows,
        Bool.false_eq_true,↓reduceIte,show 3*k-3-2*k=k-3 by omega]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hi,ho]
    · by_cases hy : y<3*k-3
      · simp only [beforeExitLabel,freshSwapLabel,hO,hO',undoExchange,labelInRows,
          Bool.false_eq_true,hu,show ¬3*k-3<y by omega,false_and,↓reduceIte]
        rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
      · have hc : 3*k-3<y ∧ y≤3*k+1 := by omega
        have hidx : y-2*k-(k-3)=(y-1-2*k-(k-3))+1 := by omega
        simp only [beforeExitLabel,freshSwapLabel,hO,hO',undoExchange,labelInRows,
          Bool.false_eq_true,hu,hc,and_self,↓reduceIte]
        rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        simp only [ho,hidx,List.getElem?_cons_succ]
        let xs := [terminalC k (k-4),terminalC k (k-3),terminalC k (k-1),terminalC k k]
        change xs[y-1-2*k-(k-3)]? = (xs++[terminalD k (k-1)])[y-1-2*k-(k-3)]?
        exact (List.getElem?_append_left (by dsimp [xs]; omega)).symm
  · simp [target] at hq
    by_cases hv : y=3*k+1
    · subst y
      simp only [beforeExitLabel,freshSwapLabel,beforeExitInner,hO,undoExchange,labelInRows,
        Bool.false_eq_true,↓reduceIte,
        show 3*k+1-(2*k+1)=k by omega,show 3*k+1-2*k=k+1 by omega]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hi,ho,show k-(k-3)=3 by omega,show k+1-(k-3)=4 by omega]
    · by_cases hu : y≤3*k-3
      · simp only [beforeExitLabel,freshSwapLabel,beforeExitInner,hI,undoExchange,labelInRows,
          hv,hu,true_or,↓reduceIte,show y-1-2*k=y-(2*k+1) by omega]
        rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
      · have hidx : y-2*k-(k-3)=(y-(2*k+1)-(k-3))+1 := by omega
        have hc : ¬ (y≤3*k-3 ∨ 3*k+1<y) := by omega
        simp only [beforeExitLabel,freshSwapLabel,beforeExitInner,hI,undoExchange,labelInRows,
          hv,hc,↓reduceIte]
        rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        simp only [hi,hidx,List.getElem?_cons_succ]
        let xs := [terminalD k (k-3),terminalD k (k-2),terminalC k (k-2)]
        change (xs++[terminalD k (k-1)])[y-(2*k+1)-(k-3)]? = xs[y-(2*k+1)-(k-3)]?
        exact List.getElem?_append_left (by dsimp [xs]; omega)

theorem late_exchange_rows (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position) :
    let nz : ℤ := 3*(k:ℤ)+2
    (inRow (rowBounds nz (2*nz-2)) p ↔ source (2*k) (3*k+1) p) ∧
    (inRow (rowBounds nz (2*nz-1)) p ↔ target (2*k) (3*k+1) p) := by
  dsimp only
  have hs := tail_rows_even k hk hn (-2) (by omega) (by omega)
  have ht := tail_rows_even k hk hn (-1) (by omega) (by omega)
  dsimp only at hs ht
  rw [show 2*(3*(k:ℤ)+2)-2=2*(3*(k:ℤ)+2)+(-2) by omega,
      show 2*(3*(k:ℤ)+2)-1=2*(3*(k:ℤ)+2)+(-1) by omega,hs,ht]
  rcases p with ⟨a,y⟩
  cases a <;> simp [tailOffsets,inRow,source,target] <;> omega

theorem late_exchange_step (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    let u := 3*k-3
    let v := 3*k+1
    (∀ p, inRow (rowBounds nz (2*nz-2)) p →
      let q := exchange u v p
      inRow (rowBounds nz (2*nz-1)) q ∧ undoExchange u v q=p ∧
        beforeExitLabel k q=freshSwapLabel k p ∧
        unitStep (rowPoint n (2*n-2) p) (rowPoint n (2*n-1) q)) ∧
    (∀ q, inRow (rowBounds nz (2*nz-1)) q →
      let p := undoExchange u v q
      inRow (rowBounds nz (2*nz-2)) p ∧ exchange u v p=q) := by
  dsimp only
  obtain ⟨hfor,hback⟩ := regular_exchange (2*k) (3*k+1) (3*k) (3*k-3) (3*k+1)
    (by omega) (by omega) (by omega) le_rfl
  have hm p := late_exchange_rows k hk hn p
  constructor
  · intro p hp
    obtain ⟨hq,hi,ha⟩ := hfor p ((hm p).1.mp hp)
    refine ⟨(hm _).2.mpr hq,hi,?_,?_⟩
    · rw [late_exchange_transport k hn _ hq,hi]
    · rw [show 2*(3*k+2)-1=2*(3*k+2)-2+1 by omega]
      apply literal_step
      · have hp' := (hm p).1.mp hp
        rcases p with ⟨a,y⟩
        cases a <;> simp [source] at hp' <;>
          apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      · rcases hq' : exchange (3*k-3) (3*k+1) p with ⟨a,y⟩
        rw [hq'] at hq
        cases a <;> simp [target] at hq <;>
          apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      · simpa only [show 2*(3*k+2)-2-(3*k+2)=3*k by omega] using ha
  · intro q hq
    obtain ⟨hp,he⟩ := hback q ((hm q).2.mp hq)
    exact ⟨(hm _).1.mpr hp,he⟩


def suffixInner (k : ℕ) : List ℕ := (List.range k).map (terminalD k)
def suffixOuter (k : ℕ) : List ℕ := (List.range (k+1)).map (terminalC k)

def afterExitLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*k+2) (2*k+1) (suffixInner k) (3*k :: suffixOuter k) p

def suffixEntryLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows (2*k+2) (2*k+2) (suffixInner k) (suffixOuter k) p

private theorem exit_list_decompositions (k : ℕ) (hn : 10≤k) :
    let ip := (List.range (k-1)).map (terminalD k)
    let op := [3*k] ++ (List.range (k-2)).map (terminalC k)
    beforeExitInner k=ip++[terminalC k (k-2),terminalD k (k-1)] ∧
    suffixInner k=ip++[terminalD k (k-1)] ∧
    beforeExitOuter k=(3*(k-1)+2)::(op++[terminalC k (k-1),terminalC k k]) ∧
    3*k::suffixOuter k=op++[terminalC k (k-2),terminalC k (k-1),terminalC k k] ∧
    ip.length=k-1 ∧ op.length=k-1 := by
  have h₀ : k=(k-1)+1 := by omega
  have h₁ : k-1=(k-2)+1 := by omega
  have h₂ : k-2=(k-3)+1 := by omega
  have hd : List.range k=List.range (k-1)++[k-1] := by
    conv_lhs => rw [h₀,List.range_succ]
  have hd' : List.range (k-1)=List.range (k-3)++[k-3,k-2] := by
    conv_lhs => rw [h₁,List.range_succ,h₂,List.range_succ]
    simp [List.append_assoc,←h₂]
  have hc : List.range (k+1)=List.range (k-2)++[k-2,k-1,k] := by
    conv_lhs => rw [List.range_succ,h₀,List.range_succ,h₁,List.range_succ]
    simp [List.append_assoc,←h₁,←h₀]
  simp [beforeExitInner,suffixInner,beforeExitOuter,suffixOuter,lateInnerPrefix,hd,hd',hc,
    List.append_assoc,show k-2+1=k-1 by omega,show k-3+2=k-1 by omega]

/-- The last outward crossing can use the ordinary exchange with an extra
outside source point and its matching extra inside target excluded. -/
theorem exit_row_models (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position) :
    let nz : ℤ := 3*(k:ℤ)+2
    (inRow (rowBounds nz (2*nz-1)) p ∧ p≠(false,2*k) ↔
      source (2*k+1) (3*k+2) p ∧ p≠(false,3*k+2)) ∧
    (inRow (rowBounds nz (2*nz)) p ↔
      target (2*k+1) (3*k+2) p ∧ p≠(true,3*k+2)) := by
  dsimp only
  have hs := tail_rows_even k hk hn (-1) (by omega) (by omega)
  have ht := tail_rows_even k hk hn 0 (by omega) (by omega)
  simp only [Int.add_zero] at ht
  dsimp only at hs
  rw [show 2*(3*(k:ℤ)+2)-1=2*(3*(k:ℤ)+2)+(-1) by omega,hs,ht]
  rcases p with ⟨a,y⟩
  cases a <;> simp [tailOffsets,inRow,source,target] <;> omega

private theorem exit_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : target (2*k+1) (3*k+2) q) (he : q≠(true,3*k+2)) :
    afterExitLabel k q=beforeExitLabel k (undoExchange (3*k) (3*k+2) q) := by
  obtain ⟨hI,hI',hO,hO',hi,ho⟩ := exit_list_decompositions k hn
  rcases q with ⟨a,y⟩
  cases a
  · simp [target] at hq
    by_cases hu : y=3*k
    · subst y
      simp only [afterExitLabel,beforeExitLabel,hI,hO',labelInRows,undoExchange,
        Bool.false_eq_true,↓reduceIte,show 3*k-(2*k+1)=k-1 by omega]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hi,show k-1-(k-2+1)=0 by omega]
    · by_cases hy : y<3*k
      · have hidx : y-2*k=y-(2*k+1)+1 := by omega
        simp only [afterExitLabel,beforeExitLabel,hO,hO',labelInRows,undoExchange,
          Bool.false_eq_true,hu,show ¬3*k<y by omega,false_and,↓reduceIte,
          hidx,List.getElem?_cons_succ]
        rw [List.getElem?_append_left (l₁ := [3*k] ++ (List.range (k-2)).map (terminalC k)) (by omega),
            List.getElem?_append_left (l₁ := [3*k] ++ (List.range (k-2)).map (terminalC k)) (by omega)]
      · have hc : 3*k<y ∧ y≤3*k+2 := by omega
        have hidx' : y-1-2*k=y-(2*k+1) := by omega
        have htail : y-(2*k+1)-(k-1)=(y-(2*k+1)-1-(k-1))+1 := by omega
        simp only [afterExitLabel,beforeExitLabel,hO,hO',labelInRows,undoExchange,
          Bool.false_eq_true,hu,hc,and_self,↓reduceIte,hidx']
        have hidx'' : y-(2*k+1)=(y-(2*k+1)-1)+1 := by omega
        conv_rhs => rw [hidx'',List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        simp only [ho,htail,List.getElem?_cons_succ]
  · simp [target] at hq
    have hv : y≠3*k+2 := fun hy => he (by simp [hy])
    by_cases hu : y≤3*k
    · have hidx : y-1-(2*k+1)=y-(2*k+2) := by omega
      simp only [afterExitLabel,beforeExitLabel,hI,hI',labelInRows,undoExchange,
        hv,hu,true_or,↓reduceIte,hidx]
      rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    · have hy : y=3*k+1 := by omega
      subst y
      simp only [afterExitLabel,beforeExitLabel,hI,hI',labelInRows,undoExchange,
        show 3*k+1≠3*k+2 by omega,show ¬ (3*k+1≤3*k ∨ 3*k+2<3*k+1) by omega,↓reduceIte,
        show 3*k+1-(2*k+2)=k-1 by omega,show 3*k+1-(2*k+1)=k by omega]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hi,show k-(k-1)=1 by omega]

theorem exit_step (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    let u := 3*k
    (∀ p, inRow (rowBounds nz (2*nz-1)) p → p≠(false,2*k) →
      let q := exchange u n p
      inRow (rowBounds nz (2*nz)) q ∧ undoExchange u n q=p ∧
        afterExitLabel k q=beforeExitLabel k p ∧
        unitStep (rowPoint n (2*n-1) p) (rowPoint n (2*n) q)) ∧
    (∀ q, inRow (rowBounds nz (2*nz)) q →
      let p := undoExchange u n q
      inRow (rowBounds nz (2*nz-1)) p ∧ p≠(false,2*k) ∧ exchange u n p=q) := by
  dsimp only
  obtain ⟨hfor,hback⟩ := regular_exchange (2*k+1) (3*k+2) (3*k+1) (3*k) (3*k+2)
    (by omega) (by omega) (by omega) le_rfl
  have hm p := exit_row_models k hk hn p
  have hf : exchange (3*k) (3*k+2) (false,3*k+2)=(true,3*k+2) := by simp [exchange]
  have hb : undoExchange (3*k) (3*k+2) (true,3*k+2)=(false,3*k+2) := by simp [undoExchange]
  constructor
  · intro p hp he
    obtain ⟨hs,hnp⟩ := (hm p).1.mp ⟨hp,he⟩
    obtain ⟨hq,hi,ha⟩ := hfor p hs
    have hne : exchange (3*k) (3*k+2) p≠(true,3*k+2) := by
      intro h
      rw [h,hb] at hi
      exact hnp hi.symm
    refine ⟨(hm _).2.mpr ⟨hq,hne⟩,hi,?_,?_⟩
    · rw [exit_transport k hn _ hq hne,hi]
    · rw [show 2*(3*k+2)=2*(3*k+2)-1+1 by omega]
      apply literal_step
      · rcases p with ⟨a,y⟩
        cases a <;> simp [source] at hs hnp <;>
          apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      · rcases hz : exchange (3*k) (3*k+2) p with ⟨a,y⟩
        rw [hz] at hq hne
        cases a <;> simp [target] at hq hne <;>
          apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      · simpa only [show 2*(3*k+2)-1+1-1-(3*k+2)=3*k+1 by omega] using ha
  · intro q hq
    obtain ⟨ht,hne⟩ := (hm q).2.mp hq
    obtain ⟨hp,hg⟩ := hback q ht
    have h' : undoExchange (3*k) (3*k+2) q≠(false,3*k+2) := by
      intro h
      rw [h,hf] at hg
      exact hne hg.symm
    exact ⟨((hm _).1.mpr ⟨hp,h'⟩).1,((hm _).1.mpr ⟨hp,h'⟩).2,hg⟩

theorem suffix_entry_step (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    (inRow (rowBounds nz (2*nz)) p ∧ p≠(false,2*k+1) ↔
      inRow (rowBounds nz (2*nz+1)) p) ∧
    (inRow (rowBounds nz (2*nz+1)) p →
      suffixEntryLabel k p=afterExitLabel k p ∧
        unitStep (rowPoint n (2*n) p) (rowPoint n (2*n+1) p)) := by
  dsimp only
  have hs := tail_rows_even k hk hn 0 (by omega) (by omega)
  have ht := tail_rows_even k hk hn 1 (by omega) (by omega)
  simp only [Int.add_zero] at hs
  dsimp only at ht
  rw [hs,ht]
  rcases p with ⟨a,y⟩
  have h : ∀ a : Bool,
      inRow ((2*(k:ℤ)+2,3*(k:ℤ)+2),(2*(k:ℤ)+2,3*(k:ℤ)+2+(-1))) (a,y) →
        unitStep (rowPoint (3*k+2) (2*(3*k+2)) (a,y))
          (rowPoint (3*k+2) (2*(3*k+2)+1) (a,y)) := by
    intro a hp
    apply literal_step
    · cases a <;> simp [inRow] at hp <;>
        apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    · cases a <;> simp [inRow] at hp <;>
        apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    · simp [allowed]
  cases a
  · refine ⟨by simp [inRow,tailOffsets]; omega,?_⟩
    intro hp
    have hy : 2*k+2≤y := by simp [inRow,tailOffsets] at hp; omega
    exact ⟨by simp [suffixEntryLabel,afterExitLabel,labelInRows,show y-(2*k+1)=y-(2*k+2)+1 by omega],
      h false (by simpa [tailOffsets] using hp)⟩
  · refine ⟨by simp [inRow,tailOffsets],?_⟩
    intro hp
    exact ⟨rfl,h true (by simpa [tailOffsets] using hp)⟩


theorem suffix_entry_ends (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    beforeExitLabel k (false,2*k)=some (3*(k-1)+2) ∧
    2*n-1=3*(k-1)+2+(n+2) ∧
    afterExitLabel k (false,2*k+1)=some (3*k) ∧
    2*n=3*k+(n+2) := by
  dsimp only
  simp only [beforeExitLabel,beforeExitOuter,afterExitLabel,labelInRows,
    Bool.false_eq_true,ite_false,Nat.sub_self,List.getElem?_cons_zero,true_and]
  exact ⟨by rfl,by omega,by omega⟩

/-- The label on the initial row at rank n - 1, before reflecting the prefix. -/
def prefixLastLabel (p : Position) : ℕ :=
  if p.1 then 3*(p.2-1)+2 else 3*p.2

/-- At rank 2n + 1 the two ordered lists are exactly the reflected initial
lists, with each birth label changed to the reflection of its end rank. -/
theorem suffix_reflected_entry (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : inRow (rowBounds (3*(k:ℤ)+2) (2*(3*(k:ℤ)+2)+1)) p) :
    let n := 3*k+2
    let q : Position := (p.1,n-p.2)
    let a := rowPoint n (n-1) q
    suffixEntryLabel k p=some (2*n-2-prefixLastLabel q) ∧
      rowPoint n (2*n+1) p=⟨n-a.z,n-a.y,n-a.x⟩ := by
  have ht := tail_rows_even k hk hn 1 (by omega) (by omega)
  dsimp only at ht
  rw [ht] at hp
  rcases p with ⟨b,y⟩
  dsimp only
  cases b
  · simp [inRow,tailOffsets] at hp
    constructor
    · simp [suffixEntryLabel,suffixOuter,labelInRows,prefixLastLabel,terminalC,
        show y-(2*k+2)<k+1 by omega]
      omega
    · simp only [rowPoint,Bool.false_eq_true,ite_false,Nat.sub_zero]
      rw [Nat.min_eq_left (by omega),Nat.min_eq_right (by omega)]
      simp only [Triple.mk.injEq]
      exact ⟨by omega,by omega,by omega⟩
  · simp [inRow,tailOffsets] at hp
    constructor
    · simp [suffixEntryLabel,suffixInner,labelInRows,prefixLastLabel,terminalD,terminalC,
        show y-(2*k+2)<k by omega]
      omega
    · simp only [rowPoint,ite_true]
      rw [Nat.min_eq_left (by omega),Nat.min_eq_right (by omega)]
      simp only [Triple.mk.injEq]
      exact ⟨by omega,by omega,by omega⟩


theorem late_crossing_ports (k : ℕ) (hn : 10≤k) :
    freshSwapLabel k (true,3*k-3)=some (terminalC k (k-5)) ∧
    freshSwapLabel k (false,3*k+1)=some (terminalD k (k-1)) ∧
    beforeExitLabel k (true,3*k)=some (terminalC k (k-2)) ∧
    exchange (3*k) (3*k+2) (true,3*k)=(false,3*k) ∧
    afterExitLabel k (false,3*k)=some (terminalC k (k-2)) := by
  obtain ⟨hi,ho⟩ := late_prefix_lengths k hn
  obtain ⟨hI,hO,_⟩ := late_exchange_lists k hn
  refine ⟨?_,?_,?_,by simp [exchange],?_⟩
  · simp only [freshSwapLabel,hI,labelInRows,ite_true,show 3*k-3-2*k=k-3 by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [hi]
  · simp only [freshSwapLabel,hO,labelInRows,Bool.false_eq_true,ite_false,show 3*k+1-2*k=k+1 by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [ho,show k+1-(k-3)=4 by omega]
  · simp only [beforeExitLabel,beforeExitInner,labelInRows,ite_true,show 3*k-(2*k+1)=k-1 by omega]
    rw [List.getElem?_append_right (by omega)]
    simp [hi,show k-1-(k-3)=2 by omega]
  · obtain ⟨_,_,_,hO,_,hLen⟩ := exit_list_decompositions k hn
    simp only [afterExitLabel,hO,labelInRows,Bool.false_eq_true,ite_false,show 3*k-(2*k+1)=k-1 by omega]
    rw [List.getElem?_append_right (by omega)]
    rw [hLen]
    simp

end ArmstrongInnerShell.Interface

end
