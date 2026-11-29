import RibbonSchedule
import RibbonBoundary

section

-- LiteralShell
namespace ArmstrongInnerShell.Interface

def oldWidth (t : ℕ) : ℕ := 6*t-2

def shellWidth (t : ℕ) : ℕ := 6*t+2

/-- The literal top-ordinate prescription using the finite positive
coefficient at the old width. -/
def oldCanonicalStart (t : ℕ) (q : Triple) : Prop :=
  fits (oldWidth t) q ∧ q.x=0 ∧
    (q.rank:ℤ)/2 < (q.y:ℤ)+(oldStartPairs t q.rank).card

def lowAttachment (d : ℕ) (q : Triple) : Triple := ⟨d,q.y+2,q.z+2⟩

def canonicalLowAttachment (t : ℕ) (p : Triple) : Prop :=
  ∃ d q, d≤1 ∧ oldCanonicalStart t q ∧ p=lowAttachment d q

def canonicalHighAttachment (t : ℕ) (p : Triple) : Prop :=
  canonicalLowAttachment t (reflected (shellWidth t) p)

private theorem depth_upper_bounds (n : ℕ) (p : Triple) (hp : fits n p) :
    let d := layer n p
    (p.y:ℤ)≤((p.rank:ℤ)-d)/2 ∧ (p.y:ℤ)≤(n:ℤ)-d := by
  dsimp only
  have hx := Nat.min_le_left p.x (n-p.z)
  have hz := Nat.min_le_right p.x (n-p.z)
  unfold layer Triple.rank
  unfold fits at hp
  omega

private theorem cutoff_rank_form (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    let n := shellWidth t
    let r : ℤ := p.rank
    let d : ℤ := layer n p
    upperRow n r d < (p.y:ℤ) ↔ (r-d)/2 < (p.y:ℤ)+oldPortCount n r d := by
  let n := shellWidth t
  let d := layer n p
  let r : ℤ := p.rank
  have hn : (n:ℤ)=6*(t:ℤ)+2 := by unfold n shellWidth; omega
  obtain ⟨h₀,h₁⟩ := depth_upper_bounds n p hp
  change (p.y:ℤ)≤(r-d)/2 at h₀
  change (p.y:ℤ)≤(n:ℤ)-d at h₁
  change d≤1 at hd
  change upperRow n r d < (p.y:ℤ) ↔ (r-d)/2 < (p.y:ℤ)+oldPortCount n r d
  have hc : 0≤oldPortCount n r d := by rw [hn]; exact oldPortCount_nonneg t r d (by omega)
  by_cases he : oldPortCount n r d=0
  · unfold upperRow
    simp only [he,Int.sub_zero,Int.add_zero]
    split <;> omega
  · have hpos : 0<oldPortCount (6*(t:ℤ)+2) r d := by rw [←hn]; omega
    have hbound : r-d-4≤12*(t:ℤ)-6 := (positive_old_count_bounds t r d (by omega) hpos).2.1
    have hclip : (r-d)/2≤(n:ℤ)-d := by omega
    simp [upperRow,hclip]
    omega

/-- The low attachments delete precisely the upper tail, even at a rank
where some layer points lie on the high face. -/
theorem canonical_low_iff (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    canonicalLowAttachment t p ↔
      upperRow (shellWidth t) p.rank (layer (shellWidth t) p) < (p.y:ℤ) := by
  let n := shellWidth t
  let d := layer n p
  let r : ℤ := p.rank
  let s := r-(d:ℤ)-4
  let c := oldPortCount (6*(t:ℤ)+2) r d
  have hn : (n:ℤ)=6*(t:ℤ)+2 := by unfold n shellWidth; omega
  have hm : ((oldWidth t:ℕ):ℤ)=6*(t:ℤ)-2 := by unfold oldWidth; omega
  have hcard : c=((oldStartPairs t s).card:ℤ) := old_count_eq_pair_card t r d (by omega)
  have hcut := cutoff_rank_form t ht p hp hd
  dsimp only at hcut
  rw [hcut]
  change canonicalLowAttachment t p ↔ (r-d)/2 < (p.y:ℤ)+oldPortCount n r d
  rw [hn]
  change canonicalLowAttachment t p ↔ (r-d)/2 < (p.y:ℤ)+c
  constructor
  · rintro ⟨e,q,he,⟨hq,hx,hc⟩,rfl⟩
    have hqd : layer n (lowAttachment e q)=e := by
      unfold layer lowAttachment
      dsimp only
      rw [Nat.min_eq_left]
      · unfold n shellWidth
        unfold oldWidth fits at hq
        omega
    have hs : s=(q.rank:ℤ) := by
      dsimp [s,r,d]
      rw [hqd]
      unfold lowAttachment Triple.rank
      dsimp only
      omega
    change ((r:ℤ)-(d:ℤ))/2 < ((lowAttachment e q).y:ℤ)+c
    rw [hcard,hs]
    dsimp [r,d]
    rw [hqd]
    simp only [lowAttachment,Triple.rank] at hc ⊢
    omega
  · intro hc
    have hy₀ := (depth_upper_bounds n p hp).1
    have hpos : 0<c := by change (p.y:ℤ)≤(r-d)/2 at hy₀; omega
    have hb := positive_old_count_bounds t r d (by omega) hpos
    change 0≤s ∧ s≤12*(t:ℤ)-6 ∧ c≤s/2+1 ∧ c≤(12*(t:ℤ)-6-s)/2+1 at hb
    have hy : 2≤p.y := by dsimp [s] at hb; omega
    have hz : (r:ℤ)-(d:ℤ)-(p.y:ℤ)≤6*(t:ℤ) := by dsimp [s] at hb; omega
    have hx : p.x=d := by
      have hzcap := hp.2.2
      have hmin : d=p.x ∨ d=n-p.z := by unfold d layer; omega
      rcases hmin with h|h
      · exact h.symm
      · by_contra! hne
        have hxd : d≤p.x := Nat.min_le_left _ _
        dsimp [n,shellWidth] at h hzcap
        change d≤1 at hd
        change (p.x:ℤ)+p.y+p.z-(d:ℤ)-p.y≤6*(t:ℤ) at hz
        omega
    have hz' : p.z≤6*t := by
      change ((p.x+p.y+p.z:ℕ):ℤ)-(d:ℤ)-(p.y:ℤ)≤6*(t:ℤ) at hz
      omega
    let q : Triple := ⟨0,p.y-2,p.z-2⟩
    have hs : (q.rank:ℤ)=s := by
      dsimp [q,s,r,Triple.rank]
      have horder := hp.2.1
      omega
    refine ⟨d,q,hd,⟨?_,rfl,?_⟩,?_⟩
    · unfold fits oldWidth
      dsimp [q]
      have horder := hp.2.1
      omega
    · rw [hs,←hcard]
      dsimp [s,q] at *
      omega
    · rcases p with ⟨x,y,z⟩
      have horder := hp.2.1
      simp only [q,lowAttachment,Triple.mk.injEq] at *
      omega

private theorem reflection_data (n : ℕ) (p : Triple) (hp : fits n p) :
    fits n (reflected n p) ∧ ((reflected n p).rank:ℤ)=3*(n:ℤ)-(p.rank:ℤ) ∧
      layer n (reflected n p)=layer n p := by
  refine ⟨?_,?_,?_⟩
  · simp only [fits,reflected] at hp ⊢
    omega
  · unfold fits at hp
    simp only [Triple.rank,reflected]
    omega
  · unfold layer
    simp only [reflected]
    rw [show n-(n-p.x)=p.x by unfold fits at hp; omega,min_comm]

theorem canonical_high_iff (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    canonicalHighAttachment t p ↔ (p.y:ℤ) <
      lowerRow (shellWidth t) p.rank (layer (shellWidth t) p) := by
  obtain ⟨hf,hr,hl⟩ := reflection_data (shellWidth t) p hp
  unfold canonicalHighAttachment
  rw [canonical_low_iff t ht _ hf (by simpa only [hl] using hd),hr,hl]
  unfold lowerRow reflected
  dsimp only
  have h := hp.2.1
  have hz := hp.2.2
  omega

def canonicalGeometry (t : ℕ) (p : Triple) : Prop :=
  inRow (rowBounds (shellWidth t) p.rank) (position (shellWidth t) p)

theorem canonical_geometry_iff (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    canonicalGeometry t p ↔ ¬canonicalLowAttachment t p ∧ ¬canonicalHighAttachment t p := by
  rw [canonical_low_iff t ht p hp hd,canonical_high_iff t ht p hp hd,not_lt,not_lt,and_comm]
  have h : layer (shellWidth t) p=0 ∨ layer (shellWidth t) p=1 := by omega
  rcases h with h|h <;> simp [canonicalGeometry,position,rowBounds,inRow,h]

def oldRemoved (t : ℕ) : Triple := ⟨0,oldWidth t-2,oldWidth t-2⟩

def oldInserted (t : ℕ) : Triple := ⟨0,oldWidth t-3,oldWidth t-1⟩

/-- The scheduled widths here are beyond the unmodified width-14 step. -/
def oldSwappedStart (t : ℕ) (q : Triple) : Prop :=
  (oldCanonicalStart t q ∧ q≠oldRemoved t) ∨ q=oldInserted t

def swappedLowAttachment (t : ℕ) (p : Triple) : Prop :=
  ∃ d q, d≤1 ∧ oldSwappedStart t q ∧ p=lowAttachment d q

def restoredPoint (t d : ℕ) : Triple := lowAttachment d (oldRemoved t)

def occupiedPoint (t d : ℕ) : Triple := lowAttachment d (oldInserted t)

def restoredSpot (t : ℕ) (p : Triple) : Prop := ∃ d≤1, p=restoredPoint t d

def occupiedSpot (t : ℕ) (p : Triple) : Prop := ∃ d≤1, p=occupiedPoint t d

private theorem attachment_injective (d e : ℕ) (p q : Triple)
    (hp : p.x=0) (hq : q.x=0) (he : lowAttachment d p=lowAttachment e q) :
    d=e ∧ p=q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  simp only [lowAttachment,Triple.mk.injEq] at he
  dsimp only at hp hq
  rcases he with ⟨rfl,h₀,h₁⟩
  refine ⟨rfl,?_⟩
  simp only [Triple.mk.injEq]
  omega

theorem swapped_low_iff (t : ℕ) (p : Triple) :
    swappedLowAttachment t p ↔
      (canonicalLowAttachment t p ∧ ¬restoredSpot t p) ∨ occupiedSpot t p := by
  constructor
  · rintro ⟨d,q,hd,hq,he⟩
    rcases hq with ⟨hc,hn⟩|rfl
    · refine Or.inl ⟨⟨d,q,hd,hc,he⟩,?_⟩
      rintro ⟨e,_,hh⟩
      exact hn (attachment_injective d e q _ hc.2.1 rfl (he.symm.trans hh)).2
    · exact Or.inr ⟨d,hd,he⟩
  · rintro (⟨⟨d,q,hd,hq,he⟩,hnot⟩|⟨d,hd,he⟩)
    · refine ⟨d,q,hd,Or.inl ⟨hq,?_⟩,he⟩
      rintro rfl
      exact hnot ⟨d,hd,he⟩
    · exact ⟨d,oldInserted t,hd,Or.inr rfl,he⟩

theorem attachment_rank_count (t : ℕ) (ht : 5≤t) :
    (oldStartPairs t (12*(t:ℤ)-8)).card=1 := by
  have hl := old_count_eq_window_length t (12*(t:ℤ)-4) 0 (by omega)
  have hc := old_count_eq_pair_card t (12*(t:ℤ)-4) 0 (by omega)
  have he : 12*(t:ℤ)-4-0-4=12*(t:ℤ)-8 := by omega
  dsimp only at hl
  rw [he] at hl hc
  have hmod : (12*(t:ℤ)-8)%2=0 := by omega
  have hh : (12*(t:ℤ)-8-0)/6=2*(t:ℤ)-2 := by omega
  have hb : (12*(t:ℤ)-8-0-2*(3*(t:ℤ)-0)+5)/6=(t:ℤ)-1 := by omega
  simp only [oldIndexHigh,oldIndexLow,oldStepTwoMax,oldOffset,hmod,Int.mul_zero,hh,hb] at hl
  have hmax : (max 0 ((t:ℤ)-1))=(t:ℤ)-1 := max_eq_right (by omega)
  have hmin : (min ((t:ℤ)-1) (2*(t:ℤ)-2))=(t:ℤ)-1 := min_eq_left (by omega)
  rw [hmin,hmax] at hl
  omega

private theorem old_removed_is_start (t : ℕ) (ht : 5≤t) : oldCanonicalStart t (oldRemoved t) := by
  have hr : ((oldRemoved t).rank:ℤ)=12*(t:ℤ)-8 := by
    unfold oldRemoved oldWidth Triple.rank
    dsimp only
    omega
  have hc := attachment_rank_count t ht
  refine ⟨?_,rfl,?_⟩
  · unfold oldRemoved oldWidth fits
    dsimp only
    omega
  · rw [hr,hc]
    simp only [oldRemoved,oldWidth]
    omega

private theorem restored_low (t : ℕ) (ht : 5≤t) (p : Triple) (hp : restoredSpot t p) :
    canonicalLowAttachment t p := by
  obtain ⟨d,hd,he⟩ := hp
  exact ⟨d,oldRemoved t,hd,old_removed_is_start t ht,he⟩

private theorem restored_not_high (t : ℕ) (ht : 5≤t) (p : Triple) (hp : restoredSpot t p) :
    ¬canonicalHighAttachment t p := by
  obtain ⟨d,hd,rfl⟩ := hp
  rintro ⟨e,q,he,_,hh⟩
  have hx := congrArg Triple.x hh
  simp only [reflected,restoredPoint,lowAttachment,oldRemoved,oldWidth,shellWidth] at hx
  omega

private theorem restored_not_occupied (t : ℕ) (ht : 5≤t) (p : Triple) (hp : restoredSpot t p) :
    ¬occupiedSpot t p := by
  obtain ⟨d,hd,rfl⟩ := hp
  rintro ⟨e,he,hh⟩
  have hy := congrArg Triple.y hh
  simp only [occupiedPoint,restoredPoint,lowAttachment,oldInserted,oldRemoved,oldWidth] at hy
  omega

/-- Exterior points after deleting both low attachments, with the
inherited start swap, and both canonical high attachments. -/
def literalShell (t : ℕ) (p : Triple) : Prop :=
  fits (shellWidth t) p ∧ layer (shellWidth t) p≤1 ∧
    ¬swappedLowAttachment t p ∧ ¬canonicalHighAttachment t p

theorem literal_shell_update (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    literalShell t p ↔
      (canonicalGeometry t p ∧ ¬occupiedSpot t p) ∨ restoredSpot t p := by
  unfold literalShell
  rw [swapped_low_iff,canonical_geometry_iff t ht p hp hd]
  have hR : restoredSpot t p → ¬canonicalHighAttachment t p ∧ ¬occupiedSpot t p :=
    fun h => ⟨restored_not_high t ht p h,restored_not_occupied t ht p h⟩
  tauto

private theorem spot_data (t d : ℕ) (ht : 5≤t) (hd : d≤1) :
    let n := shellWidth t
    (fits n (restoredPoint t d) ∧ layer n (restoredPoint t d)=d ∧
      (restoredPoint t d).rank=2*n-8+d ∧ (restoredPoint t d).y=n-4) ∧
    (fits n (occupiedPoint t d) ∧ layer n (occupiedPoint t d)=d ∧
      (occupiedPoint t d).rank=2*n-8+d ∧ (occupiedPoint t d).y=n-5) := by
  simp only [restoredPoint,occupiedPoint,lowAttachment,oldRemoved,oldInserted,oldWidth,
    shellWidth,fits,Triple.rank,layer]
  repeat' apply And.intro
  all_goals omega

private theorem same_key (n : ℕ) (p q : Triple) (hp : fits n p) (hq : fits n q)
    (hdp : layer n p≤1) (hdq : layer n q≤1)
    (hr : p.rank=q.rank) (hs : position n p=position n q) : p=q := by
  rw [←rowPoint_inverse n p hp hdp,←rowPoint_inverse n q hq hdq]
  rw [hr,hs]

private theorem spot_keys (n y : ℕ) (f : ℕ → Triple) (p : Triple) (hn : 4≤n)
    (hp : fits n p) (hd : layer n p≤1)
    (hf : ∀ d≤1, fits n (f d) ∧ layer n (f d)=d ∧ (f d).rank=2*n-8+d ∧ (f d).y=y) :
    (∃ d≤1, p=f d) ↔
      (p.rank=2*n-8 ∧ position n p=(false,y)) ∨
      (p.rank=2*n-7 ∧ position n p=(true,y)) := by
  constructor
  · rintro ⟨d,hd',rfl⟩
    obtain ⟨_,hl,hr,hy⟩ := hf d hd'
    have he : d=0 ∨ d=1 := by omega
    rcases he with rfl|rfl
    · exact Or.inl ⟨by omega,by simp [position,hl,hy]⟩
    · exact Or.inr ⟨by omega,by simp [position,hl,hy]⟩
  · rintro (⟨hr,hp'⟩|⟨hr,hp'⟩)
    · obtain ⟨hf,hl,hr',hy⟩ := hf 0 (by decide)
      refine ⟨0,by decide,same_key n p _ hp hf hd (by omega) (by omega) ?_⟩
      rw [hp']
      simp [position,hl,hy]
    · obtain ⟨hf,hl,hr',hy⟩ := hf 1 (by decide)
      refine ⟨1,by decide,same_key n p _ hp hf hd (by omega) (by omega) ?_⟩
      rw [hp']
      simp [position,hl,hy]

/-- At all scheduled widths the literal complement agrees with the analytic
domain, including exactly the two inherited rank corrections. -/
theorem literal_analytic_shell (t : ℕ) (ht : 5≤t) (p : Triple) :
    literalShell t p ↔ analyticShell (2*t) p := by
  let n := shellWidth t
  have hn : 3*(2*t)+2=n := by unfold n shellWidth; omega
  have hn' : 3*(2*(t:ℤ))+2=(n:ℤ) := by unfold n shellWidth; omega
  have h3 : terminalRank (2*t) 3=2*n-8 := by unfold terminalRank n shellWidth; omega
  have h4 : terminalRank (2*t) 4=2*n-7 := by unfold terminalRank n shellWidth; omega
  have h₃ : 2*(n:ℤ)-8=((2*n-8:ℕ):ℤ) := by unfold n shellWidth; omega
  have h₄ : 2*(n:ℤ)-7=((2*n-7:ℕ):ℤ) := by unfold n shellWidth; omega
  have hrest : 3*(2*t)-2=n-4 := by unfold n shellWidth; omega
  have hocc : 3*(2*t)-3=n-5 := by unfold n shellWidth; omega
  have hgap : 2*n-8≠2*n-7 := by unfold n shellWidth; omega
  unfold analyticShell
  rw [hn,h3,h4]
  by_cases hp : fits n p
  · by_cases hd : layer n p≤1
    · rw [literal_shell_update t ht p hp hd]
      simp only [hp,hd,true_and]
      rw [show restoredSpot t p ↔ _ from
        spot_keys n (n-4) (restoredPoint t) p (by unfold n shellWidth; omega) hp hd fun d h => (spot_data t d ht h).1,
        show occupiedSpot t p ↔ _ from
        spot_keys n (n-5) (occupiedPoint t) p (by unfold n shellWidth; omega) hp hd fun d h => (spot_data t d ht h).2]
      have hg : canonicalGeometry t p =
          inRow (rowBounds (n:ℤ) p.rank) (position n p) := rfl
      rw [hg]
      by_cases h₀ : p.rank=2*n-8
      · simp [h₀,hgap,terminalDefectPosition,hn',h₃,hrest,hocc]
      · by_cases h₁ : p.rank=2*n-7
        · have hh : n-4-1=n-5 := by omega
          simp [h₁,Ne.symm hgap,defectMiddlePosition,defectHigh,hn',h₄,hrest,hh]
        · simp [geometricRow,hn',h₀,h₁]
    · have h : ¬layer (shellWidth t) p≤1 := hd
      simp [literalShell,hp,hd,h]
  · have h : ¬fits (shellWidth t) p := hp
    simp [literalShell,hp,h]

theorem literal_shell_partition (t : ℕ) (ht : 5≤t) (p : Triple) (hp : literalShell t p) :
    let k := 2*t
    let hk : k%2=0 := by omega
    let hn : 10≤k := by omega
    ∃! bi : (analyticSchedule k hk hn).Birth × ℕ,
      bi.2<shellWidth t+3 ∧ (analyticSchedule k hk hn).point bi.1 bi.2=p := by
  have he : 3*(2*t)+2=shellWidth t := by unfold shellWidth; omega
  simpa only [he] using
    analytic_shell_partition (2*t) (by omega) (by omega) p ((literal_analytic_shell t ht p).mp hp)

end ArmstrongInnerShell.Interface

end

section

-- StretchDomain
namespace ArmstrongInnerShell.Interface

def shiftTwo (p : Triple) : Triple := ⟨p.x+2,p.y+2,p.z+2⟩

def highAttachment (n d : ℕ) (q : Triple) : Triple := ⟨q.x+2,q.y+2,n-d⟩

/-- Two low steps, the translated old ribbon, and two high steps. -/
def stretchedPoint {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (j : I) (i : ℕ) : Triple :=
  if i<2 then lowAttachment i (old.atPoint j 0)
  else if i<oldWidth t+5 then shiftTwo (old.atPoint j (i-2))
  else highAttachment (shellWidth t) (oldWidth t+6-i) (old.atPoint j (oldWidth t+2))

def stretchedDomain {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (p : Triple) : Prop :=
  ∃ j i, i<shellWidth t+3 ∧ stretchedPoint old j i=p

/-- Exact start and end prescriptions for the cover being extended. -/
structure OldPortPrescription {t : ℕ} {I : Type}
    (old : RibbonCover (oldWidth t) (oldWidth t+3) I) : Prop where
  starts : ∀ q, oldSwappedStart t q ↔ ∃ j, old.atPoint j 0=q
  ends : ∀ q, oldCanonicalStart t q ↔ ∃ j, reflected (oldWidth t) (old.atPoint j (oldWidth t+2))=q

private theorem high_attachment_reflection (t d : ℕ) (ht : 5≤t) (hd : d≤1) (q : Triple)
    (hq : fits (oldWidth t) q) :
    reflected (shellWidth t) (highAttachment (shellWidth t) d q)=
      lowAttachment d (reflected (oldWidth t) q) := by
  have h : shellWidth t=oldWidth t+4 := by unfold shellWidth oldWidth; omega
  simp only [highAttachment,lowAttachment,reflected,Triple.mk.injEq,h]
  unfold fits at hq
  omega

private theorem reflect_twice_on_fit (n : ℕ) (p : Triple) (hp : fits n p) :
    reflected n (reflected n p)=p := by
  rcases p with ⟨x,y,z⟩
  simp only [fits,reflected,Triple.mk.injEq] at hp ⊢
  omega

/-- The stretched domain is precisely the translated core and its two
sets of attachments. The individual pairings of the old ports are free. -/
theorem stretched_domain_iff {t : ℕ} {I : Type}
    (old : RibbonCover (oldWidth t) (oldWidth t+3) I) (ht : 5≤t)
    (ports : OldPortPrescription old) (p : Triple) (hp : fits (shellWidth t) p) :
    stretchedDomain old p ↔
      (2≤p.x ∧ p.z≤shellWidth t-2) ∨ swappedLowAttachment t p ∨ canonicalHighAttachment t p := by
  have hn : shellWidth t=oldWidth t+4 := by unfold shellWidth oldWidth; omega
  constructor
  · rintro ⟨j,i,hi,hp'⟩
    by_cases hl : i<2
    · rw [stretchedPoint,ite_eq_left hl] at hp'
      exact Or.inr (Or.inl ⟨i,old.atPoint j 0,by omega,(ports.starts _).mpr ⟨j,rfl⟩,hp'.symm⟩)
    · by_cases hc : i<oldWidth t+5
      · rw [stretchedPoint,ite_eq_right hl,ite_eq_left hc] at hp'
        have hf := old.valid j (i-2) (by omega)
        rw [←hp']
        exact Or.inl ⟨by simp only [shiftTwo]; omega,by simp only [shiftTwo]; unfold fits at hf; omega⟩
      · let d := oldWidth t+6-i
        let q := old.atPoint j (oldWidth t+2)
        rw [stretchedPoint,ite_eq_right hl,ite_eq_right hc] at hp'
        have hq := old.valid j (oldWidth t+2) (by omega)
        have hd : d≤1 := by dsimp [d]; omega
        have hh : reflected (shellWidth t) p=lowAttachment d (reflected (oldWidth t) q) := by
          rw [←hp']
          exact high_attachment_reflection t d ht hd q hq
        exact Or.inr (Or.inr ⟨d,reflected (oldWidth t) q,hd,
          (ports.ends _).mpr ⟨j,rfl⟩,hh⟩)
  · rintro (⟨hx,hz⟩|⟨d,q,hd,hq,he⟩|⟨d,q,hd,hq,he⟩)
    · let q : Triple := ⟨p.x-2,p.y-2,p.z-2⟩
      have hf : fits (oldWidth t) q := by
        unfold fits at hp ⊢
        dsimp [q]
        omega
      obtain ⟨j,i,hi,hj⟩ := old.complete q hf
      refine ⟨j,i+2,by omega,?_⟩
      rw [stretchedPoint,ite_eq_right (show ¬i+2<2 by omega),
        ite_eq_left (show i+2<oldWidth t+5 by omega),show i+2-2=i by omega,hj]
      rcases p with ⟨x,y,z⟩
      simp only [q,shiftTwo,Triple.mk.injEq] at *
      unfold fits at hp
      dsimp only at *
      omega
    · obtain ⟨j,hj⟩ := (ports.starts q).mp hq
      refine ⟨j,d,by omega,?_⟩
      rw [stretchedPoint,ite_eq_left (show d<2 by omega),hj,he]
    · obtain ⟨j,hj⟩ := (ports.ends q).mp hq
      let i := oldWidth t+6-d
      have hi₀ : ¬i<2 := by dsimp [i]; omega
      have hi₁ : ¬i<oldWidth t+5 := by dsimp [i]; omega
      have hi₂ : oldWidth t+6-i=d := by dsimp [i]; omega
      refine ⟨j,i,by dsimp [i]; omega,?_⟩
      rw [stretchedPoint,ite_eq_right hi₀,ite_eq_right hi₁,hi₂]
      let q₀ := old.atPoint j (oldWidth t+2)
      have hq₀ := old.valid j (oldWidth t+2) (by omega)
      have hfit : fits (shellWidth t) (highAttachment (shellWidth t) d q₀) := by
        change fits (oldWidth t) q₀ at hq₀
        unfold fits at hq₀ ⊢
        simp only [highAttachment]
        omega
      have hh := high_attachment_reflection t d ht hd q₀ hq₀
      rw [show reflected (oldWidth t) q₀=q from hj,←he] at hh
      have heq := congrArg (reflected (shellWidth t)) hh
      rwa [reflect_twice_on_fit _ _ hfit,reflect_twice_on_fit _ _ hp] at heq

theorem literal_stretched_complement {t : ℕ} {I : Type}
    (old : RibbonCover (oldWidth t) (oldWidth t+3) I) (ht : 5≤t)
    (ports : OldPortPrescription old) (p : Triple) :
    literalShell t p ↔ fits (shellWidth t) p ∧ ¬stretchedDomain old p := by
  by_cases hp : fits (shellWidth t) p
  · have h : layer (shellWidth t) p≤1 ↔ ¬(2≤p.x ∧ p.z≤shellWidth t-2) := by
      unfold layer
      have hn : 2≤shellWidth t := by unfold shellWidth; omega
      omega
    rw [stretched_domain_iff old ht ports p hp]
    unfold literalShell
    rw [h]
    tauto
  · simp [literalShell,hp]

end ArmstrongInnerShell.Interface

end

section

-- StretchCover
namespace ArmstrongInnerShell.Interface

private theorem width_difference (t : ℕ) (ht : 5≤t) :
    shellWidth t=oldWidth t+4 := by unfold shellWidth oldWidth; omega

private theorem old_start_x {t : ℕ} {I : Type} {old : RibbonCover (oldWidth t) (oldWidth t+3) I}
    (ports : OldPortPrescription old) (j : I) : (old.atPoint j 0).x=0 := by
  rcases (ports.starts _).mpr ⟨j,rfl⟩ with h|h
  · exact h.1.2.1
  · rw [h]
    rfl

private theorem old_end_z {t : ℕ} {I : Type} {old : RibbonCover (oldWidth t) (oldWidth t+3) I}
    (ports : OldPortPrescription old) (j : I) : (old.atPoint j (oldWidth t+2)).z=oldWidth t := by
  have hf := (old.valid j (oldWidth t+2) (by omega)).2.2
  have hx := ((ports.ends _).mpr ⟨j,rfl⟩).2.1
  change oldWidth t-(old.atPoint j (oldWidth t+2)).z=0 at hx
  omega

theorem stretched_valid {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (j : I) (i : ℕ) (hi : i<shellWidth t+3) :
    fits (shellWidth t) (stretchedPoint old j i) := by
  have hw := width_difference t ht
  unfold stretchedPoint
  split
  · have hq := old.valid j 0 (by omega)
    simp only [fits,lowAttachment] at hq ⊢
    omega
  · split
    · have hq := old.valid j (i-2) (by omega)
      simp only [fits,shiftTwo] at hq ⊢
      omega
    · have hq := old.valid j (oldWidth t+2) (by omega)
      simp only [fits,highAttachment] at hq ⊢
      omega

private theorem shift_two_step {p q : Triple} (h : unitStep p q) :
    unitStep (shiftTwo p) (shiftTwo q) := by
  simp only [unitStep,shiftTwo] at h ⊢
  rcases h with h|h|h
  · exact Or.inl ⟨by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

theorem stretched_step {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (ports : OldPortPrescription old) (j : I) (i : ℕ)
    (hi : i+1<shellWidth t+3) :
    unitStep (stretchedPoint old j i) (stretchedPoint old j (i+1)) := by
  have hw := width_difference t ht
  by_cases h₀ : i=0
  · subst i
    exact Or.inl ⟨rfl,rfl,rfl⟩
  by_cases h₁ : i=1
  · subst i
    have h : 2<oldWidth t+5 := by omega
    simp [stretchedPoint,h,lowAttachment,shiftTwo,old_start_x ports j,unitStep]
  by_cases hm : i+1<oldWidth t+5
  · rw [stretchedPoint,ite_eq_right (by omega),ite_eq_left (by omega),
      stretchedPoint,ite_eq_right (by omega),ite_eq_left hm,
      show i+1-2=(i-2)+1 by omega]
    exact shift_two_step (old.step j (i-2) (by omega))
  by_cases he : i=oldWidth t+4
  · rw [he,stretchedPoint,ite_eq_right (by omega),ite_eq_left (by omega),
      stretchedPoint,ite_eq_right (by omega),ite_eq_right (by omega),
      show oldWidth t+4-2=oldWidth t+2 by omega,
      show oldWidth t+6-(oldWidth t+4+1)=1 by omega]
    simp only [unitStep,shiftTwo,highAttachment,old_end_z ports j]
    exact Or.inr (Or.inr ⟨trivial,trivial,by omega⟩)
  · rw [stretchedPoint,ite_eq_right (by omega),ite_eq_right (by omega),
      stretchedPoint,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact Or.inr (Or.inr ⟨rfl,rfl,by simp only [highAttachment]; omega⟩)

private def recover (m : ℕ) (p : Triple) : Triple := ⟨p.x-2,p.y-2,min (p.z-2) m⟩

private theorem recover_old_point {t : ℕ} {I : Type}
    (old : RibbonCover (oldWidth t) (oldWidth t+3) I) (ht : 5≤t)
    (ports : OldPortPrescription old) (j : I) (i : ℕ) (hi : i<shellWidth t+3) :
    ∃ h<oldWidth t+3, recover (oldWidth t) (stretchedPoint old j i)=old.atPoint j h := by
  have hw := width_difference t ht
  by_cases h₀ : i<2
  · refine ⟨0,by omega,?_⟩
    have hf := (old.valid j 0 (by omega)).2.2
    rw [stretchedPoint,ite_eq_left h₀]
    cases he : old.atPoint j 0 with
    | mk x y z =>
      have hx := old_start_x ports j
      rw [he] at hf hx
      simp only at hf hx
      subst x
      simp [recover,lowAttachment,Nat.min_eq_left hf,show i-2=0 by omega]
  · by_cases hm : i<oldWidth t+5
    · refine ⟨i-2,by omega,?_⟩
      have hf := (old.valid j (i-2) (by omega)).2.2
      rw [stretchedPoint,ite_eq_right h₀,ite_eq_left hm]
      cases he : old.atPoint j (i-2) with
      | mk x y z =>
        rw [he] at hf
        simp [recover,shiftTwo,Nat.min_eq_left hf]
    · refine ⟨oldWidth t+2,by omega,?_⟩
      rw [stretchedPoint,ite_eq_right h₀,ite_eq_right hm]
      cases he : old.atPoint j (oldWidth t+2) with
      | mk x y z =>
        have hz := old_end_z ports j
        rw [he] at hz
        simp only at hz
        subst z
        simp [recover,highAttachment,Nat.min_eq_right (show
          oldWidth t≤shellWidth t-(oldWidth t+6-i)-2 by omega)]

private theorem stretched_rank {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (ports : OldPortPrescription old) (j : I) (i : ℕ) (hi : i<shellWidth t+3) :
    (stretchedPoint old j i).rank=(stretchedPoint old j 0).rank+i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := stretched_step old ht ports j i hi
    have hr := ih (by omega)
    unfold unitStep at h
    unfold Triple.rank at hr ⊢
    rcases h with h|h|h <;> omega

theorem stretched_unique {t : ℕ} {I : Type} (old : RibbonCover (oldWidth t) (oldWidth t+3) I)
    (ht : 5≤t) (ports : OldPortPrescription old) {j k : I} {i b : ℕ}
    (hi : i<shellWidth t+3) (hb : b<shellWidth t+3)
    (he : stretchedPoint old j i=stretchedPoint old k b) : j=k ∧ i=b := by
  obtain ⟨u,hu,hu'⟩ := recover_old_point old ht ports j i hi
  obtain ⟨v,hv,hv'⟩ := recover_old_point old ht ports k b hb
  have hj := (old.unique hu hv (hu'.symm.trans ((congrArg (recover (oldWidth t)) he).trans hv'))).1
  subst k
  have h := congrArg Triple.rank he
  rw [stretched_rank old ht ports j i hi,stretched_rank old ht ports j b hb] at h
  exact ⟨rfl,by omega⟩

private abbrev newSchedule (t : ℕ) (ht : 5≤t) :=
  analyticSchedule (2*t) (by omega) (by omega)

private theorem new_path_literal (t : ℕ) (ht : 5≤t) (b : (newSchedule t ht).Birth)
    (i : ℕ) (hi : i<shellWidth t+3) :
    literalShell t ((newSchedule t ht).point b i) := by
  have hwidth : shellWidth t=3*(2*t)+2 := by unfold shellWidth; omega
  have hm := (newSchedule t ht).point_mem b i (by omega)
  exact (literal_analytic_shell t ht _).mpr ((analytic_shell_iff _ _ _ _).mp hm)

/-- Glue the stretched old ribbons to the verified literal complement.
The conclusion is a full cover at the new width. Its next-generation
port prescription is a separate statement. -/
noncomputable def extendTwoLayer {t : ℕ} {I : Type}
    (old : RibbonCover (oldWidth t) (oldWidth t+3) I) (ht : 5≤t)
    (ports : OldPortPrescription old) :
    RibbonCover (shellWidth t) (shellWidth t+3) (I ⊕ (newSchedule t ht).Birth) where
  atPoint := fun j i => j.elim (fun j => stretchedPoint old j i)
    (fun b => (newSchedule t ht).point b i)
  valid := by
    intro j i hi
    rcases j with j|b
    · exact stretched_valid old ht j i hi
    · exact (new_path_literal t ht b i hi).1
  step := by
    intro j i hi
    rcases j with j|b
    · exact stretched_step old ht ports j i hi
    · have hwidth : shellWidth t=3*(2*t)+2 := by unfold shellWidth; omega
      exact (newSchedule t ht).point_step b i (by omega)
  unique := by
    intro j k i b hi hb he
    rcases j with j|j <;> rcases k with k|k
    · obtain ⟨hj,hi'⟩ := stretched_unique old ht ports hi hb he
      exact ⟨congrArg Sum.inl hj,hi'⟩
    · have hs := new_path_literal t ht k b hb
      exact (((literal_stretched_complement old ht ports _).mp hs).2 ⟨j,i,hi,he⟩).elim
    · have hs := new_path_literal t ht j i hi
      exact (((literal_stretched_complement old ht ports _).mp hs).2 ⟨k,b,hb,he.symm⟩).elim
    · have hwidth : shellWidth t=3*(2*t)+2 := by unfold shellWidth; omega
      obtain ⟨hj,hi'⟩ := (newSchedule t ht).point_unique (by omega) (by omega) he
      exact ⟨congrArg Sum.inr hj,hi'⟩
  complete := by
    intro p hp
    by_cases h : stretchedDomain old p
    · obtain ⟨j,i,hi,he⟩ := h
      exact ⟨Sum.inl j,i,hi,he⟩
    · have hl := (literal_stretched_complement old ht ports p).mpr ⟨hp,h⟩
      obtain ⟨⟨j,i⟩,⟨hi,he⟩,_⟩ := literal_shell_partition t ht p hl
      exact ⟨Sum.inr j,i,hi,he⟩

end ArmstrongInnerShell.Interface

end

section

-- TargetPortSets
namespace ArmstrongInnerShell.Interface

abbrev canonicalBirthRank (n r : ℕ) : Prop := r<2*n-1 ∧ r%3≠1

def newCanonicalStart (t : ℕ) (p : Triple) : Prop :=
  fits (shellWidth t) p ∧ p.x=0 ∧
    (p.rank:ℤ)/2 < (p.y:ℤ)+(openingStartPairs (2*t) p.rank).card

def freshRemoved (n : ℕ) : Triple := ⟨0,n-1,n-1⟩
def freshInserted (n : ℕ) : Triple := ⟨0,n-2,n⟩

def newSwappedStart (t : ℕ) (p : Triple) : Prop :=
  (newCanonicalStart t p ∧ p≠freshRemoved (shellWidth t)) ∨ p=freshInserted (shellWidth t)

def residualStart (t : ℕ) (p : Triple) : Prop :=
  fits (shellWidth t) p ∧ p.x=0 ∧ canonicalBirthRank (shellWidth t) p.rank ∧
    (p.y:ℤ)+oldPortCount (shellWidth t) p.rank 0=(p.rank:ℤ)/2

def inheritedStart (t : ℕ) (p : Triple) : Prop :=
  ∃ q, oldCanonicalStart t q ∧ p=lowAttachment 0 q

def inheritedSwappedStart (t : ℕ) (p : Triple) : Prop :=
  ∃ q, oldSwappedStart t q ∧ p=lowAttachment 0 q

def residualSwappedStart (t : ℕ) (p : Triple) : Prop :=
  (residualStart t p ∧ p≠occupiedPoint t 0 ∧ p≠freshRemoved (shellWidth t)) ∨
    p=restoredPoint t 0 ∨ p=freshInserted (shellWidth t)

theorem upper_at_birth_rank (t r : ℕ) (hr : canonicalBirthRank (shellWidth t) r) :
    upperRow (shellWidth t) r 0=(r:ℤ)/2-oldPortCount (shellWidth t) r 0 := by
  have hc : (r:ℤ)/2≤(shellWidth t:ℤ) := by have := hr.1; omega
  simp [upperRow,hc]

theorem inherited_start_cutoff (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hx : p.x=0) :
    inheritedStart t p ↔ (p.rank:ℤ)/2 < (p.y:ℤ)+oldPortCount (shellWidth t) p.rank 0 := by
  have hd : layer (shellWidth t) p=0 := by simp [layer,hx]
  have hface : inheritedStart t p ↔ canonicalLowAttachment t p := by
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨0,q,by decide,hq,he⟩
    · rintro ⟨d,q,_,hq,he⟩
      have hh := congrArg Triple.x he
      change p.x=d at hh
      rw [hx] at hh
      subst d
      exact ⟨q,hq,he⟩
  rw [hface,canonical_low_iff t ht p hp (by omega),hd]
  simp only [Int.natCast_zero]
  have hy : (p.y:ℤ)≤(p.rank:ℤ)/2 := by unfold Triple.rank; have := hp.2.1; omega
  have hyn : p.y≤shellWidth t := le_trans hp.2.1 hp.2.2
  have hn : (shellWidth t:ℤ)=6*(t:ℤ)+2 := by simp [shellWidth]
  by_cases hc : 0<oldPortCount (shellWidth t) p.rank 0
  · have hc' := hc
    rw [hn] at hc'
    have hbound := (positive_old_count_bounds (t:ℤ) p.rank 0 (by omega) hc').2.1
    change (p.rank:ℤ)-0-4≤12*(t:ℤ)-6 at hbound
    have he : (p.rank:ℤ)/2≤(shellWidth t:ℤ) := by omega
    simp [upperRow,he]
    omega
  · have hnneg : 0≤oldPortCount (shellWidth t) p.rank 0 := by
      rw [hn]
      exact oldPortCount_nonneg t p.rank 0 (by omega)
    have hzero : oldPortCount (shellWidth t) p.rank 0=0 := by omega
    simp only [upperRow,Int.sub_zero,hzero,Int.add_zero]
    split <;> omega

private theorem inherited_fit {t : ℕ} (ht : 5≤t) (p : Triple) (hp : inheritedStart t p) :
    fits (shellWidth t) p ∧ p.x=0 := by
  obtain ⟨q,hq,rfl⟩ := hp
  have hf := hq.1
  simp only [fits,oldWidth] at hf
  refine ⟨?_,rfl⟩
  simp only [fits,lowAttachment,shellWidth]
  omega

theorem canonical_start_split (t : ℕ) (ht : 5≤t) (p : Triple) :
    newCanonicalStart t p ↔ inheritedStart t p ∨ residualStart t p := by
  have h := residual_start_pair_count t p.rank (by omega)
  have hn : (shellWidth t:ℤ)=6*(t:ℤ)+2 := by simp [shellWidth]
  have ho := old_count_eq_pair_card (t:ℤ) (p.rank:ℤ) 0 (by omega)
  simp only [Int.sub_zero] at ho
  rw [←hn] at ho
  rw [←ho] at h
  change ((openingStartPairs (2*t) p.rank).card:ℤ)-oldPortCount (shellWidth t) p.rank 0=
    if canonicalBirthRank (shellWidth t) p.rank then 1 else 0 at h
  by_cases hp : fits (shellWidth t) p ∧ p.x=0
  · rw [inherited_start_cutoff t ht p hp.1 hp.2]
    unfold newCanonicalStart residualStart
    simp only [hp.1,hp.2,true_and]
    by_cases hr : canonicalBirthRank (shellWidth t) p.rank
    · simp only [ite_eq_left hr] at h
      omega
    · simp only [ite_eq_right hr] at h
      simp only [hr,false_and,or_false]
      omega
  · constructor
    · intro h
      exact (hp ⟨h.1,h.2.1⟩).elim
    · rintro (h|h)
      · exact (hp (inherited_fit ht p h)).elim
      · exact (hp ⟨h.1,h.2.1⟩).elim

theorem inherited_swapped_split (t : ℕ) (p : Triple) :
    inheritedSwappedStart t p ↔
      (inheritedStart t p ∧ p≠restoredPoint t 0) ∨ p=occupiedPoint t 0 := by
  constructor
  · rintro ⟨q,hq,hp⟩
    rcases hq with ⟨hq,hn⟩|rfl
    · refine Or.inl ⟨⟨q,hq,hp⟩,?_⟩
      intro he
      apply hn
      have hh : lowAttachment 0 q=lowAttachment 0 (oldRemoved t) := hp.symm.trans he
      rcases q with ⟨x,y,z⟩
      have hx := hq.2.1
      simp only [lowAttachment,oldRemoved,Triple.mk.injEq] at hh ⊢
      dsimp only at hx
      omega
    · exact Or.inr hp
  · rintro (⟨⟨q,hq,hp⟩,hn⟩|hp)
    · refine ⟨q,Or.inl ⟨hq,?_⟩,hp⟩
      rintro rfl
      exact hn hp
    · exact ⟨oldInserted t,Or.inr rfl,hp⟩

theorem inherited_count (t : ℕ) (ht : 5≤t) :
    oldPortCount (shellWidth t) (2*shellWidth t-8:ℕ) 0=1 := by
  have hc := attachment_rank_count t ht
  have hn : (shellWidth t:ℤ)=6*(t:ℤ)+2 := by simp [shellWidth]
  have hr : ((2*shellWidth t-8:ℕ):ℤ)-0-4=12*(t:ℤ)-8 := by unfold shellWidth; omega
  rw [hn,old_count_eq_pair_card (t:ℤ) _ 0 (by omega),hr,hc]
  rfl

theorem fresh_count (t : ℕ) (ht : 5≤t) :
    oldPortCount (shellWidth t) (2*shellWidth t-2:ℕ) 0=0 := by
  have hn : (shellWidth t:ℤ)=6*(t:ℤ)+2 := by simp [shellWidth]
  have hc : 0≤oldPortCount (shellWidth t) (2*shellWidth t-2:ℕ) 0 := by
    rw [hn]
    exact oldPortCount_nonneg _ _ _ (by omega)
  by_contra! h
  have hh : 0<oldPortCount (6*(t:ℤ)+2) (2*shellWidth t-2:ℕ) 0 := by rw [←hn]; omega
  have hb := (positive_old_count_bounds _ _ _ (by omega) hh).2.1
  unfold shellWidth at hb
  omega

private theorem shell_width_cast (t : ℕ) : (shellWidth t:ℤ)=6*(t:ℤ)+2 := by simp [shellWidth]

theorem birth_upper_nonneg (t r : ℕ) (ht : 5≤t) (hr : canonicalBirthRank (shellWidth t) r) :
    0≤upperRow (shellWidth t) r 0 := by
  rw [upper_at_birth_rank t r hr,shell_width_cast]
  have hc := oldPortCount_nonneg (t:ℤ) r 0 (by omega)
  by_cases h : 0<oldPortCount (6*(t:ℤ)+2) r 0
  · have hl := (positive_old_count_bounds _ _ _ (by omega) h).2.2.1
    change oldPortCount (6*(t:ℤ)+2) r 0≤((r:ℤ)-0-4)/2+1 at hl
    omega
  · omega

private theorem residual_rank_le (t r y : ℕ) (ht : 5≤t)
    (hr : canonicalBirthRank (shellWidth t) r)
    (hy : (y:ℤ)+oldPortCount (shellWidth t) r 0=(r:ℤ)/2) :
    r≤shellWidth t+y := by
  rw [shell_width_cast] at hy
  have hc := oldPortCount_nonneg (t:ℤ) r 0 (by omega)
  by_cases h : 0<oldPortCount (6*(t:ℤ)+2) r 0
  · have hb := (positive_old_count_bounds _ _ _ (by omega) h).2.2.2
    change oldPortCount (6*(t:ℤ)+2) r 0≤(12*(t:ℤ)-6-((r:ℤ)-0-4))/2+1 at hb
    unfold shellWidth
    omega
  · have := hr.1
    omega

theorem face_from_outer_key (n : ℕ) (p : Triple) (hp : fits n p) (hd : layer n p≤1)
    {y : ℕ} (hy : position n p=(false,y)) (hr : p.rank≤n+y) : p.x=0 := by
  have hh := congrArg Prod.fst hy
  have he := congrArg Prod.snd hy
  change p.y=y at he
  have hl : layer n p=0 := by
    change decide (layer n p=1)=false at hh
    have hn : layer n p≠1 := by simpa only [decide_eq_false_iff_not] using hh
    omega
  unfold layer at hl
  unfold Triple.rank at hr
  have := hp.2.2
  omega

theorem residual_start_key (t : ℕ) (ht : 5≤t) (p : Triple)
    (hp : fits (shellWidth t) p) (hd : layer (shellWidth t) p≤1) :
    residualStart t p ↔ canonicalBirthRank (shellWidth t) p.rank ∧
      position (shellWidth t) p=(false,(upperRow (shellWidth t) p.rank 0).toNat) := by
  constructor
  · rintro ⟨_,hx,hr,hy⟩
    refine ⟨hr,?_⟩
    simp only [position,layer,hx,Nat.zero_min,show ¬(0:ℕ)=1 by decide,decide_false,
      Prod.mk.injEq,true_and]
    rw [upper_at_birth_rank _ _ hr]
    omega
  · rintro ⟨hr,hs⟩
    have hy := congrArg Prod.snd hs
    change p.y=(upperRow (shellWidth t) p.rank 0).toNat at hy
    have hn := birth_upper_nonneg t p.rank ht hr
    rw [upper_at_birth_rank _ _ hr] at hy hn
    have h : (p.y:ℤ)+oldPortCount (shellWidth t) p.rank 0=(p.rank:ℤ)/2 := by omega
    have hpos := hs
    have hkey : (upperRow (shellWidth t) p.rank 0).toNat=p.y := (congrArg Prod.snd hs).symm
    rw [hkey] at hpos
    exact ⟨hp,face_from_outer_key _ p hp hd hpos (residual_rank_le t p.rank p.y ht hr h),hr,h⟩

theorem restored_is_inherited (t : ℕ) (ht : 5≤t) :
    inheritedStart t (restoredPoint t 0) := by
  let p := restoredPoint t 0
  have hx : p.x=0 := rfl
  have hp : fits (shellWidth t) p := by
    unfold p restoredPoint lowAttachment oldRemoved oldWidth shellWidth fits
    dsimp only
    omega
  apply (inherited_start_cutoff t ht p hp hx).mpr
  have hr : p.rank=2*shellWidth t-8 := by
    unfold p restoredPoint lowAttachment oldRemoved oldWidth shellWidth Triple.rank
    dsimp only
    omega
  rw [hr,inherited_count t ht]
  unfold p restoredPoint lowAttachment oldRemoved oldWidth shellWidth
  dsimp only
  omega

theorem occupied_is_residual (t : ℕ) (ht : 5≤t) : residualStart t (occupiedPoint t 0) := by
  let p := occupiedPoint t 0
  have hr : p.rank=2*shellWidth t-8 := by
    unfold p occupiedPoint lowAttachment oldInserted oldWidth shellWidth Triple.rank
    dsimp only
    omega
  refine ⟨?_,rfl,?_,?_⟩
  · unfold occupiedPoint lowAttachment oldInserted oldWidth shellWidth fits
    dsimp only
    omega
  · rw [hr]
    unfold canonicalBirthRank shellWidth
    omega
  · rw [hr,inherited_count t ht]
    unfold occupiedPoint lowAttachment oldInserted oldWidth shellWidth
    dsimp only
    omega

theorem fresh_old_is_residual (t : ℕ) (ht : 5≤t) : residualStart t (freshRemoved (shellWidth t)) := by
  let p := freshRemoved (shellWidth t)
  have hr : p.rank=2*shellWidth t-2 := by unfold p freshRemoved shellWidth Triple.rank; dsimp only; omega
  refine ⟨?_,rfl,?_,?_⟩
  · unfold freshRemoved shellWidth fits
    dsimp only
    omega
  · rw [hr]
    unfold canonicalBirthRank shellWidth
    omega
  · rw [hr,fresh_count t ht]
    unfold freshRemoved shellWidth
    dsimp only
    omega

theorem inherited_not_residual (t : ℕ) (ht : 5≤t) (p : Triple)
    (h : inheritedStart t p) (hr : residualStart t p) : False := by
  have hgt := (inherited_start_cutoff t ht p hr.1 hr.2.1).mp h
  have he := hr.2.2.2
  omega

set_option maxHeartbeats 1200000 in
theorem target_swapped_split (t : ℕ) (ht : 5≤t) (p : Triple) :
    newSwappedStart t p ↔ inheritedSwappedStart t p ∨ residualSwappedStart t p := by
  unfold newSwappedStart residualSwappedStart
  rw [canonical_start_split t ht p,inherited_swapped_split]
  have hR : p=restoredPoint t 0 → inheritedStart t p := fun h => h ▸ restored_is_inherited t ht
  have hO : p=occupiedPoint t 0 → residualStart t p := fun h => h ▸ occupied_is_residual t ht
  have hF : p=freshRemoved (shellWidth t) → residualStart t p := fun h => h ▸ fresh_old_is_residual t ht
  have hX : p=freshRemoved (shellWidth t) → ¬inheritedStart t p :=
    fun h h' => inherited_not_residual t ht p h' (hF h)
  have hOF : p=occupiedPoint t 0 → p≠freshRemoved (shellWidth t) := by
    rintro rfl h
    have he := congrArg Triple.y h
    simp only [occupiedPoint,oldInserted,oldWidth,lowAttachment,freshRemoved,shellWidth] at he
    omega
  have hRF : p=restoredPoint t 0 → p≠freshRemoved (shellWidth t) :=
    fun h₁ h₂ => hX h₂ (hR h₁)
  tauto

end ArmstrongInnerShell.Interface

end

section

-- OneLayerInputPorts
namespace ArmstrongInnerShell.Interface

/-- The low port count at translated rank `s+2` is the finite input
coefficient at rank `s`. -/
theorem one_layer_input_port_count (t s : ℕ) (ht : 1≤t) :
    portCount t (s+2) = (openingStartPairs (2*t) s).card := by
  have hc := next_count_eq_pair_card t s ht
  rw [next_count_eq_window_length (t:ℤ) (s:ℤ) (by omega)] at hc
  unfold portCount
  have hn : width t=6*t+4 := rfl
  rw [hn]
  have hs : s%2=0 ∨ s%2=1 := by omega
  rcases hs with h|h <;>
    have hshift : (s+2)%2=s%2 := by omega
  all_goals rw [hshift,h]
  all_goals
    have hz : (s:ℤ)%2=(s%2:ℕ) := by omega
    rw [hz,h] at hc
    simp [min_def, max_def] at hc ⊢
    repeat' first | split | split at hc
    all_goals omega

theorem one_layer_input_start_iff (t : ℕ) (ht : 1≤t) (p : Triple) :
    prescribedStart t p ↔ newCanonicalStart t p := by
  have hw : width t-2=shellWidth t := by
    unfold width shellWidth
    omega
  rw [prescribedStart, newCanonicalStart, hw, one_layer_input_port_count t p.rank ht]
  constructor
  · rintro ⟨hp,hx,hc⟩
    exact ⟨hp,hx,by omega⟩
  · rintro ⟨hp,hx,hc⟩
    exact ⟨hp,hx,by omega⟩

end ArmstrongInnerShell.Interface

end

section

-- InnerShellSwap
namespace ArmstrongInnerShell

private theorem tripleAt_low {t j i y z : ℕ} (hy : j + offset t (3*j+i)=y)
    (hz : 3*j+i-y=z) (hb : z≤width t) : tripleAt t j i = ⟨0,y,z⟩ := by
  unfold tripleAt
  simp only [hy,hz,Nat.sub_eq_zero_of_le hb,min_eq_left hb]

/-- At the admissible ranks the first two moves can trade order. The
alternative middle point fills the hole at the lowest prescribed port. -/
theorem prescribed_port_square (t k : ℕ) (hk : k≤2*t) :
    let j := 2*t+1+k
    let y := j+k
    let z := 4*t+3+k
    let q : Triple := ⟨0,y,z-2⟩
    let v : Triple := ⟨0,y-1,z-1⟩
    prescribedStart t q ∧ fits (width t-2) v ∧ ¬prescribedStart t v ∧
      low v = tripleAt t j 1 ∧
      unitStep (tripleAt t j 0) (low q) ∧ unitStep (low q) (tripleAt t j 2) := by
  dsimp only
  let j := 2*t+1+k
  let y := j+k
  let z := 4*t+3+k
  let q : Triple := ⟨0,y,z-2⟩
  let v : Triple := ⟨0,y-1,z-1⟩
  change prescribedStart t q ∧ fits (width t-2) v ∧ ¬prescribedStart t v ∧
    low v=tripleAt t j 1 ∧ unitStep (tripleAt t j 0) (low q) ∧
    unitStep (low q) (tripleAt t j 2)
  have hN : width t = 6*t+4 := rfl
  have hQ : ribbonCount t = 4*t+3 := rfl
  have hy : y>0 := by dsimp [y,j]; omega
  have hb : z<width t := by dsimp [z]; omega
  have hj : j<ribbonCount t := by dsimp [j]; omega
  have hoff (i : ℕ) (hi : i≤2) : offset t (3*j+i)=k+i/2 := by
    rw [offset,ite_eq_left (by dsimp [j]; omega)]
    dsimp [j]
    omega
  have h0 : tripleAt t j 0 = ⟨0,y,z-1⟩ := by
    apply tripleAt_low
    · rw [hoff 0 (by decide)]
      rfl
    · dsimp [y,z,j]; omega
    · omega
  have h1 : tripleAt t j 1 = ⟨0,y,z⟩ := by
    apply tripleAt_low
    · rw [hoff 1 (by decide)]
      rfl
    · dsimp [y,z,j]; omega
    · omega
  have h2 : tripleAt t j 2 = ⟨0,y+1,z⟩ := by
    apply tripleAt_low
    · rw [hoff 2 (by decide)]
      dsimp [y]; omega
    · dsimp [y,z,j]; omega
    · omega
  have hq : low q = ⟨0,y+1,z-1⟩ := by
    change (⟨0,y+1,z-2+1⟩ : Triple) = ⟨0,y+1,z-1⟩
    rw [show z-2+1=z-1 by dsimp [z]; omega]
  have hv : low v = tripleAt t j 1 := by
    rw [h1]
    change (⟨0,y-1+1,z-1+1⟩ : Triple) = ⟨0,y,z⟩
    rw [show y-1+1=y by omega,show z-1+1=z by omega]
  have qfits : fits (width t) (low q) := by
    rw [hq]
    change 0≤y+1 ∧ y+1≤z-1 ∧ z-1≤width t
    dsimp [y,z,j]; omega
  have vfits : fits (width t-2) v := by
    change 0≤y-1 ∧ y-1≤z-1 ∧ z-1≤width t-2
    dsimp [y,z,j]; omega
  have hqr : (low q).rank=3*j+1 := by
    rw [hq]
    dsimp [Triple.rank,y,z,j]
    omega
  have qmissing : ¬inShell t (low q) := by
    intro hin
    have hu := hin.2.2.2.2.2
    change (low q).y≤upperShell t (low q).rank at hu
    rw [hqr,hq] at hu
    change y+1≤upperShell t (3*j+1) at hu
    unfold upperShell at hu
    rw [hoff 1 (by decide)] at hu
    have hm := min_le_right (ribbonCount t-1) ((3*j+1)/3)
    dsimp [y] at *
    omega
  have qprescribed : prescribedStart t q := by
    obtain ⟨q',hq',he⟩ := (low_hole_iff t (low q) qfits rfl (by rw [hq]; dsimp; omega)).mp qmissing
    have hx' := hq'.2.1
    have hh₁ := congrArg Triple.y he
    have hh₂ := congrArg Triple.z he
    rcases q' with ⟨x',y',z'⟩
    change x'=0 at hx'
    change y'+1=q.y+1 at hh₁
    change z'+1=q.z+1 at hh₂
    have heq : (⟨x',y',z'⟩ : Triple)=q := by
      dsimp [q] at *
      congr <;> omega
    exact heq ▸ hq'
  have vnot : ¬prescribedStart t v := by
    intro hvp
    have hm := tripleAt_mem t j 1 hj (by omega)
    rw [← hv] at hm
    have hfit : fits (width t) (low v) := ⟨hm.1,hm.2.1,hm.2.2.1⟩
    have hz' : (low v).z<width t := by rw [hv,h1]; exact hb
    exact ((low_hole_iff t (low v) hfit rfl hz').mpr ⟨v,hvp,rfl⟩) hm
  refine ⟨qprescribed,vfits,vnot,hv,?_,?_⟩
  · rw [h0,hq]
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  · rw [hq,h2]
    exact Or.inr (Or.inr ⟨rfl,rfl,by dsimp; omega⟩)


/-- Replace the first interior vertex of one shell ribbon by the other vertex
of a unit square. The two endpoints of every shell ribbon are unchanged. -/
def shellReplace (t : ℕ) (index : Fin (ribbonCount t)) (p : Triple)
    (hp : fits (width t) p) (hf : p.x=0)
    (hnew : ¬inShell t p)
    (hin : unitStep (tripleAt t index 0) p)
    (hout : unitStep p (tripleAt t index 2)) : ShellCover t where
  contains := fun v => (inShell t v ∧ v≠tripleAt t index 1) ∨ v=p
  atPoint := fun j i => if j=index ∧ i=1 then p else tripleAt t j i
  face := by
    rintro v (⟨hv,_⟩ | rfl)
    · exact (canonicalShell t).face _ hv
    · exact ⟨hp,Or.inl hf⟩
  mem := by
    intro j i hi
    by_cases h : j=index ∧ i=1
    · simp [h]
    · simp only [ite_eq_right h]
      refine Or.inl ⟨tripleAt_mem t j i j.isLt hi,?_⟩
      intro heq
      exact h ((canonicalShell t).unique hi (by simp [width]) heq)
  step := by
    intro j i hi
    by_cases hj : j=index
    · subst j
      by_cases h₀ : i=0
      · simpa [h₀] using hin
      · by_cases h₁ : i=1
        · simpa [h₁] using hout
        · have hstep : unitStep (tripleAt t index i) (tripleAt t index (i+1)) :=
            tripleAt_cover t index i index.isLt hi
          simpa [h₁,h₀] using hstep
    · have hstep : unitStep (tripleAt t j i) (tripleAt t j (i+1)) :=
        tripleAt_cover t j i j.isLt hi
      simpa [hj] using hstep
  unique := by
    intro j k i b hi hb heq
    by_cases hji : j=index ∧ i=1 <;> by_cases hkb : k=index ∧ b=1
    · exact ⟨hji.1.trans hkb.1.symm,hji.2.trans hkb.2.symm⟩
    · simp only [ite_eq_left hji,ite_eq_right hkb] at heq
      exact False.elim (hnew (heq.symm ▸ tripleAt_mem t k b k.isLt hb))
    · simp only [ite_eq_right hji,ite_eq_left hkb] at heq
      exact False.elim (hnew (heq ▸ tripleAt_mem t j i j.isLt hi))
    · simp only [ite_eq_right hji,ite_eq_right hkb] at heq
      exact (canonicalShell t).unique hi hb heq
  complete := by
    rintro v (⟨hv,hne⟩ | rfl)
    · obtain ⟨j,i,hi,h⟩ := (canonicalShell t).complete v hv
      refine ⟨j,i,hi,?_⟩
      have hindex : ¬ (j=index ∧ i=1) := by
        rintro ⟨rfl,rfl⟩
        exact hne h.symm
      simpa only [ite_eq_right hindex, canonicalShell] using h
    · exact ⟨index,1,by simp [width],by simp⟩

def squareStart (t k : ℕ) : Triple := ⟨0,2*t+1+2*k,4*t+1+k⟩

def squareDetour (t k : ℕ) : Triple := ⟨0,2*t+2*k,4*t+2+k⟩

def swappedStart (t k : ℕ) (p : Triple) : Prop :=
  (prescribedStart t p ∧ p≠squareStart t k) ∨ p=squareDetour t k

private theorem low_inj_on_face {p q : Triple} (hp : p.x=0) (hq : q.x=0)
    (h : low p=low q) : p=q := by
  cases p
  cases q
  simp only [low, Triple.mk.injEq] at hp hq h ⊢
  omega

/-- A cover whose only change is one eligible start swap admits the same
one-layer extension, using the square to partition the modified shell. -/
theorem extend_swapped_start {I : Type} (t k : ℕ) (hk : k≤2*t)
    (old : RibbonCover (width t-2) (width t+1) I)
    (hs : ∀ p, swappedStart t k p ↔ ∃ j, old.atPoint j 0=p)
    (he : ∀ p, prescribedEnd t p ↔ ∃ j, old.atPoint j (width t)=p) :
    ∃ newCover : RibbonCover (width t) (width t+3) (I ⊕ Fin (ribbonCount t)),
      (∀ i, newCover.atPoint (Sum.inl i) 0=low (old.atPoint i 0) ∧
        newCover.atPoint (Sum.inl i) (width t+2)=high (width t) (old.atPoint i (width t))) ∧
      (∀ j, newCover.atPoint (Sum.inr j) 0=tripleAt t j 0 ∧
        newCover.atPoint (Sum.inr j) (width t+2)=tripleAt t j (width t+2)) := by
  let q := squareStart t k
  let v := squareDetour t k
  let j : Fin (ribbonCount t) := ⟨2*t+1+k,by simp only [ribbonCount]; omega⟩
  obtain ⟨hq,hv,hvn,hm,hprev,hnext⟩ : prescribedStart t q ∧ fits (width t-2) v ∧
      ¬prescribedStart t v ∧ low v=tripleAt t j 1 ∧
      unitStep (tripleAt t j 0) (low q) ∧ unitStep (low q) (tripleAt t j 2) := by
    simpa [q,v,j,squareStart,squareDetour,show 2*t+1+k+k=2*t+1+2*k by omega,
      show 2*t+1+k+k-1=2*t+2*k by omega,
      show 4*t+3+k-2=4*t+1+k by omega,
      show 4*t+3+k-1=4*t+2+k by omega] using prescribed_port_square t k hk
  have low_fits (u : Triple) (hu : fits (width t-2) u) :
      fits (width t) (low u) ∧ (low u).z<width t := by
    obtain ⟨_,h₁,h₂⟩ := hu
    simp only [low,fits]
    have : 2≤width t := by simp [width]
    omega
  have ⟨hqfit,hqtop⟩ := low_fits q hq.1
  have ⟨_,hvtop⟩ := low_fits v hv
  have hnew := (low_hole_iff t (low q) hqfit rfl hqtop).mpr ⟨q,hq,rfl⟩
  let shell := shellReplace t j (low q) hqfit rfl hnew hprev hnext
  have hx (i : I) : (old.atPoint i 0).x=0 := by
    rcases (hs _).mpr ⟨i,rfl⟩ with ⟨h,_⟩ | h
    · exact h.2.1
    · rw [h]; rfl
  have hz (i : I) : (old.atPoint i (width t)).z=width t-2 := by
    have h := ((he _).mpr ⟨i,rfl⟩).2.2.1
    have hz' := (old.valid i (width t) (by omega)).2.2
    simp only [reflected] at h
    omega
  have hLow : ∀ p, fits (width t) p → p.x=0 → p.z<width t →
      (¬shell.contains p ↔ ∃ i, low (old.atPoint i 0)=p) := by
    intro p hp hpx hpz
    have hcanonical := low_hole_iff t p hp hpx hpz
    change (¬ ((inShell t p ∧ p≠tripleAt t j 1) ∨ p=low q)) ↔
      ∃ i, low (old.atPoint i 0)=p
    rw [← hm]
    constructor
    · intro h
      by_cases hvp' : p=low v
      · obtain ⟨i,hi⟩ := (hs v).mp (Or.inr rfl)
        exact ⟨i,(congrArg low hi).trans hvp'.symm⟩
      · have hn : ¬inShell t p := fun hin => h (Or.inl ⟨hin,hvp'⟩)
        obtain ⟨u,hu,hep⟩ := hcanonical.mp hn
        have hne : u≠q := fun huq => h (Or.inr (huq ▸ hep.symm))
        obtain ⟨i,hi⟩ := (hs u).mp (Or.inl ⟨hu,hne⟩)
        exact ⟨i,(congrArg low hi).trans hep⟩
    · rintro ⟨i,hi⟩ (⟨hmem,hne⟩ | hqeq)
      · rcases (hs _).mpr ⟨i,rfl⟩ with ⟨hu,_⟩ | hv'
        · exact (hcanonical.mpr ⟨_,hu,hi⟩) hmem
        · exact hne (hi.symm.trans (congrArg low hv'))
      · have hEq := low_inj_on_face (hx i) (show q.x=0 by rfl) (hi.trans hqeq)
        rcases (hs _).mpr ⟨i,rfl⟩ with ⟨_,hu⟩ | hv'
        · exact hu hEq
        · have heq : q=v := hEq.symm.trans hv'
          exact hvn (heq ▸ hq)
  have hHigh : ∀ p, fits (width t) p → p.z=width t →
      (¬shell.contains p ↔ ∃ i, high (width t) (old.atPoint i (width t))=p) := by
    intro p hp hpz
    have hu : p≠low v := by intro h; rw [h] at hpz; omega
    have hq' : p≠low q := by intro h; rw [h] at hpz; omega
    change (¬ ((inShell t p ∧ p≠tripleAt t j 1) ∨ p=low q)) ↔
      ∃ i, high (width t) (old.atPoint i (width t))=p
    rw [← hm]
    rw [show (p ≠ low v) = True from propext (iff_true_intro hu)]
    simp only [hq',and_true,or_false]
    rw [high_hole_iff t p hp hpz]
    constructor
    · rintro ⟨u,hu,hu'⟩
      obtain ⟨i,hi⟩ := (he u).mp hu
      exact ⟨i,(congrArg (high (width t)) hi).trans hu'⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,(he _).mpr ⟨i,rfl⟩,hi⟩

  refine ⟨extendWith t shell old hx hz hLow hHigh, ?_, ?_⟩
  · intro i
    change prolong old i 0=_ ∧ prolong old i (width t+2)=_
    simp [prolong, show ¬ width t+2≤width t+1 by omega]
  · intro i
    change shell.atPoint i 0=_ ∧ shell.atPoint i (width t+2)=_
    have hlast : width t+2≠1 := by omega
    simp [shell,shellReplace,hlast]

/-- The last admissible square carries exactly the late start of the
finite nested witnesses into the next inner box. -/
theorem late_swap_points (t : ℕ) :
    squareStart t (2*t) = ⟨0,width t-3,width t-3⟩ ∧
    squareDetour t (2*t) = ⟨0,width t-4,width t-2⟩ ∧
    low (squareStart t (2*t)) = ⟨0,width t-2,width t-2⟩ ∧
    low (squareDetour t (2*t)) = ⟨0,width t-3,width t-1⟩ := by
  simp [squareStart,squareDetour,low,width]
  omega

end ArmstrongInnerShell

end
