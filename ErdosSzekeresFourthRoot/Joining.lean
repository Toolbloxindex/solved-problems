module

public import ErdosSzekeresFourthRoot.Bridge

/-! Capacity loss at bridge edges. -/

@[expose] public section
noncomputable section
namespace ES

open Finset
variable {c b t : ℝ} {S T P L R : Points} {p q l r : Pt} {A U W χ : ℕ} {f x y : Rank}

def AtEnd (c : ℝ) (left : Bool) (S : Points) (p : Pt) : Prop :=
  p ∈ S ∧ ∀ z ∈ S, if left then X c p ≤ X c z else X c z ≤ X c p

theorem Valid.tail (hv : Valid c b P A f) (ho : Ordered c P) (hs : S ⊆ P)
    (ha : Arc c b S) (hp : AtEnd c true S p)
    (hf : ∀ z ∈ S, z ≠ p → slope c b p z ≤ t) :
    f p t + S.card ≤ A + 1 := by
  obtain ⟨q,hq,hm⟩ := S.exists_max_image (X c) ⟨p,hp.1⟩
  obtain ⟨z,_,hz⟩ := S.exists_min_image (fun z => slope c b z q) ⟨p,hp.1⟩
  have he : Ends c S p q := ⟨hp.1,hq,by simpa using hp.2,hm⟩
  rcases hv.length ho hs ha he hf (fun z h _ => hz z h) with h|h
  · have := hv.bound q (hs hq) (slope c b z q)
    omega
  subst q
  have hc : S.card ≤ 1 := card_le_one.mpr (by
    intro a ha d hd
    exact ho (hs ha) (hs hd) (le_antisymm ((he.hi a ha).trans (he.lo d hd))
      ((he.hi d hd).trans (he.lo a ha))))
  have := hv.bound p (hs hp.1) t
  omega

theorem Valid.head (hv : Valid c b P A f) (ho : Ordered c P) (hs : S ⊆ P)
    (ha : Arc c b S) (hp : AtEnd c false S p)
    (hf : ∀ z ∈ S, z ≠ p → t ≤ slope c b z p) :
    S.card ≤ f p t + 1 := by
  obtain ⟨q,hq,hm⟩ := S.exists_min_image (X c) ⟨p,hp.1⟩
  obtain ⟨z,_,hz⟩ := S.exists_max_image (slope c b q) ⟨p,hp.1⟩
  have he : Ends c S q p := ⟨hq,hp.1,hm,by simpa using hp.2⟩
  rcases hv.length ho hs ha he (fun z h _ => hz z h) hf with h|h
  · omega
  subst q
  have hc : S.card ≤ 1 := card_le_one.mpr (by
    intro a ha d hd
    exact ho (hs ha) (hs hd) (le_antisymm ((he.hi a ha).trans (he.lo d hd))
      ((he.hi d hd).trans (he.lo a ha))))
  omega

theorem Valid.capacity (hv : Valid c b P A f) (ho : Ordered c P) : Capacity c b P A := by
  intro S hs ha
  by_cases hn : S.Nonempty
  · obtain ⟨p,hp,hm⟩ := S.exists_min_image (X c) hn
    obtain ⟨z,_,hz⟩ := S.exists_max_image (slope c b p) hn
    have := hv.tail ho hs ha (p := p) ⟨hp,by simpa using hm⟩ (fun z h _ => hz z h)
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

def Jump (c b : ℝ) (P : Points) (f : Rank) (W : ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, X c p < X c q → f q (slope c b p q) + 1 ≤ f p (slope c b p q) + W

theorem join_size (ho : Ordered c P) (hg : InGeneralPosition P) (hb : b ≠ 0)
    (hv : Valid c b P A f) (hw : Jump c b P f W)
    (hs : S ⊆ P) (hts : T ⊆ P) (h : Before c S T)
    (ha : Arc c b S) (ha' : Arc c b T) (hl : AtEnd c true S l) (hr : AtEnd c false T r) :
    ∃ V ⊆ P, Arc c b V ∧ Ends c V l r ∧ S.card + T.card + 1 ≤ V.card + A + W := by
  obtain ⟨p,q,he⟩ := bridge hg hb hs hts ⟨l,hl.1⟩ ⟨r,hr.1⟩ h
  have os := ho.mono hs
  have ot := ho.mono hts
  have lo : ∀ z ∈ S, X c l ≤ X c z := by simpa using hl.2
  have hi : ∀ z ∈ T, X c z ≤ X c r := by simpa using hr.2
  have pl := pre_sub c S p
  have qr := post_sub c T q
  refine ⟨_, union_subset (pl.trans hs) (qr.trans hts), he.join os ot ha ha' h, ?_, ?_⟩
  · refine ⟨mem_union_left _ (mem_filter.mpr ⟨hl.1,lo _ he.left⟩),
      mem_union_right _ (mem_filter.mpr ⟨hr.1,hi _ he.right⟩), ?_, ?_⟩
    · intro z hz
      exact (mem_union.mp hz).elim (fun e => lo _ (pl e)) (fun e => (h _ hl.1 _ (qr e)).le)
    intro z hz
    exact (mem_union.mp hz).elim (fun e => (h _ (pl e) _ hr.1).le) (fun e => hi _ (qr e))
  rw [card_union_of_disjoint (h.mono pl qr).disjoint]
  have h1 := hv.tail ho ((post_sub c S p).trans hs) (ha.mono (post_sub c S p))
    (p := p) (t := slope c b p q) ⟨mem_filter.mpr ⟨he.left,le_rfl⟩,
      fun z hz => (mem_filter.mp hz).2⟩ (by
      intro z hz hn
      obtain ⟨hz,hx⟩ := mem_filter.mp hz
      exact ((slope_lt (hx.lt_of_ne (fun e => hn (os hz he.left e.symm)))).mpr
        (he.aboveL z hz hn)).le)
  have h2 := hv.head ho ((pre_sub c T q).trans hts) (ha'.mono (pre_sub c T q))
    (p := q) (t := slope c b p q) ⟨mem_filter.mpr ⟨he.right,le_rfl⟩,
      fun z hz => (mem_filter.mp hz).2⟩ (by
      intro z hz hn
      obtain ⟨hz,hx⟩ := mem_filter.mp hz
      exact ((lt_slope (hx.lt_of_ne (fun e => hn (ot hz he.right e)))).mpr
        (he.aboveR z hz hn)).le)
  have h3 := hw p (hs he.left) q (hts he.right) (h _ he.left _ he.right)
  have h4 := split_card os he.left
  have h5 := split_card ot he.right
  omega

def Narrow (c : ℝ) (P : Points) (x y : Rank) (W : ℕ) : Prop :=
  Jump c 1 P x W ∧ Jump c (-1) P y W

def Short (c : ℝ) (left : Bool) (L : Points) (m : ℕ) : Prop :=
  ∀ l ∈ L, ∀ S ⊆ L, Arc c 1 S → AtEnd c left S l →
    ∀ T ⊆ L, Arc c (-1) T → AtEnd c left T l → S.card + T.card ≤ m + 2

theorem join_halves (ho : Ordered c P) (hg : InGeneralPosition P) (hm : Limited P χ)
    (hv : Labels c P A U x y) (hw : Narrow c P x y W)
    (hl : L ⊆ P) (hr : R ⊆ P) (h : Before c L R)
    {m : ℕ} (ht : χ + A + U + 2 * W ≤ 2 * m + 5) :
    Short c true L m ∨ Short c false R m := by
  by_contra! hbad
  obtain ⟨hlong,hrong⟩ := hbad
  unfold Short at hlong hrong
  push Not at hlong hrong
  obtain ⟨l,_,S,hs,ha,he,T,hts,hb,hf,hL⟩ := hlong
  obtain ⟨r,_,S',hs',ha',he',T',hts',hb',hf',hR⟩ := hrong
  obtain ⟨C,hc,hac,hec,hC⟩ := join_size ho hg one_ne_zero hv.cap hw.1 (hs.trans hl)
    (hs'.trans hr) (h.mono hs hs') ha ha' he he'
  obtain ⟨D,hd,had,hed,hD⟩ := join_size ho hg (by norm_num : (-1 : ℝ) ≠ 0) hv.cup hw.2
    (hts.trans hl) (hts'.trans hr) (h.mono hts hts') hb hb' hf hf'
  obtain ⟨hconv,hsum⟩ := hac.polygon had hec hed (ho.mono hc) (ho.mono hd)
  have := hm _ (union_subset hc hd) hconv
  omega

end ES
