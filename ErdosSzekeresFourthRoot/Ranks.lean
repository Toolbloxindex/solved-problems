module

public import ErdosSzekeresFourthRoot.Geometry

/-! Ending ranks, and length certificates from arbitrary valid ranks. -/

@[expose] public section
noncomputable section
namespace ES

variable {c b t : ℝ} {S T P : Points} {p q r : Pt} {A : ℕ}

structure Landing (c b : ℝ) (S : Points) (p : Pt) (t : ℝ) : Prop where
  arc : Arc c b S
  mem : p ∈ S
  last : ∀ z ∈ S, z ≠ p → X c z < X c p ∧ t ≤ slope c b z p

theorem single_landing (c b : ℝ) (p : Pt) (t : ℝ) : Landing c b {p} p t :=
  ⟨arc_single c b p, Finset.mem_singleton_self _, by simp⟩

theorem Landing.extend (hg : InGeneralPosition P) (hb : b ≠ 0)
    (hs : S ⊆ P) (hq : q ∈ P) (hpq : X c p < X c q)
    (h : Landing c b S p (slope c b p q)) :
    Landing c b (insert q S) q (slope c b p q) := by
  have step : ∀ z ∈ S, z ≠ p → X c z < X c p ∧ slope c b z q < slope c b z p ∧
      slope c b p q < slope c b z q := by
    intro z hz hn
    obtain ⟨hxp,hsl⟩ := h.last z hz hn
    have hl := hsl.lt_of_ne (slopes_ne hg hb (hs hz) (hs h.mem) hq hxp hpq).symm
    refine ⟨hxp, (slope_lt (hxp.trans hpq)).mpr ?_, (lt_slope (hxp.trans hpq)).mpr ?_⟩
    · rw [ht_eq b hxp]
      exact (slope_lt hpq).mp hl
    · rw [← ht_eq b hpq]
      exact (lt_slope hxp).mp hl
  have top : ∀ z ∈ insert q S, X c z ≤ X c q := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hs
    · exact le_rfl
    rcases eq_or_ne z p with rfl|hn
    · exact hpq.le
    exact ((h.last z hs hn).1.trans hpq).le
  refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
  · intro x hx y hy z hz hxy hyz
    have nx : x ≠ q := fun e => (hxy.trans_le (top y hy)).ne (congrArg _ e)
    have ny : y ≠ q := fun e => (hyz.trans_le (top z hz)).ne (congrArg _ e)
    have hx' := (Finset.mem_insert.mp hx).resolve_left nx
    have hy' := (Finset.mem_insert.mp hy).resolve_left ny
    rcases Finset.mem_insert.mp hz with rfl|hz'
    · rcases eq_or_ne y p with rfl|hn
      · exact lt_of_le_of_ne (h.last x hx' (ne_of_apply_ne _ hxy.ne)).2
          (slopes_ne hg hb (hs hx') (hs hy') hq hxy hyz).symm
      exact (step y hy' hn).2.1.trans
        (h.arc x hx' y hy' p h.mem hxy (step y hy' hn).1)
    exact h.arc x hx' y hy' z hz' hxy hyz
  · intro z hz hn
    have hz' := (Finset.mem_insert.mp hz).resolve_left hn
    rcases eq_or_ne z p with rfl|hn'
    · exact ⟨hpq, le_rfl⟩
    exact ⟨(step z hz' hn').1.trans hpq, (step z hz' hn').2.2.le⟩

abbrev Rank := Pt → ℝ → ℕ

structure Valid (c b : ℝ) (P : Points) (A : ℕ) (f : Rank) : Prop where
  bound : ∀ p ∈ P, ∀ t, f p t ≤ A
  anti : ∀ p ∈ P, Antitone (f p)
  grow : ∀ p ∈ P, ∀ q ∈ P, X c p < X c q → f p (slope c b p q) < f q (slope c b p q)

def Capacity (c b : ℝ) (P : Points) (A : ℕ) : Prop :=
  ∀ S ⊆ P, Arc c b S → S.card ≤ A + 1

open scoped Classical
def options (c b : ℝ) (P : Points) (p : Pt) (t : ℝ) :=
  P.powerset.filter fun S => Landing c b S p t

def rank (c b : ℝ) (P : Points) (p : Pt) (t : ℝ) : ℕ :=
  (options c b P p t).sup fun S => S.card - 1

theorem rank_le (hs : S ⊆ P) (h : Landing c b S p t) :
    S.card - 1 ≤ rank c b P p t := by
  unfold rank
  exact Finset.le_sup (f := fun S : Points => S.card - 1)
    (show S ∈ options c b P p t from Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,h⟩)

theorem realize (c b : ℝ) (hp : p ∈ P) (t : ℝ) :
    ∃ S ⊆ P, Landing c b S p t ∧ rank c b P p t + 1 = S.card := by
  have hn : (options c b P p t).Nonempty :=
    ⟨{p}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp),
       single_landing c b p t⟩⟩
  obtain ⟨S,hs,he⟩ := Finset.exists_mem_eq_sup _ hn (fun S : Points => S.card - 1)
  obtain ⟨hsub,hl⟩ := Finset.mem_filter.mp hs
  refine ⟨S, Finset.mem_powerset.mp hsub, hl, ?_⟩
  unfold rank
  rw [he, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,hl.mem⟩)]

theorem rank_valid (hg : InGeneralPosition P) (hb : b ≠ 0) (ha : Capacity c b P A) :
    Valid c b P A (rank c b P) := by
  constructor
  · intro p hp t
    obtain ⟨S,hs,hl,he⟩ := realize c b hp t
    exact Nat.le_of_succ_le_succ (he.trans_le (ha S hs hl.arc))
  · intro p hp t u hu
    obtain ⟨S,hs,hl,he⟩ := realize c b hp u
    have h : Landing c b S p t := ⟨hl.arc,hl.mem,fun z hz hn =>
      ⟨(hl.last z hz hn).1, hu.trans (hl.last z hz hn).2⟩⟩
    have := rank_le hs h
    omega
  · intro p hp q hq h
    obtain ⟨S,hs,hl,he⟩ := realize c b hp (slope c b p q)
    have hn : q ∉ S := fun hmem =>
      (hl.last q hmem (ne_of_apply_ne _ h.ne.symm)).1.not_ge h.le
    have hc := rank_le (Finset.insert_subset hq hs) (hl.extend hg hb hs hq h)
    rw [Finset.card_insert_of_notMem hn] at hc
    omega

variable {f : Rank}

theorem Valid.mono (hv : Valid c b P A f) (hs : S ⊆ P) : Valid c b S A f :=
  ⟨fun p hp => hv.bound p (hs hp), fun p hp => hv.anti p (hs hp),
   fun p hp q hq => hv.grow p (hs hp) q (hs hq)⟩

theorem Valid.length (hv : Valid c b P A f) (ho : Ordered c P)
    (hs : S ⊆ P) (ha : Arc c b S) (he : Ends c S p q)
    (hfirst : ∀ z ∈ S, z ≠ p → slope c b p z ≤ t)
    {u : ℝ} (hlast : ∀ z ∈ S, z ≠ q → u ≤ slope c b z q) :
    f p t + S.card ≤ f q u + 1 ∨ p = q := by
  induction S using Finset.strongInductionOn generalizing q u with
  | _ S ih =>
    by_cases h : p = q
    · exact Or.inr h
    left
    have hem := he.right
    obtain ⟨r, hr, hm⟩ := (S.erase q).exists_max_image (X c)
      ⟨p,Finset.mem_erase.mpr ⟨h,he.left⟩⟩
    have hr' := Finset.mem_erase.mp hr
    have hx := (he.hi r hr'.2).lt_of_ne (fun e => hr'.1 (ho (hs hr'.2) (hs hem) e))
    have hg := (hv.grow r (hs hr'.2) q (hs hem) hx).trans_le
      (hv.anti q (hs hem) (hlast r hr'.2 hr'.1))
    have hsub := Finset.erase_subset q S
    have he' : Ends c (S.erase q) p r :=
      ⟨Finset.mem_erase.mpr ⟨h,he.left⟩,hr,fun z hz => he.lo z (hsub hz),hm⟩
    have hlast' : ∀ z ∈ S.erase q, z ≠ r → slope c b r q ≤ slope c b z r := by
      intro z hz hn
      have hz' := (hm z hz).lt_of_ne (fun e => hn (ho (hs (hsub hz)) (hs hr'.2) e))
      exact (ha z (hsub hz) r hr'.2 q hem hz' hx).le
    have hc := Finset.card_erase_of_mem hem
    rcases ih (S.erase q) (Finset.erase_ssubset hem) (hsub.trans hs) (ha.mono hsub) he'
        (fun z hz => hfirst z (hsub hz)) hlast' with hrec|heq
    · omega
    subst r
    have hz : (S.erase q).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro z hz w hw
      apply ho (hs (hsub hz)) (hs (hsub hw))
      exact (le_antisymm (hm z hz) (he.lo z (hsub hz))).trans
        (le_antisymm (he.lo w (hsub hw)) (hm w hw))
    have := hv.anti p (hs he.left) (hfirst q hem (Ne.symm h))
    omega

end ES
