module

public import ErdosSzekeresFourthRoot.Joining

/-! Ordered splitting and grouping points by a feasible cap capacity. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {c b : ℝ} {S T P : Points} {p : Pt} {A U W χ d m : ℕ} {x y : Rank} {side : Bool}

theorem largest {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (hn : t.Nonempty) :
    ∃ b ∈ t, s.card ≤ t.card * (s.filter fun a => f a = b).card := by
  obtain ⟨b,hb,hm⟩ := t.exists_max_image (fun b => (s.filter fun a => f a = b).card) hn
  refine ⟨b,hb,?_⟩
  have he : s.filter (fun i => f i ∈ t) = s := filter_true_of_mem hf
  have := sum_le_sum hm
  rw [sum_card_fiberwise_eq_card_filter, he, sum_const, smul_eq_mul] at this
  exact this

theorem cut (ho : Ordered c P) (k : ℕ) (hk : k ≤ P.card) :
    ∃ L ⊆ P, ∃ R ⊆ P, Before c L R ∧ L.card = k ∧ R.card + k = P.card := by
  induction k generalizing P with
  | zero => exact ⟨∅,empty_subset _,P,Subset.rfl,by simp [Before],by simp,by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,hm⟩ := P.exists_min_image (X c) (card_pos.mp (by omega))
    have hc := card_erase_of_mem hp
    have hs := erase_subset p P
    obtain ⟨L,hl,R,hr,hord,he,hf⟩ := ih (ho.mono hs) (by omega)
    refine ⟨insert p L,insert_subset hp (hl.trans hs),R,hr.trans hs,?_,?_,by omega⟩
    · intro a ha z hz
      rcases mem_insert.mp ha with rfl|ha
      · exact (hm z (hs (hr hz))).lt_of_ne (fun e =>
          (mem_erase.mp (hr hz)).1 (ho (hs (hr hz)) hp e.symm))
      exact hord a ha z hz
    rw [card_insert_of_notMem (fun hh => notMem_erase p P (hl hh)),he]

def group (c b : ℝ) (P : Points) (side : Bool) (p : Pt) :=
  P.powerset.filter fun S => Arc c b S ∧ AtEnd c side S p

def spanAt (c b : ℝ) (P : Points) (side : Bool) (p : Pt) : ℕ :=
  (group c b P side p).sup fun S => S.card - 1

theorem span_realized (c b : ℝ) (side : Bool) (hp : p ∈ P) :
    ∃ S ⊆ P, Arc c b S ∧ AtEnd c side S p ∧ spanAt c b P side p + 1 = S.card := by
  have hn : (group c b P side p).Nonempty :=
    ⟨{p}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),
       arc_single c b p,by simp [AtEnd]⟩⟩
  obtain ⟨S,hs,he⟩ := exists_mem_eq_sup _ hn (fun S : Points => S.card - 1)
  obtain ⟨hsub,ha,hl⟩ := mem_filter.mp hs
  refine ⟨S, mem_powerset.mp hsub, ha, hl, ?_⟩
  unfold spanAt
  rw [he, Nat.sub_add_cancel (card_pos.mpr ⟨_,hl.1⟩)]

theorem end_exists (c : ℝ) (side : Bool) (hn : S.Nonempty) :
    ∃ p, AtEnd c side S p := by
  cases side
  · simpa [AtEnd] using S.exists_max_image (X c) hn
  simpa [AtEnd] using S.exists_min_image (X c) hn

theorem capacity_of_span (hs : S ⊆ P) (h : ∀ p ∈ S, spanAt c b P side p ≤ A) :
    Capacity c b S A := by
  intro T ht ha
  by_cases hn : T.Nonempty
  · obtain ⟨p,hp⟩ := end_exists c side hn
    have hm : T ∈ group c b P side p :=
      mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hs),ha,hp⟩
    have hl := (le_sup (f := fun S : Points => S.card - 1) hm).trans (h p (ht hp.1))
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

def Reduced (c : ℝ) (A U d : ℕ) (S : Points) : Prop :=
  ∃ A' U' : ℕ, A' ≤ A ∧ U' ≤ U ∧ A' + U' + d = A + U ∧
    Capacity c 1 S A' ∧ Capacity c (-1) S U'

theorem bucket (h : Short c side P m) (ha : Capacity c 1 P A) (hu : Capacity c (-1) P U)
    (hd : m + d = A + U) :
    ∃ S ⊆ P, P.card ≤ (d + 1) * S.card ∧ Reduced c A U d S := by
  let g := fun p => A - max (m - U) (spanAt c 1 P side p)
  have he : ∀ p ∈ P, g p ≤ d ∧ g p ≤ A ∧ A - g p ≤ m ∧ m - (A - g p) ≤ U ∧
      spanAt c 1 P side p ≤ A - g p ∧ spanAt c (-1) P side p ≤ m - (A - g p) := by
    intro p hp
    obtain ⟨S,hs,h1,h2,h3⟩ := span_realized c 1 side hp
    obtain ⟨T,ht,h4,h5,h6⟩ := span_realized c (-1) side hp
    have := h p hp S hs h1 h2 T ht h4 h5
    have := ha S hs h1
    have := hu T ht h4
    unfold g
    omega
  by_cases hn : P.Nonempty
  · obtain ⟨i,_,hi⟩ := largest (t := range (d + 1)) g
      (fun p hp => mem_range.mpr (Nat.lt_succ_iff.mpr (he p hp).1)) nonempty_range_add_one
    rw [card_range] at hi
    let S := P.filter fun a => g a = i
    have hs : S ⊆ P := filter_subset _ _
    have hs' : S.Nonempty := by
      by_contra h'
      change P.card ≤ (d + 1) * S.card at hi
      rw [not_nonempty_iff_eq_empty.mp h',card_empty,mul_zero] at hi
      exact (card_pos.mpr hn).not_ge hi
    obtain ⟨p,hp⟩ := hs'
    have h0 := he p (hs hp)
    rw [(mem_filter.mp hp).2] at h0
    refine ⟨S,hs,hi,A-i,m-(A-i),by omega,by omega,by omega,
      capacity_of_span (side := side) hs ?_,capacity_of_span (side := side) hs ?_⟩
    · intro q hq
      rw [← (mem_filter.mp hq).2]
      exact (he q (hs hq)).2.2.2.2.1
    intro q hq
    rw [← (mem_filter.mp hq).2]
    exact (he q (hs hq)).2.2.2.2.2
  have hz := not_nonempty_iff_eq_empty.mp hn
  subst P
  exact ⟨∅,Subset.rfl,by simp,min A m,m - min A m,by omega,by omega,by omega,
    by simp [Capacity],by simp [Capacity]⟩

theorem reduce (ho : Ordered c P) (hg : InGeneralPosition P) (hm : Limited P χ)
    (hv : Labels c P A U x y) (hw : Narrow c P x y W) (hd : m + d = A + U)
    (ht : χ + A + U + 2 * W ≤ 2 * m + 5) :
    ∃ S ⊆ P, P.card ≤ 3 * ((d + 1) * S.card) ∧ Reduced c A U d S := by
  by_cases hc : P.card ≤ 1
  · have hsmall : ∀ a b, Capacity c b P a := by
      intro a b S hs _
      have := card_le_card hs
      omega
    exact ⟨P,Subset.rfl,by rw [Nat.add_mul,one_mul]; omega,min A m,m - min A m,
      by omega,by omega,by omega,hsmall _ _,hsmall _ _⟩
  obtain ⟨L,hl,R,hr,hord,he,hf⟩ := cut ho (P.card / 2) (by omega)
  rcases join_halves ho hg hm hv hw hl hr hord ht with h|h
  · obtain ⟨S,hs,hi,hy⟩ := bucket h ((hv.cap.mono hl).capacity (ho.mono hl))
      ((hv.cup.mono hl).capacity (ho.mono hl)) hd
    exact ⟨S,hs.trans hl,by omega,hy⟩
  obtain ⟨S,hs,hi,hy⟩ := bucket h ((hv.cap.mono hr).capacity (ho.mono hr))
    ((hv.cup.mono hr).capacity (ho.mono hr)) hd
  exact ⟨S,hs.trans hr,by omega,hy⟩

end ES
