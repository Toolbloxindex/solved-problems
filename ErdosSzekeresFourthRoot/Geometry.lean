module

public import ErdosSzekeresFourthRoot.Definitions
import Mathlib.Tactic.LinearCombination

/-! A common horizontal order and the two orientations of a convex chain. -/

@[expose] public section
noncomputable section
namespace ES

abbrev Pt := ℝ × ℝ
abbrev Points := Finset Pt

def X (c : ℝ) (p : Pt) : ℝ := p.1 + c * p.2

def Ordered (c : ℝ) (P : Points) : Prop := Set.InjOn (X c) P

theorem shear (P : Points) : ∃ c, Ordered c P := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    ((P ×ˢ P).image (fun pq => (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2)))
  refine ⟨c, ?_⟩
  intro p hp q hq he
  unfold X at he
  by_cases hy : p.2 = q.2
  · rw [hy] at he
    exact Prod.ext (add_right_cancel he) hy
  exfalso
  apply hc
  refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by dsimp; linarith)

variable {c b t : ℝ} {P S T : Points} {p q r : Pt}

theorem Ordered.mono (h : Ordered c P) (hs : S ⊆ P) : Ordered c S :=
  Set.InjOn.mono (Finset.coe_subset.mpr hs) h

def slope (c b : ℝ) (p q : Pt) : ℝ := (b * q.2 - b * p.2) / (X c q - X c p)

def ht (c b t : ℝ) (p : Pt) := b * p.2 - t * X c p

theorem slope_lt (h : X c p < X c q) : slope c b p q < t ↔ ht c b t q < ht c b t p := by
  rw [slope, div_lt_iff₀ (sub_pos.mpr h)]
  unfold ht
  constructor <;> intro H <;> linarith

theorem lt_slope (h : X c p < X c q) : t < slope c b p q ↔ ht c b t p < ht c b t q := by
  rw [slope, lt_div_iff₀ (sub_pos.mpr h)]
  unfold ht
  constructor <;> intro H <;> linarith

theorem ht_eq (b : ℝ) (h : X c p < X c q) :
    ht c b (slope c b p q) p = ht c b (slope c b p q) q :=
  le_antisymm (not_lt.mp (by rw [← slope_lt h]; exact lt_irrefl _))
    (not_lt.mp (by rw [← lt_slope h]; exact lt_irrefl _))

theorem slopes_ne (hg : InGeneralPosition P) (hb : b ≠ 0)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (h : X c p < X c q) (k : X c q < X c r) :
    slope c b p q ≠ slope c b q r := by
  intro he
  have he' := (div_eq_div_iff (sub_pos.mpr h).ne' (sub_pos.mpr k).ne').mp he
  apply hg p hp q hq r hr (ne_of_apply_ne _ h.ne) (ne_of_apply_ne _ (h.trans k).ne)
    (ne_of_apply_ne _ k.ne)
  unfold Collinear3
  apply mul_left_cancel₀ hb
  unfold X at he'
  linear_combination -he'

/-- The slopes in a cap decrease. Negating the ordinate gives the cup convention. -/
def Arc (c b : ℝ) (S : Points) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, X c p < X c q → X c q < X c r →
    slope c b q r < slope c b p q

theorem Arc.mono (h : Arc c b S) (hs : T ⊆ S) : Arc c b T :=
  fun p hp q hq r hr => h p (hs hp) q (hs hq) r (hs hr)

theorem arc_single (c b : ℝ) (p : Pt) : Arc c b {p} := by
  simp [Arc]

private theorem separator (L R : Finset ℝ) (h : ∀ l ∈ L, ∀ r ∈ R, l < r) :
    ∃ t, (∀ l ∈ L, l < t) ∧ (∀ r ∈ R, t < r) := by
  by_cases hl : L.Nonempty
  · obtain ⟨l, hl, hle⟩ := L.exists_max_image id hl
    by_cases hr : R.Nonempty
    · obtain ⟨r, hr, hre⟩ := R.exists_min_image id hr
      obtain ⟨t, ht, ht'⟩ := exists_between (h l hl r hr)
      exact ⟨t, fun x hx => lt_of_le_of_lt (hle x hx) ht,
        fun x hx => lt_of_lt_of_le ht' (hre x hx)⟩
    exact ⟨l + 1, fun x hx => lt_of_le_of_lt (hle x hx) (lt_add_one l),
      fun x hx => (hr ⟨x,hx⟩).elim⟩
  by_cases hr : R.Nonempty
  · obtain ⟨r, hr, hre⟩ := R.exists_min_image id hr
    exact ⟨r - 1, fun x hx => (hl ⟨x,hx⟩).elim,
      fun x hx => lt_of_lt_of_le (sub_one_lt r) (hre x hx)⟩
  exact ⟨0, fun x hx => (hl ⟨x,hx⟩).elim, fun x hx => (hr ⟨x,hx⟩).elim⟩

theorem Arc.support (ha : Arc c b S) (ho : Ordered c S) (hp : p ∈ S) :
    ∃ t, ∀ q ∈ S, q ≠ p → ht c b t q < ht c b t p := by
  let L := (S.filter fun q => X c p < X c q).image (slope c b p)
  let R := (S.filter fun q => X c q < X c p).image (fun q => slope c b q p)
  obtain ⟨t, hl, hr⟩ := separator L R (by
    intro l hl r hr
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
    exact ha u hu p hp z hz hu' hz')
  refine ⟨t, ?_⟩
  intro q hq hn
  rcases lt_or_gt_of_ne (show X c q ≠ X c p from fun he => hn (ho hq hp he)) with h | h
  · exact (lt_slope h).mp (hr _ (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,h⟩,rfl⟩))
  · exact (slope_lt h).mp (hl _ (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,h⟩,rfl⟩))

theorem outside (h : ∀ q ∈ S, q ≠ p → ht c b t q < ht c b t p) :
    p ∉ convexHull ℝ (↑(S.erase p) : Set Pt) := by
  have hlin : IsLinearMap ℝ (ht c b t) := by
    constructor <;> intros <;> simp [ht, X] <;> ring
  have hs : (↑(S.erase p) : Set Pt) ⊆ {q | ht c b t q < ht c b t p} := by
    intro q hq
    exact h q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
  exact fun hp => lt_irrefl (ht c b t p) (convexHull_min hs (convex_halfSpace_lt hlin _) hp)

theorem Arc.convex (ha : Arc c b S) (ho : Ordered c S) : InConvexPosition S := by
  intro p hp
  obtain ⟨_,h⟩ := ha.support ho hp
  exact outside h

structure Ends (c : ℝ) (S : Points) (p r : Pt) : Prop where
  left : p ∈ S
  right : r ∈ S
  lo : ∀ q ∈ S, X c p ≤ X c q
  hi : ∀ q ∈ S, X c q ≤ X c r

theorem slope_neg (c b : ℝ) (p q : Pt) : slope c (-b) p q = -slope c b p q := by
  unfold slope
  ring

theorem Arc.below (ha : Arc c (-b) T) (he : Ends c T p r) (ho : Ordered c T)
    (hq : q ∈ T) (hp : q ≠ p) (hr : q ≠ r) (t : ℝ) :
    ht c b t q < ht c b t p ∨ ht c b t q < ht c b t r := by
  have h := (he.lo q hq).lt_of_ne (fun h => hp (ho hq he.left h.symm))
  have k := (he.hi q hq).lt_of_ne (fun h => hr (ho hq he.right h))
  have hs := ha p he.left q hq r he.right h k
  rw [slope_neg, slope_neg, neg_lt_neg_iff] at hs
  rw [← slope_lt h, ← lt_slope k]
  exact (lt_or_ge (slope c b p q) t).imp_right (fun ge => ge.trans_lt hs)

theorem Arc.outside_union (ha : Arc c b S) (hd : Arc c (-b) T) (he : Ends c S p r)
    (hf : Ends c T p r) (ho : Ordered c S) (ho' : Ordered c T) (hq : q ∈ S) :
    q ∉ convexHull ℝ (↑((S ∪ T).erase q) : Set Pt) := by
  obtain ⟨t, ht'⟩ := ha.support ho hq
  have hw : ∀ a ∈ S, ht c b t a ≤ ht c b t q := by
    intro a h
    rcases eq_or_ne a q with e|e
    · exact le_of_eq (congrArg _ e)
    · exact (ht' a h e).le
  apply outside (c := c) (b := b) (t := t)
  intro a h hn
  rcases Finset.mem_union.mp h with hs|ht
  · exact ht' a hs hn
  by_cases hp : a = p
  · exact ht' a (hp.symm ▸ he.left) hn
  by_cases hr : a = r
  · exact ht' a (hr.symm ▸ he.right) hn
  exact (hd.below hf ho' ht hp hr t).elim (fun h => h.trans_le (hw p he.left))
    (fun h => h.trans_le (hw r he.right))

theorem Arc.polygon (ha : Arc c b S) (hd : Arc c (-b) T) (he : Ends c S p r)
    (hf : Ends c T p r) (ho : Ordered c S) (ho' : Ordered c T) :
    InConvexPosition (S ∪ T) ∧ S.card + T.card ≤ (S ∪ T).card + 2 := by
  constructor
  · intro a h
    rcases Finset.mem_union.mp h with hs|ht
    · exact ha.outside_union hd he hf ho ho' hs
    rw [Finset.union_comm]
    exact hd.outside_union (by simpa using ha) hf he ho' ho ht
  have hi : S ∩ T ⊆ ({p,r} : Points) := by
    intro a h
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hne
    obtain ⟨t,hw⟩ := ha.support ho hs
    exact (hd.below hf ho' ht hne.1 hne.2 t).elim
      (fun h => (hw p he.left hne.1.symm).not_ge h.le)
      (fun h => (hw r he.right hne.2.symm).not_ge h.le)
  have hc : (S ∩ T).card ≤ 2 := (Finset.card_le_card hi).trans (by
    exact (Finset.card_insert_le _ _).trans (by simp))
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_left hc _

end ES
