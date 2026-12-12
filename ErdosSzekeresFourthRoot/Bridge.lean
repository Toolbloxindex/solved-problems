module

public import ErdosSzekeresFourthRoot.Words

/-! A supporting bridge and the two pieces retained by the join. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
variable {c b t : ℝ} {S T P : Points} {p q r : Pt}

def Before (c : ℝ) (S T : Points) : Prop :=
  ∀ p ∈ S, ∀ q ∈ T, X c p < X c q

theorem Before.mono {L R : Points} (h : Before c L R) (hs : S ⊆ L) (ht : T ⊆ R) :
    Before c S T := fun p hp q hq => h p (hs hp) q (ht hq)

theorem Before.disjoint (h : Before c S T) : Disjoint S T :=
  disjoint_left.mpr fun p hp hq => (h p hp p hq).false

structure Bridge (c b : ℝ) (S T : Points) (p q : Pt) : Prop where
  left : p ∈ S
  right : q ∈ T
  aboveL : ∀ a ∈ S, a ≠ p → ht c b (slope c b p q) a < ht c b (slope c b p q) p
  aboveR : ∀ a ∈ T, a ≠ q → ht c b (slope c b p q) a < ht c b (slope c b p q) q

private theorem ht_ne (hg : InGeneralPosition P) (hb : b ≠ 0)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (h : X c p < X c q) (hrp : r ≠ p) (hrq : r ≠ q) :
    ht c b (slope c b p q) r ≠ ht c b (slope c b p q) p := by
  intro he
  apply hg p hp q hq r hr (ne_of_apply_ne _ h.ne) hrp.symm hrq.symm
  have hn := (sub_pos.mpr h).ne'
  unfold ht slope at he
  field_simp at he
  unfold Collinear3
  unfold X at he
  linear_combination he

theorem bridge (hg : InGeneralPosition P) (hb : b ≠ 0) (hs : S ⊆ P) (hts : T ⊆ P)
    (hn : S.Nonempty) (hm : T.Nonempty) (h : Before c S T) :
    ∃ p q, Bridge c b S T p q := by
  choose f hf hmax using fun z : Pt => T.exists_max_image (slope c b z) hm
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image (fun z => slope c b z (f z)) hn
  let q := f p
  have hq : q ∈ T := hf p
  let t := slope c b p q
  have hpq := h p hp q hq
  have hr : ∀ z ∈ T, ht c b t z ≤ ht c b t p := by
    intro z hz
    exact not_lt.mp (fun hl => (hmax p z hz).not_gt ((lt_slope (h p hp z hz)).mpr hl))
  refine ⟨p,q,hp,hq,?_,?_⟩
  · intro z hz hn
    have hu : ht c b t z ≤ ht c b t (f z) := by
      exact not_lt.mp (fun hl => (hmin z hz).not_gt ((slope_lt (h z hz _ (hf z))).mpr hl))
    exact (hu.trans (hr _ (hf z))).lt_of_ne (ht_ne hg hb (hs hp) (hts hq) (hs hz) hpq hn
      (ne_of_apply_ne _ (h z hz q hq).ne))
  · intro z hz hn
    rw [← ht_eq b hpq]
    exact (hr z hz).lt_of_ne (ht_ne hg hb (hs hp) (hts hq) (hts hz) hpq
      (ne_of_apply_ne _ (h p hp z hz).ne.symm) hn)

def pre (c : ℝ) (S : Points) (p : Pt) := S.filter fun z => X c z ≤ X c p
def post (c : ℝ) (S : Points) (p : Pt) := S.filter fun z => X c p ≤ X c z

theorem pre_sub (c : ℝ) (S : Points) (p : Pt) : pre c S p ⊆ S := filter_subset _ _
theorem post_sub (c : ℝ) (S : Points) (p : Pt) : post c S p ⊆ S := filter_subset _ _

theorem split_card (ho : Ordered c S) (hp : p ∈ S) :
    (pre c S p).card + (post c S p).card = S.card + 1 := by
  have hu : pre c S p ∪ post c S p = S := by
    ext z
    simp only [pre,post,mem_union,mem_filter]
    grind [le_total]
  have hi : pre c S p ∩ post c S p = {p} := by
    ext z
    rw [pre,post,mem_inter,mem_filter,mem_filter,mem_singleton]
    exact ⟨fun h => ho h.1.1 hp (le_antisymm h.1.2 h.2.2),
      by rintro rfl; exact ⟨⟨hp,le_rfl⟩,hp,le_rfl⟩⟩
  rw [← card_union_add_card_inter, hu, hi, card_singleton]

theorem Bridge.join (h : Bridge c b S T p q) (ho : Ordered c S) (ho' : Ordered c T)
    (hs : Arc c b S) (hts : Arc c b T) (hST : Before c S T) :
    Arc c b (pre c S p ∪ post c T q) := by
  let t := slope c b p q
  have hpq := hST p h.left q h.right
  have hl : ∀ a ∈ pre c S p, ∀ z ∈ pre c S p, X c a < X c z → t < slope c b a z := by
    intro a ha z hz haz
    obtain ⟨hz,hzp⟩ := mem_filter.mp hz
    by_cases he : z = p
    · subst z
      exact (lt_slope haz).mpr (h.aboveL a (pre_sub _ _ _ ha) (ne_of_apply_ne _ haz.ne))
    have hx := hzp.lt_of_ne (fun e => he (ho hz h.left e))
    exact ((lt_slope hx).mpr (h.aboveL z hz he)).trans
      (hs a (pre_sub _ _ _ ha) z hz p h.left haz hx)
  have hr : ∀ a ∈ post c T q, ∀ z ∈ post c T q, X c a < X c z → slope c b a z < t := by
    intro a ha z hz haz
    obtain ⟨ha,hqa⟩ := mem_filter.mp ha
    by_cases he : a = q
    · subst a
      exact (slope_lt haz).mpr (h.aboveR z (post_sub _ _ _ hz) (ne_of_apply_ne _ haz.ne.symm))
    have hx := hqa.lt_of_ne (fun e => he (ho' ha h.right e.symm))
    exact (hts q h.right a ha z (post_sub _ _ _ hz) hx haz).trans
      ((slope_lt hx).mpr (h.aboveR a ha he))
  intro a ha d hd z hz had hdz
  rcases mem_union.mp hd with hd|hd
  · have ha' := (mem_union.mp ha).resolve_right (fun h' =>
      (hST d (pre_sub _ _ _ hd) a (post_sub _ _ _ h')).not_ge had.le)
    rcases mem_union.mp hz with hz|hz
    · exact hs a (pre_sub _ _ _ ha') d (pre_sub _ _ _ hd) z (pre_sub _ _ _ hz) had hdz
    have hlt := hl a ha' d hd had
    have hdp : ht c b (slope c b a d) p ≤ ht c b (slope c b a d) d := by
      rcases (mem_filter.mp hd).2.lt_or_eq with hx|hx
      · exact ((slope_lt hx).mp (hs a (pre_sub _ _ _ ha') d (pre_sub _ _ _ hd)
          p h.left had hx)).le
      rw [ho (pre_sub _ _ _ hd) h.left hx]
    have hsq : ht c b (slope c b a d) z ≤ ht c b (slope c b a d) q := by
      rcases (mem_filter.mp hz).2.lt_or_eq with hx|hx
      · exact ((slope_lt hx).mp ((hr q (mem_filter.mpr ⟨h.right,le_rfl⟩) z hz hx).trans hlt)).le
      rw [ho' h.right (post_sub _ _ _ hz) hx]
    exact (slope_lt hdz).mpr (hsq.trans_lt (((slope_lt hpq).mp hlt).trans_le hdp))
  · have hz' := (mem_union.mp hz).resolve_left (fun h' =>
      (hST z (pre_sub _ _ _ h') d (post_sub _ _ _ hd)).not_ge hdz.le)
    rcases mem_union.mp ha with ha|ha
    · have hlt := hr d hd z hz' hdz
      have hap : ht c b (slope c b d z) a ≤ ht c b (slope c b d z) p := by
        rcases (mem_filter.mp ha).2.lt_or_eq with hx|hx
        · exact ((lt_slope hx).mp (hlt.trans (hl a ha p (mem_filter.mpr ⟨h.left,le_rfl⟩) hx))).le
        rw [ho (pre_sub _ _ _ ha) h.left hx]
      have hqd : ht c b (slope c b d z) q ≤ ht c b (slope c b d z) d := by
        rcases (mem_filter.mp hd).2.lt_or_eq with hx|hx
        · exact ((lt_slope hx).mp (hts q h.right d (post_sub _ _ _ hd) z
            (post_sub _ _ _ hz') hx hdz)).le
        rw [ho' h.right (post_sub _ _ _ hd) hx]
      exact (lt_slope had).mpr (hap.trans_lt (((lt_slope hpq).mp hlt).trans_le hqd))
    exact hts a (post_sub _ _ _ ha) d (post_sub _ _ _ hd) z (post_sub _ _ _ hz') had hdz

end ES
