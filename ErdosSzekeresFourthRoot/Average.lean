module

public import ErdosSzekeresFourthRoot.Partition

/-!
# Averaging over partition records

We sum one finite random coordinate at a time. This permits induction on the
set of nodes, with a different point set in every fiber of a partition.
-/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {α : Type} {I : Finset α} {fee : α → ℝ} {ok : α → Walk → Prop}
    {Q : Constraint} {m h l : ℕ} {u : Node} {P : Points} {x : Pt → Walk}
    {err : α → Node → ℕ} {ref : α → Signal}

def term (ok : Walk → Prop) (Q : Constraint) (r : ℝ) :=
  if ∃ w, ok w ∧ Q w then r else 0

def bill (I : Finset α) (ok : α → Walk → Prop) (fee : α → ℝ) (Q : Constraint) :=
  ∑ i ∈ I, term (ok i) Q (fee i)

theorem term_nn {ok : Walk → Prop} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ term ok Q r := by
  unfold term
  split <;> simp [hr]

theorem bill_nn (hf : ∀ i ∈ I, 0 ≤ fee i) : 0 ≤ bill I ok fee Q :=
  sum_nonneg (fun i hi => term_nn (hf i hi))

def same (m h : ℕ) (T : Finset Node) (P : Points) (x : Pt → Walk) :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ z ∈ T, Match h z.1 (Node.left h z) (height m (x p)) (height m (x q))

def Trust (m h : ℕ) (T : Finset Node) (I : Finset α) (ok : α → Walk → Prop)
    (err : α → Node → ℕ) (ref : α → Signal) (l : ℕ) :=
  ∀ i ∈ I, ∀ u ∈ T, 4*err i u + 2 ≤ 2^l ∧
    ∀ w, ok i w → OnNode h (err i u) u (ref i) (height m w)

theorem fiber_cost {r : ℝ} {ok : Walk → Prop} {D : ℕ} {v : Signal}
    (hr : 0 ≤ r) (hh : 0 < h) (hl : 4*D+2 ≤ 2^l)
    (ht : ∀ w, ok w → OnNode h D u v (height m w))
    (F : ℕ → Finset (Option ℤ)) :
    ∑ z ∈ range h, ∑ b ∈ F z, term ok (fun w => Q w ∧ tag h z u (height m w) = b) r ≤
      h * term ok Q (r * factor h l D u v) := by
  by_cases he : ∃ w, ok w ∧ Q w
  · rw [term,ite_eq_left he]
    calc
      _ ≤ ∑ z ∈ range h, (menuAt h z D u v).card * r := by
        apply sum_le_sum
        intro z _
        let M := menuAt h z D u v
        calc
          _ ≤ ∑ b ∈ F z, if b ∈ M then r else 0 := by
            apply sum_le_sum
            intro b _
            unfold term
            split
            · rename_i h'
              obtain ⟨w,hw,_,rfl⟩ := h'
              rw [ite_eq_left (show tag h z u (height m w) ∈ M from menu_mem hh (ht w hw))]
            split <;> simp [hr]
          _ ≤ _ := by
            rw [sum_ite_mem,sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
              (card_le_card inter_subset_right)) hr
      _ ≤ _ := by
        rw [← sum_mul, mul_left_comm (h:ℝ) r, mul_comm r]
        exact mul_le_mul_of_nonneg_right (average_cost hh hl) hr
  have hn (z : ℕ) (b : Option ℤ) :
      ¬∃ w, ok w ∧ (Q w ∧ tag h z u (height m w) = b) := by
    rintro ⟨w,h1,h2,_⟩
    exact he ⟨w,h1,h2⟩
  simp [term,he,hn]

theorem average_one (hh : 0 < h) (hf : ∀ i ∈ I, 0 ≤ fee i)
    (ht : ∀ i ∈ I, 4*err i u + 2 ≤ 2^l ∧
      ∀ w, ok i w → OnNode h (err i u) u (ref i) (height m w))
    (hcount : ∀ z < h, ∀ b : Option ℤ,
      ((P.filter fun p => tag h z u (height m (x p)) = b).card : ℝ) ≤
      bill I ok fee (fun w => Q w ∧ tag h z u (height m w) = b)) :
    (P.card : ℝ) ≤ bill I ok (fun i => fee i * factor h l (err i u) u (ref i)) Q := by
  let F := fun z => P.image fun p => tag h z u (height m (x p))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < h by positivity)
  have he (z : ℕ) : (P.card : ℝ) = ∑ b ∈ F z,
      ((P.filter fun p => tag h z u (height m (x p)) = b).card : ℝ) := by
    have hc := sum_card_fiberwise_eq_card_filter P (F z) (fun p => tag h z u (height m (x p)))
    rw [filter_true_of_mem (fun p hp => mem_image_of_mem _ hp)] at hc
    exact_mod_cast hc.symm
  have h0 : (h:ℝ)*P.card = ∑ _z ∈ range h, (P.card : ℝ) := by simp
  rw [h0]
  calc
    _ ≤ ∑ z ∈ range h, ∑ i ∈ I, ∑ b ∈ F z,
        term (ok i) (fun w => Q w ∧ tag h z u (height m w) = b) (fee i) := by
      apply sum_le_sum
      intro z hz
      rw [he z,sum_comm]
      exact sum_le_sum (fun b _ => hcount z (mem_range.mp hz) b)
    _ ≤ _ := by
      rw [sum_comm,bill,mul_sum]
      exact sum_le_sum (fun i hi => fiber_cost (hf i hi) hh (ht i hi).1 (ht i hi).2 F)

theorem average_nodes (T : Finset Node) (hh : 0 < h) (hf : ∀ i ∈ I, 0 ≤ fee i)
    (ht : Trust m h T I ok err ref l)
    (hcount : ∀ S ⊆ P, ∀ Q : Constraint, (∀ p ∈ S, Q (x p)) → same m h T S x →
      (S.card : ℝ) ≤ bill I ok fee Q)
    (hq : ∀ p ∈ P, Q (x p)) :
    (P.card : ℝ) ≤ bill I ok (fun i => fee i * ∏ u ∈ T, factor h l (err i u) u (ref i)) Q := by
  induction T using Finset.induction_on generalizing fee with
  | empty =>
    simp only [prod_empty,mul_one]
    exact hcount P Subset.rfl Q hq (by simp [same])
  | @insert u T hu ih =>
    simp only [prod_insert hu,← mul_assoc]
    refine ih (fun i hi => mul_nonneg (hf i hi) (zero_le_one.trans (factor_one _ _ _ _ _)))
      (fun i hi v hv => ht i hi v (mem_insert_of_mem hv)) ?_
    intro S hs Q hq' hsame
    refine average_one (x := x) hh hf (fun i hi => ht i hi u (mem_insert_self _ _)) ?_
    intro z hz b
    apply hcount _ ((filter_subset _ _).trans hs)
    · intro p hp
      exact ⟨hq' _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    intro p hp q hq v hv
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    rcases mem_insert.mp hv with rfl|hv
    · exact tag_match hh hz (hp'.trans hq'.symm)
    exact hsame p hp q hq v hv

end ES
