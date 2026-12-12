module

public import ErdosSzekeresFourthRoot.Records

/-! A finite, point-set independent family of insertion rules. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {m d dx dy A U A' U' a H B L i j t : ℕ} {f g : ℕ → ℕ} {x y : Rank} {p : Pt}
    {S : Points} {c : ℝ}

structure Mask where
  pos : ℕ → ℕ
  neg : ℕ → ℕ

namespace Mask

def total (M : Mask) (t : ℕ) := M.pos t + M.neg t
def idx (M : Mask) (t : ℕ) := t - M.total t
def lift (M : Mask) (w : ℕ → ℕ) (t : ℕ) := w (M.idx t) + M.pos t

structure Legal (m dx dy : ℕ) (M : Mask) : Prop where
  plus : Monotone M.pos
  minus : Monotone M.neg
  stair : Stair M.total
  endP : M.pos m = dx
  endN : M.neg m = dy

def Fits (m d : ℕ) (M : Mask) := ∃ dx dy, dx + dy = d ∧ Legal m dx dy M

variable {M N : Mask}

theorem Legal.idx_eq (h : Legal m dx dy M) (i : ℕ) : M.idx i + M.total i = i := by
  apply Nat.sub_add_cancel
  have := h.stair.pace 0 i (Nat.zero_le _)
  rw [h.stair.start] at this
  omega

theorem Legal.idx_mono (h : Legal m dx dy M) : Monotone M.idx := by
  intro i j hij
  have := h.stair.pace i j hij
  unfold idx
  omega

theorem Legal.idx_le (h : Legal m dx dy M) (ht : t ≤ m) : M.idx t ≤ m - (dx + dy) := by
  have := h.idx_mono ht
  simpa only [idx,total,h.endP,h.endN] using this

theorem Legal.lift (h : Legal m dx dy M) (hw : Stair f) : Stair (M.lift f) := by
  have h0 := h.stair.start
  unfold total at h0
  constructor
  · have hh : M.pos 0 = 0 := by omega
    simp [Mask.lift,idx,hw.start,hh]
  · intro i j hij
    exact Nat.add_le_add (hw.mono (h.idx_mono hij)) (h.plus hij)
  intro i j hij
  have := hw.pace _ _ (h.idx_mono hij)
  have := h.minus hij
  have h1 := h.idx_eq i
  have h2 := h.idx_eq j
  unfold total at h1 h2
  unfold Mask.lift
  omega

def Same (m dx dy H B a : ℕ) (M N : Mask) :=
  SameTime m dx H B a M.pos N.pos ∧ SameTime m dy H B a M.neg N.neg

abbrev Record (m dx dy H : ℕ) := Code m dx H × Code m dy H
def pack (m dx dy H B a : ℕ) (M : Mask) : Record m dx dy H :=
  (tCode m dx H B a M.pos, tCode m dy H B a M.neg)

def decode (m dx dy H B a : ℕ) (r : Record m dx dy H) : Mask :=
  if h : ∃ M, Legal m dx dy M ∧ pack m dx dy H B a M = r then h.choose
  else ⟨fun _ => 0, fun _ => 0⟩

def menu (m dx dy H B a : ℕ) :=
  (((codes m dx H (m/B + 2) a ×ˢ codes m dy H (m/B + 2) a).image
    (decode m dx dy H B a))).filter (Legal m dx dy)

def family (m d H B a : ℕ) :=
  (range (d+1)).biUnion fun dx => menu m dx (d-dx) H B a

theorem family_fits (h : M ∈ family m d H B a) : Fits m d M := by
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp h
  exact ⟨i,d-i,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),(mem_filter.mp hm).2⟩

theorem choose_mask (hB : 0 < B) (h : Legal m dx dy M) (hd : dx + dy = d) (H a : ℕ) :
    ∃ N ∈ family m d H B a, Legal m dx dy N ∧ Same m dx dy H B a M N := by
  let r := pack m dx dy H B a M
  let N := decode m dx dy H B a r
  have hn : Legal m dx dy N ∧ pack m dx dy H B a N = r := by
    have hex : ∃ N, Legal m dx dy N ∧ pack m dx dy H B a N = r := ⟨M,h,rfl⟩
    unfold N decode
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨N,?_,hn.1,tCode_agree h.plus hn.1.plus (congrArg Prod.fst hn.2.symm),
    tCode_agree h.minus hn.1.minus (congrArg Prod.snd hn.2.symm)⟩
  apply mem_biUnion.mpr
  refine ⟨dx,mem_range.mpr (by omega),?_⟩
  rw [show d - dx = dy by omega]
  exact mem_filter.mpr ⟨mem_image.mpr ⟨r,mem_product.mpr ⟨tCode_mem hB h.plus h.endP,
    tCode_mem hB h.minus h.endN⟩,rfl⟩,hn.1⟩

theorem div_sum (i j k : ℕ) : i/k + j/k ≤ (i+j)/k := by
  by_cases hk : k = 0
  · simp [hk]
  rw [Nat.le_div_iff_mul_le (by omega),add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem family_card (m d H B a : ℕ) :
    (family m d H B a).card ≤ (d+1) * ((m+1)^(d/H) * 2^(2*(m/B+2) + d/a)) := by
  apply card_biUnion_le.trans
  have he : (d+1) * ((m+1)^(d/H) * 2^(2*(m/B+2) + d/a)) =
      ∑ _i ∈ range (d+1), (m+1)^(d/H) * 2^(2*(m/B+2) + d/a) := by simp
  rw [he]
  apply sum_le_sum
  intro i hi
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_product,codes_card,codes_card,mul_mul_mul_comm,← pow_add,← pow_add]
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hh := div_sum i (d-i) H
  have ha := div_sum i (d-i) a
  rw [Nat.add_sub_of_le hi'] at hh ha
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hh)
    (Nat.pow_le_pow_right (by omega) (by omega))

end Mask

def eraseSteps (U dy : ℕ) (x y : Rank) (p : Pt) (f g : ℕ → ℕ) : Mask :=
  ⟨fun i => f (path U x y p i), fun i => dy - g (coPath U x y p i)⟩

theorem path_zero (U : ℕ) (x y : Rank) (p : Pt) : path U x y p 0 = 0 :=
  Nat.eq_zero_of_le_zero (path_le _ _ _ _ _)

theorem co_zero (U : ℕ) (x y : Rank) (p : Pt) : coPath U x y p 0 = U := by
  simp [coPath,path_zero]

theorem path_last (h : Labels c S A U x y) (hp : p ∈ S) :
    path U x y p (A+U) = A ∧ coPath U x y p (A+U) = 0 := by
  have := path_end h hp le_rfl
  have := path_eqn U x y p (A+U)
  omega

theorem co_anti (U : ℕ) (x y : Rank) (p : Pt) : Antitone (coPath U x y p) := by
  intro i j h
  have := path_steps U x y p h
  unfold coPath
  omega

theorem co_le (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) : coPath U x y p i ≤ U :=
  (co_anti U x y p (Nat.zero_le i)).trans_eq (co_zero _ _ _ _)

theorem erase_legal (h : Labels c S A U x y) (hp : p ∈ S)
    (hf : Stair f) (hg : Stair g) (hf' : f A = dx) (hg' : g U = dy) :
    Mask.Legal (A+U) dx dy (eraseSteps U dy x y p f g) := by
  obtain ⟨he,he'⟩ := path_last h hp
  constructor
  · intro i j hij
    exact hf.mono (path_steps U x y p hij).1
  · intro i j hij
    exact Nat.sub_le_sub_left (hg.mono (co_anti U x y p hij)) _
  · constructor
    · simp [eraseSteps,Mask.total,path_zero,co_zero,hf.start,hg']
    · intro i j hij
      exact Nat.add_le_add (hf.mono (path_steps U x y p hij).1)
        (Nat.sub_le_sub_left (hg.mono (co_anti U x y p hij)) _)
    intro i j hij
    have := hf.pace _ _ (path_steps U x y p hij).1
    have := hg.pace _ _ (co_anti U x y p hij)
    have := path_eqn U x y p i
    have := path_eqn U x y p j
    have := hg.mono (co_le U x y p i)
    have := hg.mono (co_le U x y p j)
    simp only [Mask.total,eraseSteps]
    omega
  · exact (congrArg f he).trans hf'
  simp [eraseSteps,he',hg.start]

end ES
