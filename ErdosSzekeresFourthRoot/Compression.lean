module

public import ErdosSzekeresFourthRoot.Mask

/-! A compression step and its two error bounds, measured in positive steps. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {m d dx dy A U A' U' a H B L i j t D : ℕ} {f g : ℕ → ℕ} {x y : Rank} {p : Pt}
    {S Y : Points} {c : ℝ} {M : Mask} {C E : Finset ℕ}

def Regular (m B : ℕ) (w : ℕ → ℕ) :=
  ∀ i j, i + 5 * B ≤ j → j ≤ m → w i + B ≤ w j ∧ w j + i + B ≤ w i + j

def Near (m H B a : ℕ) (M : Mask) (w v : ℕ → ℕ) :=
  ∀ t ≤ m, Close (3*H) (w t) (M.lift v t) ∧
  (Regular m B w → ∃ i j, i ≤ t ∧ t ≤ j ∧ j ≤ m ∧ t ≤ i + 6*B ∧ j ≤ t + 6*B ∧
    Close (2*a + (M.total j - M.total i)) (w t) (M.lift v t))

structure Setup (c : ℝ) (Y S : Points) (x y : Rank) (A U A' U' dx dy H B a : ℕ)
    (C E : Finset ℕ) : Prop where
  ord : Ordered c Y
  gen : InGeneralPosition Y
  lab : Labels c Y A U x y
  cap : Capacity c 1 Y A'
  cup : Capacity c (-1) Y U'
  dropX : A' + dx = A
  dropY : U' + dy = U
  pos : 0 < a
  le : a ≤ H
  step : 0 < B
  sub : S ⊆ Y
  gridX : ∀ p ∈ S, C = checkpoints A dx H B (best c 1 Y x) p
  gridY : ∀ p ∈ S, E = checkpoints U dy H B (best c (-1) Y y) p
  agreeX : Agree C dx a (best c 1 Y x) S
  agreeY : Agree E dy a (best c (-1) Y y) S

def removal (c : ℝ) (Y : Points) (x y : Rank) (U dx dy : ℕ) (C E : Finset ℕ) (p : Pt) :=
  eraseSteps U dy x y p (curve C dx (best c 1 Y x) p) (curve E dy (best c (-1) Y y) p)

namespace Setup
variable (h : Setup c Y S x y A U A' U' dx dy H B a C E)
include h

theorem legal (hp : p ∈ S) :
    Mask.Legal (A+U) dx dy (removal c Y x y U dx dy C E p) := by
  apply erase_legal h.lab (h.sub hp) (curve_stair _ _ _ _) (curve_stair _ _ _ _)
  · apply curve_end (best_control h.ord h.lab.cap h.cap) (h.sub hp) _ h.dropX
    rw [h.gridX p hp]
    exact mem_union_left _ (mem_insert_self _ _)
  apply curve_end (best_control h.ord h.lab.cup h.cup) (h.sub hp) _ h.dropY
  rw [h.gridY p hp]
  exact mem_union_left _ (mem_insert_self _ _)

theorem labels :
    Labels c S A' U' (rebuild c 1 Y S x C dx a) (rebuild c (-1) Y S y E dy a) :=
  ⟨rebuild_valid h.ord h.gen one_ne_zero h.lab.cap h.cap h.dropX h.pos h.sub h.agreeX,
    rebuild_valid h.ord h.gen (by norm_num) h.lab.cup h.cup h.dropY h.pos h.sub h.agreeY⟩

theorem compare (hp : p ∈ S) (hm : Mask.Legal (A+U) dx dy M) (ht : t ≤ A+U)
    (hx : Accuracy C dx a (best c 1 Y x) p (path U x y p t) (M.pos t) D)
    (hy : Accuracy E dy a (best c (-1) Y y) p (coPath U x y p t) (dy - M.neg t) D) :
    Close D (path U x y p t) (M.lift (path U' (rebuild c 1 Y S x C dx a)
      (rebuild c (-1) Y S y E dy a) p) t) := by
  obtain ⟨htx,h1⟩ := hx.tracks h.ord h.gen one_ne_zero h.lab.cap h.cap h.pos h.sub h.agreeX hp
  obtain ⟨hty,h2⟩ := hy.tracks h.ord h.gen (by norm_num) h.lab.cup h.cup h.pos h.sub h.agreeY hp
  apply compare_paths h.lab (h.sub hp) h.labels hp _ htx hty h1 h2
  have he := hm.idx_eq t
  unfold Mask.total at he
  have := (hm.minus ht).trans_eq hm.endN
  have := h.dropY
  omega

theorem near (hp : p ∈ S) (hm : Mask.Legal (A+U) dx dy M)
    (hs : Mask.Same (A+U) dx dy H B a (removal c Y x y U dx dy C E p) M) :
    Near (A+U) H B a M (path U x y p) (path U' (rebuild c 1 Y S x C dx a)
      (rebuild c (-1) Y S y E dy a) p) := by
  intro t ht
  have hp' := h.sub hp
  have hH := h.pos.trans_le h.le
  have kx := best_control h.ord h.lab.cap h.cap
  have ky := best_control h.ord h.lab.cup h.cup
  have hl := h.legal hp
  let G := curve E dy (best c (-1) Y y) p
  have hg (i : ℕ) : G (coPath U x y p i) ≤ dy := by
    have hu : U ∈ E := by rw [h.gridY _ hp]; exact mem_union_left _ (mem_insert_self _ _)
    exact ((curve_stair E dy _ p).mono (co_le U x y p i)).trans_eq (curve_end ky hp' hu h.dropY)
  have hn {i D : ℕ} (hi : i ≤ A+U)
      (hh : Close D ((removal c Y x y U dx dy C E p).neg i) (M.neg i)) :
      Close D (G (coPath U x y p i)) (dy - M.neg i) := by
    have := hg i
    have := (hm.minus hi).trans_eq hm.endN
    change Close D (dy - G (coPath U x y p i)) _ at hh
    unfold Close at *
    omega
  constructor
  · apply h.compare hp hm ht
    · exact accuracy_uniform kx hp' hH h.step h.pos h.le (h.gridX _ hp) (path_end h.lab hp' ht)
        (hs.1.uniform hl.plus hm.plus hl.endP hm.endP hH ht)
    exact accuracy_uniform ky hp' hH h.step h.pos h.le (h.gridY _ hp) (co_le U x y p t)
      (hn ht (hs.2.uniform hl.minus hm.minus hl.endN hm.endN hH ht))
  intro hr
  obtain ⟨i,hi,j,hj,hit,htj,hj',hu,hv,hl',hr'⟩ := window h.step ht
  have hz : (path U x y p i = 0 ∨ path U x y p i + B ≤ path U x y p t) ∧
      (coPath U x y p i = U ∨ coPath U x y p t + B ≤ coPath U x y p i) := by
    rcases hl' with rfl|hle
    · exact ⟨Or.inl (path_zero _ _ _ _),Or.inl (co_zero _ _ _ _)⟩
    obtain ⟨h1,h2⟩ := hr i t hle ht
    have := path_eqn U x y p i
    have := path_eqn U x y p t
    omega
  have hw : (path U x y p j = A ∨ path U x y p t + B ≤ path U x y p j) ∧
      (coPath U x y p j = 0 ∨ coPath U x y p j + B ≤ coPath U x y p t) := by
    rcases hr' with rfl|hle
    · exact ⟨Or.inl (path_last h.lab hp').1,Or.inl (path_last h.lab hp').2⟩
    obtain ⟨h1,h2⟩ := hr t j hle hj'
    have := path_eqn U x y p t
    have := path_eqn U x y p j
    omega
  have hp1 := hm.plus hit
  have hp2 := hm.plus htj
  have hn1 := hm.minus hit
  have hn2 := hm.minus htj
  refine ⟨i,j,hit,htj,hj',hu,hv,h.compare hp hm ht ?_ ?_⟩
  · exact accuracy_local kx hp' hH h.step h.pos (h.gridX _ hp) (path_end h.lab hp' ht)
      hz.1 hw.1 (hs.1.mesh h.pos hi) (hs.1.mesh h.pos hj) hp1 hp2 (by unfold Mask.total; omega)
  exact accuracy_local ky hp' hH h.step h.pos (h.gridY _ hp) (co_le U x y p t)
    hw.2 hz.2 (hn (show j ≤ A + U from hj') (hs.2.mesh h.pos hj))
    (hn (hit.trans ht) (hs.2.mesh h.pos hi)) (by omega) (by omega) (by unfold Mask.total; omega)

end Setup
end ES
