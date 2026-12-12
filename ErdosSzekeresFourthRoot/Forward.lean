module

public import ErdosSzekeresFourthRoot.Compression

/-! Counting inside one partition class. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

abbrev Walk := ℕ → ℕ
abbrev Constraint := Walk → Prop

variable {m d dx dy A U A' U' a H B W χ : ℕ} {x y : Rank} {p : Pt}
    {S Y P : Points} {c : ℝ} {M : Mask} {C E : Finset ℕ} {Q : Constraint}

theorem general_sub (hg : InGeneralPosition P) (hs : S ⊆ P) : InGeneralPosition S :=
  fun p hp q hq r hr => hg p (hs hp) q (hs hq) r (hs hr)

theorem Limited.sub (hm : Limited P χ) (hs : S ⊆ P) : Limited S χ :=
  fun T ht => hm T (ht.trans hs)

theorem Labels.sub (hv : Labels c P A U x y) (hs : S ⊆ P) : Labels c S A U x y :=
  ⟨hv.cap.mono hs, hv.cup.mono hs⟩

def Counts (χ m : ℕ) (Q : Constraint) (R : ℝ) :=
  ∀ (c : ℝ) (P : Points) (A U : ℕ) (x y : Rank),
    Ordered c P → InGeneralPosition P → Limited P χ → Labels c P A U x y →
    A + U = m → (∀ p ∈ P, Q (path U x y p)) → (P.card : ℝ) ≤ R

def previous (Q : Constraint) (m H B a : ℕ) (M : Mask) : Constraint :=
  fun v => ∃ w, Q w ∧ Stair w ∧ Near m H B a M w v

theorem path_stair (U : ℕ) (x y : Rank) (p : Pt) : Stair (path U x y p) :=
  ⟨path_zero _ _ _ _,fun _ _ h => (path_steps U x y p h).1,
    fun _ _ h => (path_steps U x y p h).2⟩

theorem setup_count (h : Setup c Y S x y A U A' U' dx dy H B a C E)
    (hm : Limited Y χ) (hd : dx+dy=d) (hq : ∀ p ∈ S, Q (path U x y p))
    {R : Mask → ℝ} (hr : ∀ M ∈ Mask.family (A+U) d H B a,
      Counts χ (A+U-d) (previous Q (A+U) H B a M) (R M)) :
    (S.card : ℝ) ≤ ∑ M ∈ Mask.family (A+U) d H B a, R M := by
  let F := Mask.family (A+U) d H B a
  let J := fun p M => M ∈ F ∧ Mask.Legal (A+U) dx dy M ∧
    Mask.Same (A+U) dx dy H B a (removal c Y x y U dx dy C E p) M
  have hex : ∀ p ∈ S, ∃ M, J p M := fun p hp => Mask.choose_mask h.step (h.legal hp) hd H a
  let f := fun p => if h : p ∈ S then (hex p h).choose else (⟨fun _ => 0,fun _ => 0⟩ : Mask)
  have hf : ∀ p ∈ S, J p (f p) := by
    intro p hp
    unfold f
    rw [dite_eq_left hp]
    exact (hex p hp).choose_spec
  have he : S.card = ∑ M ∈ F, (S.filter fun p => f p = M).card := by
    have hc := sum_card_fiberwise_eq_card_filter S F f
    rw [filter_true_of_mem (fun p hp => (hf p hp).1)] at hc
    exact hc.symm
  rw [he,Nat.cast_sum]
  apply sum_le_sum
  intro M hM
  let T := S.filter fun p => f p = M
  have ht : T ⊆ S := filter_subset _ _
  have hs := ht.trans h.sub
  have hx := h.dropX
  have hy := h.dropY
  apply hr M hM c T A' U' _ _ (h.ord.mono hs) (general_sub h.gen hs) (hm.sub hs)
    (h.labels.sub ht) (by omega)
  intro p hp
  have hj := hf p (ht hp)
  rw [(mem_filter.mp hp).2] at hj
  exact ⟨_,hq p (ht hp),path_stair _ _ _ _,h.near (ht hp) hj.2.1 hj.2.2⟩

def rankCost (m d H B a : ℕ) : ℕ := (m+1)^(d/H) * 2^(m/B + 4 + d/H + d/a)

theorem rankCost_bound (hd : dx+dy=d) :
    (codes A dx H (A/B + 2 + dx/H) a ×ˢ codes U dy H (U/B + 2 + dy/H) a).card ≤
      rankCost (A+U) d H B a := by
  rw [card_product,codes_card,codes_card,mul_mul_mul_comm,← pow_add]
  have h1 := Mask.div_sum A U B
  have h2 := Mask.div_sum dx dy H
  have h3 := Mask.div_sum dx dy a
  rw [hd] at h2 h3
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ ≤ (A+U+1)^(dx/H) * (A+U+1)^(dy/H) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) h2

theorem compress_count (ho : Ordered c Y) (hg : InGeneralPosition Y) (hm : Limited Y χ)
    (hv : Labels c Y A U x y) (hy : Reduced c A U d Y)
    (ha : 0 < a) (ha' : a ≤ H) (hB : 0 < B) (hq : ∀ p ∈ Y, Q (path U x y p))
    {R : Mask → ℝ} (hr0 : ∀ M ∈ Mask.family (A+U) d H B a, 0 ≤ R M)
    (hr : ∀ M ∈ Mask.family (A+U) d H B a, Counts χ (A+U-d) (previous Q (A+U) H B a M) (R M)) :
    (Y.card : ℝ) ≤ rankCost (A+U) d H B a * ∑ M ∈ Mask.family (A+U) d H B a, R M := by
  obtain ⟨A',U',hx,hy,hd,h1,h2⟩ := hy
  let dx := A-A'
  let dy := U-U'
  have he : dx+dy=d := by unfold dx dy; omega
  let f := fun p => (rCode A dx H B a (best c 1 Y x) p, rCode U dy H B a (best c (-1) Y y) p)
  let F := codes A dx H (A/B + 2 + dx/H) a ×ˢ codes U dy H (U/B + 2 + dy/H) a
  have hf : ∀ p ∈ Y, f p ∈ F := fun _ _ =>
    mem_product.mpr ⟨rCode_mem _ _ _ _ _ _ _,rCode_mem _ _ _ _ _ _ _⟩
  have hn := sum_nonneg hr0
  by_cases hn' : Y.Nonempty
  · obtain ⟨q,hq'⟩ := hn'
    obtain ⟨r,_,hs⟩ := largest f hf ⟨_,hf q hq'⟩
    let T := Y.filter fun p => f p = r
    have ht : T ⊆ Y := filter_subset _ _
    have ht' : T.Nonempty := by
      by_contra ht0
      change Y.card ≤ F.card * T.card at hs
      rw [not_nonempty_iff_eq_empty.mp ht0, card_empty, mul_zero] at hs
      exact (card_pos.mpr ⟨q,hq'⟩).not_ge hs
    obtain ⟨p,hp⟩ := ht'
    have hcode : ∀ p ∈ T, ∀ q ∈ T, f p = f q :=
      fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    have hc : ∀ q ∈ T, checkpoints A dx H B (best c 1 Y x) p =
        checkpoints A dx H B (best c 1 Y x) q :=
      fun q h => rCode_check (congrArg Prod.fst (hcode p hp q h))
    have hg' : ∀ q ∈ T, checkpoints U dy H B (best c (-1) Y y) p =
        checkpoints U dy H B (best c (-1) Y y) q :=
      fun q h => rCode_check (congrArg Prod.snd (hcode p hp q h))
    have hh : Setup c Y T x y A U A' U' dx dy H B a
        (checkpoints A dx H B (best c 1 Y x) p) (checkpoints U dy H B (best c (-1) Y y) p) :=
      ⟨ho,hg,hv,h1,h2,Nat.add_sub_of_le hx,Nat.add_sub_of_le hy,ha,ha',hB,ht,hc,hg',
        rCode_agree (fun p hp q hq => congrArg Prod.fst (hcode p hp q hq)) hc,
        rCode_agree (fun p hp q hq => congrArg Prod.snd (hcode p hp q hq)) hg'⟩
    have hw := setup_count hh hm he (fun p e => hq p (ht e)) hr
    calc
      _ ≤ (F.card : ℝ) * T.card := by exact_mod_cast hs
      _ ≤ _ := mul_le_mul (Nat.cast_le.mpr (rankCost_bound he)) hw (by positivity) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hn',card_empty,Nat.cast_zero]
  exact mul_nonneg (by positivity) hn

theorem class_count (ho : Ordered c P) (hg : InGeneralPosition P) (hm : Limited P χ)
    (hv : Labels c P A U x y) (hw : Narrow c P x y W) (hd : d ≤ A+U)
    (ht : χ + A + U + 2 * W ≤ 2 * (A+U-d) + 5)
    (ha : 0 < a) (ha' : a ≤ H) (hB : 0 < B) (hq : ∀ p ∈ P, Q (path U x y p))
    {R : Mask → ℝ} (hr0 : ∀ M ∈ Mask.family (A+U) d H B a, 0 ≤ R M)
    (hr : ∀ M ∈ Mask.family (A+U) d H B a, Counts χ (A+U-d) (previous Q (A+U) H B a M) (R M)) :
    (P.card : ℝ) ≤ (3 * ((d : ℝ)+1) * rankCost (A+U) d H B a) *
      ∑ M ∈ Mask.family (A+U) d H B a, R M := by
  obtain ⟨Y,hy,hsize,hrd⟩ := reduce ho hg hm hv hw (Nat.sub_add_cancel hd) ht
  have hc := compress_count (ho.mono hy) (general_sub hg hy) (hm.sub hy) (hv.sub hy) hrd
    ha ha' hB (fun p hp => hq p (hy hp)) hr0 hr
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3 * ((d : ℝ)+1)))
  rw [mul_assoc]
  exact_mod_cast hsize

end ES
