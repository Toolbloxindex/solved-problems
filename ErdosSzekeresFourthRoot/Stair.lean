module

public import ErdosSzekeresFourthRoot.Lifting

/-! Interpolation and the first passage and uniform grids. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {m d A A' a B H i j r : ℕ} {Y : Points} {p : Pt} {k : Table}
    {C : Finset ℕ} {f g : ℕ → ℕ}

structure Stair (f : ℕ → ℕ) : Prop where
  start : f 0 = 0
  mono : Monotone f
  pace : ∀ i j, i ≤ j → f j + i ≤ f i + j

def interpolate (C : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) :=
  C.sup fun j => f j - (j - r)

theorem interpolate_stair (hf : ∀ i ∈ C, f i ≤ i) : Stair (interpolate C f) := by
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro i hi
    have := hf i hi
    omega
  · intro i j hij
    apply Finset.sup_le
    intro z hz
    have h : f z - (z - j) ≤ interpolate C f j :=
      le_sup (f := fun z => f z - (z - j)) hz
    omega
  intro i j hij
  suffices interpolate C f j ≤ interpolate C f i + j - i by omega
  apply Finset.sup_le
  intro z hz
  have h : f z - (z - i) ≤ interpolate C f i :=
    le_sup (f := fun z => f z - (z - i)) hz
  omega

def curve (C : Finset ℕ) (d : ℕ) (k : Table) (p : Pt) :=
  interpolate C (loss C d k p)

theorem curve_stair (C : Finset ℕ) (d : ℕ) (k : Table) (p : Pt) :
    Stair (curve C d k p) := interpolate_stair fun _ _ => loss_rank

theorem curve_at (hk : Control Y A' k) (hp : p ∈ Y) (hi : i ∈ C) :
    curve C d k p i = loss C d k p i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    rcases le_total j i with h|h
    · exact (Nat.sub_le _ _).trans (loss_mono _ _ _ _ h)
    have := loss_step (d := d) hk hp hi h
    omega
  have := le_sup (f := fun j => loss C d k p j - (j - i)) hi
  simpa [curve,interpolate] using this

theorem curve_end (hk : Control Y A' k) (hp : p ∈ Y) (hA : A ∈ C) (hd : A' + d = A) :
    curve C d k p A = d := by
  rw [curve_at hk hp hA]
  have := hk.cap p hp A
  have := loss_at (p := p) (k := k) (d := d) hA le_rfl
  exact le_antisymm loss_cap (by omega)

def full (A d : ℕ) (k : Table) (p : Pt) := loss (range (A + 1)) d k p

def hit (m : ℕ) (f : ℕ → ℕ) (l : ℕ) :=
  if h : ∃ i, i ≤ m ∧ l ≤ f i then Nat.find h else m

theorem hit_spec (hm : i ≤ m) (hi : j ≤ f i) :
    hit m f j ≤ i ∧ j ≤ f (hit m f j) ∧ ∀ z < hit m f j, f z < j := by
  have he : ∃ z, z ≤ m ∧ j ≤ f z := ⟨i,hm,hi⟩
  rw [hit,dite_eq_left he]
  have hh := Nat.find_min' he ⟨hm,hi⟩
  refine ⟨hh,(Nat.find_spec he).2,?_⟩
  intro z hz
  exact lt_of_not_ge (fun h => Nat.find_min he hz ⟨hz.le.trans (hh.trans hm),h⟩)

def passages (m d H : ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  (range (d / H)).image fun l => hit m f ((l + 1) * H)

def grid (m B : ℕ) : Finset ℕ :=
  insert m ((range (m / B + 1)).image fun i => i * B)

theorem grid_bounds (hB : 0 < B) (hr : r ≤ m) :
    ∃ i ∈ grid m B, ∃ j ∈ grid m B, i ≤ r ∧ r ≤ j ∧ j ≤ i + B := by
  have h0 : r / B ≤ m / B := Nat.div_le_div_right hr
  have hlo := Nat.div_mul_le_self r B
  have hhi := Nat.lt_mul_div_succ r hB
  refine ⟨r / B * B, mem_insert_of_mem (mem_image.mpr
    ⟨r/B,mem_range.mpr (by omega),rfl⟩),min m ((r / B + 1) * B),?_,hlo,?_,?_⟩
  · by_cases h : r / B + 1 ≤ m / B
    · have h' := (Nat.le_div_iff_mul_le hB).mp h
      rw [min_eq_right h']
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩)
    have h' := lt_of_not_ge (mt (Nat.le_div_iff_mul_le hB).mpr h)
    rw [min_eq_left h'.le]
    exact mem_insert_self _ _
  · rw [mul_comm] at hhi
    omega
  rw [add_mul,one_mul]
  omega

theorem level_gap (hH : 0 < H) (h : i + H ≤ j) (hj : j ≤ d) :
    ∃ l < d / H, i < (l + 1) * H ∧ (l + 1) * H ≤ j ∧ l * H ≤ i := by
  have := Nat.div_mul_le_self i H
  have h1 := Nat.lt_mul_div_succ i hH
  rw [mul_comm,add_mul,one_mul] at h1
  have hl : i / H + 1 ≤ d / H :=
    (Nat.le_div_iff_mul_le hH).mpr (by rw [add_mul,one_mul]; omega)
  exact ⟨i/H,hl,by rw [add_mul,one_mul]; omega⟩

theorem hit_loss (h : hit A (full A d k p) j ∈ C) (hi : i ≤ A)
    (hj : j ≤ full A d k p i) : j ≤ loss C d k p (hit A (full A d k p) j) := by
  obtain ⟨hl,hh,hm⟩ := hit_spec hi hj
  let z := hit A (full A d k p) j
  obtain ⟨u,hu,he⟩ := exists_mem_eq_sup ((range (A + 1)).filter (· ≤ z))
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.zero_le _⟩⟩
      (fun u => min d (u - k p u))
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  change full A d k p z = _ at he
  have hw : u = z := by
    refine le_antisymm hu' (le_of_not_gt fun h' => (hm u h').not_ge ?_)
    exact (hh.trans_eq he).trans (loss_at hu le_rfl)
  subst u
  exact (hh.trans_eq he).trans (loss_at h le_rfl)

def checkpoints (A d H B : ℕ) (k : Table) (p : Pt) :=
  grid A B ∪ passages A d H (full A d k p)

theorem checkpoint_bounds (hk : Control Y A' k) (hp : p ∈ Y) (hH : 0 < H) (hB : 0 < B) (hr : r ≤ A)
    (hc : C = checkpoints A d H B k p) :
    ∃ i ∈ C, ∃ j ∈ C, i ≤ r ∧ r ≤ j ∧ j ≤ i + B ∧ loss C d k p j ≤ loss C d k p i + H := by
  obtain ⟨u,hu,v,hv,hur,hrv,huv⟩ := grid_bounds hB hr
  have hu' : u ∈ C := by rw [hc]; exact mem_union_left _ hu
  have hv' : v ∈ C := by rw [hc]; exact mem_union_left _ hv
  obtain ⟨i,hi,hmax⟩ := (C.filter (· ≤ r)).exists_max_image id ⟨u,mem_filter.mpr ⟨hu',hur⟩⟩
  obtain ⟨j,hj,hmin⟩ := (C.filter (r ≤ ·)).exists_min_image id ⟨v,mem_filter.mpr ⟨hv',hrv⟩⟩
  have h1 : u ≤ i := hmax u (mem_filter.mpr ⟨hu',hur⟩)
  have h2 : j ≤ v := hmin v (mem_filter.mpr ⟨hv',hrv⟩)
  obtain ⟨hi,hir⟩ := mem_filter.mp hi
  obtain ⟨hj,hrj⟩ := mem_filter.mp hj
  refine ⟨i,hi,j,hj,hir,hrj,by omega,?_⟩
  have hjA : j ≤ A := hmin A (mem_filter.mpr ⟨by
    rw [hc]; exact mem_union_left _ (mem_insert_self _ _),hr⟩)
  have hfull : loss C d k p j ≤ full A d k p j := by
    apply Finset.sup_le
    intro z hz
    have hz' := (mem_filter.mp hz).2
    exact loss_at (mem_range.mpr (by omega)) hz'
  by_contra! h
  obtain ⟨l,hl,hlo,hhi,hnext⟩ := level_gap hH (show loss C d k p i + H ≤ loss C d k p j by omega)
    loss_cap
  let w := hit A (full A d k p) ((l + 1) * H)
  have hw : w ∈ C := by
    rw [hc]
    exact mem_union_right _ (mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)
  obtain ⟨hwj,_,hm⟩ := hit_spec hjA (hhi.trans hfull)
  have hiw : i < w := by
    have h' := hit_loss hw hjA (hhi.trans hfull)
    exact lt_of_not_ge fun e => hlo.not_ge (h'.trans (loss_mono _ _ _ _ e))
  have hrw : r < w := lt_of_not_ge fun e => hiw.not_ge (hmax _ (mem_filter.mpr ⟨hw,e⟩))
  have hw' : w = j := le_antisymm hwj (hmin _ (mem_filter.mpr ⟨hw,hrw.le⟩))
  have hjpos : 0 < j := by omega
  have hstep : full A d k p j + (j-1) ≤ full A d k p (j-1) + j :=
    loss_step hk hp (mem_range.mpr (by omega)) (by omega)
  have hpre := hm (j-1) (show j - 1 < w by omega)
  rw [add_mul,one_mul] at hlo hhi hpre
  omega

end ES
