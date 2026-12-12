module

public import ErdosSzekeresFourthRoot.Stair

/-! Uniform and localized estimates for lifting a coordinate. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {c b : ℝ} {Y S : Points} {p : Pt} {A A' U U' d a H B i j t m D : ℕ}
    {x y : Rank} {k : Table} {C : Finset ℕ} {f g : ℕ → ℕ}

def Close (D i j : ℕ) := i ≤ j + D ∧ j ≤ i + D

theorem Close.symm (h : Close D i j) : Close D j i := ⟨h.2,h.1⟩

def SameTime (m d H B a : ℕ) (f g : ℕ → ℕ) :=
  (∀ l < d / H, hit m f ((l+1)*H) = hit m g ((l+1)*H)) ∧
  ∀ i ∈ grid m B, f i / a = g i / a

theorem SameTime.uniform (h : SameTime m d H B a f g)
    (hf : Monotone f) (hg : Monotone g) (hf' : f m = d) (hg' : g m = d)
    (hH : 0 < H) (ht : t ≤ m) : Close H (f t) (g t) := by
  have aux : ∀ F G : ℕ → ℕ, Monotone G → F t ≤ d → G m = d →
      (∀ l < d / H, hit m F ((l+1)*H) = hit m G ((l+1)*H)) → F t ≤ G t + H := by
    intro F G hG hF hG' he
    by_contra! h'
    obtain ⟨l,hl,hl',hl'',_⟩ := level_gap hH h'.le hF
    have hu := (hit_spec ht hl'').1
    rw [he l hl] at hu
    exact hl'.not_ge ((hit_spec (le_refl m) ((hl''.trans hF).trans_eq hG'.symm)).2.1.trans
      (hG hu))
  exact ⟨aux f g hg ((hf ht).trans_eq hf') hg' h.1,
    aux g f hf ((hg ht).trans_eq hg') hf' (fun l hl => (h.1 l hl).symm)⟩

theorem SameTime.mesh (h : SameTime m d H B a f g) (ha : 0 < a) (hi : i ∈ grid m B) :
    Close a (f i) (g i) := by
  have h1 := Nat.lt_mul_div_succ (f i) ha
  have h2 := Nat.lt_mul_div_succ (g i) ha
  rw [h.2 i hi,mul_comm,add_mul,one_mul] at h1
  rw [← h.2 i hi,mul_comm,add_mul,one_mul] at h2
  have := Nat.div_mul_le_self (f i) a
  have := Nat.div_mul_le_self (g i) a
  unfold Close
  omega

def Accuracy (C : Finset ℕ) (d a : ℕ) (k : Table) (p : Pt) (z M D : ℕ) :=
  ∃ i ∈ C, ∃ j ∈ C, i ≤ z ∧ z ≤ j ∧
    M ≤ low C d a k p i + D ∧ low C d a k p j + a ≤ M + D

theorem accuracy_uniform (hk : Control Y A' k) (hp : p ∈ Y)
    (hH : 0 < H) (hB : 0 < B) (ha : 0 < a) (ha' : a ≤ H)
    (hc : C = checkpoints A d H B k p) {z M : ℕ} (hz : z ≤ A)
    (ht : Close H (curve C d k p z) M) : Accuracy C d a k p z M (3 * H) := by
  obtain ⟨i,hi,j,hj,hiz,hzj,_,he⟩ := checkpoint_bounds hk hp hH hB hz hc
  have hl := (curve_stair C d k p).mono hiz
  have hr := (curve_stair C d k p).mono hzj
  rw [curve_at hk hp hi] at hl
  rw [curve_at hk hp hj] at hr
  have h1 := loss_lt (C := C) (k := k) (d := d) (p := p) (r := i) ha
  have h2 := low_le (C := C) (k := k) (d := d) (p := p) (r := j) (a := a)
  unfold Close at ht
  exact ⟨i,hi,j,hj,hiz,hzj,by omega,by omega⟩

theorem accuracy_local (hk : Control Y A' k) (hp : p ∈ Y)
    (hH : 0 < H) (hB : 0 < B) (ha : 0 < a) (hc : C = checkpoints A d H B k p)
    {z M z₁ z₂ M₁ M₂ w : ℕ} (hz : z ≤ A)
    (hl : z₁ = 0 ∨ z₁ + B ≤ z) (hr : z₂ = A ∨ z + B ≤ z₂)
    (h1 : Close a (curve C d k p z₁) M₁) (h2 : Close a (curve C d k p z₂) M₂)
    (hm : M₁ ≤ M) (hm' : M ≤ M₂) (hw : M₂ ≤ M₁ + w) :
    Accuracy C d a k p z M (2 * a + w) := by
  obtain ⟨i,hi,j,hj,hiz,hzj,hb,_⟩ := checkpoint_bounds hk hp hH hB hz hc
  have hjA : j ≤ A := by
    have hj' := hj
    rw [hc,checkpoints,mem_union] at hj'
    rcases hj' with hj'|hj'
    · rcases mem_insert.mp hj' with hj'|hj'
      · omega
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj'
      exact (Nat.le_div_iff_mul_le hB).mp (Nat.le_of_lt_succ (mem_range.mp hu))
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj'
    unfold hit
    split
    · rename_i h; exact (Nat.find_spec h).1
    exact le_rfl
  have hlo := (curve_stair C d k p).mono (show z₁ ≤ i by omega)
  have hhi := (curve_stair C d k p).mono (show j ≤ z₂ by omega)
  rw [curve_at hk hp hi] at hlo
  rw [curve_at hk hp hj] at hhi
  have h3 := loss_lt (C := C) (k := k) (d := d) (p := p) (r := i) ha
  have h4 := low_le (C := C) (k := k) (d := d) (p := p) (r := j) (a := a)
  unfold Close at h1 h2
  exact ⟨i,hi,j,hj,hiz,hzj,by omega,by omega⟩

theorem Accuracy.tracks (ho : Ordered c Y) (hg : InGeneralPosition Y) (hb : b ≠ 0)
    (hv : Valid c b Y A x) (hu : Capacity c b Y A') (ha : 0 < a)
    (hs : S ⊆ Y) (he : Agree C d a (best c b Y x) S) (hp : p ∈ S)
    {z M : ℕ} (hh : Accuracy C d a (best c b Y x) p z M D) :
    Tracks x (rebuild c b Y S x C d a) p z M D ∧ M ≤ z + D := by
  obtain ⟨i,hi,j,hj,hl,hr,h1,h2⟩ := hh
  have h3 : low C d a (best c b Y x) p i ≤ i := low_le.trans loss_rank
  exact ⟨rebuild_tracks ho hg hb hv hu ha hs he hp hi hl hj hr h1 h2, by omega⟩

def Balanced (m B : ℕ) (f : ℕ → ℕ) :=
  ∀ i j, i + 5 * B ≤ j → j ≤ m → f i + B ≤ f j

theorem window (hB : 0 < B) (ht : t ≤ m) :
    ∃ i ∈ grid m B, ∃ j ∈ grid m B, i ≤ t ∧ t ≤ j ∧ j ≤ m ∧
      t ≤ i + 6 * B ∧ j ≤ t + 6 * B ∧ (i = 0 ∨ i + 5 * B ≤ t) ∧ (j = m ∨ t + 5 * B ≤ j) := by
  obtain ⟨i,hi,_,_,hl,hl',hl''⟩ := grid_bounds hB (show t - 5 * B ≤ m by omega)
  obtain ⟨_,_,j,hj,hr,hr',hr''⟩ := grid_bounds hB (show min m (t + 5 * B) ≤ m by omega)
  by_cases h : j ≤ m
  · exact ⟨i,hi,j,hj,by omega⟩
  exact ⟨i,hi,m,mem_insert_self _ _,by omega⟩

end ES
