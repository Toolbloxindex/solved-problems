module

public import ErdosSzekeresFourthRoot.Regular

/-! Reconstruction for a fixed sequence of masks and all bottom words. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {χ m n l e ε A h d H a B : ℕ} {T V : ℝ} {M : Mask} {s : Bits}
    {w v : Walk} {ok : Bits → Walk → Prop}

structure Trace (χ n e A ε : ℕ) (T V : ℝ) (ok : Bits → Walk → Prop) where
  mask : Mask
  errors : Profile
  length : n ≤ χ+e
  fits : mask.Fits (χ+e) (χ+e-n)
  sparse : Sparse χ e A T errors
  uniform : ∀ s w, ok s w → ∀ t ≤ χ+e, Close ε (w t) (mask.lift (ones s) t)
  localize : (e:ℝ) ≤ T → ∀ s, Good n V s → ∀ w, ok s w → ∀ t ≤ χ+e,
    ∀ i j, i ≤ t → t ≤ j → Close (errors i j) (w t) (mask.lift (ones s) t)

def initialTrace (χ e : ℕ) (T V : ℝ) :
    Trace χ (χ+e) e 0 0 T V (bottom (χ+e)) := by
  have he (s : Bits) (w : Walk) (hw : bottom (χ+e) s w) (t : ℕ) (ht : t ≤ χ+e) :
      Close 0 (w t) (blank.lift (ones s) t) := by
    simp [Close,hw t ht,blank,Mask.lift,Mask.idx,Mask.total]
  exact ⟨blank,fun _ _ => 0,le_rfl,by rw [Nat.sub_self]; exact blank_fits _,
    sparse_zero _ _ _,he,fun _ s _ w hw t ht _ _ _ _ => he s w hw t ht⟩

def child (ok : Bits → Walk → Prop) (m H B a : ℕ) (M : Mask) (s : Bits) (w : Walk) :=
  Stair w ∧ ∃ v, ok s v ∧ Near m H B a M w v

namespace Trace

variable (R : Trace χ n e A ε T V ok)

def extend (R : Trace χ n e A ε T V ok) (hm : M.Fits (χ+(e+d)) d)
    (hl : (↑(e+d:ℕ) : ℝ) ≤ T →
      T ≤ B ∧ 13*B*d ≤ 6*χ*a ∧ 32*V ≤ B ∧ 10*(e+d+(ε+3*H)) ≤ B)
    (hn : χ ≤ n) :
    Trace χ n (e+d) (A+a) (ε+3*H) T V (child ok (χ+(e+d)) H B a M) := by
  have hlen := R.length
  have hfit : (stack M R.mask).Fits (χ+(e+d)) (χ+(e+d)-n) := by
    rw [show χ+(e+d)-n = d+(χ+e-n) by omega]
    exact stack_fits hm (by rw [show χ+(e+d)-d = χ+e by omega]; exact R.fits)
  have he : Sparse χ (e+d) (A+a) T (update (χ+(e+d)) d B a M R.errors) := by
    by_cases h : (↑(e+d:ℕ) : ℝ) ≤ T
    · exact R.sparse.step hm (hl h).1 (hl h).2.1
    intro r N u _ _ hu
    exact (h (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg u)) hu)).elim
  have hxy := hm.choose_spec.choose_spec.1
  have hm := hm.choose_spec.choose_spec.2
  have hidx (t) (ht : t ≤ χ+(e+d)) : M.idx t ≤ χ+e := (hm.idx_le ht).trans (by omega)
  have hu : ∀ s w, child ok (χ+(e+d)) H B a M s w → ∀ t ≤ χ+(e+d),
      Close (ε+3*H) (w t) ((stack M R.mask).lift (ones s) t) := by
    rintro s w ⟨_,v,hv,hc⟩ t ht
    have hu := R.uniform s v hv _ (hidx t ht)
    have hx := (hc t ht).1
    rw [stack_lift]
    unfold Close at hu hx ⊢
    simp only [Mask.lift] at hx hu ⊢
    omega
  refine ⟨stack M R.mask,_,by omega,hfit,he,hu,?_⟩
  intro hlow s hs w hw t ht i j hit htj
  obtain ⟨_,_,hV,hB⟩ := hl hlow
  have hr := hs.regular hfit (by omega) hV (by omega) (hu _ _ hw)
  obtain ⟨_,v,hv,hnear⟩ := hw
  obtain ⟨u,z,hut,htz,hz,hu',hz',hc⟩ := (hnear t ht).2 hr
  have hidx' := hm.idx_eq t
  have hb : M.total t ≤ d := (hm.stair.mono ht).trans
    (by rw [Mask.total,hm.endP,hm.endN,hxy])
  have ha := R.localize (by push_cast at hlow; linarith) s hs v hv _ (hidx t ht)
    (i-d) j (by omega) (by omega)
  have hh : M.total z - M.total u ≤ mass (χ+(e+d)) B M i j :=
    tsub_le_tsub (hm.stair.mono (by omega)) (hm.stair.mono (by omega))
  rw [stack_lift]
  unfold update
  unfold Close at hc ha ⊢
  simp only [Mask.lift] at hc ha ⊢
  omega

def regularTable (R : Trace χ n e A ε T V ok) (h : ℕ) (u : Node) :=
  if (e:ℝ) ≤ T ∧ Node.right h u ≤ χ+e then table h ε R.errors u else ε

def deviation (R : Trace χ n e A ε T V ok) (h : ℕ) (s : Bits) (u : Node) :=
  if Good n V s then R.regularTable h u else ε

theorem reg_le (h : ℕ) (u : Node) : R.regularTable h u ≤ ε := by
  unfold regularTable table
  split <;> omega

theorem dev_le (h : ℕ) (s : Bits) (u : Node) : R.deviation h s u ≤ ε := by
  unfold deviation
  split_ifs
  · exact R.reg_le _ _
  exact le_rfl

theorem trusted (h : ℕ) (s : Bits) (u : Node) (hw : ok s w) :
    OnNode h (R.deviation h s u) u (reference (χ+e) R.mask s) (height (χ+e) w) := by
  intro t ht ht'
  let r := min t (χ+e)
  have hb : r ≤ χ+e := min_le_right _ _
  have hu := R.uniform s w hw r hb
  have hc : Close (R.deviation h s u) (w r) (R.mask.lift (ones s) r) := by
    unfold deviation regularTable table
    split
    · rename_i hs
      split
      · rename_i hf
        obtain ⟨he,hf⟩ := hf
        have hl' : Node.left h u ≤ r := le_min ht (ht.trans (ht'.trans hf))
        have hr : r ≤ Node.right h u := (min_le_left _ _).trans ht'
        have := R.localize he s hs w hw r hb _ _ hl' hr
        unfold Close at hu this ⊢
        omega
      exact hu
    exact hu
  unfold Close at hc
  unfold reference height
  unfold r at hc
  omega

end Trace
end ES
