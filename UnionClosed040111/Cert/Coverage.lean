module

public import UnionClosed040111.Cert.Tables

@[expose] public section

namespace UnionClosed040111.Cert

theorem batch_spec {f : Nat → Bool} {n : Nat} (h : batch f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = n
    · exact he.symm ▸ h.1
    · exact ih h.2 i (by omega)

def Covers (t : Test) (b : Band) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ j, i ≤ j → j < t.size b → ∃ w, t.compare b i j w = true

theorem covers_zero {t : Test} {b : Band} : Covers t b 0 :=
  fun i hi => (Nat.not_lt_zero i hi).elim

theorem covers_step {t : Test} {b : Band} {i w : Nat}
    (h : Covers t b i) (hw : rowTest t b i w = true) : Covers t b (i+1) := by
  intro k hk j hkj hj
  by_cases he : k = i
  · subst k
    change batch (fun l => t.compare b i (i + l) (field w l t.bits)) (t.size b - i) = true at hw
    have hc := batch_spec hw (j-i) (by omega)
    rw [Nat.add_sub_of_le hkj] at hc
    exact ⟨_,hc⟩
  · exact h k (by omega) j hkj hj

structure Verified (b : Band) : Prop where
  shape_ok : shape b = true
  grid_ok : Covers grid b b.nodes
  dual_ok : Covers dual b b.refs

inductive Chain : Nat → Nat → Prop
  | single {b : Band} : Verified b → Chain b.lo b.hi
  | cons {b : Band} {hi : Nat} : Verified b → Chain b.hi hi → Chain b.lo hi

theorem Chain.locate {lo hi : Nat} (h : Chain lo hi) (x y : Nat)
    (hx : lo * y ≤ x) (hy : x ≤ hi * y) :
    ∃ b : Band, Verified b ∧ b.lo * y ≤ x ∧ x ≤ b.hi * y := by
  induction h with
  | single h => exact ⟨_,h,hx,hy⟩
  | @cons b _ hb _ ih =>
    by_cases he : x ≤ b.hi * y
    · exact ⟨_,hb,hx,he⟩
    · exact ih (by omega) hy

end UnionClosed040111.Cert
