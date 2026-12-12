module

public import ErdosSzekeresFourthRoot.Ranks
public import ErdosSzekeresFourthRoot.Consequences

/-! The lattice path of a point. Its value at time i counts the positive steps. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {c : ℝ} {S P : Points} {p q : Pt} {A U χ : ℕ} {x y : Rank}

structure Labels (c : ℝ) (P : Points) (A U : ℕ) (x y : Rank) : Prop where
  cap : Valid c 1 P A x
  cup : Valid c (-1) P U y

def path (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) : ℕ :=
  Nat.findGreatest (fun j => j + U ≤ i ∨
    ∃ t, j ≤ x p t ∧ j + U ≤ i + y p (-t)) i

theorem path_le (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) : path U x y p i ≤ i :=
  Nat.findGreatest_le _

theorem path_law (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) :
    path U x y p i + U ≤ i ∨
    ∃ t, path U x y p i ≤ x p t ∧ path U x y p i + U ≤ i + y p (-t) ∨
    path U x y p i = 0 := by
  by_cases hz : path U x y p i = 0
  · exact Or.inr ⟨0,Or.inr hz⟩
  have hn := Nat.findGreatest_pos.mp (show 0 < path U x y p i from Nat.pos_of_ne_zero hz)
  obtain ⟨j,hj,hji,hj'⟩ := hn
  rcases Nat.findGreatest_spec (P := fun k => k + U ≤ i ∨ ∃ t, k ≤ x p t ∧ k + U ≤ i + y p (-t)) hji hj' with hl|⟨t,ht⟩
  · exact Or.inl hl
  · exact Or.inr ⟨t,Or.inl ht⟩

theorem path_fit (h : Labels c P A U x y) (hp : p ∈ P) (t : ℝ) :
    path U x y p (x p t + U - y p (-t)) = x p t := by
  have hu := h.cup.bound p hp (-t)
  apply le_antisymm
  · rcases path_law U x y p (x p t + U - y p (-t)) with hl|⟨s,⟨hs,hs'⟩|hs⟩
    · omega
    · rcases le_total t s with he|he
      · exact hs.trans (h.cap.anti p hp he)
      have := h.cup.anti p hp (neg_le_neg he)
      omega
    · omega
  unfold path
  exact Nat.le_findGreatest (by omega) (Or.inr ⟨t,le_rfl,by omega⟩)

theorem path_steps (U : ℕ) (x y : Rank) (p : Pt) {i j : ℕ} (hij : i ≤ j) :
    path U x y p i ≤ path U x y p j ∧ path U x y p j + i ≤ path U x y p i + j := by
  have hi := path_le U x y p i
  have hj := path_le U x y p j
  constructor
  · rcases path_law U x y p i with hl|⟨t,⟨ht,ht'⟩|ht⟩
    · exact Nat.le_findGreatest (hi.trans hij) (Or.inl (by omega))
    · exact Nat.le_findGreatest (hi.trans hij) (Or.inr ⟨t,ht,by omega⟩)
    · omega
  by_cases ht : path U x y p j + i ≤ j
  · omega
  suffices path U x y p j + i - j ≤ path U x y p i by omega
  rcases path_law U x y p j with hl|⟨t,⟨ht,ht'⟩|ht⟩
  · exact Nat.le_findGreatest (by omega) (Or.inl (by omega))
  · exact Nat.le_findGreatest (by omega) (Or.inr ⟨t,by omega,by omega⟩)
  · omega

def word (A U : ℕ) (x y : Rank) (p : Pt) : Finset ℕ :=
  (range (A + U)).filter fun i => path U x y p i < path U x y p (i + 1)

theorem same_path
    (he : word A U x y p = word A U x y q) {i : ℕ} (hi : i ≤ A + U) :
    path U x y p i = path U x y q i := by
  induction i with
  | zero => have := path_le U x y p 0; have := path_le U x y q 0; omega
  | succ i ih =>
    have he' : (i ∈ word A U x y p) ↔ i ∈ word A U x y q := by rw [he]
    simp only [word, mem_filter, mem_range, show i < A + U from hi, true_and] at he'
    have h1 := path_steps U x y p (Nat.le_succ i)
    have h2 := path_steps U x y q (Nat.le_succ i)
    change (path U x y p i < path U x y p i.succ ↔ path U x y q i < path U x y q i.succ) at he'
    specialize ih (by omega)
    change path U x y p i.succ = path U x y q i.succ
    rw [ih] at h1 he'
    omega

theorem Labels.growth (h : Labels c P A U x y) (hp : p ∈ P) (hq : q ∈ P)
    (hl : X c p < X c q) :
    x p (slope c 1 p q) < x q (slope c 1 p q) ∧
    y p (-slope c 1 p q) < y q (-slope c 1 p q) := by
  have hy := h.cup.grow p hp q hq hl
  rw [slope_neg] at hy
  exact ⟨h.cap.grow p hp q hq hl,hy⟩

theorem words_ne (h : Labels c P A U x y) (hp : p ∈ P) (hq : q ∈ P)
    (hl : X c p < X c q) : word A U x y p ≠ word A U x y q := by
  intro he
  let t := slope c 1 p q
  obtain ⟨hx,hy⟩ := h.growth hp hq hl
  have h1 := h.cap.bound p hp t
  have h2 := h.cup.bound q hq (-t)
  have he' := same_path he
    (show x p t + U - y p (-t) ≤ A + U by omega)
  rw [path_fit h hp] at he'
  have he'' := path_fit h hq t
  change x p t < x q t at hx
  change y p (-t) < y q (-t) at hy
  rcases le_total (x p t + U - y p (-t)) (x q t + U - y q (-t)) with hh|hh
  · have := path_steps U x y q hh
    omega
  · have := path_steps U x y q hh
    omega

theorem Labels.count (h : Labels c P A U x y) (ho : Ordered c P) :
    P.card ≤ 2 ^ (A + U) := by
  have hle : P.card ≤ (range (A + U)).powerset.card := by
    apply card_le_card_of_injOn (word A U x y)
    · intro p _
      exact mem_powerset.mpr (filter_subset _ _)
    intro p hp q hq he
    rcases lt_trichotomy (X c p) (X c q) with hl|hl|hl
    · exact (words_ne h hp hq hl he).elim
    · exact ho hp hq hl
    · exact (words_ne h hq hp hl he.symm).elim
  simpa using hle

def Limited (P : Points) (χ : ℕ) : Prop := ∀ S ⊆ P, InConvexPosition S → S.card ≤ χ

theorem initial (ho : Ordered c P) (hg : InGeneralPosition P) (hm : Limited P χ) :
    Labels c P (χ - 1) (χ - 1) (rank c 1 P) (rank c (-1) P) := by
  have h : ∀ b, Capacity c b P (χ - 1) := by
    intro b S hs ha
    have := hm S hs (ha.convex (ho.mono hs))
    omega
  exact ⟨rank_valid hg one_ne_zero (h 1), rank_valid hg (by norm_num) (h (-1))⟩

theorem base_log (hp : P.Nonempty) (hg : InGeneralPosition P) (hm : Limited P χ) :
    Real.logb 2 (P.card : ℝ) ≤ ((χ - 1 + (χ - 1) : ℕ) : ℝ) := by
  obtain ⟨c,ho⟩ := shear P
  have hc : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  rw [Real.logb_le_iff_le_rpow (by norm_num) hc, Real.rpow_natCast]
  exact_mod_cast (initial ho hg hm).count ho

theorem small_log (hp : P.Nonempty) (hg : InGeneralPosition P) (hm : Limited P χ)
    (hsmall : (χ : ℝ) ≤ 2 + 1200 * (χ : ℝ) ^ ((1 : ℝ) / 4) +
      170000 * (Nat.ceil (Real.logb 2 (4 * (χ : ℝ))) : ℝ) ^ 4) :
    Real.logb 2 (P.card : ℝ) ≤ bound χ := by
  have ht := hm {hp.choose} (singleton_subset_iff.mpr hp.choose_spec)
    ((arc_single 0 1 hp.choose).convex (by
      intro a ha b hb _
      simp only [mem_coe, mem_singleton] at ha hb
      exact ha.trans hb.symm))
  rw [card_singleton] at ht
  apply (base_log hp hg hm).trans
  rw [Nat.cast_add, Nat.cast_sub ht, Nat.cast_one, bound]
  linarith

end ES
