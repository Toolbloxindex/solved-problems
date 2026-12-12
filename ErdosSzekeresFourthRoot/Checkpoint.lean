module

public import ErdosSzekeresFourthRoot.Reduction

/-!
# Rebuilding labels inside a checkpoint class

The state variable is the old arrival rank. Rather than store the history of
a chain, we keep precisely the inequalities needed for a score to propagate
over one edge. The score is certified either by a true chain in the smaller
set, by the full deficit, or by credit up to a later checkpoint.
-/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {c b : ℝ} {S Y P : Points} {p q : Pt} {A A' d a i j r s n : ℕ} {x : Rank}

def attainable (c b : ℝ) (Y : Points) (x : Rank) (p : Pt) (r : ℕ) : Set ℕ :=
  {n | n = 0 ∨ ∃ t, x p t ≤ r ∧ rank c b Y p t = n}

abbrev Table := Pt → ℕ → ℕ

def best (c b : ℝ) (Y : Points) (x : Rank) (p : Pt) (r : ℕ) : ℕ :=
  sSup (attainable c b Y x p r)

structure Control (Y : Points) (A' : ℕ) (k : Table) : Prop where
  mono : ∀ p ∈ Y, Monotone (k p)
  le : ∀ p ∈ Y, ∀ i, k p i ≤ i
  cap : ∀ p ∈ Y, ∀ i, k p i ≤ A'

theorem rank_under (ho : Ordered c Y) (hv : Valid c b Y A x) (hp : p ∈ Y) (t : ℝ) :
    rank c b Y p t ≤ x p t := by
  obtain ⟨S,hs,hl,he⟩ := realize c b hp t
  have hh : AtEnd c false S p := by
    refine ⟨hl.mem,?_⟩
    intro z hz
    rcases eq_or_ne z p with rfl|hn
    · exact le_rfl
    exact (hl.last z hz hn).1.le
  exact Nat.le_of_succ_le_succ (he.trans_le
    (hv.head ho hs hl.arc hh (fun z hz hn => (hl.last z hz hn).2)))

theorem att_bdd (ho : Ordered c Y) (hv : Valid c b Y A x) (hp : p ∈ Y) (r : ℕ) :
    BddAbove (attainable c b Y x p r) := by
  refine ⟨r,?_⟩
  rintro n (rfl|⟨t,ht,rfl⟩)
  · exact Nat.zero_le _
  exact (rank_under ho hv hp t).trans ht

theorem best_spec (ho : Ordered c Y) (hv : Valid c b Y A x) (hp : p ∈ Y) (r : ℕ) :
    best c b Y x p r = 0 ∨ ∃ t, x p t ≤ r ∧ rank c b Y p t = best c b Y x p r :=
  Nat.sSup_mem (s := attainable c b Y x p r) ⟨0,Or.inl rfl⟩ (att_bdd ho hv hp r)

theorem best_control (ho : Ordered c Y) (hv : Valid c b Y A x) (hu : Capacity c b Y A') :
    Control Y A' (best c b Y x) := by
  constructor
  · intro p hp r s h
    apply le_csSup (att_bdd ho hv hp s)
    rcases best_spec ho hv hp r with he|⟨t,ht,he⟩
    · exact Or.inl he
    exact Or.inr ⟨t,ht.trans h,he⟩
  · intro p hp r
    rcases best_spec ho hv hp r with he|⟨t,ht,he⟩
    · omega
    exact he ▸ (rank_under ho hv hp t).trans ht
  intro p hp r
  rcases best_spec ho hv hp r with he|⟨t,_,he⟩
  · omega
  obtain ⟨S,hs,hl,hc⟩ := realize c b hp t
  have := hu S hs hl.arc
  omega

theorem best_above (ho : Ordered c Y) (hv : Valid c b Y A x) (hp : p ∈ Y) (t : ℝ) :
    rank c b Y p t ≤ best c b Y x p (x p t) :=
  le_csSup (att_bdd ho hv hp _) (Or.inr ⟨t,le_rfl,rfl⟩)

theorem best_below (ho : Ordered c Y) (hv : Valid c b Y A x) (hg : InGeneralPosition Y)
    (hb : b ≠ 0) (hu : Capacity c b Y A') (hp : p ∈ Y) {t : ℝ} (hl : i < x p t) :
    best c b Y x p i ≤ rank c b Y p t := by
  rcases best_spec ho hv hp i with h|⟨s,hs,he⟩
  · omega
  have ht : t ≤ s := le_of_not_gt fun h => (hs.trans_lt hl).not_ge (hv.anti p hp h.le)
  rw [← he]
  exact (rank_valid hg hb hu).anti p hp ht

variable {k : Table} {C : Finset ℕ}

def loss (C : Finset ℕ) (d : ℕ) (k : Table) (p : Pt) (r : ℕ) :=
  (C.filter (· ≤ r)).sup fun i => min d (i - k p i)

def low (C : Finset ℕ) (d a : ℕ) (k : Table) (p : Pt) (r : ℕ) :=
  loss C d k p r / a * a

theorem loss_mono (C : Finset ℕ) (d : ℕ) (k : Table) (p : Pt) :
    Monotone (loss C d k p) := by
  intro i j h
  exact Finset.sup_mono (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans h⟩)

theorem loss_cap : loss C d k p r ≤ d := Finset.sup_le fun _ _ => min_le_left _ _

theorem loss_rank : loss C d k p r ≤ r := by
  apply Finset.sup_le
  intro i hi
  exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans (mem_filter.mp hi).2)

theorem loss_at (hi : i ∈ C) (h : i ≤ r) : min d (i - k p i) ≤ loss C d k p r :=
  le_sup (f := fun z => min d (z - k p z)) (mem_filter.mpr ⟨hi,h⟩)

theorem loss_step (hk : Control Y A' k) (hp : p ∈ Y) (hi : i ∈ C) (hij : i ≤ j) :
    loss C d k p j + i ≤ loss C d k p i + j := by
  suffices loss C d k p j ≤ loss C d k p i + j - i by omega
  apply Finset.sup_le
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  rcases le_total z i with hl|hl
  · have := loss_at (k := k) (p := p) (d := d) hz hl
    omega
  have := hk.mono p hp hl
  have := loss_at (k := k) (p := p) (d := d) hi le_rfl
  omega

theorem low_le : low C d a k p r ≤ loss C d k p r := Nat.div_mul_le_self _ _

theorem loss_lt (ha : 0 < a) : loss C d k p r < low C d a k p r + a := by
  simpa [low,mul_add,mul_comm] using Nat.lt_mul_div_succ (loss C d k p r) ha

def Agree (C : Finset ℕ) (d a : ℕ) (k : Table) (S : Points) :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ i ∈ C, low C d a k p i = low C d a k q i

def Barrier (S : Points) (k : Table) (i l : ℕ) := ∀ p ∈ S, k p i + l ≤ i

theorem first_level (hk : Control Y A' k) (hs : S ⊆ Y) (he : Agree C d a k S)
    (hp : p ∈ S) (hi : i ∈ C) :
    ∃ j ∈ C, j ≤ i ∧ Barrier S k j (low C d a k p i) := by
  let l := low C d a k p i
  have hn : ∃ j, j ∈ C ∧ l ≤ low C d a k p j := ⟨i,hi,le_rfl⟩
  let j := Nat.find hn
  obtain ⟨hj,hl⟩ := Nat.find_spec hn
  refine ⟨j,hj,Nat.find_min' hn ⟨hi,le_rfl⟩,?_⟩
  intro z hz
  have hu : l ≤ loss C d k z j := by
    refine le_trans ?_ (low_le (a := a))
    rw [← he p hp z hz j hj]
    exact hl
  obtain ⟨u,hu',hv⟩ := exists_mem_eq_sup (C.filter (· ≤ j)) ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩
    (fun z' => min d (z' - k z z'))
  obtain ⟨hc,hle⟩ := mem_filter.mp hu'
  have heq : loss C d k z u = loss C d k z j :=
    le_antisymm (loss_mono _ _ _ _ hle) (hv.trans_le (loss_at hc le_rfl))
  have hju : j ≤ u := by
    apply Nat.find_min' hn
    refine ⟨hc,?_⟩
    rw [he p hp z hz u hc, low, heq]
    change l ≤ low C d a k z j
    rw [← he p hp z hz j hj]
    exact hl
  have he' : u = j := le_antisymm hle hju
  subst u
  change k z j + l ≤ j
  have := hk.le z (hs hz) j
  change loss C d k z j = _ at hv
  omega

def Score (C : Finset ℕ) (S : Points) (k : Table) (d a : ℕ) (p : Pt) (r u n : ℕ) : Prop :=
  n ≤ r ∧
  (∀ i ∈ C, i ≤ r → ∀ l ≤ d, Barrier S k i l → n + l ≤ r) ∧
  (n ≤ u ∨ n + d ≤ r ∨ ∃ j ∈ C, r ≤ j ∧ n + low C d a k p j + a ≤ r)

def score (C : Finset ℕ) (S : Points) (k : Table) (d a : ℕ) (p : Pt) (r u : ℕ) :=
  Nat.findGreatest (Score C S k d a p r u) r

variable {u v δ : ℕ}

theorem Score.le (h : Score C S k d a p r u n) : n ≤ score C S k d a p r u :=
  Nat.le_findGreatest h.1 h

theorem score_spec (C : Finset ℕ) (k : Table) (d a r u : ℕ) (hp : p ∈ S) :
    Score C S k d a p r u (score C S k d a p r u) := by
  refine Nat.findGreatest_spec (P := Score C S k d a p r u) (Nat.zero_le r)
    ⟨Nat.zero_le _,?_,Or.inl (Nat.zero_le _)⟩
  intro i _ hi l _ hb
  have := hb p hp
  omega

theorem Score.advance (h : Score C S k d a p r u n) (hk : Control Y A' k)
    (hs : S ⊆ Y) (he : Agree C d a k S) (ha : 0 < a) (hp : p ∈ S) (hq : q ∈ S)
    (hδ : δ ≤ 1) (hr : r + δ ≤ s) (hu : u + δ ≤ v) (hu' : u ≤ k p r)
    (hv : ∀ i < s, k q i ≤ v) (hv' : v ≤ k q s) : Score C S k d a q s v (n + δ) := by
  obtain ⟨hn,hb,hc⟩ := h
  refine ⟨by omega,?_,?_⟩
  · intro i hi his l hl hbar
    rcases le_total i r with hir|hir
    · have := hb i hi hir l hl hbar
      omega
    have := hbar p hp
    rcases hc with h0|h0|⟨j,hj,hrj,hcredit⟩
    · have := hk.mono p (hs hp) hir
      by_cases hri : r = i
      · have := hb i hi (by omega) l hl hbar
        omega
      by_cases hi' : i = s
      · subst i
        have h1 := hbar q hq
        exact le_trans (Nat.add_le_add_right ((Nat.add_le_add_right h0 δ).trans hu) l)
          ((Nat.add_le_add_right hv' l).trans h1)
      omega
    · omega
    have h1 := loss_lt (C := C) (d := d) (p := p) (k := k) (r := j) ha
    rcases le_total i j with hij|hji
    · have := loss_at (p := p) (k := k) (d := d) hi hij
      omega
    have := loss_at (p := p) (k := k) (d := d) hi le_rfl
    have := loss_step (d := d) hk (hs hp) hj hji
    omega
  rcases hc with h0|h0|⟨j,hj,hrj,hcredit⟩
  · left; omega
  · right; left; omega
  rw [he p hp q hq j hj] at hcredit
  rcases lt_or_ge j s with hjs|hsj
  · have := loss_lt (C := C) (d := d) (p := q) (k := k) (r := j) ha
    have := loss_at (p := q) (k := k) (d := d) hj le_rfl
    have := hv j hjs
    omega
  exact Or.inr (Or.inr ⟨j,hj,hsj,by omega⟩)

theorem Score.cap (h : Score C S k d a p r u n) (hk : Control Y A' k)
    (hp : p ∈ Y) (ha : 0 < a) (hr : r ≤ A' + d) (hu : u ≤ A') : n ≤ A' := by
  rcases h.2.2 with he|he|⟨j,hj,hj',he⟩
  · omega
  · omega
  have := hk.cap p hp j
  have := loss_lt (C := C) (d := d) (p := p) (k := k) (r := j) ha
  have := loss_at (p := p) (k := k) (d := d) hj le_rfl
  omega

theorem score_bracket (hk : Control Y A' k) (hs : S ⊆ Y) (he : Agree C d a k S)
    (hp : p ∈ S) (hi : i ∈ C) (hir : i ≤ r) (hj : j ∈ C) (hrj : r ≤ j) (ha : 0 < a) (u : ℕ) :
    score C S k d a p r u + low C d a k p i ≤ r ∧
    r ≤ score C S k d a p r u + low C d a k p j + a := by
  constructor
  · obtain ⟨z,hz,hzi,hb⟩ := first_level hk hs he hp hi
    exact (score_spec C k d a r u hp).2.1 z hz (hzi.trans hir) _
      (low_le.trans loss_cap) hb
  by_cases h : r ≤ low C d a k p j + a
  · omega
  let m := r - (low C d a k p j + a)
  have hc : Score C S k d a p r u m := by
    refine ⟨Nat.sub_le _ _,?_,Or.inr (Or.inr ⟨j,hj,hrj,by unfold m; omega⟩)⟩
    intro z hz hzr l hl hb
    have := hb p hp
    have := loss_at (d := d) (p := p) (k := k) hz (hzr.trans hrj)
    have := loss_lt (C := C) (d := d) (p := p) (k := k) (r := j) ha
    unfold m
    omega
  have := hc.le
  unfold m at this
  omega

def rebuild (c b : ℝ) (Y S : Points) (x : Rank) (C : Finset ℕ) (d a : ℕ) : Rank :=
  fun p t => score C S (best c b Y x) d a p (x p t) (rank c b Y p t)

theorem rebuild_valid (ho : Ordered c Y) (hg : InGeneralPosition Y) (hb : b ≠ 0)
    (hv : Valid c b Y A x) (hu : Capacity c b Y A') (hd : A' + d = A) (ha : 0 < a)
    (hs : S ⊆ Y) (he : Agree C d a (best c b Y x) S) :
    Valid c b S A' (rebuild c b Y S x C d a) := by
  have hk := best_control ho hv hu
  have ht := rank_valid hg hb hu
  constructor
  · intro p hp t
    exact (score_spec _ _ _ _ _ _ hp).cap hk (hs hp) ha
      (hd.symm ▸ hv.bound p (hs hp) t) (ht.bound p (hs hp) t)
  · intro p hp u v huv
    have h := score_spec C (best c b Y x) d a (x p v) (rank c b Y p v) hp
    exact (h.advance hk hs he ha hp hp (δ := 0) (by decide)
      (hv.anti p (hs hp) huv) (ht.anti p (hs hp) huv) (best_above ho hv (hs hp) v)
      (fun _ => best_below ho hv hg hb hu (hs hp)) (best_above ho hv (hs hp) u)).le
  intro p hp q hq hl
  let t := slope c b p q
  have h := score_spec C (best c b Y x) d a (x p t) (rank c b Y p t) hp
  exact (h.advance hk hs he ha hp hq (δ := 1) le_rfl
    (hv.grow p (hs hp) q (hs hq) hl) (ht.grow p (hs hp) q (hs hq) hl)
    (best_above ho hv (hs hp) t) (fun _ => best_below ho hv hg hb hu (hs hq))
    (best_above ho hv (hs hq) t)).le

end ES
