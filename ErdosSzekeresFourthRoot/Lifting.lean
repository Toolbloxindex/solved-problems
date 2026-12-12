module

public import ErdosSzekeresFourthRoot.Checkpoint

/-!
# Comparing compressed paths

The path used here is the lower envelope of all completions through the prescribed
rank pairs. Its comparison with a second path can be tested coordinate by
coordinate at a single time, without choosing adjacent prescribed vertices.
-/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {c b : ℝ} {S Y : Points} {p : Pt} {A A' U U' d a i j r z n u : ℕ}
    {x y x' y' : Rank} {k : Table} {C : Finset ℕ}

theorem Score.left (h : Score C S k d a p r u n) (hk : Control Y A' k) (hs : S ⊆ Y)
    (he : Agree C d a k S) (hp : p ∈ S) (ha : 0 < a) (hu : u ≤ k p r)
    (hi : i ∈ C) (hiz : i ≤ z) (hrz : r ≤ z) : n + low C d a k p i ≤ z := by
  obtain ⟨w,hw,hwi,hb⟩ := first_level hk hs he hp hi
  have hd : low C d a k p i ≤ d := low_le.trans loss_cap
  rcases le_total w r with hwr|hrw
  · exact (h.2.1 w hw hwr _ hd hb).trans hrz
  have hm := hb p hp
  rcases h.2.2 with he'|he'|⟨j,hj,hrj,hcredit⟩
  · have := hk.mono p (hs hp) hrw
    omega
  · omega
  have := loss_lt (C := C) (d := d) (p := p) (k := k) (r := j) ha
  rcases le_total w j with hwj|hjw
  · have := loss_at (p := p) (k := k) (d := d) hw hwj
    omega
  have := loss_at (p := p) (k := k) (d := d) hw le_rfl
  have := loss_step (d := d) hk (hs hp) hj hjw
  omega

theorem score_right (hp : p ∈ S) (ha : 0 < a) (hj : j ∈ C) (hzj : z ≤ j)
    (hzr : z ≤ r) (hu : ∀ i < r, k p i ≤ u) (hmono : Monotone (k p)) :
    z ≤ score C S k d a p r u + low C d a k p j + a := by
  by_cases h : z ≤ low C d a k p j + a
  · omega
  let m := z - (low C d a k p j + a)
  have he : m + low C d a k p j + a = z := by unfold m; omega
  have hv := loss_lt (C := C) (d := d) (p := p) (k := k) (r := j) ha
  have hc : Score C S k d a p r u m := by
    refine ⟨by omega,?_,?_⟩
    · intro w hw hwr l hl hb
      have := hb p hp
      rcases le_total w j with hwj|hjw
      · have := loss_at (d := d) (p := p) (k := k) hw hwj
        omega
      have := loss_at (d := d) (p := p) (k := k) hj le_rfl
      have := hmono hjw
      omega
    rcases lt_or_ge j r with hjr|hrj
    · have := hu j hjr
      have := loss_at (d := d) (p := p) (k := k) hj le_rfl
      omega
    exact Or.inr (Or.inr ⟨j,hj,hrj,by omega⟩)
  have := hc.le
  omega

/-- Two inequalities at a single coordinate value. The sign of the error
depends on which side of that coordinate the old rank occupies. -/
def Tracks (x x' : Rank) (p : Pt) (z M D : ℕ) :=
  ∀ t, (x p t ≤ z → x' p t + M ≤ z + D) ∧ (z ≤ x p t → z ≤ x' p t + M + D)

theorem rebuild_tracks (ho : Ordered c Y) (hg : InGeneralPosition Y) (hb : b ≠ 0)
    (hv : Valid c b Y A x) (hu : Capacity c b Y A') (ha : 0 < a)
    (hs : S ⊆ Y) (he : Agree C d a (best c b Y x) S) (hp : p ∈ S)
    (hi : i ∈ C) (hiz : i ≤ z) (hj : j ∈ C) (hzj : z ≤ j) {M D : ℕ}
    (h1 : M ≤ low C d a (best c b Y x) p i + D)
    (h2 : low C d a (best c b Y x) p j + a ≤ M + D) :
    Tracks x (rebuild c b Y S x C d a) p z M D := by
  intro t
  have hk := best_control ho hv hu
  unfold rebuild
  constructor
  · intro h
    have := (score_spec C (best c b Y x) d a (x p t) (rank c b Y p t) hp).left hk hs he hp ha
      (best_above ho hv (hs hp) t) hi hiz h
    omega
  intro h
  have := score_right (d := d) hp ha hj hzj h (fun _ => best_below ho hv hg hb hu (hs hp)
    (t := t)) (hk.mono p (hs hp))
  omega

theorem path_start (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) :
    i ≤ path U x y p i + U := by
  by_cases hi : U ≤ i
  · have h : i - U ≤ path U x y p i := Nat.le_findGreatest (Nat.sub_le i U) (Or.inl (by omega))
    omega
  omega

theorem path_max (hL : Labels c S A U x y) (hp : p ∈ S) (i : ℕ) (t : ℝ) :
    x p t ≤ path U x y p i ∨ i + y p (-t) ≤ path U x y p i + U := by
  by_contra! h
  have hu := hL.cup.bound p hp (-t)
  have hj : path U x y p i + 1 ≤ i := by omega
  have : path U x y p i + 1 ≤ path U x y p i :=
    Nat.le_findGreatest hj (Or.inr ⟨t,h.1,by omega⟩)
  omega

def coPath (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) := path U x y p i + U - i

theorem path_case (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) :
    path U x y p i = 0 ∨ coPath U x y p i = 0 ∨
    ∃ t, path U x y p i ≤ x p t ∧ coPath U x y p i ≤ y p (-t) := by
  unfold coPath
  rcases path_law U x y p i with h|⟨t,⟨ht,ht'⟩|ht⟩
  · omega
  · exact Or.inr (Or.inr ⟨t,ht,by omega⟩)
  · omega

theorem path_end (hL : Labels c S A U x y) (hp : p ∈ S) (hi : i ≤ A + U) :
    path U x y p i ≤ A := by
  rcases path_law U x y p i with h|⟨t,⟨ht,_⟩|ht⟩
  · omega
  · exact ht.trans (hL.cap.bound p hp t)
  · omega

theorem path_eqn (U : ℕ) (x y : Rank) (p : Pt) (i : ℕ) :
    coPath U x y p i + i = path U x y p i + U :=
  Nat.sub_add_cancel (path_start U x y p i)

theorem compare_paths (h : Labels c Y A U x y) (hp : p ∈ Y)
    (h' : Labels c S A' U' x' y') (hp' : p ∈ S) {M N D : ℕ}
    (ht : j + M + U = i + N + U')
    (hx : Tracks x x' p (path U x y p i) M D) (hy : Tracks y y' p (coPath U x y p i) N D)
    (hm : M ≤ path U x y p i + D) (hn : N ≤ coPath U x y p i + D) :
    path U x y p i ≤ path U' x' y' p j + M + D ∧
    path U' x' y' p j + M ≤ path U x y p i + D := by
  have he := path_eqn U x y p i
  have he' := path_eqn U' x' y' p j
  constructor
  · rcases path_case U x y p i with h0|h0|⟨t,htx,hty⟩
    · omega
    · omega
    have hu := (hx t).2 htx
    have hv := (hy (-t)).2 hty
    have := path_max h' hp' j t
    omega
  rcases path_case U' x' y' p j with h0|h0|⟨t,htx,hty⟩
  · omega
  · omega
  rcases path_max h hp i t with hu|hu
  · have := (hx t).1 hu
    omega
  have := (hy (-t)).1 (show y p (-t) ≤ coPath U x y p i by omega)
  omega

end ES
