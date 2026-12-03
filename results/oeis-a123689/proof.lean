import OMAStatements.S_oeis_a123689

namespace A123689

open OMA.S_oeis_a123689

theorem memBox (n : ℕ) (p : ℤ × ℤ) :
    p ∈ latticeBox n ↔
      -(n : ℤ) ≤ p.1 ∧ p.1 ≤ (n : ℤ) + 1 ∧ -(n : ℤ) ≤ p.2 ∧ p.2 ≤ (n : ℤ) + 1 := by
  have coord (z : ℤ) :
      z ∈ (Finset.range (2 * n + 2)).image (fun i : ℕ => (i : ℤ) - (n : ℤ)) ↔
        -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) + 1 := by
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨hl, hr⟩
      exact ⟨(z + (n : ℤ)).toNat, by omega, by omega⟩
  simp [latticeBox, coord, and_assoc]

-- In the half square, only coordinates from -n/2 to n/2+1 can occur.
def points (n : ℕ) : List (ℤ × ℤ) :=
  let m := n / 2
  let coords := (List.range (2 * m + 2)).map fun i : ℕ => (i : ℤ) - (m : ℤ)
  coords.flatMap fun i => coords.map fun j => (i, j)

theorem pointsNodup (n : ℕ) : (points n).Nodup := by
  let m := n / 2
  let coords := (List.range (2 * m + 2)).map fun i : ℕ => (i : ℤ) - (m : ℤ)
  have hc : coords.Nodup := List.nodup_range.map (by intro i j h; dsimp at h; omega)
  change (coords.flatMap fun i => coords.map fun j => (i, j)).Nodup
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => hc.map (fun a b h => congrArg Prod.snd h), ?_⟩
  apply List.Pairwise.imp (l := coords) _ hc
  intro i j hij p hi hj
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨b, _, hb⟩ := List.mem_map.mp hj
  exact hij (congrArg Prod.fst hb).symm

theorem pointsFinset (n : ℕ) : (points n).toFinset = latticeBox (n / 2) := by
  ext p
  simp [points, latticeBox, List.mem_flatMap, Finset.mem_image, and_left_comm,
    Prod.ext_iff, eq_comm]

def inside (n : ℕ) (x y : ℝ) (p : ℤ × ℤ) : Prop :=
  ((p.1 : ℝ) - x)^2 + ((p.2 : ℝ) - y)^2 ≤ ((n : ℝ) / 2)^2

noncomputable def insideBool (n : ℕ) (x y : ℝ) (p : ℤ × ℤ) : Bool :=
  @decide (inside n x y p) (by unfold inside; infer_instance)

@[local simp] theorem insideBool_eq (n : ℕ) (x y : ℝ) (p : ℤ × ℤ) :
    insideBool n x y p = true ↔ inside n x y p := by
  simp [insideBool]

theorem insideCoord (n : ℕ) (i : ℤ) (x : ℝ)
    (hx : 0 ≤ x) (hX : x ≤ 1/2) (h : ((i : ℝ) - x)^2 ≤ ((n : ℝ)/2)^2) :
    -(↑(n/2) : ℤ) ≤ i ∧ i ≤ (↑(n/2) : ℤ)+1 := by
  have h0 : 0 ≤ (n : ℝ)/2 := by positivity
  have h' : |(i : ℝ) - x| ≤ (n : ℝ)/2 := by
    simpa only [abs_of_nonneg h0] using sq_le_sq.mp h
  obtain ⟨hl, hr⟩ := abs_le.mp h'
  have hl' : -(n : ℤ) ≤ 2*i := by
    exact_mod_cast (show -(n : ℝ) ≤ 2*(i : ℝ) by linarith)
  have hr' : 2*i ≤ (n : ℤ)+1 := by
    exact_mod_cast (show 2*(i : ℝ) ≤ (n : ℝ)+1 by linarith)
  omega

theorem countPoints (n : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hX : x ≤ 1/2) (hy : 0 ≤ y) (hY : y ≤ 1/2) :
    coveredCount n (x,y) = (points n).countP (insideBool n x y) := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((pointsNodup n).filter _), List.toFinset_filter, pointsFinset]
  change ((latticeBox n).filter (inside n x y)).card = _
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, insideBool_eq, memBox]
  constructor
  · rintro ⟨_, h⟩
    have h' := h
    unfold inside at h'
    have ⟨hl, hr⟩ := insideCoord n p.1 x hx hX (by linarith [sq_nonneg ((p.2 : ℝ)-y)])
    have ⟨hb, ht⟩ := insideCoord n p.2 y hy hY (by linarith [sq_nonneg ((p.1 : ℝ)-x)])
    exact ⟨⟨hl, hr, hb, ht⟩, h⟩
  · rintro ⟨⟨hl, hr, hb, ht⟩, h⟩
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, h⟩

def flipInt (b : Bool) (i : ℤ) : ℤ := if b then 1 - i else i

def flipReal (b : Bool) (x : ℝ) : ℝ := if b then 1 - x else x

theorem flipInt_twice (b : Bool) (i : ℤ) : flipInt b (flipInt b i) = i := by
  cases b <;> simp [flipInt]

theorem flipReal_twice (b : Bool) (x : ℝ) : flipReal b (flipReal b x) = x := by
  cases b <;> simp [flipReal]

theorem flipInt_bounds (b : Bool) {n : ℕ} {i : ℤ}
    (hl : -(n : ℤ) ≤ i) (hr : i ≤ (n : ℤ) + 1) :
    -(n : ℤ) ≤ flipInt b i ∧ flipInt b i ≤ (n : ℤ) + 1 := by
  cases b <;> simp [flipInt] <;> omega

theorem flip_sq (b : Bool) (i : ℤ) (x : ℝ) :
    ((flipInt b i : ℝ) - flipReal b x)^2 = ((i : ℝ) - x)^2 := by
  cases b <;> (simp [flipInt, flipReal]; try ring)

theorem countFlip (n : ℕ) (bx by_ : Bool) (x y : ℝ) :
    coveredCount n (x,y) = coveredCount n (flipReal bx x, flipReal by_ y) := by
  classical
  let f (p : ℤ × ℤ) := (flipInt bx p.1, flipInt by_ p.2)
  have twice (p : ℤ × ℤ) : f (f p) = p := by
    simp [f, flipInt_twice]
  have send (u v : ℝ) (p : ℤ × ℤ)
      (h : p ∈ (latticeBox n).filter (inside n u v)) :
      f p ∈ (latticeBox n).filter (inside n (flipReal bx u) (flipReal by_ v)) := by
    rw [Finset.mem_filter, memBox] at h ⊢
    obtain ⟨⟨hl, hr, hb, ht⟩, hp⟩ := h
    obtain ⟨hl', hr'⟩ := flipInt_bounds bx hl hr
    obtain ⟨hb', ht'⟩ := flipInt_bounds by_ hb ht
    refine ⟨⟨hl', hr', hb', ht'⟩, ?_⟩
    simpa [inside, f, flip_sq] using hp
  change ((latticeBox n).filter (inside n x y)).card =
    ((latticeBox n).filter (inside n (flipReal bx x) (flipReal by_ y))).card
  apply Finset.card_bij' (fun p _ => f p) (fun p _ => f p)
  · exact send x y
  · intro p hp
    simpa only [flipReal_twice] using send _ _ p hp
  · exact fun p _ => twice p
  · exact fun p _ => twice p

theorem countSwap (n : ℕ) (x y : ℝ) :
    coveredCount n (x,y) = coveredCount n (y,x) := by
  classical
  have send (u v : ℝ) (p : ℤ × ℤ) (h : p ∈ (latticeBox n).filter (inside n u v)) :
      p.swap ∈ (latticeBox n).filter (inside n v u) := by
    simp only [Finset.mem_filter, memBox, inside, Prod.fst_swap, Prod.snd_swap] at h ⊢
    exact ⟨⟨h.1.2.2.1, h.1.2.2.2, h.1.1, h.1.2.1⟩, by simpa [add_comm] using h.2⟩
  change ((latticeBox n).filter (inside n x y)).card =
    ((latticeBox n).filter (inside n y x)).card
  refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · exact send x y
  · exact send y x
  · exact fun p _ => Prod.swap_swap p
  · exact fun p _ => Prod.swap_swap p

theorem halfFlip {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    ∃ b : Bool, 0 ≤ flipReal b x ∧ flipReal b x ≤ 1/2 := by
  by_cases h : x ≤ 1/2
  · exact ⟨false, h₀, h⟩
  · exact ⟨true, by simp [flipReal]; linarith, by simp [flipReal]; linarith⟩

theorem reduceCenter {n k : ℕ}
    (h : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1/2 → k ≤ coveredCount n (x,y))
    (x y : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    k ≤ coveredCount n (x,y) := by
  obtain ⟨bx, hx₀', hx₁'⟩ := halfFlip hx₀ hx₁
  obtain ⟨by_, hy₀', hy₁'⟩ := halfFlip hy₀ hy₁
  rw [countFlip n bx by_ x y]
  rcases le_total (flipReal bx x) (flipReal by_ y) with hxy | hyx
  · exact h _ _ hx₀' hxy hy₁'
  · rw [countSwap]
    exact h _ _ hy₀' hyx hx₁'

structure Rect where
  l : ℤ
  r : ℤ
  b : ℤ
  t : ℤ

def InRect (d : ℤ) (c : Rect) (x y : ℝ) : Prop :=
  (c.l : ℝ) ≤ (d : ℝ) * x ∧ (d : ℝ) * x ≤ (c.r : ℝ) ∧
  (c.b : ℝ) ≤ (d : ℝ) * y ∧ (d : ℝ) * y ≤ (c.t : ℝ)

-- A bound at the farthest corner suffices for the entire rectangle.
def farSq (d i u v : ℤ) : ℤ :=
  max ((d*i-u)^2) ((d*i-v)^2)

def boxGood (n : ℕ) (d : ℤ) (c : Rect) (p : ℤ × ℤ) : Bool :=
  decide (4*(farSq d p.1 c.l c.r + farSq d p.2 c.b c.t) ≤ ((n : ℤ)*d)^2)

theorem scaleInside (n : ℕ) (d : ℤ) (hd : 0 < d)
    (x y : ℝ) (p : ℤ × ℤ) :
    inside n x y p ↔
      4*(((d : ℝ)*(p.1 : ℝ)-(d : ℝ)*x)^2 + ((d : ℝ)*(p.2 : ℝ)-(d : ℝ)*y)^2)
        ≤ ((n : ℝ)*(d : ℝ))^2 := by
  unfold inside
  have hh : 0 < (d : ℝ)^2 := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    positivity
  constructor
  · intro h
    nlinarith only [mul_le_mul_of_nonneg_left h hh.le]
  · intro h
    by_contra! h'
    nlinarith only [h, mul_lt_mul_of_pos_left h' hh]

theorem le_farSq (d i u v : ℤ) (x : ℝ)
    (hl : (u : ℝ) ≤ (d : ℝ)*x) (hr : (d : ℝ)*x ≤ (v : ℝ)) :
    ((d : ℝ)*(i : ℝ)-(d : ℝ)*x)^2 ≤ (farSq d i u v : ℝ) := by
  push_cast [farSq]
  have habs := abs_le_max_abs_abs
    (sub_le_sub_left hr ((d : ℝ)*(i : ℝ))) (sub_le_sub_left hl ((d : ℝ)*(i : ℝ)))
  rcases le_total |(d : ℝ)*(i : ℝ)-(v : ℝ)| |(d : ℝ)*(i : ℝ)-(u : ℝ)| with h | h
  · rw [max_eq_right h] at habs
    exact le_max_of_le_left (sq_le_sq.mpr habs)
  · rw [max_eq_left h] at habs
    exact le_max_of_le_right (sq_le_sq.mpr habs)

theorem boxSound {n : ℕ} {d : ℤ} {c : Rect} {p : ℤ × ℤ} {x y : ℝ}
    (hd : 0 < d) (hxy : InRect d c x y) (h : boxGood n d c p = true) :
    inside n x y p := by
  apply (scaleInside n d hd x y p).mpr
  have h' : 4*((farSq d p.1 c.l c.r : ℝ) + (farSq d p.2 c.b c.t : ℝ)) ≤
      ((n : ℝ)*(d : ℝ))^2 := by
    have hi := of_decide_eq_true h
    exact_mod_cast hi
  linarith only [h', le_farSq d p.1 c.l c.r x hxy.1 hxy.2.1,
    le_farSq d p.2 c.b c.t y hxy.2.2.1 hxy.2.2.2]

def sector (s : Bool) (x y : ℝ) : Prop :=
  if s then y ≤ 4*x else 4*x ≤ y

-- For lattice points on the circle centered at the origin, a directional
-- bound handles rectangles that touch the origin.
def radialGood (n : ℕ) (s : Bool) (p : ℤ × ℤ) : Bool :=
  decide (4*(p.1^2+p.2^2) = (n : ℤ)^2 ∧ 4 ≤ p.1+4*p.2 ∧
    (if s then 1 ≤ p.1+p.2 else 1 ≤ p.2))

theorem radialSound {n : ℕ} {s : Bool} {p : ℤ × ℤ} {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) (hs : sector s x y)
    (h : radialGood n s p = true) :
    inside n x y p := by
  obtain ⟨he, hm, ha⟩ := of_decide_eq_true h
  have he' : 4*((p.1 : ℝ)^2+(p.2 : ℝ)^2) = (n : ℝ)^2 := by exact_mod_cast he
  have hm' : 4 ≤ (p.1 : ℝ)+4*(p.2 : ℝ) := by exact_mod_cast hm
  have dot : y ≤ (p.1 : ℝ)*x+(p.2 : ℝ)*y := by
    cases s
    · have hj : 1 ≤ (p.2 : ℝ) := by exact_mod_cast ha
      have hs' : 0 ≤ y-4*x := sub_nonneg.mpr hs
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj) hs',
        mul_nonneg (sub_nonneg.mpr hm') hx]
    · have hj : 1 ≤ (p.1 : ℝ)+(p.2 : ℝ) := by exact_mod_cast ha
      have hs' : 0 ≤ 4*x-y := sub_nonneg.mpr hs
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj) hs',
        mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hxy)]
  have hy₀ : 0 ≤ y := hx.trans hxy
  have hsquares : x^2+y^2 ≤ y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy₀ hx),
      mul_nonneg hy₀ (show 0 ≤ 1-2*y by linarith)]
  unfold inside
  nlinarith only [he', dot, hsquares, hy₀]

def root (d : ℤ) : Rect := ⟨0, d/2, 0, d/2⟩

def always (n : ℕ) (p : ℤ × ℤ) : Bool := boxGood n 2 (root 2) p

def near (i : ℤ) : ℤ := max (-2*i) (2*i-1)

def possible (n : ℕ) (p : ℤ × ℤ) : Bool :=
  decide (near p.1 ^ 2 + near p.2 ^ 2 ≤ (n : ℤ)^2)

theorem nearSound (i : ℤ) {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/2) :
    (near i : ℝ)^2 ≤ (2*(i : ℝ)-2*x)^2 := by
  have h0 : 0 ≤ (near i : ℝ) := by
    have hi : 0 ≤ near i := by
      unfold near
      by_cases h : i ≤ 0
      · exact le_max_of_le_left (by omega)
      · exact le_max_of_le_right (by omega)
    exact_mod_cast hi
  apply sq_le_sq.mpr
  rw [abs_of_nonneg h0]
  push_cast [near]
  exact max_le
    ((show -2*(i : ℝ) ≤ -(2*(i : ℝ)-2*x) by linarith).trans (neg_le_abs _))
    ((show 2*(i : ℝ)-1 ≤ 2*(i : ℝ)-2*x by linarith).trans (le_abs_self _))

theorem possibleSound {n : ℕ} {x y : ℝ} {p : ℤ × ℤ}
    (hx : 0 ≤ x) (hX : x ≤ 1/2) (hy : 0 ≤ y) (hY : y ≤ 1/2)
    (h : inside n x y p) : possible n p = true := by
  apply decide_eq_true
  have hh := (scaleInside n 2 (by decide) x y p).mp h
  norm_num at hh
  have h' : (near p.1 : ℝ)^2 + (near p.2 : ℝ)^2 ≤ (n : ℝ)^2 := by
    nlinarith only [hh, nearSound p.1 hx hX, nearSound p.2 hy hY]
  exact_mod_cast h'

theorem count_partition {α : Type} (l : List α) (p a b : α → Bool)
    (ha : ∀ i ∈ l, a i = true → p i = true)
    (hb : ∀ i ∈ l, p i = true → b i = true) :
    l.countP p = (l.filter a).length + (l.filter fun i => !a i && b i).countP p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ha₁ := ha i (by simp)
    have hb₁ := hb i (by simp)
    have ht := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hb j (by simp [hj]))
    cases h₁ : a i <;> cases h₂ : b i <;> cases h₃ : p i <;>
      simp_all <;> omega

theorem count_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ i ∈ l, p i = true → q i = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih =>
    have h₁ := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    cases hp : p i <;> cases hq : q i <;> (simp_all; try omega)

-- Count points common to the entire half square once and discard points
-- that cannot be covered anywhere in it.
def base (n : ℕ) : ℕ := ((points n).filter (always n)).length

def fringe (n : ℕ) : List (ℤ × ℤ) :=
  (points n).filter fun i => !always n i && possible n i

theorem count_decompose (n : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hX : x ≤ 1/2) (hy : 0 ≤ y) (hY : y ≤ 1/2) :
    coveredCount n (x,y) = base n + (fringe n).countP (insideBool n x y) := by
  rw [countPoints n x y hx hX hy hY]
  apply count_partition
  · intro p _ h
    apply (insideBool_eq _ _ _ _).mpr
    apply boxSound (by decide : (0 : ℤ) < 2) _ h
    unfold InRect root
    norm_num
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p _ h
    exact possibleSound hx hX hy hY ((insideBool_eq _ _ _ _).mp h)

def children (c : Rect) : List Rect :=
  let x := (c.l+c.r)/2
  let y := (c.b+c.t)/2
  [⟨c.l,x,c.b,y⟩, ⟨c.l,x,y,c.t⟩, ⟨x,c.r,c.b,y⟩, ⟨x,c.r,y,c.t⟩]

theorem childCovers {d : ℤ} {c : Rect} {x y : ℝ} (h : InRect d c x y) :
    ∃ e ∈ children c, InRect d e x y := by
  let u := (c.l+c.r)/2
  let v := (c.b+c.t)/2
  obtain ⟨hl, hr, hb, ht⟩ := h
  rcases le_total ((d : ℝ)*x) (u : ℝ) with h₁ | h₁ <;>
    rcases le_total ((d : ℝ)*y) (v : ℝ) with h₂ | h₂
  · exact ⟨⟨c.l,u,c.b,v⟩, by simp [children, u, v], hl, h₁, hb, h₂⟩
  · exact ⟨⟨c.l,u,v,c.t⟩, by simp [children, u, v], hl, h₁, h₂, ht⟩
  · exact ⟨⟨u,c.r,c.b,v⟩, by simp [children, u, v], h₁, hr, hb, h₂⟩
  · exact ⟨⟨u,c.r,v,c.t⟩, by simp [children, u, v], h₁, hr, h₂, ht⟩

def skip (s : Bool) (c : Rect) : Bool :=
  decide (c.t < c.l ∨ (if s then 4*c.r < c.b else c.t < 4*c.l))

theorem skipImpossible {s : Bool} {c : Rect} {x y : ℝ}
    (hxy : x ≤ y) (hs : sector s x y) (hc : InRect 2048 c x y)
    (h : skip s c = true) : False := by
  obtain ⟨hl, hr, hb, ht⟩ := hc
  norm_num at hl hr hb ht
  rcases of_decide_eq_true h with hh | hh
  · have h' : (c.t : ℝ) < (c.l : ℝ) := by exact_mod_cast hh
    linarith
  · cases s
    · have h' : (c.t : ℝ) < 4*(c.l : ℝ) := by exact_mod_cast hh
      have hs' : 4*x ≤ y := hs
      linarith
    · have h' : 4*(c.r : ℝ) < (c.b : ℝ) := by exact_mod_cast hh
      have hs' : y ≤ 4*x := hs
      linarith

theorem or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

def stop (n k b : ℕ) (ps : List (ℤ × ℤ)) (s : Bool) (c : Rect) : Bool :=
  skip s c || decide (k ≤ b + ps.countP fun p => radialGood n s p || boxGood n 2048 c p)

def certificate (n k b : ℕ) (ps : List (ℤ × ℤ)) (s : Bool) : ℕ → Rect → Bool
  | 0, c => stop n k b ps s c
  | fuel + 1, c =>
    stop n k b ps s c || (children c).all (certificate n k b ps s fuel)

theorem certSound {n k b : ℕ} {ps : List (ℤ × ℤ)}
    (hbase : base n = b) (hfringe : fringe n = ps) {s : Bool} {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) (hs : sector s x y)
    {fuel : ℕ} {c : Rect} (hc : InRect 2048 c x y)
    (h : certificate n k b ps s fuel c = true) :
    k ≤ coveredCount n (x,y) := by
  have stopSound (e : Rect) (he : InRect 2048 e x y) (hstop : stop n k b ps s e = true) :
      k ≤ coveredCount n (x,y) := by
    rcases or_true hstop with hskip | hcount
    · exact (skipImpossible hxy hs he hskip).elim
    · rw [count_decompose n hx (hxy.trans hy) (hx.trans hxy) hy, hbase, hfringe]
      apply (of_decide_eq_true hcount).trans
      apply Nat.add_le_add_left
      apply count_mono
      intro p _ hp
      apply (insideBool_eq _ _ _ _).mpr
      rcases or_true hp with hr | hb
      · exact radialSound hx hxy hy hs hr
      · exact boxSound (by decide) he hb
  induction fuel generalizing c with
  | zero => exact stopSound c hc h
  | succ f ih =>
    change (stop n k b ps s c || (children c).all (certificate n k b ps s f)) = true at h
    rcases or_true h with hstop | hchildren
    · exact stopSound c hc hstop
    · obtain ⟨e, he, he'⟩ := childCovers hc
      exact ih he' (List.all_eq_true.mp hchildren e he)

def sample (n : ℕ) (u v : ℤ) (p : ℤ × ℤ) : Bool :=
  boxGood n 200 ⟨u,u,v,v⟩ p

theorem sample_eq (n : ℕ) (u v : ℤ) (p : ℤ × ℤ) :
    sample n u v p = insideBool n ((u : ℝ)/200) ((v : ℝ)/200) p := by
  have hh : (200 : ℝ) * ((u : ℝ)/200) = (u : ℝ) := by ring
  have hh' : (200 : ℝ) * ((v : ℝ)/200) = (v : ℝ) := by ring
  suffices h : sample n u v p = true ↔ inside n ((u : ℝ)/200) ((v : ℝ)/200) p by
    rw [← insideBool_eq] at h
    cases h₁ : sample n u v p <;>
      cases h₂ : insideBool n ((u : ℝ)/200) ((v : ℝ)/200) p <;> simp_all
  rw [scaleInside n 200 (by decide)]
  simp only [sample, boxGood, farSq, max_self, decide_eq_true_eq]
  push_cast
  rw [hh, hh']
  let lhs : ℤ := 4 * (((200 : ℤ)*p.1-u)^2 + (200*p.2-v)^2)
  let rhs : ℤ := ((n : ℤ)*200)^2
  change lhs ≤ rhs ↔ _
  have bridge : lhs ≤ rhs ↔ (lhs : ℝ) ≤ (rhs : ℝ) := Int.cast_le.symm
  rw [bridge]
  dsimp only [lhs, rhs]
  push_cast
  rfl

theorem verified (n k : ℕ) (u v : ℤ) (b : ℕ) (ps : List (ℤ × ℤ))
    (hb : base n = b) (hp : fringe n = ps)
    (hlo : certificate n k b ps false 10 (root 2048) = true)
    (hhi : certificate n k b ps true 10 (root 2048) = true)
    (hu : 0 ≤ u ∧ u ≤ 100) (hv : 0 ≤ v ∧ v ≤ 100)
    (hval : b + ps.countP (sample n u v) = k) :
    a n = k := by
  have lower (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
      k ≤ coveredCount n (x,y) := by
    have hh : InRect 2048 (root 2048) x y := by
      unfold InRect root
      norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rcases le_total (4*x) y with h | h
    · exact certSound hb hp hx hxy hy (show sector false x y from h) hh hlo
    · exact certSound hb hp hx hxy hy (show sector true x y from h) hh hhi
  have hx : 0 ≤ (u : ℝ)/200 ∧ (u : ℝ)/200 ≤ 1/2 := by
    have h₀ : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
    have h₁ : (u : ℝ) ≤ 100 := by exact_mod_cast hu.2
    exact ⟨by linarith, by linarith⟩
  have hy : 0 ≤ (v : ℝ)/200 ∧ (v : ℝ)/200 ≤ 1/2 := by
    have h₀ : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
    have h₁ : (v : ℝ) ≤ 100 := by exact_mod_cast hv.2
    exact ⟨by linarith, by linarith⟩
  have heq : k = coveredCount n ((u : ℝ)/200, (v : ℝ)/200) := by
    rw [count_decompose n hx.1 hx.2 hy.1 hy.2, hb, hp]
    rw [show insideBool n ((u : ℝ)/200) ((v : ℝ)/200) = sample n u v from
      funext fun p => (sample_eq n u v p).symm]
    exact hval.symm
  let attainable : Set ℕ := {m | ∃ center : ℝ × ℝ,
    0 ≤ center.1 ∧ center.1 ≤ 1 ∧ 0 ≤ center.2 ∧ center.2 ≤ 1 ∧
      m = coveredCount n center}
  have hk : k ∈ attainable :=
    ⟨_, hx.1, hx.2.trans (by norm_num), hy.1, hy.2.trans (by norm_num), heq⟩
  change sInf attainable = k
  refine le_antisymm (Nat.sInf_le hk) ?_
  obtain ⟨⟨x,y⟩, hx₀, hx₁, hy₀, hy₁, he⟩ := Nat.sInf_mem (show attainable.Nonempty from ⟨k,hk⟩)
  rw [he]
  exact reduceCenter lower x y hx₀ hx₁ hy₀ hy₁

-- Witness centers below have denominator 200.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value21 : a 21 = 332 := by
  exact verified 21 332 98 99 322 (fringe 21)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value22 : a 22 = 374 := by
  exact verified 22 374 0 1 357 (fringe 22)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value23 : a 23 = 408 := by
  exact verified 23 408 45 100 390 (fringe 23)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value24 : a 24 = 438 := by
  exact verified 24 438 0 1 424 (fringe 24)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value25 : a 25 = 484 := by
  exact verified 25 484 50 100 465 (fringe 25)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value26 : a 26 = 522 := by
  exact verified 26 522 0 1 504 (fringe 26)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value27 : a 27 = 560 := by
  exact verified 27 560 99 99 545 (fringe 27)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value28 : a 28 = 608 := by
  exact verified 28 608 0 25 585 (fringe 28)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value29 : a 29 = 648 := by
  exact verified 29 648 99 99 628 (fringe 29)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value30 : a 30 = 698 := by
  exact verified 30 698 0 97 675 (fringe 30)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value31 : a 31 = 740 := by
  exact verified 31 740 99 99 719 (fringe 31)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value32 : a 32 = 794 := by
  exact verified 32 794 0 1 770 (fringe 32)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value33 : a 33 = 846 := by
  exact verified 33 846 25 100 819 (fringe 33)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value34 : a 34 = 894 := by
  exact verified 34 894 0 1 872 (fringe 34)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value35 : a 35 = 952 := by
  exact verified 35 952 99 99 928 (fringe 35)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value36 : a 36 = 1006 := by
  exact verified 36 1006 0 1 977 (fringe 36)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value37 : a 37 = 1060 := by
  exact verified 37 1060 99 100 1036 (fringe 37)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value38 : a 38 = 1124 := by
  exact verified 38 1124 0 17 1090 (fringe 38)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value39 : a 39 = 1184 := by
  exact verified 39 1184 89 99 1155 (fringe 39)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value40 : a 40 = 1248 := by
  exact verified 40 1248 0 73 1216 (fringe 40)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

end A123689

open A123689 OMA.S_oeis_a123689

theorem OMA.solution : type_of% @OMA.S_oeis_a123689.main := by
  change [a 21, a 22, a 23, a 24, a 25, a 26, a 27, a 28, a 29, a 30,
    a 31, a 32, a 33, a 34, a 35, a 36, a 37, a 38, a 39, a 40] =
    [332, 374, 408, 438, 484, 522, 560, 608, 648, 698, 740, 794, 846, 894, 952, 1006,
      1060, 1124, 1184, 1248]
  rw [value21, value22, value23, value24, value25, value26, value27, value28, value29,
    value30, value31, value32, value33, value34, value35, value36, value37, value38,
    value39, value40]
