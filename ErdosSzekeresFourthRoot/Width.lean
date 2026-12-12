module

public import ErdosSzekeresFourthRoot.Forward

/-! Dyadic intervals and the width of one partition class. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

abbrev Signal := ℕ → ℤ

def height (m : ℕ) (w : Walk) (t : ℕ) : ℤ := 2 * (w (min t m) : ℤ) - min t m
def Speed (w : Signal) := ∀ i j : ℕ, i ≤ j → (w i - w j).natAbs ≤ j - i

variable {w v : Signal} {m h k K i j s t u r : ℕ} {f : Walk}

theorem height_speed (m : ℕ) (hw : Stair f) : Speed (height m f) := by
  intro i j hij
  have he : min i m ≤ min j m := by omega
  have := hw.mono he
  have := hw.pace _ _ he
  unfold height
  omega

def osc (w : Signal) (i j : ℕ) :=
  (Icc i j ×ˢ Icc i j).sup fun z => (w z.1 - w z.2).natAbs

theorem osc_bound (w : Signal) (hs : i ≤ s) (hs' : s ≤ j) (ht : i ≤ t) (ht' : t ≤ j) :
    (w s - w t).natAbs ≤ osc w i j :=
  Finset.le_sup (f := fun z : ℕ × ℕ => (w z.1 - w z.2).natAbs)
    (show (s,t) ∈ Icc i j ×ˢ Icc i j from
      mem_product.mpr ⟨mem_Icc.mpr ⟨hs,hs'⟩,mem_Icc.mpr ⟨ht,ht'⟩⟩)

structure Covered (h i j : ℕ) (w v : Signal) : Prop where
  across : (w i - v j).natAbs ≤ j - i
  start : ∀ t, i ≤ t → t ≤ j → (w i - v t).natAbs ≤ t - i ∨ (v i - v t).natAbs ≤ h
  finish : ∀ s, i ≤ s → s ≤ j → (w s - v j).natAbs ≤ j - s ∨ (w s - w j).natAbs ≤ h
  inside : ∀ s t, i ≤ s → s ≤ t → t ≤ j →
    (w s - v t).natAbs ≤ t - s ∨ (w s - v t).natAbs < 3*h

theorem covered_small (hij : i + 2*h ≤ j) (hi : (w i - v i).natAbs < h)
    (hw : osc w i j ≤ h) (hv : osc v i j ≤ h) : Covered h i j w v := by
  have hle : i ≤ j := by omega
  constructor
  · have := osc_bound v le_rfl hle hle le_rfl
    omega
  · exact fun t ht ht' => Or.inr ((osc_bound v le_rfl hle ht ht').trans hv)
  · exact fun s hs hs' => Or.inr ((osc_bound w hs hs' hle le_rfl).trans hw)
  intro s t his hst htj
  have := osc_bound v le_rfl hle (his.trans hst) htj
  have := osc_bound w his (hst.trans htj) le_rfl hle
  omega

theorem covered_exact (hw : Speed w) (hv : Speed v) (hi : (w i - v i).natAbs < h)
    (he : w (i+h) = v (i+h)) (hj : i+h+h = j) : Covered h i j w v := by
  have hl := hw i (i+h) (by omega)
  have hr := hv (i+h) j (by omega)
  constructor
  · omega
  · intro t hit htj
    rcases le_total t (i+h) with h'|h'
    · have := hv i t hit
      omega
    have := hv _ _ h'
    omega
  · intro s his hsj
    rcases le_total s (i+h) with h'|h'
    · have := hw _ _ h'
      omega
    have := hw s j hsj
    omega
  intro s t his hst htj
  rcases le_total t (i+h) with h'|h'
  · have := hw i s his
    have := hv i t (his.trans hst)
    omega
  rcases le_total s (i+h) with h''|h''
  · have := hw _ _ h''
    have := hv _ _ h'
    omega
  have := hw _ _ h''
  have := hv _ _ h'
  omega

theorem Covered.join (hw : Speed w) (hv : Speed v) (hi : i ≤ u) (hj : u ≤ j)
    (he : (w u - v u).natAbs < h) (hl : Covered h i u w v) (hr : Covered h u j w v) :
    Covered h i j w v := by
  constructor
  · have := hl.across
    have := hv _ _ hj
    omega
  · intro t hit htj
    rcases le_total t u with h'|h'
    · exact hl.start _ hit h'
    have := hl.across
    have := hv _ _ h'
    omega
  · intro s his hsj
    rcases le_total s u with h'|h'
    · have := hr.across
      have := hw _ _ h'
      omega
    exact hr.finish _ h' hsj
  intro s t his hst htj
  rcases le_total t u with ht|ht
  · exact hl.inside _ _ his hst ht
  rcases le_total u s with hs|hs
  · exact hr.inside _ _ hs hst htj
  have := hl.finish _ his hs
  have := hr.start _ ht htj
  have := hw _ _ hs
  have := hv _ _ ht
  omega

def width (h k : ℕ) := h * 2^k

def Match (h k i : ℕ) (w v : Signal) :=
  (osc w i (i + width h (k+1)) ≤ h ∧ osc v i (i + width h (k+1)) ≤ h) ∨
  (if k = 0 then w (i + width h k) = v (i + width h k)
    else (w (i + width h k) - v (i + width h k)).natAbs < h)

theorem width_succ (h k : ℕ) : width h (k+1) = width h k + width h k := by
  simp [width,pow_succ,mul_add,mul_two]

theorem width_pos (_hh : 0 < h) (k : ℕ) : h ≤ width h k :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem dyadic_cover (hw : Speed w) (hv : Speed v) (hh : 0 < h)
    (hi : (w i - v i).natAbs < h) (hm : ∀ a ≤ k, ∀ b : ℕ, i ≤ b * width h (a+1) →
      b * width h (a+1) + width h (a+1) ≤ i + width h (k+1) →
      Match h a (b * width h (a+1)) w v)
    (hd : ∃ n, i = n * width h (k+1)) :
    Covered h i (i + width h (k+1)) w v := by
  induction k generalizing i with
  | zero =>
    obtain ⟨n,hn⟩ := hd
    have hu := hm _ le_rfl n (by omega) (by omega)
    rw [← hn] at hu
    rcases hu with hs|hs
    · exact covered_small (by rw [width_succ]; have := width_pos hh 0; omega) hi hs.1 hs.2
    · simp [width] at hs
      exact covered_exact hw hv hi hs (by simp [width,mul_two,add_assoc])
  | succ k ih =>
    obtain ⟨n,hn⟩ := hd
    have hu := hm _ le_rfl n (by omega) (by omega)
    rw [← hn] at hu
    rcases hu with hs|hs
    · apply covered_small _ hi hs.1 hs.2
      rw [width_succ]
      have := width_pos hh (k+1)
      omega
    simp only [Nat.succ_ne_zero,ite_false] at hs
    have hlen := width_succ h (k+1)
    have hmul : i = (n+n) * width h (k+1) := by rw [hn,hlen,mul_add,add_mul]
    have hl := ih hi (fun a ha b hb hb' => hm a (by omega) b hb (by omega)) ⟨_,hmul⟩
    have hr := ih hs (fun a ha b hb hb' => hm a (by omega) b (by omega) (by omega))
      ⟨n+n+1,by rw [add_mul (n+n) 1,one_mul,← hmul]⟩
    rw [hlen,← add_assoc]
    exact Covered.join hw hv (by omega) (by omega) hs hl hr


abbrev Node := ℕ × ℕ
def nodes (K : ℕ) := range K ×ˢ range (2^K)

def Node.left (h : ℕ) (z : Node) := z.2 * width h (z.1+1)
def Node.right (h : ℕ) (z : Node) := Node.left h z + width h (z.1+1)
def Node.mid (h : ℕ) (z : Node) := Node.left h z + width h z.1

theorem cover_all (hw : Speed w) (hv : Speed v) (hh : 0 < h) (hK : 0 < K)
    (hi : w 0 = v 0) (hm : ∀ z ∈ nodes K, Match h z.1 (Node.left h z) w v) :
    Covered h 0 (width h K) w v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [← zero_add (width h (k+1))]
  apply dyadic_cover hw hv hh (by rw [hi]; simp [hh]) _ ⟨0,by simp⟩
  intro a ha b _ hb
  have hwid := width_pos hh (a+1)
  have he : b < 2^(k+1) := by
    by_contra! h'
    have hle := Nat.mul_le_mul h' hwid
    rw [mul_comm (2^(k+1)) h] at hle
    change width h (k+1) ≤ _ at hle
    omega
  exact hm (a,b) (mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr he⟩)

variable {c : ℝ} {S : Points} {x y : Rank} {A U : ℕ}

theorem narrow_of_match (hl : Labels c S A U x y) (hh : 0 < h) (hK : 0 < K)
    (hm : A + U ≤ width h K)
    (he : ∀ p ∈ S, ∀ q ∈ S, ∀ z ∈ nodes K, Match h z.1 (Node.left h z)
      (height (A+U) (path U x y p)) (height (A+U) (path U x y q))) :
    Narrow c S x y (3*h-1) := by
  have hc : ∀ p ∈ S, ∀ q ∈ S, Covered h 0 (width h K)
      (height (A+U) (path U x y p)) (height (A+U) (path U x y q)) := by
    intro p hp q hq
    apply cover_all (height_speed _ (path_stair _ _ _ _))
      (height_speed _ (path_stair _ _ _ _)) hh hK _ (he p hp q hq)
    simp [height,path_zero]
  have step : ∀ p ∈ S, ∀ q ∈ S, X c p < X c q →
      x q (slope c 1 p q) + 1 ≤ x p (slope c 1 p q) + (3*h-1) ∧
      y q (-slope c 1 p q) + 1 ≤ y p (-slope c 1 p q) + (3*h-1) := by
    intro p hp q hq hpq
    let a := slope c 1 p q
    let i := x p a + U - y p (-a)
    let j := x q a + U - y q (-a)
    have h1 := hl.cap.bound p hp a
    have h2 := hl.cap.bound q hq a
    have h3 := hl.cup.bound p hp (-a)
    have h4 := hl.cup.bound q hq (-a)
    have hi : i ≤ A+U := by unfold i; omega
    have hj : j ≤ A+U := by unfold j; omega
    have hx : x p a < x q a := (hl.growth hp hq hpq).1
    have hy : y p (-a) < y q (-a) := (hl.growth hp hq hpq).2
    have h5 : path U x y p i = x p a := path_fit hl hp a
    have h6 : path U x y q j = x q a := path_fit hl hq a
    change x q a + 1 ≤ x p a + _ ∧ y q (-a) + 1 ≤ y p (-a) + _
    rcases le_total i j with hij|hij
    · have h7 := (hc p hp q hq).inside i j (Nat.zero_le _) hij (hj.trans hm)
      simp only [height, min_eq_left hi, min_eq_left hj, h5, h6] at h7
      unfold i j at h7 hij
      omega
    have h7 := (hc q hq p hp).inside j i (Nat.zero_le _) hij (hi.trans hm)
    simp only [height, min_eq_left hi, min_eq_left hj, h5, h6] at h7
    unfold i j at h7 hij
    omega
  refine ⟨fun p hp q hq h => (step p hp q hq h).1,?_⟩
  intro p hp q hq h
  rw [slope_neg]
  exact (step p hp q hq h).2

end ES
