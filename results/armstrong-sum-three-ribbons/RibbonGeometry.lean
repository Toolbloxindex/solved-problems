import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

section

-- InnerShell
namespace ArmstrongInnerShell

/-- Tuples of zero-based column heights. -/
structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def Triple.rank (p : Triple) : ℕ := p.x + p.y + p.z

def width (t : ℕ) : ℕ := 6 * t + 4

def ribbonCount (t : ℕ) : ℕ := 4 * t + 3

def offset (t r : ℕ) : ℕ :=
  if r ≤ 2 * width t - 2 then (r + 2 - width t) / 3
  else min (width t) (r / 2) - (ribbonCount t - 1)

/-- The two exterior faces flatten to the coordinates `(y, x + z)`. -/
def tripleAt (t j i : ℕ) : Triple :=
  let r := 3 * j + i
  let y := j + offset t r
  let w := r - y
  ⟨w - width t, y, min w (width t)⟩

def inShell (t : ℕ) (p : Triple) : Prop :=
  p.x ≤ p.y ∧ p.y ≤ p.z ∧ p.z ≤ width t ∧ (p.x = 0 ∨ p.z = width t) ∧
    offset t p.rank + (p.rank - width t) / 3 ≤ p.y ∧
    p.y ≤ offset t p.rank + min (ribbonCount t - 1) (p.rank / 3)

private theorem offset_step (t r : ℕ) :
    offset t (r + 1) = offset t r ∨ offset t (r + 1) = offset t r + 1 := by
  by_cases hnext : r + 1 ≤ 2 * width t - 2
  · have hcur : r ≤ 2 * width t - 2 := by omega
    simp only [offset, ite_eq_left hnext, ite_eq_left hcur]
    omega
  · by_cases hcur : r ≤ 2 * width t - 2
    · have hmin : (r + 1) / 2 ≤ width t := by omega
      simp only [offset, ite_eq_right hnext, ite_eq_left hcur, min_eq_right hmin]
      simp only [width, ribbonCount] at *
      omega
    · simp only [offset, ite_eq_right hnext, ite_eq_right hcur]
      by_cases h₁ : width t ≤ r / 2
      · have h₂ : width t ≤ (r + 1) / 2 := by omega
        simp only [min_eq_left h₁, min_eq_left h₂, true_or]
      · by_cases h₂ : width t ≤ (r + 1) / 2
        · rw [min_eq_left h₂, min_eq_right (by omega : r / 2 ≤ width t)]
          omega
        · rw [min_eq_right (by omega : (r + 1) / 2 ≤ width t),
              min_eq_right (by omega : r / 2 ≤ width t)]
          omega

private theorem height_bounds (t j i : ℕ) (hj : j < ribbonCount t)
    (hi : i < width t + 3) :
    let r := 3 * j + i
    let y := j + offset t r
    2 * y ≤ r ∧ r ≤ 2 * y + width t ∧ y ≤ width t := by
  dsimp [offset]
  split <;> simp only [width, ribbonCount, Nat.min_def] at *
  · omega
  · split <;> omega

theorem tripleAt_rank (t j i : ℕ) (hj : j < ribbonCount t) (hi : i < width t + 3) :
    (tripleAt t j i).rank = 3 * j + i := by
  have h := (height_bounds t j i hj hi).1
  simp only [tripleAt, Triple.rank, Nat.min_def]
  split <;> omega

theorem tripleAt_mem (t j i : ℕ) (hj : j < ribbonCount t) (hi : i < width t + 3) :
    inShell t (tripleAt t j i) := by
  have h := height_bounds t j i hj hi
  unfold inShell
  rw [tripleAt_rank t j i hj hi]
  simp only [tripleAt, Nat.min_def]
  split <;> split <;> omega

/-- Every point of the perforated shell occurs at one ribbon and phase. -/
theorem shell_partition (t : ℕ) (p : Triple) (hp : inShell t p) :
    ∃ ji : ℕ × ℕ,
      (ji.1 < ribbonCount t ∧ ji.2 < width t + 3 ∧ tripleAt t ji.1 ji.2 = p) ∧
      ∀ kj : ℕ × ℕ, (kj.1 < ribbonCount t ∧ kj.2 < width t + 3 ∧
        tripleAt t kj.1 kj.2 = p) → kj = ji := by
  rcases p with ⟨x,y,z⟩
  rcases hp with ⟨hxy,hyz,hz,hface,hlo,hhi⟩
  dsimp only at hxy hyz hz hface
  let r := x + y + z
  change offset t r + (r - width t) / 3 ≤ y at hlo
  change y ≤ offset t r + min (ribbonCount t - 1) (r / 3) at hhi
  let j := y - offset t r
  let i := r - 3 * j
  have hj : j < ribbonCount t := by
    have hcount : 0 < ribbonCount t := by unfold ribbonCount; omega
    simp only [Nat.min_def] at hhi
    split at hhi <;> omega
  have hrj : 3 * j ≤ r := by
    simp only [Nat.min_def] at hhi
    split at hhi <;> omega
  have hi : i < width t + 3 := by
    have h₁ : (r - width t) / 3 ≤ j := by omega
    have h₂ := Nat.mod_lt (r - width t) (by decide : 0 < 3)
    have h₃ := Nat.mod_add_div (r - width t) 3
    change r - 3*j < width t+3
    omega
  have hr : 3 * j + i = r := by omega
  have hy : j + offset t r = y := by omega
  have hji : tripleAt t j i = ⟨x,y,z⟩ := by
    unfold tripleAt
    rw [hr]
    dsimp only
    rw [hy]
    dsimp only [r]
    cases hface with
    | inl hx =>
        have hw : x + y + z - y = z := by omega
        rw [hw, Nat.min_eq_left hz, Nat.sub_eq_zero_of_le hz, hx]
    | inr hz' =>
        have hw : x + y + z - y = x + width t := by omega
        rw [hw, Nat.min_eq_right (by omega : width t ≤ x + width t), Nat.add_sub_cancel, hz']
  refine ⟨(j,i), ⟨hj,hi,hji⟩, ?_⟩
  rintro ⟨j',i'⟩ ⟨hj',hi',hp⟩
  have hr' : 3 * j' + i' = r := by
    rw [← tripleAt_rank t j' i' hj' hi', hp]
    rfl
  have hy' := congrArg Triple.y hp
  change j' + offset t (3 * j' + i') = y at hy'
  rw [hr'] at hy'
  congr <;> omega

/-- Each adjacent pair differs by one positive unit in one coordinate. -/
theorem tripleAt_cover (t j i : ℕ) (hj : j < ribbonCount t) (hi : i + 1 < width t + 3) :
    let p := tripleAt t j i
    let q := tripleAt t j (i+1)
    (q.x = p.x+1 ∧ q.y = p.y ∧ q.z = p.z) ∨
      (q.x = p.x ∧ q.y = p.y+1 ∧ q.z = p.z) ∨
      (q.x = p.x ∧ q.y = p.y ∧ q.z = p.z+1) := by
  let r := 3*j+i
  let y := j+offset t r
  let y' := j+offset t (r+1)
  let w := r-y
  let w' := r+1-y'
  have h : y ≤ r := le_trans (by omega : y ≤ 2*y) (height_bounds t j i hj (by omega)).1
  simp only [tripleAt, show 3*j+(i+1)=r+1 by omega]
  change
    (w'-width t=w-width t+1 ∧ y'=y ∧ min w' (width t)=min w (width t)) ∨
    (w'-width t=w-width t ∧ y'=y+1 ∧ min w' (width t)=min w (width t)) ∨
    (w'-width t=w-width t ∧ y'=y ∧ min w' (width t)=min w (width t)+1)
  rcases offset_step t r with hstay | hshift
  · have hy : y'=y := by dsimp only [y',y]; rw [hstay]
    have hw : w'=w+1 := by dsimp only [w',w]; rw [hy]; omega
    rw [hy, hw]
    by_cases hwcap : w < width t
    · rw [min_eq_left (Nat.le_of_lt hwcap), min_eq_left (by omega : w+1 ≤ width t)]
      exact Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)
    · rw [min_eq_right (by omega : width t ≤ w),
          min_eq_right (by omega : width t ≤ w+1)]
      exact Or.inl ⟨by omega, rfl, rfl⟩
  · have hy : y'=y+1 := by dsimp only [y',y]; rw [hshift]; omega
    have hw : w'=w := by dsimp only [w',w]; rw [hy]; omega
    exact Or.inr (Or.inl ⟨by rw [hw], hy, by rw [hw]⟩)

/-- The ribbons start on the low face and end on the high face. -/
theorem tripleAt_ends (t j : ℕ) (hj : j < ribbonCount t) :
    (tripleAt t j 0).x = 0 ∧ (tripleAt t j (width t + 2)).z = width t := by
  constructor
  · have hr : 3*j+0 ≤ 2*width t-2 := by simp only [width,ribbonCount] at *; omega
    simp only [tripleAt]
    rw [offset, ite_eq_left hr]
    simp only [width,ribbonCount] at *
    omega
  · simp only [tripleAt]
    apply min_eq_right
    let r := 3*j+(width t+2)
    change width t ≤ r-(j+offset t r)
    by_cases hr : r ≤ 2*width t-2
    · rw [offset, ite_eq_left hr]
      simp only [width, ribbonCount, r] at *
      omega
    · rw [offset, ite_eq_right hr]
      simp only [width, ribbonCount, r, Nat.min_def] at *
      split <;> omega

end ArmstrongInnerShell

end

section

-- InnerShellExtension
namespace ArmstrongInnerShell

def fits (n : ℕ) (p : Triple) : Prop := p.x ≤ p.y ∧ p.y ≤ p.z ∧ p.z ≤ n

def unitStep (p q : Triple) : Prop :=
  (q.x = p.x+1 ∧ q.y = p.y ∧ q.z = p.z) ∨
  (q.x = p.x ∧ q.y = p.y+1 ∧ q.z = p.z) ∨
  (q.x = p.x ∧ q.y = p.y ∧ q.z = p.z+1)

structure RibbonCover (n length : ℕ) (I : Type) where
  atPoint : I → ℕ → Triple
  valid : ∀ j i, i < length → fits n (atPoint j i)
  step : ∀ j i, i+1 < length → unitStep (atPoint j i) (atPoint j (i+1))
  unique : ∀ {j k i b}, i < length → b < length → atPoint j i = atPoint k b → j = k ∧ i = b
  complete : ∀ p, fits n p → ∃ j i, i < length ∧ atPoint j i = p

def shift (p : Triple) : Triple := ⟨p.x+1,p.y+1,p.z+1⟩

def low (p : Triple) : Triple := ⟨0,p.y+1,p.z+1⟩

def high (n : ℕ) (p : Triple) : Triple := ⟨p.x+1,p.y+1,n⟩

def unshift (n : ℕ) (p : Triple) : Triple := ⟨p.x-1,p.y-1,min (p.z-1) (n-2)⟩

def prolong {I : Type} {n : ℕ} (old : RibbonCover (n-2) (n+1) I) (j : I) (i : ℕ) : Triple :=
  if i=0 then low (old.atPoint j 0)
  else if i≤n+1 then shift (old.atPoint j (i-1))
  else high n (old.atPoint j n)

private theorem prolong_bounds {I : Type} {n : ℕ} (hn : 2 ≤ n)
    (old : RibbonCover (n-2) (n+1) I) (j : I) (i : ℕ) (hi : i < n+3) :
    fits n (prolong old j i) ∧
      ((prolong old j i).x = 0 ↔ i=0) ∧ ((prolong old j i).z = n ↔ i=n+2) := by
  unfold prolong
  split
  · rename_i hstart
    obtain ⟨_,h₂,h₃⟩ := old.valid j 0 (by omega)
    refine ⟨⟨by simp [low],by simp only [low]; omega,by simp only [low]; omega⟩, ?_, ?_⟩
    · simp [low,hstart]
    · simp only [low]; omega
  · split
    · obtain ⟨h₁,h₂,h₃⟩ := old.valid j (i-1) (by omega)
      simp only [shift, fits]
      omega
    · obtain ⟨h₁,h₂,h₃⟩ := old.valid j n (by omega)
      refine ⟨⟨by simp only [high]; omega,by simp only [high]; omega,by simp [high]⟩, ?_, ?_⟩
      · simp only [high]; omega
      · simp [high, show i=n+2 by omega]

private theorem prolong_step {I : Type} {n : ℕ}
    (old : RibbonCover (n-2) (n+1) I) (hx : ∀ j, (old.atPoint j 0).x=0)
    (hz : ∀ j, (old.atPoint j n).z=n-2) (hn : 2 ≤ n)
    (j : I) (i : ℕ) (hi : i+1 < n+3) :
    unitStep (prolong old j i) (prolong old j (i+1)) := by
  by_cases hstart : i=0
  · subst i
    simp only [Nat.zero_add]
    rw [prolong, ite_eq_left (rfl : (0 : ℕ)=0), prolong,
      ite_eq_right (by decide : ¬ (1 : ℕ)=0), ite_eq_left (by omega : 1 ≤ n+1)]
    exact Or.inl ⟨by simpa only [shift,low,Nat.sub_self] using congrArg (· + 1) (hx j), rfl, rfl⟩
  · by_cases hend : i=n+1
    · subst i
      have hlast : (n+1)-1=n := by omega
      simp only [prolong, ite_eq_right hstart, ite_eq_right (by omega : ¬ n+1+1=0),
        ite_eq_left (by omega : n+1≤n+1), ite_eq_right (by omega : ¬ n+1+1≤n+1), hlast]
      exact Or.inr (Or.inr ⟨rfl, rfl, by simp only [high,shift,hz]; omega⟩)
    · have hnext : (i+1)-1 = (i-1)+1 := by omega
      simp only [prolong, ite_eq_right hstart, ite_eq_right (by omega : ¬ i+1=0),
        ite_eq_left (by omega : i≤n+1), ite_eq_left (by omega : i+1≤n+1), hnext]
      have hs := old.step j (i-1) (by omega)
      unfold unitStep at hs ⊢
      simp only [shift]
      omega

private theorem prolong_unshift {I : Type} {n : ℕ}
    (old : RibbonCover (n-2) (n+1) I) (hx : ∀ j, (old.atPoint j 0).x=0)
    (hz : ∀ j, (old.atPoint j n).z=n-2) (hn : 2 ≤ n)
    (j : I) (i : ℕ) : unshift n (prolong old j i) = old.atPoint j (min (i-1) n) := by
  unfold prolong
  split
  · rename_i hi
    obtain ⟨_,_,h₃⟩ := old.valid j 0 (by omega)
    rw [hi]
    simp only [low, unshift, Nat.add_sub_cancel, Nat.zero_sub, Nat.min_eq_left (Nat.zero_le n),
      Nat.min_eq_left h₃]
    cases hp : old.atPoint j 0 with
    | mk x y z =>
        have hh := hx j
        rw [hp] at hh
        change x=0 at hh
        rw [hh]
  · split
    · rename_i hi
      obtain ⟨_,_,h₃⟩ := old.valid j (i-1) (by omega)
      rw [Nat.min_eq_left (by omega : i-1 ≤ n)]
      simp only [shift, unshift, Nat.add_sub_cancel, Nat.min_eq_left h₃]
    · rename_i hi
      rw [Nat.min_eq_right (by omega : n ≤ i-1)]
      simp only [high, unshift, Nat.add_sub_cancel, Nat.min_eq_right (by omega : n-2 ≤ n-1)]
      cases hp : old.atPoint j n with
      | mk x y z =>
          have hh := hz j
          rw [hp] at hh
          change z=n-2 at hh
          rw [hh]

private theorem prolong_unique {I : Type} {n : ℕ}
    (old : RibbonCover (n-2) (n+1) I) (hx : ∀ j, (old.atPoint j 0).x=0)
    (hz : ∀ j, (old.atPoint j n).z=n-2) (hn : 2 ≤ n)
    {j k : I} {i b : ℕ} (hi : i<n+3) (hb : b<n+3) (heq : prolong old j i=prolong old k b) :
    j=k ∧ i=b := by
  have hh := congrArg (unshift n) heq
  rw [prolong_unshift old hx hz hn, prolong_unshift old hx hz hn] at hh
  have hmid := old.unique (by have := Nat.min_le_right (i-1) n; omega)
    (by have := Nat.min_le_right (b-1) n; omega) hh
  have h₁ := (prolong_bounds hn old j i hi).2
  have h₂ := (prolong_bounds hn old k b hb).2
  rw [heq] at h₁
  have hstart : i=0 ↔ b=0 := h₁.1.symm.trans h₂.1
  have hend : i=n+2 ↔ b=n+2 := h₁.2.symm.trans h₂.2
  refine ⟨hmid.1, ?_⟩
  rcases hmid with ⟨_,hidx⟩
  by_cases hi₀ : i=0
  · omega
  · by_cases hiend : i=n+2
    · omega
    · rw [Nat.min_eq_left (by omega : i-1≤n), Nat.min_eq_left (by omega : b-1≤n)] at hidx
      omega

/-- An exact partition of a subset of the two exterior faces. -/
structure ShellCover (t : ℕ) where
  contains : Triple → Prop
  atPoint : Fin (ribbonCount t) → ℕ → Triple
  face : ∀ p, contains p → fits (width t) p ∧ (p.x=0 ∨ p.z=width t)
  mem : ∀ j i, i<width t+3 → contains (atPoint j i)
  step : ∀ j i, i+1<width t+3 → unitStep (atPoint j i) (atPoint j (i+1))
  unique : ∀ {j k i b}, i<width t+3 → b<width t+3 →
    atPoint j i=atPoint k b → j=k ∧ i=b
  complete : ∀ p, contains p → ∃ j i, i<width t+3 ∧ atPoint j i=p

def canonicalShell (t : ℕ) : ShellCover t where
  contains := inShell t
  atPoint := fun j i => tripleAt t j i
  face := fun _ h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2.1⟩
  mem := fun j i hi => tripleAt_mem t j i j.isLt hi
  step := fun j i hi => tripleAt_cover t j i j.isLt hi
  unique := by
    intro j k i b hi hb heq
    obtain ⟨u,_,hu⟩ := shell_partition t (tripleAt t j i) (tripleAt_mem t j i j.isLt hi)
    have h := (hu (j,i) ⟨j.isLt,hi,rfl⟩).trans (hu (k,b) ⟨k.isLt,hb,heq.symm⟩).symm
    exact ⟨Fin.ext (congrArg Prod.fst h),congrArg Prod.snd h⟩
  complete := by
    intro p hp
    obtain ⟨⟨j,i⟩,⟨hj,hi,h⟩,_⟩ := shell_partition t p hp
    exact ⟨⟨j,hj⟩,i,hi,h⟩

/-- Glue a two-face shell partition to the prolonged inner cover. -/
def extendWith {I : Type} (t : ℕ) (shell : ShellCover t)
    (old : RibbonCover (width t-2) (width t+1) I)
    (hx : ∀ j, (old.atPoint j 0).x=0)
    (hz : ∀ j, (old.atPoint j (width t)).z=width t-2)
    (hLow : ∀ p, fits (width t) p → p.x=0 → p.z<width t →
      (¬shell.contains p ↔ ∃ j, low (old.atPoint j 0)=p))
    (hHigh : ∀ p, fits (width t) p → p.z=width t →
      (¬shell.contains p ↔ ∃ j, high (width t) (old.atPoint j (width t))=p)) :
    RibbonCover (width t) (width t+3) (I ⊕ Fin (ribbonCount t)) where
  atPoint := fun j i => j.elim (fun k => prolong old k i) (fun k => shell.atPoint k i)
  valid := by
    have hn : 2 ≤ width t := by unfold width; omega
    intro j i hi
    rcases j with k | k
    · exact (prolong_bounds hn old k i hi).1
    · exact (shell.face _ (shell.mem k i hi)).1
  step := by
    have hn : 2 ≤ width t := by unfold width; omega
    intro j i hi
    rcases j with k | k
    · exact prolong_step old hx hz hn k i hi
    · exact shell.step k i hi
  unique := by
    have hn : 2 ≤ width t := by unfold width; omega
    have hdisj (j : I) (i : ℕ) (hi : i<width t+3) : ¬shell.contains (prolong old j i) := by
      have ⟨hp,hleft,hright⟩ := prolong_bounds hn old j i hi
      by_cases hstart : i=0
      · have hzlt : (prolong old j i).z<width t := lt_of_le_of_ne hp.2.2 (by
          intro hz'; have := hright.mp hz'; omega)
        exact (hLow _ hp (hleft.mpr hstart) hzlt).mpr ⟨j, by simp only [prolong, ite_eq_left hstart]⟩
      · by_cases hend : i=width t+2
        · exact (hHigh _ hp (hright.mpr hend)).mpr
            ⟨j, by simp only [prolong, ite_eq_right hstart, ite_eq_right (by omega : ¬ i≤width t+1)]⟩
        · intro hin
          rcases (shell.face _ hin).2 with h | h
          · exact hstart (hleft.mp h)
          · exact hend (hright.mp h)
    intro j k i b hi hb heq
    rcases j with j | j <;> rcases k with k | k
    · obtain ⟨hk,hs⟩ := prolong_unique old hx hz hn hi hb heq
      exact ⟨congrArg Sum.inl hk,hs⟩
    · change prolong old j i = shell.atPoint k b at heq
      exact False.elim (hdisj j i hi (heq.symm ▸ shell.mem k b hb))
    · change shell.atPoint j i = prolong old k b at heq
      exact False.elim (hdisj k b hb (heq ▸ shell.mem j i hi))
    · obtain ⟨hk,hs⟩ := shell.unique hi hb heq
      exact ⟨congrArg Sum.inr hk,hs⟩
  complete := by
    intro p hp
    by_cases hs : shell.contains p
    · obtain ⟨j,i,hi,heq⟩ := shell.complete p hs
      exact ⟨Sum.inr j,i,hi,heq⟩
    · by_cases hz' : p.z=width t
      · obtain ⟨j,hj⟩ := (hHigh p hp hz').mp hs
        refine ⟨Sum.inl j,width t+2,by omega,?_⟩
        change prolong old j (width t+2)=p
        simpa only [prolong, ite_eq_right (by omega : ¬ width t+2=0),
          ite_eq_right (by omega : ¬ width t+2≤width t+1)] using hj
      · by_cases hx' : p.x=0
        · obtain ⟨j,hj⟩ := (hLow p hp hx' (lt_of_le_of_ne hp.2.2 hz')).mp hs
          refine ⟨Sum.inl j,0,by omega,?_⟩
          change prolong old j 0=p
          rw [prolong, ite_eq_left (rfl : (0 : ℕ)=0)]
          exact hj
        · let q : Triple := ⟨p.x-1,p.y-1,p.z-1⟩
          have hq : fits (width t-2) q := by
            obtain ⟨h₁,h₂,h₃⟩ := hp
            change p.x-1≤p.y-1 ∧ p.y-1≤p.z-1 ∧ p.z-1≤width t-2
            omega
          obtain ⟨j,i,hi,hji⟩ := old.complete q hq
          refine ⟨Sum.inl j,i+1,by omega,?_⟩
          change prolong old j (i+1)=p
          simp only [prolong, ite_eq_right (by omega : ¬i+1=0),
            ite_eq_left (by omega : i+1≤width t+1), Nat.add_sub_cancel, hji, shift, q]
          cases p with
          | mk x y z =>
              obtain ⟨h₁,h₂,_⟩ := hp
              have hx₀ : 0 < x := by exact Nat.pos_of_ne_zero hx'
              have hxy : x ≤ y := h₁
              have hyz : y ≤ z := h₂
              rw [show x-1+1=x by omega,show y-1+1=y by omega,show z-1+1=z by omega]


/-- Glue the canonical shell to any exact inner cover with the stated boundary ports. -/
def extend {I : Type} (t : ℕ)
    (old : RibbonCover (width t-2) (width t+1) I)
    (hx : ∀ j, (old.atPoint j 0).x=0)
    (hz : ∀ j, (old.atPoint j (width t)).z=width t-2)
    (hLow : ∀ p, fits (width t) p → p.x=0 → p.z<width t →
      (¬inShell t p ↔ ∃ j, low (old.atPoint j 0)=p))
    (hHigh : ∀ p, fits (width t) p → p.z=width t →
      (¬inShell t p ↔ ∃ j, high (width t) (old.atPoint j (width t))=p)) :
    RibbonCover (width t) (width t+3) (I ⊕ Fin (ribbonCount t)) :=
  extendWith t (canonicalShell t) old hx hz hLow hHigh

end ArmstrongInnerShell

end

section

-- FiniteCoverTable
namespace ArmstrongInnerShell

/-- A finite path table and its inverse lookup give a ribbon cover
after the two round trips, vertex bounds, and individual edges are checked. -/
def coverOfTables {n length count : ℕ}
    (point : Fin count → Fin length → Triple)
    (owner : ℕ → ℕ → ℕ → Fin count × Fin length)
    (valid : ∀ j i, fits n (point j i))
    (step : ∀ j (i : Fin length) (h : i.val+1 < length),
      unitStep (point j i) (point j ⟨i.val+1,h⟩))
    (lookupPoint : ∀ j i, let p := point j i; owner p.x p.y p.z = (j,i))
    (lookupOwner : ∀ x y z : Fin (n+1), x.val ≤ y.val → y.val ≤ z.val →
      let o := owner x.val y.val z.val; point o.1 o.2 = ⟨x.val,y.val,z.val⟩) :
    RibbonCover n length (Fin count) where
  atPoint j i := if h : i < length then point j ⟨i,h⟩ else ⟨0,0,0⟩
  valid := by
    intro j i hi
    simpa only [dite_eq_left hi] using valid j ⟨i,hi⟩
  step := by
    intro j i hi
    have h : i < length := by omega
    simpa only [dite_eq_left h,dite_eq_left hi] using step j ⟨i,h⟩ hi
  unique := by
    intro j k i b hi hb h
    simp only [dite_eq_left hi,dite_eq_left hb] at h
    have ho := congrArg (fun p => owner p.x p.y p.z) h
    rw [lookupPoint,lookupPoint] at ho
    exact ⟨congrArg Prod.fst ho,congrArg (fun o => o.2.val) ho⟩
  complete p hp := by
    obtain ⟨hxy,hyz,hz⟩ := hp
    let o := owner p.x p.y p.z
    have h := lookupOwner ⟨p.x,by omega⟩ ⟨p.y,by omega⟩ ⟨p.z,by omega⟩ hxy hyz
    refine ⟨o.1,o.2.val,o.2.isLt,?_⟩
    simpa only [dite_eq_left o.2.isLt] using h

end ArmstrongInnerShell

end

section

-- SmallCheck
namespace ArmstrongTableCheck

private def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => (p k && allBelow p k)

private theorem sound {p : Nat → Bool} {n : Nat} (h : allBelow p n = true) :
    ∀ k, k<n → p k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    intro k hk
    by_cases e : k=n
    · exact e ▸ hl
    · exact ih hr k (by omega)

def scan {n : Nat} (p : Fin n → Bool) : Bool :=
  allBelow (fun i => if hi : i<n then p ⟨i,hi⟩ else false) n

theorem atIndex {n : Nat} {p : Fin n → Bool} (h : scan p = true) (i : Fin n) : p i = true := by
  have hi := sound h i.val i.isLt
  simpa [i.isLt] using hi

theorem checked₂ {m n : Nat} {P : Fin m → Fin n → Prop} [∀ i j, Decidable (P i j)]
    (h : scan (fun i => scan (fun j => decide (P i j))) = true) : ∀ i j, P i j :=
  fun i j => of_decide_eq_true (atIndex (atIndex h i) j)

theorem checked₃ {m n r : Nat} {P : Fin m → Fin n → Fin r → Prop} [∀ i j k, Decidable (P i j k)]
    (h : scan (fun i => scan (fun j => scan (fun k => decide (P i j k)))) = true) : ∀ i j k, P i j k :=
  fun i j k => of_decide_eq_true (atIndex (atIndex (atIndex h i) j) k)
end ArmstrongTableCheck

end
