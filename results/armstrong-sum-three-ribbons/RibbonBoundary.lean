import RibbonLabels
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Basic
import RibbonGeometry

section

-- OpeningRows
namespace ArmstrongInnerShell.Interface

private theorem unrestricted_shift (s t : ℤ) (hs : 0≤s) (ht : 0≤t) :
    unrestricted (s+6*t)=unrestricted s+t := by
  simp only [unrestricted,show ¬s<0 by omega,show ¬s+6*t<0 by omega,↓reduceIte]
  have h₂ : (s+6*t+2)/2=(s+2)/2+3*t := by omega
  have h₃ : (s+6*t+2)/3=(s+2)/3+2*t := by omega
  rw [h₂,h₃]
  omega

private theorem opening_high_zero (t r d : ℤ) (ht : 0≤t) (hr : 0≤r)
    (hr' : r<6*t+2) (hd : 0≤d) (hd' : d≤1) :
    oldPortCount (6*t+2) (3*(6*t+2)-r) d=0 := by
  let n := 6*t+2
  let v := 3*n-r-d
  change unrestricted (v-4)-unrestricted (v-n-2)-unrestricted (v-n-1)+unrestricted (v-2*n+1)=0
  have ha : v-4=(v-n-2)+6*t := by dsimp [n]; omega
  have hb : v-n-1=(v-2*n+1)+6*t := by dsimp [n]; omega
  have h₀ : 0≤v-n-2 := by dsimp [v,n]; omega
  have h₁ : 0≤v-2*n+1 := by dsimp [v,n]; omega
  rw [ha,hb,unrestricted_shift _ _ h₀ ht,unrestricted_shift _ _ h₁ ht]
  omega

private theorem opening_low_upper (n r d : ℤ) (hn : 8≤n) (hr : 0≤r)
    (hr' : r<n) (hd : 0≤d) (hd' : d≤1) :
    upperRow n r d = if r=0 ∧ d=1 then -1 else (r-d+1)/3 := by
  unfold upperRow oldPortCount
  dsimp only
  simp only [unrestricted,show (r-d)/2≤n-d by omega,
    show r-d-n-2<0 by omega,show r-d-n-1<0 by omega,
    show r-d-2*n+1<0 by omega,↓reduceIte,Int.sub_zero,Int.add_zero]
  split <;> split <;> omega

/-- The opening interval has the simple modulo-three bounds. At rank zero
the signed upper bound of the empty inner interval is -1. -/
theorem opening_row_bounds (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2) :
    rowBounds (3*(k:ℤ)+2) (r:ℤ) =
      ((0,((r:ℤ)+1)/3),(1,if r=0 then -1 else (r:ℤ)/3)) := by
  have hn' : 6*((k:ℤ)/2)+2=3*(k:ℤ)+2 := by omega
  have hl (d : ℤ) (h₀ : 0≤d) (h₁ : d≤1) :
      lowerRow (3*(k:ℤ)+2) (r:ℤ) d=d := by
    have hz := opening_high_zero ((k:ℤ)/2) (r:ℤ) d (by omega) (by omega) (by omega) h₀ h₁
    rw [hn'] at hz
    unfold lowerRow upperRow
    rw [hz]
    split <;> omega
  have hwidth : (8:ℤ)≤3*(k:ℤ)+2 := by omega
  have hr₀ : (0:ℤ)≤(r:ℤ) := by omega
  have hr₁ : (r:ℤ)<3*(k:ℤ)+2 := by omega
  have ho := opening_low_upper _ _ 0 hwidth hr₀ hr₁ (by decide) (by decide)
  have hi := opening_low_upper _ _ 1 hwidth hr₀ hr₁ (by decide) (by decide)
  unfold rowBounds
  rw [hl 0 (by decide) (by decide),hl 1 (by decide) (by decide),ho,hi]
  have he : (((r:ℤ) - 1 + 1) / 3)=((r:ℤ)/3) := by omega
  rw [he]
  by_cases h : r=0
  · subst r; rfl
  · have hf : ¬((r:ℤ)=0 ∧ (1:ℤ)=1) := by omega
    rw [ite_eq_right hf,ite_eq_right h]
    simp

def openingRow (r : ℕ) (p : Position) : Prop :=
  if p.1 then 1≤p.2 ∧ p.2≤r/3 else p.2≤(r+1)/3

theorem opening_row_model (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2)
    (p : Position) :
    inRow (rowBounds (3*(k:ℤ)+2) (r:ℤ)) p ↔ openingRow r p := by
  rw [opening_row_bounds k r hk hn hr]
  rcases p with ⟨a,y⟩
  cases a <;> simp [inRow,openingRow] <;> omega

/-- The opening A and B labels and the exceptional B label still outside
at its birth. The value on each row is the birth rank. -/
def openingLabel (r : ℕ) (p : Position) : ℕ :=
  if p.1 ∨ (r%3=2 ∧ p.2=(r+1)/3) then 3*(p.2-1)+2 else 3*p.2

def openingBirth (r : ℕ) (p : Position) : Prop :=
  (r%3=0 ∨ r%3=2) ∧ p=(false,(r+1)/3)

def openingNext (r : ℕ) (p : Position) : Position :=
  if r%3=2 ∧ p=(false,(r+1)/3) then (true,p.2) else p

def openingBack (r : ℕ) (q : Position) : Position :=
  if r%3=2 ∧ q=(true,(r+1)/3) then (false,q.2) else q

theorem opening_birth_rank (r : ℕ) (p : Position) (hb : openingBirth r p) :
    openingRow r p ∧ openingLabel r p=r := by
  obtain ⟨hm,rfl⟩ := hb
  rcases hm with hm|hm <;> simp [openingRow,openingLabel,hm] <;> omega

theorem opening_same_label_at_entry (k : ℕ) (p : Position) :
    openingLabel (3*k+2-1) p=prefixLastLabel p := by
  simp [openingLabel,prefixLastLabel]

/-- At most one point changes lane. Removing the new birth from the
destination leaves a bijection and preserves every birth rank. -/
theorem opening_bijection (r : ℕ) :
    (∀ p, openingRow r p →
      let q := openingNext r p
      openingRow (r+1) q ∧ ¬openingBirth (r+1) q ∧ openingBack r q=p ∧
      openingLabel (r+1) q=openingLabel r p ∧ allowed 0 p q) ∧
    (∀ q, openingRow (r+1) q → ¬openingBirth (r+1) q →
      let p := openingBack r q
      openingRow r p ∧ openingNext r p=q) := by
  have hr : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
  have hm (m : ℕ) (h : r%3=m) : (r+1)%3=(m+1)%3 := by omega
  constructor
  · rintro ⟨a,y⟩ hp
    by_cases hy : y=(r+1)/3
    · subst y
      rcases hr with h|h|h <;> cases a <;>
        simp [openingRow,openingNext,openingBack,openingBirth,openingLabel,allowed,
          h,hm _ h] at hp ⊢ <;> omega
    · by_cases hz : y=(r+1+1)/3
      · subst y
        rcases hr with h|h|h <;> cases a <;>
          simp [openingRow,openingNext,openingBack,openingBirth,openingLabel,allowed,
            h,hm _ h,hy] at hp ⊢ <;> omega
      · rcases hr with h|h|h <;> cases a <;>
          simp [openingRow,openingNext,openingBack,openingBirth,openingLabel,allowed,
            h,hm _ h,hy,hz] at hp ⊢ <;> omega
  · rintro ⟨a,y⟩ hq hb
    by_cases hy : y=(r+1)/3
    · subst y
      rcases hr with h|h|h <;> cases a <;>
        simp [openingRow,openingNext,openingBack,openingBirth,h,hm _ h] at hq hb ⊢ <;> omega
    · rcases hr with h|h|h <;> cases a <;>
        simp [openingRow,openingNext,openingBack,openingBirth,h,hm _ h,hy] at hq hb ⊢ <;> omega

theorem opening_decode (k r : ℕ) (hn : 10≤k) (hr : r<3*k+2) (p : Position)
    (hp : openingRow r p) :
    let n := 3*k+2
    fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧
      layer n (rowPoint n r p)≤1 ∧ position n (rowPoint n r p)=p := by
  rcases p with ⟨a,y⟩
  cases a <;> simp [openingRow] at hp <;>
    apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Both maps are on literal rows and every continuation is a unit step. -/
theorem opening_literal_step (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r+1<3*k+2) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    (∀ p, inRow (rowBounds nz (r:ℤ)) p →
      let q := openingNext r p
      inRow (rowBounds nz ((r+1:ℕ):ℤ)) q ∧ ¬openingBirth (r+1) q ∧ openingBack r q=p ∧
        openingLabel (r+1) q=openingLabel r p ∧ unitStep (rowPoint n r p) (rowPoint n (r+1) q)) ∧
    (∀ q, inRow (rowBounds nz ((r+1:ℕ):ℤ)) q → ¬openingBirth (r+1) q →
      let p := openingBack r q
      inRow (rowBounds nz (r:ℤ)) p ∧ openingNext r p=q) := by
  dsimp only
  obtain ⟨hf,hb⟩ := opening_bijection r
  constructor
  · intro p hp
    have hp' := (opening_row_model k r hk hn (by omega) p).mp hp
    obtain ⟨hq,hnew,hi,hl,ha⟩ := hf p hp'
    refine ⟨(opening_row_model k (r+1) hk hn hr _).mpr hq,hnew,hi,hl,?_⟩
    apply literal_step _ _ _ _ (opening_decode k r hn (by omega) _ hp')
      (opening_decode k (r+1) hn hr _ hq)
    rwa [show r-(3*k+2)=0 by omega]
  · intro q hq hnew
    obtain ⟨hp,hi⟩ := hb q ((opening_row_model k (r+1) hk hn hr q).mp hq) hnew
    exact ⟨(opening_row_model k r hk hn (by omega) _).mpr hp,hi⟩

end ArmstrongInnerShell.Interface

end

section

-- OpeningPorts
namespace ArmstrongInnerShell.Interface

/-- When the opening rank is below the width, the point is on the low
face of its layer. -/
theorem opening_point_coordinates (k r : ℕ) (hr : r<3*k+2) (p : Position)
    (hp : openingRow r p) :
    let d := if p.1 then 1 else 0
    rowPoint (3*k+2) r p=⟨d,p.2,r-p.2-d⟩ := by
  rcases p with ⟨a,y⟩
  cases a
  · simp [openingRow] at hp
    simp only [rowPoint,Bool.false_eq_true,ite_false,Nat.sub_zero]
    rw [Nat.min_eq_right (by omega)]
    simp
  · simp [openingRow] at hp
    simp only [rowPoint,ite_true]
    rw [Nat.min_eq_right (by omega)]
    simp only [Triple.mk.injEq, and_self, and_true]
    omega

/-- At an opening rank, intersecting the high-ordinate start cutoff
with the outside row leaves exactly the reserved birth. -/
theorem opening_birth_cutoff (r y : ℕ) (hy : y≤(r+1)/3) :
    (r:ℤ)/2 < (y:ℤ)+unrestricted (r:ℤ) ↔ openingBirth r (false,y) := by
  simp only [unrestricted,show ¬(r:ℤ)<0 by omega,↓reduceIte,openingBirth,Prod.mk.injEq,true_and]
  omega

/-- The new opening birth lies on the required outside row, is identified
by its rank, and has the literal coordinates of its reserved slot. -/
theorem opening_birth_coordinates (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2)
    (p : Position) (hb : openingBirth r p) :
    inRow (rowBounds (3*(k:ℤ)+2) (r:ℤ)) p ∧ openingLabel r p=r ∧
      rowPoint (3*k+2) r p=⟨0,(r+1)/3,r-(r+1)/3⟩ := by
  obtain ⟨hm,rfl⟩ := hb
  have he := opening_birth_rank r (false,(r+1)/3) ⟨hm,rfl⟩
  exact ⟨(opening_row_model k r hk hn hr _).mpr he.1,he.2,
    by simpa using opening_point_coordinates k r hr _ he.1⟩

theorem opening_A_stays (r i : ℕ) (hi : 3*i≤r) :
    openingRow r (false,i) ∧ openingLabel r (false,i)=3*i ∧
      openingNext r (false,i)=(false,i) := by
  have h : ¬ (r%3=2 ∧ i=(r+1)/3) := by omega
  simp [openingRow,openingLabel,openingNext,h]
  omega

theorem opening_B_crosses (i : ℕ) :
    openingBirth (3*i+2) (false,i+1) ∧
      openingLabel (3*i+2) (false,i+1)=3*i+2 ∧
      openingNext (3*i+2) (false,i+1)=(true,i+1) ∧
      openingLabel (3*i+3) (true,i+1)=3*i+2 := by
  simp [openingBirth,openingLabel,openingNext,show (3*i+2+1)/3=i+1 by omega]

theorem opening_B_stays_inside (r i : ℕ) (hi : 3*i+3≤r) :
    openingRow r (true,i+1) ∧ openingLabel r (true,i+1)=3*i+2 ∧
      openingNext r (true,i+1)=(true,i+1) := by
  simp [openingRow,openingLabel,openingNext]
  omega


/-- Exponents in the two finite progressions of the target start polynomial. -/
def openingStartPairs (k r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range ((3*k+2)/2+1) ×ˢ Finset.range (k+1)).filter
    (fun p => 2*p.1+3*p.2=r)

private def coefficientPair (r i : ℕ) : ℕ × ℕ :=
  let j := 2*i+r%2
  ((r-3*j)/2,j)

/-- The low-rank analytic cutoff uses the cardinality of the literal
two-progression coefficient. -/
theorem opening_start_count (k r : ℕ) (hr : r<3*k+2) :
    ((openingStartPairs k r).card:ℤ)=unrestricted (r:ℤ) := by
  let count := (r+6-3*(r%2))/6
  have he : (Finset.range count).image (coefficientPair r)=openingStartPairs k r := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [Finset.mem_image,Finset.mem_range,openingStartPairs,Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨i,hi,h⟩
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp only [coefficientPair] at hx hy
      dsimp [count] at hi
      omega
    · rintro ⟨⟨hx,hy⟩,heq⟩
      have hpar : r%2=y%2 := by omega
      have hy' : 2*(y/2)+r%2=y := by omega
      refine ⟨y/2,?_,?_⟩
      · dsimp [count]
        omega
      · simp only [coefficientPair,Prod.mk.injEq]
        omega
  rw [←he,Finset.card_image_of_injective,Finset.card_range]
  · have h : r%6=0 ∨ r%6=1 ∨ r%6=2 ∨ r%6=3 ∨ r%6=4 ∨ r%6=5 := by omega
    simp only [unrestricted,show ¬(r:ℤ)<0 by omega,↓reduceIte]
    rcases h with h|h|h|h|h|h <;> dsimp [count] <;> omega
  · intro a b hab
    have hh := congrArg Prod.snd hab
    change 2*a+r%2=2*b+r%2 at hh
    omega

theorem opening_literal_birth_iff (k r y : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2)
    (hp : inRow (rowBounds (3*(k:ℤ)+2) (r:ℤ)) (false,y)) :
    r/2 < y+(openingStartPairs k r).card ↔ openingBirth r (false,y) := by
  have hcount := opening_start_count k r hr
  have hrange := (opening_row_model k r hk hn hr (false,y)).mp hp
  have h := opening_birth_cutoff r y (by simpa [openingRow] using hrange)
  rw [←hcount] at h
  exact_mod_cast h

theorem opening_labels_distinct (r : ℕ) (p q : Position)
    (hp : openingRow r p) (hq : openingRow r q)
    (hlabel : openingLabel r p=openingLabel r q) : p=q := by
  rcases p with ⟨a,y⟩
  rcases q with ⟨b,z⟩
  cases a <;> cases b <;> simp [openingRow,openingLabel] at hp hq hlabel ⊢
  all_goals repeat' first | split at hlabel | omega

theorem opening_label_birth_iff (r : ℕ) (p : Position) (hp : openingRow r p) :
    openingLabel r p=r ↔ openingBirth r p := by
  constructor
  · intro h
    rcases p with ⟨a,y⟩
    cases a <;> simp [openingRow,openingLabel,openingBirth] at hp h ⊢
    all_goals repeat' first | split at h | omega
  · intro h
    exact (opening_birth_rank r p h).2

end ArmstrongInnerShell.Interface

end

section

-- OddTwo
namespace ArmstrongOddTwo

/-- The left column height, less one, moves right on alternate late ranks. -/
def offset (n rank : ℕ) : ℕ := (rank + 2 - 2 * n) / 2

def pairAt (n chain step : ℕ) : ℕ × ℕ :=
  let rank := 2 * chain + step
  let short := chain + offset n rank
  (short, rank - short)

theorem pairAt_ordered (n t k : ℕ) (ht : t < n) (hk : k ≤ 2 * n) :
    (pairAt n t k).1 ≤ (pairAt n t k).2 ∧ (pairAt n t k).2 < 2 * n := by
  unfold pairAt offset
  dsimp
  omega

theorem pairAt_rank (n t k : ℕ) (ht : t < n) (hk : k ≤ 2 * n) :
    (pairAt n t k).1 + (pairAt n t k).2 = 2 * t + k := by
  have ordered := (pairAt_ordered n t k ht hk).1
  unfold pairAt at ordered ⊢
  dsimp at ordered ⊢
  omega

theorem pairAt_step (n t k : ℕ) (ht : t < n) (hk : k + 1 ≤ 2 * n) :
    let p := pairAt n t k
    pairAt n t (k + 1) = (p.1 + 1,p.2) ∨
      pairAt n t (k + 1) = (p.1,p.2 + 1) := by
  have ordered := (pairAt_ordered n t k ht (by omega)).1
  unfold pairAt offset at ordered ⊢
  dsimp at ordered ⊢
  simp only [Prod.mk.injEq]
  omega

theorem pair_partition (n i j : ℕ) (hij : i ≤ j) (hj : j < 2 * n) :
    ∃! p : Fin n × Fin (2 * n + 1), pairAt n p.1.val p.2.val = (i,j) := by
  let t := i - offset n (i+j)
  let k := i + j - 2*t
  have ho : offset n (i+j) ≤ i := by unfold offset; omega
  have ht : t < n := by dsimp [t,offset]; omega
  have hk : k < 2 * n + 1 := by dsimp [k,t,offset]; omega
  have rank : 2*t+k = i+j := by dsimp [k,t]; omega
  have member : pairAt n t k = (i,j) := by
    unfold pairAt
    rw [rank]
    simp only [Prod.mk.injEq]
    dsimp [t]
    omega
  refine ⟨(⟨t,ht⟩,⟨k,hk⟩), member, ?_⟩
  intro p h
  have pr := pairAt_rank n p.1.val p.2.val p.1.isLt (by omega)
  rw [h] at pr
  change i + j = 2 * p.1.val + p.2.val at pr
  apply Prod.ext
  · apply Fin.ext
    have he := congrArg Prod.fst h
    change p.1.val + offset n (2*p.1.val+p.2.val) = i at he
    rw [← pr] at he
    dsimp [t]
    omega
  · apply Fin.ext
    have he := congrArg Prod.fst h
    change p.1.val + offset n (2*p.1.val+p.2.val) = i at he
    rw [← pr] at he
    dsimp [k,t]
    omega


/-- Exactly two columns, each positive, in the source's tilted coordinates. -/
def Diagram (n : ℕ) (y : Fin (2*n) → ℕ) : Prop :=
  Antitone y ∧ ∀ h, h.val = 0 → y h = 2

def fromPair (n i j : ℕ) (h : Fin (2*n)) : ℕ :=
  (if h.val ≤ i then 1 else 0) + (if h.val ≤ j then 1 else 0)

private theorem fromPair_mem (n i j : ℕ) : Diagram n (fromPair n i j) := by
  constructor
  · intro r s hrs
    change r.val ≤ s.val at hrs
    unfold fromPair
    split <;> split <;> split <;> split <;> omega
  · intro h hz
    simp [fromPair, hz]

private theorem threshold_one {n i j : ℕ} (order : i ≤ j) (h : Fin (2*n)) :
    1 ≤ fromPair n i j h ↔ h.val ≤ j := by
  unfold fromPair
  split <;> split <;> omega

private theorem threshold_two {n i j : ℕ} (order : i ≤ j) (h : Fin (2*n)) :
    2 ≤ fromPair n i j h ↔ h.val ≤ i := by
  unfold fromPair
  split <;> split <;> omega

private theorem fromPair_inj {n i j u v : ℕ} (ij : i ≤ j) (uv : u ≤ v)
    (hj : j < 2*n) (hv : v < 2*n) (eq : fromPair n i j = fromPair n u v) :
    i = u ∧ j = v := by
  have short (h : Fin (2*n)) : h.val ≤ i ↔ h.val ≤ u := by
    rw [← threshold_two ij, ← threshold_two uv, eq]
  have tall (h : Fin (2*n)) : h.val ≤ j ↔ h.val ≤ v := by
    rw [← threshold_one ij, ← threshold_one uv, eq]
  exact ⟨Nat.le_antisymm ((short ⟨i,by omega⟩).mp (Nat.le_refl _))
      ((short ⟨u,by omega⟩).mpr (Nat.le_refl _)),
    Nat.le_antisymm ((tall ⟨j,hj⟩).mp (Nat.le_refl _))
      ((tall ⟨v,hv⟩).mpr (Nat.le_refl _))⟩

private theorem threshold_top {m : ℕ} {y : Fin m → ℕ} (anti : Antitone y)
    (k : ℕ) (some_row : ∃ h, k ≤ y h) :
    ∃ top : Fin m, ∀ h : Fin m, k ≤ y h ↔ h ≤ top := by
  classical
  let support := Finset.univ.filter fun h => k ≤ y h
  obtain ⟨h, hh⟩ := some_row
  have nonempty : support.Nonempty := ⟨h, by simp [support,hh]⟩
  have atTop : k ≤ y (support.max' nonempty) := by
    have mem := Finset.max'_mem support nonempty
    simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and] using mem
  refine ⟨support.max' nonempty, fun r => ⟨?_,?_⟩⟩
  · intro hr
    exact Finset.le_max' support _ (by simp [support,hr])
  · intro hr
    exact atTop.trans (anti hr)

private theorem fromPair_surj {n : ℕ} (hn : 0 < n) {y : Fin (2*n) → ℕ}
    (valid : Diagram n y) :
    ∃ i j, i ≤ j ∧ j < 2*n ∧ fromPair n i j = y := by
  let zero : Fin (2*n) := ⟨0,by omega⟩
  have first : y zero = 2 := valid.2 zero rfl
  obtain ⟨i,hi⟩ := threshold_top valid.1 2 ⟨zero,by omega⟩
  obtain ⟨j,hj⟩ := threshold_top valid.1 1 ⟨zero,by omega⟩
  have hi₂ := (hi i).mpr (le_refl i)
  have order : i ≤ j := (hj i).mp (by omega)
  refine ⟨i.val,j.val,order,j.isLt,?_⟩
  funext r
  have maxTwo : y r ≤ 2 := by
    have cmp := valid.1 (show zero ≤ r by exact Nat.zero_le _)
    rwa [first] at cmp
  have h2 := hi r
  have h1 := hj r
  change (2 ≤ y r ↔ r.val ≤ i.val) at h2
  change (1 ≤ y r ↔ r.val ≤ j.val) at h1
  unfold fromPair
  split <;> split <;> omega

/-- An increase of one whole rank in the tilted order. -/
def UnitStep {n : ℕ} (before after : Fin (2*n) → ℕ) : Prop :=
  ∃ row, ∀ h, after h = before h + if h = row then 1 else 0

private theorem fromPair_step_left {n i j : ℕ} (hi : i + 1 < 2*n) :
    UnitStep (fromPair n i j) (fromPair n (i+1) j) := by
  refine ⟨⟨i+1,hi⟩, fun h => ?_⟩
  have eq : h = (⟨i+1,by omega⟩ : Fin (2*n)) ↔ h.val = i+1 := Fin.ext_iff
  simp only [eq]
  by_cases atRow : h.val = i+1
  · simp [fromPair, atRow, Nat.add_comm]
  · have same : h.val ≤ i+1 ↔ h.val ≤ i := by omega
    simp [fromPair, atRow, same]

private theorem fromPair_step_right {n i j : ℕ} (hj : j + 1 < 2*n) :
    UnitStep (fromPair n i j) (fromPair n i (j+1)) := by
  refine ⟨⟨j+1,hj⟩, fun h => ?_⟩
  have eq : h = (⟨j+1,by omega⟩ : Fin (2*n)) ↔ h.val = j+1 := Fin.ext_iff
  simp only [eq]
  by_cases atRow : h.val = j+1
  · simp [fromPair, atRow, Nat.add_comm]
  · have same : h.val ≤ j+1 ↔ h.val ≤ j := by omega
    simp [fromPair, atRow, same]

/-- Conjecture 10.2 for every odd a = 2n + 1 with c = 2 and preceding endpoint 1. -/
theorem c2_ribbon_partition (n : ℕ) (hn : 0 < n) :
    ∃ ribbons : Fin n → Fin (2*n+1) → (Fin (2*n) → ℕ),
      (∀ t k, Diagram n (ribbons t k)) ∧
      (∀ y, Diagram n y → ∃! p : Fin n × Fin (2*n+1), ribbons p.1 p.2 = y) ∧
      (∀ t u v, v.val = u.val + 1 → UnitStep (ribbons t u) (ribbons t v)) := by
  let ribbons := fun (t : Fin n) (k : Fin (2*n+1)) =>
    fromPair n (pairAt n t.val k.val).1 (pairAt n t.val k.val).2
  refine ⟨ribbons, (fun _ _ => fromPair_mem ..), ?_, ?_⟩
  · intro y valid
    obtain ⟨i,j,order,bound,eq⟩ := fromPair_surj hn valid
    obtain ⟨p,member,unique⟩ := pair_partition n i j order bound
    refine ⟨p,by simpa only [ribbons,member] using eq,?_⟩
    intro q hq
    have ordered := pairAt_ordered n q.1.val q.2.val q.1.isLt (by omega)
    have cmp := fromPair_inj ordered.1 order ordered.2 bound (hq.trans eq.symm)
    exact unique q (Prod.ext cmp.1 cmp.2)
  · intro t u v next
    have step := pairAt_step n t.val u.val t.isLt (by omega)
    rw [← next] at step
    have bound := pairAt_ordered n t.val v.val t.isLt (by omega)
    rcases step with h | h
    · rw [h] at bound
      simpa only [ribbons,h] using
        (fromPair_step_left (n := n) (i := (pairAt n t.val u.val).1) (j := (pairAt n t.val u.val).2) (by omega))
    · rw [h] at bound
      simpa only [ribbons,h] using
        (fromPair_step_right (n := n) (i := (pairAt n t.val u.val).1)
          (j := (pairAt n t.val u.val).2) (by omega))

end ArmstrongOddTwo

end

section

-- InnerShellSource
namespace ArmstrongInnerShell

private def highFaceAt (n : ℕ) (j : Fin n) (i : ℕ) : Triple :=
  let p := ArmstrongOddTwo.pairAt n j i
  ⟨p.1,p.2,2*n-1⟩

/-- Lift the established two-column ribbons to the fixed largest-column face. -/
def adjoinHighFace {I : Type} (n : ℕ) (hn : 0<n)
    (inner : RibbonCover (2*n-2) (2*n+1) I) : RibbonCover (2*n-1) (2*n+1) (I ⊕ Fin n) where
  atPoint := fun j i => j.elim (fun k => inner.atPoint k i) (fun k => highFaceAt n k i)
  valid := by
    intro j i hi
    rcases j with j | j
    · obtain ⟨hxy,hyz,hz⟩ := inner.valid j i hi
      change fits (2*n-1) (inner.atPoint j i)
      exact ⟨hxy,hyz,by omega⟩
    · have h := ArmstrongOddTwo.pairAt_ordered n j i j.isLt (by omega)
      change fits (2*n-1) (highFaceAt n j i)
      exact ⟨h.1,by change (ArmstrongOddTwo.pairAt n j i).2 ≤ 2*n-1; omega,Nat.le_refl _⟩
  step := by
    intro j i hi
    rcases j with j | j
    · exact inner.step j i hi
    · have hs := ArmstrongOddTwo.pairAt_step n j i j.isLt (by omega)
      change unitStep (highFaceAt n j i) (highFaceAt n j (i+1))
      rcases hs with hs | hs
      · unfold unitStep highFaceAt
        rw [hs]
        exact Or.inl ⟨rfl,rfl,rfl⟩
      · unfold unitStep highFaceAt
        rw [hs]
        exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  unique := by
    intro j k i b hi hb h
    rcases j with j | j <;> rcases k with k | k
    · obtain ⟨hj,hi⟩ := inner.unique hi hb h
      exact ⟨congrArg Sum.inl hj,hi⟩
    · have hz := (inner.valid j i hi).2.2
      have he := congrArg Triple.z h
      change (inner.atPoint j i).z=2*n-1 at he
      omega
    · have hz := (inner.valid k b hb).2.2
      have he := congrArg Triple.z h
      change 2*n-1=(inner.atPoint k b).z at he
      omega
    · let p := ArmstrongOddTwo.pairAt n j i
      have he := congrArg (fun q : Triple => (q.x,q.y)) h
      change p = ArmstrongOddTwo.pairAt n k b at he
      have ho := ArmstrongOddTwo.pairAt_ordered n j i j.isLt (by omega)
      obtain ⟨u,_,hu⟩ := ArmstrongOddTwo.pair_partition n p.1 p.2 ho.1 ho.2
      have hji := hu (j,⟨i,hi⟩) (Prod.eta _).symm
      have hkb := hu (k,⟨b,hb⟩) (he.symm.trans (Prod.eta _).symm)
      have hc := hji.trans hkb.symm
      exact ⟨congrArg Sum.inr (congrArg Prod.fst hc),
        congrArg (fun p : Fin n × Fin (2*n+1) => p.2.val) hc⟩
  complete := by
    intro p hp
    by_cases hz : p.z = 2*n-1
    · obtain ⟨⟨j,i⟩,hji,_⟩ := ArmstrongOddTwo.pair_partition n p.x p.y hp.1 (by
        have := hp.2.1
        omega)
      refine ⟨Sum.inr j,i,i.isLt,?_⟩
      change highFaceAt n j i = p
      unfold highFaceAt
      rw [hji, ← hz]
    · obtain ⟨j,i,hi,hji⟩ := inner.complete p ⟨hp.1,hp.2.1,by
        have := hp.2.2
        omega⟩
      exact ⟨Sum.inl j,i,hi,hji⟩

/-- A prescribed inner partition at parameter `6*t+5` gives a sum-three ribbon
partition at parameter `6*t+7`, when its endpoint ports match the shell holes. -/
theorem source_triples_extend {I : Type} (t : ℕ)
    (old : RibbonCover (width t-2) (width t+1) I)
    (hx : ∀ j, (old.atPoint j 0).x=0)
    (hz : ∀ j, (old.atPoint j (width t)).z=width t-2)
    (hLow : ∀ p, fits (width t) p → p.x=0 → p.z<width t →
      (¬inShell t p ↔ ∃ j, low (old.atPoint j 0)=p))
    (hHigh : ∀ p, fits (width t) p → p.z=width t →
      (¬inShell t p ↔ ∃ j, high (width t) (old.atPoint j (width t))=p)) :
    Nonempty (RibbonCover (6*t+5) (6*t+7)
      ((I ⊕ Fin (ribbonCount t)) ⊕ Fin (3*t+3))) := by
  have hn : 0 < 3*t+3 := by omega
  have hN : width t = 2*(3*t+3)-2 := by unfold width; omega
  have hlen : width t+3 = 2*(3*t+3)+1 := by unfold width; omega
  have hBox : 2*(3*t+3)-1 = 6*t+5 := by omega
  have hLength : 2*(3*t+3)+1 = 6*t+7 := by omega
  rw [← hBox, ← hLength]
  exact ⟨adjoinHighFace (3*t+3) hn (hN ▸ hlen ▸ extend t old hx hz hLow hHigh)⟩

/-- The three column heights give the actual tilted suffix sums. -/
def suffixAt (p : Triple) (h : ℕ) : ℕ :=
  (if h≤p.x then 1 else 0) + (if h≤p.y then 1 else 0) + (if h≤p.z then 1 else 0)

private theorem increment_indicator (c h : ℕ) :
    (if h≤c+1 then 1 else 0) = (if h≤c then 1 else 0) + (if h=c+1 then 1 else 0) := by
  split <;> split <;> split <;> omega

/-- A unit move in the sorted triple increases exactly one suffix sum. -/
theorem unitStep_suffix {p q : Triple} (hs : unitStep p q) :
    ∃ h, 0<h ∧ ∀ k, suffixAt q k = suffixAt p k + (if k=h then 1 else 0) := by
  rcases hs with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩
  · refine ⟨p.x+1,by omega, fun k => ?_⟩
    rw [suffixAt,suffixAt,hx,hy,hz,increment_indicator]
    omega
  · refine ⟨p.y+1,by omega, fun k => ?_⟩
    rw [suffixAt,suffixAt,hx,hy,hz,increment_indicator]
    omega
  · refine ⟨p.z+1,by omega, fun k => ?_⟩
    rw [suffixAt,suffixAt,hx,hy,hz,increment_indicator]
    omega

end ArmstrongInnerShell

end

section

-- InnerShellPorts
namespace ArmstrongInnerShell

/-- The number of pairs `(i,j)` with `1 ≤ i ≤ N/2`, `j < (N-1)/3`
and `2*i+3*j=r`, expressed as the length of the feasible interval for
`k` in `j=2*k+(r%2)`. The rank `r` is after translating the start. -/
def portCount (t r : ℕ) : ℕ :=
  let d := r % 2
  min ((2*t+2-d)/2) ((r+4-3*d)/6) - ((r-(width t+3*d)+5)/6)

def lowerShell (t r : ℕ) : ℕ := offset t r + (r - width t) / 3

def upperShell (t r : ℕ) : ℕ := offset t r + min (ribbonCount t - 1) (r/3)

theorem upperShell_eq (t r : ℕ) :
    upperShell t r = min (width t) (r/2) - portCount t r := by
  have hn : width t = 6*t+4 := rfl
  have hc : ribbonCount t = 4*t+3 := rfl
  by_cases h : r ≤ 2*width t-2
  · have hp : r/2 ≤ width t := by omega
    have hq : r/3 ≤ ribbonCount t-1 := by omega
    rw [upperShell, offset, ite_eq_left h, min_eq_right hq, min_eq_right hp]
    simp only [portCount, hn, Nat.min_def]
    split <;> omega
  · have hq : ribbonCount t-1 ≤ r/3 := by omega
    have hp : ribbonCount t-1 ≤ min (width t) (r/2) := by
      apply le_min <;> omega
    have hp0 : portCount t r = 0 := by
      simp only [portCount, hn, Nat.min_def]
      split <;> omega
    rw [upperShell, offset, ite_eq_right h, min_eq_left hq, Nat.sub_add_cancel hp,
      hp0, Nat.sub_zero]

theorem shell_bounds_reflect (t r : ℕ) (hr : r ≤ 3*width t) :
    lowerShell t r + upperShell t (3*width t-r) = width t := by
  let s := 3*width t-r
  change offset t r + (r-width t)/3 + (offset t s + min (ribbonCount t-1) (s/3)) = width t
  have hn : width t = 6*t+4 := rfl
  have hc : ribbonCount t = 4*t+3 := rfl
  unfold offset
  by_cases h₁ : r≤2*width t-2 <;> by_cases h₂ : s≤2*width t-2
  all_goals simp [h₁,h₂]
  all_goals simp only [hn,hc,Nat.min_def,s] at *
  all_goals split
  all_goals try split
  all_goals try split
  all_goals omega

theorem lowerShell_le_of_low (t : ℕ) (p : Triple) (hp : fits (width t) p)
    (hx : p.x=0) : lowerShell t p.rank ≤ p.y := by
  obtain ⟨_,hyz,hz⟩ := hp
  simp only [lowerShell, offset, Triple.rank, hx, Nat.zero_add, width, ribbonCount, Nat.min_def] at *
  split
  · omega
  · split <;> omega

private theorem shell_low_iff (t : ℕ) (p : Triple) (hp : fits (width t) p)
    (hx : p.x=0) : inShell t p ↔ p.y ≤ upperShell t p.rank := by
  constructor
  · intro h
    exact h.2.2.2.2.2
  · intro h
    exact ⟨hp.1,hp.2.1,hp.2.2,Or.inl hx,lowerShell_le_of_low t p hp hx,h⟩

private theorem junction_mem (t : ℕ) (p : Triple) (hp : fits (width t) p)
    (hx : p.x=0) (hz : p.z=width t) : inShell t p := by
  apply (shell_low_iff t p hp hx).mpr
  have hb := hp.2.1
  simp only [upperShell, offset, Triple.rank, hx, hz, Nat.zero_add, width, ribbonCount,
    Nat.min_def] at *
  split <;> split <;> (try split) <;> omega

def reflected (n : ℕ) (p : Triple) : Triple := ⟨n-p.z,n-p.y,n-p.x⟩

private theorem reflected_fits {n : ℕ} {p : Triple} (hp : fits n p) :
    fits n (reflected n p) := by
  obtain ⟨hxy,hyz,hz⟩ := hp
  simp only [fits, reflected]
  omega

private theorem reflected_rank {n : ℕ} {p : Triple} (hp : fits n p) :
    (reflected n p).rank = 3*n-p.rank := by
  obtain ⟨hxy,hyz,hz⟩ := hp
  simp only [Triple.rank, reflected]
  omega

theorem shell_reflect_iff (t : ℕ) (p : Triple) (hp : fits (width t) p) :
    inShell t (reflected (width t) p) ↔ inShell t p := by
  have hb : p.rank ≤ 3*width t := by
    obtain ⟨hxy,hyz,hz⟩ := hp
    unfold Triple.rank
    omega
  have h₁ := shell_bounds_reflect t p.rank hb
  have h₂ := shell_bounds_reflect t (3*width t-p.rank) (by omega)
  rw [show 3*width t-(3*width t-p.rank)=p.rank by omega] at h₂
  have hfit := reflected_fits hp
  have hface : ((reflected (width t) p).x=0 ∨ (reflected (width t) p).z=width t) ↔
      (p.x=0 ∨ p.z=width t) := by
    simp only [reflected]
    have hn : 0 < width t := by unfold width; omega
    have hz := hp.2.2
    omega
  change (_ ∧ _ ∧ _ ∧ _ ∧ lowerShell t (reflected (width t) p).rank≤_ ∧
    _≤upperShell t (reflected (width t) p).rank) ↔
    (_ ∧ _ ∧ _ ∧ _ ∧ lowerShell t p.rank≤_ ∧ _≤upperShell t p.rank)
  simp only [reflected_rank hp, hface]
  constructor
  · rintro ⟨_,_,_,hf,hl,hu⟩
    change lowerShell t (3*width t-p.rank)≤width t-p.y at hl
    change width t-p.y≤upperShell t (3*width t-p.rank) at hu
    refine ⟨hp.1,hp.2.1,hp.2.2,hf,?_,?_⟩ <;> have := hp.2.1 <;> have := hp.2.2 <;> omega
  · rintro ⟨_,_,_,hf,hl,hu⟩
    refine ⟨hfit.1,hfit.2.1,hfit.2.2,hf,?_,?_⟩
    · change lowerShell t (3*width t-p.rank)≤width t-p.y
      have := hp.2.1
      have := hp.2.2
      omega
    · change width t-p.y≤upperShell t (3*width t-p.rank)
      have := hp.2.1
      have := hp.2.2
      omega

/-- Among old rank-`s` starts on `x=0`, take the greatest middle
coordinates, in the number given by the rank-`s` start coefficient. -/
def prescribedStart (t : ℕ) (p : Triple) : Prop :=
  fits (width t-2) p ∧ p.x=0 ∧ p.rank/2 < p.y + portCount t (p.rank+2)

def prescribedEnd (t : ℕ) (p : Triple) : Prop :=
    fits (width t-2) p ∧ prescribedStart t (reflected (width t-2) p)

theorem low_hole_iff (t : ℕ) (p : Triple) (hp : fits (width t) p)
    (hx : p.x=0) (hz : p.z<width t) :
    ¬inShell t p ↔ ∃ q, prescribedStart t q ∧ low q=p := by
  have hyz := hp.2.1
  have hr : p.rank/2≤width t := by unfold Triple.rank; omega
  rw [shell_low_iff t p hp hx, upperShell_eq, min_eq_right hr]
  constructor
  · intro h
    have hy : 0<p.y := by omega
    have hw : 2≤width t := by unfold width; omega
    let q : Triple := ⟨0,p.y-1,p.z-1⟩
    have hq : q.rank+2=p.rank := by simp only [q,Triple.rank,hx]; omega
    refine ⟨q,⟨⟨by simp [q],by simp only [q]; omega,by simp only [q]; omega⟩,rfl,?_⟩,?_⟩
    · rw [hq]
      change q.rank/2 < (p.y-1) + portCount t p.rank
      omega
    · cases p with
      | mk x y z =>
        change x=0 at hx
        change 0<y at hy
        change y≤z at hyz
        subst x
        simp only [low,q]
        congr <;> omega
  · rintro ⟨q,⟨_,hqx,hq⟩,he⟩
    have hrank : q.rank+2=p.rank := by
      rw [← he]
      simp only [low, Triple.rank, hqx]
      omega
    have hmiddle := congrArg Triple.y he
    change q.y+1=p.y at hmiddle
    rw [hrank] at hq
    omega

private theorem reflected_involutive {n : ℕ} {p : Triple} (hp : fits n p) :
    reflected n (reflected n p) = p := by
  rcases p with ⟨x,y,z⟩
  rcases hp with ⟨hxy,hyz,hz⟩
  dsimp only at hxy hyz hz
  simp only [reflected]
  congr <;> omega

private theorem reflected_high {n : ℕ} (hn : 2≤n) {p : Triple} (hp : fits (n-2) p) :
    reflected n (high n p) = low (reflected (n-2) p) := by
  rcases hp with ⟨hxy,hyz,hz⟩
  simp only [reflected, high, low, Nat.sub_self]
  congr <;> omega

private theorem fits_high {n : ℕ} {p : Triple} (hp : fits (n-2) p) (hn : 2≤n) :
    fits n (high n p) := by
  rcases hp with ⟨hxy,hyz,hz⟩
  simp only [fits, high]
  omega

theorem high_hole_iff (t : ℕ) (p : Triple) (hp : fits (width t) p)
    (hz : p.z=width t) :
    ¬inShell t p ↔ ∃ q, prescribedEnd t q ∧ high (width t) q=p := by
  have hn : 2≤width t := by unfold width; omega
  by_cases hx : p.x=0
  · have hm := junction_mem t p hp hx hz
    constructor
    · exact fun h => False.elim (h hm)
    · rintro ⟨q,_,he⟩
      have hfirst := congrArg Triple.x he
      change q.x+1=p.x at hfirst
      omega
  · let v := reflected (width t) p
    have hvx : v.x=0 := by simp [v, reflected,hz]
    have hvz : v.z<width t := by
      change width t-p.x<width t
      omega
    rw [← shell_reflect_iff t p hp, low_hole_iff t v (reflected_fits hp) hvx hvz]
    constructor
    · rintro ⟨q,hs,hq⟩
      let u := reflected (width t-2) q
      have hu : fits (width t-2) u := reflected_fits hs.1
      refine ⟨u,⟨hu,?_⟩,?_⟩
      · simpa only [u, reflected_involutive hs.1] using hs
      · have he : reflected (width t) (high (width t) u) = v := by
          rw [reflected_high hn hu]
          simpa only [u, reflected_involutive hs.1] using hq
        exact (reflected_involutive (fits_high hu hn)).symm.trans
          ((congrArg (reflected (width t)) he).trans (reflected_involutive hp))
    · rintro ⟨q,he,hq⟩
      refine ⟨reflected (width t-2) q,he.2,?_⟩
      rw [← reflected_high hn he.1, hq]

/-- The port premises in the source-shaped theorem follow from the two
prescribed old endpoint sets, with no pairing assumption on individual ribbons. -/
theorem source_triples_extend_prescribed {I : Type} (t : ℕ)
    (old : RibbonCover (width t-2) (width t+1) I)
    (hs : ∀ p, prescribedStart t p ↔ ∃ j, old.atPoint j 0=p)
    (he : ∀ p, prescribedEnd t p ↔ ∃ j, old.atPoint j (width t)=p) :
    Nonempty (RibbonCover (6*t+5) (6*t+7)
      ((I ⊕ Fin (ribbonCount t)) ⊕ Fin (3*t+3))) := by
  apply source_triples_extend t old
  · intro j
    exact ((hs _).mpr ⟨j,rfl⟩).2.1
  · intro j
    have hend := (he _).mpr ⟨j,rfl⟩
    have hupper := hend.1.2.2
    have hzero := hend.2.2.1
    change width t-2-(old.atPoint j (width t)).z=0 at hzero
    omega
  · intro p hp hx hz
    rw [low_hole_iff t p hp hx hz]
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨j,rfl⟩ := (hs _).mp hq
      exact ⟨j,h⟩
    · rintro ⟨j,h⟩
      exact ⟨old.atPoint j 0,(hs _).mpr ⟨j,rfl⟩,h⟩
  · intro p hp hz
    rw [high_hole_iff t p hp hz]
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨j,rfl⟩ := (he _).mp hq
      exact ⟨j,h⟩
    · rintro ⟨j,h⟩
      exact ⟨old.atPoint j (width t),(he _).mpr ⟨j,rfl⟩,h⟩

end ArmstrongInnerShell

end

section

-- OpeningReflection
namespace ArmstrongInnerShell.Interface

def reflectPosition (n : ℕ) (p : Position) : Position := (p.1,n-p.2)

private theorem reflect_position_twice (n : ℕ) (p : Position) (h : p.2≤n) :
    reflectPosition n (reflectPosition n p)=p := by
  rcases p with ⟨a,y⟩
  simp [reflectPosition]
  omega

private theorem opening_ordinate (k r : ℕ) (hr : r<3*k+2) (p : Position)
    (hp : openingRow r p) : p.2≤3*k+2 := by
  rcases p with ⟨a,y⟩
  cases a <;> simp [openingRow] at hp <;> omega

private theorem reflected_bounds (n r : ℤ) :
    let b := rowBounds n r
    rowBounds n (3*n-r)=((n-b.1.2,n-b.1.1),(n-b.2.2,n-b.2.1)) := by
  dsimp only [rowBounds,lowerRow]
  rw [show 3*n-(3*n-r)=r by omega]
  simp only [Prod.mk.injEq,true_and]
  omega

/-- The canonical suffix positions are exactly the reflected opening positions. -/
theorem closing_row_model (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2)
    (p : Position) :
    let n := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    inRow (rowBounds nz (3*nz-(r:ℤ))) p ↔
      p.2≤n ∧ openingRow r (reflectPosition n p) := by
  dsimp only
  rw [reflected_bounds,opening_row_bounds k r hk hn hr]
  rcases p with ⟨a,y⟩
  cases a
  · simp [inRow,openingRow,reflectPosition]
    omega
  · by_cases he : r=0
    · subst r
      simp [inRow,openingRow,reflectPosition]
      omega
    · simp [inRow,openingRow,reflectPosition,he]
      omega

private theorem reflected_fit_and_rank (n : ℕ) (p : Triple) (hp : fits n p) :
    fits n (reflected n p) ∧ (reflected n p).rank=3*n-p.rank ∧
      layer n (reflected n p)=layer n p ∧
      position n (reflected n p)=reflectPosition n (position n p) := by
  have hl : layer n (reflected n p)=layer n p := by
    simp only [layer,reflected]
    rw [show n-(n-p.x)=p.x by unfold fits at hp; omega, min_comm]
  refine ⟨?_,?_,hl,?_⟩
  · simp only [fits,reflected] at hp ⊢
    omega
  · unfold fits at hp
    simp only [Triple.rank,reflected]
    omega
  · unfold position reflectPosition
    rw [hl]
    rfl

private theorem reflect_unit_step (n : ℕ) (p q : Triple) (hp : fits n p) (hq : fits n q)
    (hs : unitStep p q) :
    unitStep (reflected n q) (reflected n p) := by
  simp only [unitStep,reflected] at hs ⊢
  unfold fits at hp hq
  rcases hs with h|h|h
  · exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  · exact Or.inl ⟨by omega,by omega,by omega⟩

/-- Reflection of the literal triple agrees with reflection of its layer coordinate. -/
theorem opening_reflected_point (k r : ℕ) (hn : 10≤k) (hr : r<3*k+2)
    (p : Position) (hp : openingRow r p) :
    let n := 3*k+2
    rowPoint n (3*n-r) (reflectPosition n p)=reflected n (rowPoint n r p) := by
  dsimp only
  obtain ⟨hp',hr',hl',hq'⟩ := opening_decode k r hn hr p hp
  obtain ⟨hf,hrf,hlf,hpf⟩ := reflected_fit_and_rank _ _ hp'
  have he := rowPoint_inverse _ _ hf (hlf.trans_le hl')
  rwa [hrf,hr',hpf,hq'] at he

def closingLabel (n r : ℕ) (p : Position) : ℕ :=
  2*n-2-openingLabel r (reflectPosition n p)

def closingEnd (n r : ℕ) (p : Position) : Prop :=
  openingBirth r (reflectPosition n p)

def closingNext (n r : ℕ) (p : Position) : Position :=
  reflectPosition n (openingBack r (reflectPosition n p))

def closingBack (n r : ℕ) (q : Position) : Position :=
  reflectPosition n (openingNext r (reflectPosition n q))

theorem closing_end_rank (n r : ℕ) (hr : r<n) (p : Position) (hp : closingEnd n r p) :
    3*n-r=closingLabel n r p+(n+2) := by
  have h := (opening_birth_rank r _ hp).2
  unfold closingLabel
  rw [h]
  omega

/-- Reverse every opening matching, preserving the reflected labels. The
suffix ends are exactly the reflected vertices excluded from the source. -/
theorem closing_literal_step (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r+1<3*k+2) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    let s := 3*n-(r+1)
    (∀ p, inRow (rowBounds nz (3*nz-((r+1:ℕ):ℤ))) p → ¬closingEnd n (r+1) p →
      let q := closingNext n r p
      inRow (rowBounds nz (3*nz-(r:ℤ))) q ∧ closingBack n r q=p ∧
        closingLabel n r q=closingLabel n (r+1) p ∧ unitStep (rowPoint n s p) (rowPoint n (s+1) q)) ∧
    (∀ q, inRow (rowBounds nz (3*nz-(r:ℤ))) q →
      let p := closingBack n r q
      inRow (rowBounds nz (3*nz-((r+1:ℕ):ℤ))) p ∧ ¬closingEnd n (r+1) p ∧ closingNext n r p=q) := by
  dsimp only
  obtain ⟨hf,hb⟩ := opening_bijection r
  have hr' : r<3*k+2 := by omega
  have hmodel z (hz : z<3*k+2) p := closing_row_model k z hk hn hz p
  have hpos z (hz : z<3*k+2) p (hp : openingRow z p) :
      (reflectPosition (3*k+2) p).2≤3*k+2 ∧
      reflectPosition (3*k+2) (reflectPosition (3*k+2) p)=p :=
    ⟨by simp [reflectPosition],reflect_position_twice _ p (opening_ordinate k z hz p hp)⟩
  constructor
  · intro p hp hend
    obtain ⟨hpbound,hp'⟩ := (hmodel (r+1) hr p).mp hp
    have hp2 := reflect_position_twice (3*k+2) p hpbound
    obtain ⟨hq',he⟩ := hb _ hp' hend
    obtain ⟨_,_,_,hlab,ha⟩ := hf _ hq'
    rw [he] at hlab ha
    obtain ⟨hqbound,hq2⟩ := hpos r hr' _ hq'
    refine ⟨(hmodel r hr' _).mpr ⟨hqbound,?_⟩,?_,?_,?_⟩
    · unfold closingNext
      rwa [hq2]
    · unfold closingBack closingNext
      rw [hq2,he,hp2]
    · unfold closingLabel closingNext
      rw [hq2,hlab]
    · have hdq := opening_decode k r hn hr' _ hq'
      have hdp := opening_decode k (r+1) hn hr _ hp'
      have hu := literal_step _ r _ _ hdq hdp (by rwa [show r-(3*k+2)=0 by omega])
      have h := reflect_unit_step _ _ _ hdq.1 hdp.1 hu
      have hrank : 3*(3*k+2)-(r+1)+1=3*(3*k+2)-r := by omega
      rw [← opening_reflected_point k (r+1) hn hr _ hp',hp2,
          ← opening_reflected_point k r hn hr' _ hq'] at h
      simpa only [closingNext,hrank] using h
  · intro q hq
    obtain ⟨hqbound,hq'⟩ := (hmodel r hr' q).mp hq
    have hq2 := reflect_position_twice (3*k+2) q hqbound
    obtain ⟨hp',hb',hi,_,_⟩ := hf _ hq'
    obtain ⟨hpbound,hp2⟩ := hpos (r+1) hr _ hp'
    refine ⟨(hmodel (r+1) hr _).mpr ⟨hpbound,?_⟩,?_,?_⟩
    · unfold closingBack
      rwa [hp2]
    · unfold closingEnd closingBack
      rwa [hp2]
    · unfold closingNext closingBack
      rw [hp2,hi,hq2]

theorem closing_join (k : ℕ) (hk : k%2=0) (hn : 10≤k) (p : Position)
    (hp : inRow (rowBounds (3*(k:ℤ)+2) (2*(3*(k:ℤ)+2)+1)) p) :
    suffixEntryLabel k p=some (closingLabel (3*k+2) (3*k+2-1) p) := by
  have h := (suffix_reflected_entry k hk hn p hp).1
  simpa only [closingLabel,reflectPosition,opening_same_label_at_entry] using h


private theorem reflected_twice (n : ℕ) (p : Triple) (hp : fits n p) :
    reflected n (reflected n p)=p := by
  rcases p with ⟨x,y,z⟩
  simp only [fits] at hp
  simp only [reflected,Triple.mk.injEq]
  exact ⟨by omega,by omega,by omega⟩

/-- On every suffix row, a required end is exactly the reflection of an
outside point meeting the literal finite-coefficient start cutoff. -/
theorem closing_literal_end_iff (k r : ℕ) (hk : k%2=0) (hn : 10≤k) (hr : r<3*k+2)
    (q : Position) (hq : inRow (rowBounds (3*(k:ℤ)+2) (3*(3*(k:ℤ)+2)-(r:ℤ))) q) :
    let n := 3*k+2
    let p := reflected n (rowPoint n (3*n-r) q)
    closingEnd n r q ↔ p.x=0 ∧ r/2<p.y+(openingStartPairs k r).card := by
  dsimp only
  obtain ⟨hbound,hopen⟩ := (closing_row_model k r hk hn hr q).mp hq
  have hf := opening_reflected_point k r hn hr _ hopen
  dsimp only at hf
  rw [reflect_position_twice _ _ hbound] at hf
  have hfit := (opening_decode k r hn hr _ hopen).1
  rw [hf,reflected_twice _ _ hfit]
  rcases he : reflectPosition (3*k+2) q with ⟨b,y⟩
  rw [he] at hopen
  have hpoint := opening_point_coordinates k r hr _ hopen
  simp only [closingEnd,he,hpoint]
  cases b
  · have h := opening_literal_birth_iff k r y hk hn hr
      ((opening_row_model k r hk hn hr _).mpr hopen)
    simpa using h.symm
  · simp [openingBirth]

end ArmstrongInnerShell.Interface

end

section

-- SeamRows
namespace ArmstrongInnerShell.Interface

/-- Offsets are measured from rank n - 1. -/
def seamRow (k i : ℕ) (p : Position) : Prop :=
  match i with
  | 0 => if p.1 then 1≤p.2 ∧ p.2≤k else p.2≤k
  | 1 => if p.1 then 1≤p.2 ∧ p.2≤k else p.2≤k+1
  | 2 => if p.1 then 1≤p.2 ∧ p.2≤k+1 else 1≤p.2 ∧ p.2≤k+2
  | 3 => if p.1 then 2≤p.2 ∧ p.2≤k+2 else 1≤p.2 ∧ p.2≤k+2
  | _ => if p.1 then 2≤p.2 ∧ p.2≤k+2 else 2≤p.2 ∧ p.2≤k+3

/-- The three rows outside the proven opening and regular blocks. -/
private theorem seam_middle_bounds (t : ℤ) (ht : 5≤t) :
    let k := 2*t
    let n := 6*t+2
    rowBounds n n=((0,k+1),(1,k)) ∧
    rowBounds n (n+1)=((1,k+2),(1,k+1)) ∧
    rowBounds n (n+2)=((1,k+2),(2,k+2)) := by
  dsimp only [rowBounds,lowerRow]
  simp only [Prod.mk.injEq]
  repeat' constructor
  all_goals unfold upperRow oldPortCount unrestricted
  all_goals dsimp only
  all_goals omega

theorem seam_row_model (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i≤4) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    inRow (rowBounds n (n-1+(i:ℤ))) p ↔ seamRow k i p := by
  dsimp only
  have ht : (5:ℤ)≤(k:ℤ)/2 := by omega
  have hn' : 6*((k:ℤ)/2)+2=3*(k:ℤ)+2 := by omega
  have hk' : 2*((k:ℤ)/2)=(k:ℤ) := by omega
  have h := seam_middle_bounds ((k:ℤ)/2) ht
  dsimp only at h
  rw [hn',hk'] at h
  have hstart := opening_row_bounds k (3*k+2-1) hk hn (by omega)
  have hreg := (regular_row_formula (k:ℤ) 1 (by omega) (by omega)).1
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases p with ⟨a,y⟩
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · rw [show (3*(k:ℤ)+2)-1+↑(0:ℕ)=↑(3*k+2-1) by omega,hstart]
    cases a <;> simp [inRow,seamRow] <;> omega
  · rw [show (3*(k:ℤ)+2)-1+↑(1:ℕ)=3*(k:ℤ)+2 by omega,h.1]
    cases a <;> simp [inRow,seamRow] <;> omega
  · rw [show (3*(k:ℤ)+2)-1+↑(2:ℕ)=3*(k:ℤ)+2+1 by omega,h.2.1]
    cases a <;> simp [inRow,seamRow] <;> omega
  · rw [show (3*(k:ℤ)+2)-1+↑(3:ℕ)=3*(k:ℤ)+2+2 by omega,h.2.2]
    cases a <;> simp [inRow,seamRow] <;> omega
  · rw [show (3*(k:ℤ)+2)-1+↑(4:ℕ)=3*(k:ℤ)+2+3*1 by omega,hreg]
    cases a <;> simp [inRow,seamRow] <;> omega

def seamBirth (k i : ℕ) (p : Position) : Prop :=
  (i=1 ∧ p=(false,k+1)) ∨ (i=2 ∧ p=(false,k+2)) ∨ (i=4 ∧ p=(false,k+3))

def seamEnd (i : ℕ) (p : Position) : Prop := i=3 ∧ p=(false,1)

def seamNext (i : ℕ) (p : Position) : Position :=
  match i with
  | 1 =>
    if p.1 then (true,if 2≤p.2 then p.2+1 else p.2)
    else if p.2=2 then (true,2) else (false,if p.2<2 then p.2+1 else p.2)
  | 2 => preSwapNext p
  | _ => p

def seamBack (i : ℕ) (p : Position) : Position :=
  match i with
  | 1 =>
    if p.1 then
      if p.2=2 then (false,2) else (true,if 2<p.2 then p.2-1 else p.2)
    else (false,if p.2≤2 then p.2-1 else p.2)
  | 2 => phaseOneStraightBack p
  | _ => p

def seamLabel (k i : ℕ) (p : Position) : ℕ :=
  let y := p.2
  if p.1 then
    if i≤1 then 3*(y-1)+2 else
      let z := y-(if i=2 then 0 else 1)
      if z=1 then 2 else if z=2 then 6 else 3*(z-2)+2
  else
    if i=0 then 3*y else
    if y=k+1 then 3*k+2 else if y=k+2 then 3*k+3 else if y=k+3 then 3*k+5 else
    if 2≤i ∧ y≤2 then 3*(y-1) else 3*y

theorem seam_opening_join (k : ℕ) (p : Position) :
    seamLabel k 0 p=openingLabel (3*k+2-1) p := by
  rw [opening_same_label_at_entry]
  cases p with
  | mk a y => cases a <;> simp [seamLabel,prefixLastLabel]

private theorem seam_bijection (k i : ℕ) (hn : 10≤k) (hi : i<4) :
    (∀ p, seamRow k i p → ¬seamEnd i p →
      let q := seamNext i p
      seamRow k (i+1) q ∧ ¬seamBirth k (i+1) q ∧ seamBack i q=p ∧
        seamLabel k (i+1) q=seamLabel k i p ∧ allowed (i-1) p q) ∧
    (∀ q, seamRow k (i+1) q → ¬seamBirth k (i+1) q →
      let p := seamBack i q
      seamRow k i p ∧ ¬seamEnd i p ∧ seamNext i p=q) := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  constructor
  · rintro ⟨a,y⟩ hp he
    rcases hs with rfl|rfl|rfl|rfl <;> cases a <;>
      simp [seamRow,seamEnd,seamNext,seamBack,seamBirth,seamLabel,preSwapNext,
        phaseOneStraightBack,allowed] at hp he ⊢
    all_goals repeat' first
      | omega
      | split <;> try simp only [Prod.mk.injEq,Bool.false_eq_true,
          Bool.true_eq_false,true_and,false_and,↓reduceIte] at *
    all_goals simp_all
    all_goals omega
  · rintro ⟨a,y⟩ hq hb
    rcases hs with rfl|rfl|rfl|rfl <;> cases a <;>
      simp [seamRow,seamEnd,seamNext,seamBack,seamBirth,preSwapNext,
        phaseOneStraightBack] at hq hb ⊢
    all_goals repeat' first
      | omega
      | split <;> try simp only [Prod.mk.injEq,Bool.false_eq_true,
          Bool.true_eq_false,true_and,false_and,↓reduceIte] at *
    all_goals simp_all
    all_goals omega

theorem seam_decode (k i : ℕ) (hn : 10≤k) (hi : i≤4) (p : Position)
    (hp : seamRow k i p) :
    let n := 3*k+2
    let r := n-1+i
    fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧
      layer n (rowPoint n r p)≤1 ∧ position n (rowPoint n r p)=p := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases p with ⟨a,y⟩
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> cases a <;>
    simp [seamRow] at hp <;> apply rowPoint_fits <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The four literal seam matchings preserve all continuing labels, reserving
the three births and deleting the prescribed end at n + 2. -/
theorem seam_literal_step (k i : ℕ) (hk : k%2=0) (hn : 10≤k) (hi : i<4) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    let r := n-1+i
    let rz := nz-1+(i:ℤ)
    (∀ p, inRow (rowBounds nz rz) p → ¬seamEnd i p →
      let q := seamNext i p
      inRow (rowBounds nz (rz+1)) q ∧ ¬seamBirth k (i+1) q ∧ seamBack i q=p ∧
        seamLabel k (i+1) q=seamLabel k i p ∧ unitStep (rowPoint n r p) (rowPoint n (r+1) q)) ∧
    (∀ q, inRow (rowBounds nz (rz+1)) q → ¬seamBirth k (i+1) q →
      let p := seamBack i q
      inRow (rowBounds nz rz) p ∧ ¬seamEnd i p ∧ seamNext i p=q) := by
  dsimp only
  have hsource p := seam_row_model k i hk hn (by omega) p
  have htarget q := seam_row_model k (i+1) hk hn (by omega) q
  have hr : 3*(k:ℤ)+2-1+((i+1:ℕ):ℤ)=3*(k:ℤ)+2-1+(i:ℤ)+1 := by omega
  simp only [hr] at htarget
  obtain ⟨hf,hb⟩ := seam_bijection k i hn hi
  constructor
  · intro p hp he
    have hp' := (hsource p).mp hp
    obtain ⟨hq,hnew,hinv,hlab,ha⟩ := hf p hp' he
    refine ⟨(htarget _).mpr hq,hnew,hinv,hlab,?_⟩
    apply literal_step _ _ _ _ (seam_decode k i hn (by omega) _ hp')
      (by simpa only [Nat.add_assoc] using seam_decode k (i+1) hn (by omega) _ hq)
    rwa [show 3*k+2-1+i-(3*k+2)=i-1 by omega]
  · intro q hq hnew
    obtain ⟨hp,he,hinv⟩ := hb q ((htarget q).mp hq) hnew
    exact ⟨(hsource _).mpr hp,he,hinv⟩

end ArmstrongInnerShell.Interface

end

section

-- SeamEntry
namespace ArmstrongInnerShell.Interface

theorem seam_birth_label (k i : ℕ) (p : Position) (hb : seamBirth k i p) :
    seamRow k i p ∧ seamLabel k i p=3*k+2-1+i := by
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [seamRow,seamLabel]

theorem seam_end_label (k i : ℕ) (hn : 10≤k) (p : Position) (he : seamEnd i p) :
    seamRow k i p ∧ seamLabel k i p=0 ∧ 3*k+2-1+i=seamLabel k i p+(3*k+2)+2 := by
  obtain ⟨rfl,rfl⟩ := he
  simp [seamRow,seamLabel,show k≠0 by omega]

/-- A₂ enters at the second inner ordinate at n + 1. A₀ moves to the
new outer minimum and stays there for its prescribed ending rank. -/
theorem seam_A_paths (k : ℕ) (hn : 10≤k) :
    let n := 3*k+2
    seamLabel k 1 (false,2)=6 ∧
    seamNext 1 (false,2)=(true,2) ∧ seamLabel k 2 (true,2)=6 ∧
    rowPoint n n (false,2)=⟨0,2,n-2⟩ ∧
    rowPoint n (n+1) (true,2)=⟨1,2,n-2⟩ ∧
    seamLabel k 1 (false,0)=0 ∧ seamNext 1 (false,0)=(false,1) ∧
    seamLabel k 2 (false,1)=0 ∧ seamNext 2 (false,1)=(false,1) ∧
    seamLabel k 3 (false,1)=0 ∧ rowPoint n (n+2) (false,1)=⟨1,1,n⟩ := by
  dsimp only
  simp [seamNext,seamLabel,preSwapNext,show k≠0 by omega,show 2≠k+1 by omega]
  simp only [rowPoint,Bool.false_eq_true,ite_false,ite_true,Nat.sub_zero,Triple.mk.injEq]
  rw [Nat.min_eq_right (by omega : 3*k+2-2≤3*k+2)]
  rw [Nat.min_eq_right (by omega : 3*k+2+1-2-1≤3*k+2-1)]
  rw [Nat.min_eq_left (by omega : 3*k+2≤3*k+2+2-1)]
  repeat' constructor
  all_goals omega

def seamBlockInner (k : ℕ) : List ℕ :=
  2 :: 6 :: (List.range' 1 (k-1)).map (fun i => 3*i+2)

private def seamOuterPrefix (k : ℕ) : List ℕ :=
  3 :: (List.range' 3 (k-2)).map (fun i => 3*i)

def seamBlockOuter (k : ℕ) : List ℕ :=
  seamOuterPrefix k ++ [3*k+2,3*k+3,3*k+5]

def seamBlockLabel (k : ℕ) (p : Position) : Option ℕ :=
  labelInRows 2 2 (seamBlockInner k) (seamBlockOuter k) p

theorem seam_block_lengths (k : ℕ) (hn : 10≤k) :
    (seamBlockInner k).length=k+1 ∧ (seamBlockOuter k).length=k+2 := by
  simp [seamBlockInner,seamBlockOuter,seamOuterPrefix]
  omega

/-- The exact exit lists at n + 3 are the entrance to block one.
Their lookup agrees with the seam labels at every literal row position. -/
theorem seam_block_join (k : ℕ) (hn : 10≤k) (p : Position) (hp : seamRow k 4 p) :
    seamBlockLabel k p=some (seamLabel k 4 p) := by
  rcases p with ⟨a,y⟩
  cases a
  · simp [seamRow] at hp
    have hlen : (seamOuterPrefix k).length=k-1 := by
      simp [seamOuterPrefix]
      omega
    by_cases hy : y≤k
    · simp only [seamBlockLabel,seamBlockOuter,labelInRows,Bool.false_eq_true,ite_false]
      rw [List.getElem?_append_left (by omega)]
      by_cases he : y=2
      · subst y
        simp [seamOuterPrefix,seamLabel,show k≠0 by omega,show 2≠k+1 by omega]
      · rw [seamOuterPrefix,show y-2=(y-3)+1 by omega,List.getElem?_cons_succ,
          List.getElem?_map,List.getElem?_range' (by omega)]
        simp [seamLabel,show y≠k+1 by omega,show y≠k+2 by omega,show y≠k+3 by omega,
          show ¬y≤2 by omega,show 3+(y-3)=y by omega]
    · simp only [seamBlockLabel,seamBlockOuter,labelInRows,Bool.false_eq_true,ite_false]
      rw [List.getElem?_append_right (by omega),hlen]
      have hs : y=k+1 ∨ y=k+2 ∨ y=k+3 := by omega
      rcases hs with rfl|rfl|rfl
      · simp [seamLabel]
      · simp [seamLabel,show k-(k-1)=1 by omega]
      · simp [seamLabel,show k+1-(k-1)=2 by omega]
  · simp [seamRow] at hp
    by_cases h₂ : y=2
    · subst y; simp [seamBlockLabel,seamBlockInner,seamLabel,labelInRows]
    · by_cases h₃ : y=3
      · subst y; simp [seamBlockLabel,seamBlockInner,seamLabel,labelInRows]
      · simp only [seamBlockLabel,seamBlockInner,labelInRows,ite_true,
          show y-2=(y-4)+1+1 by omega,List.getElem?_cons_succ,List.getElem?_map]
        rw [List.getElem?_range' (by omega)]
        simp [seamLabel,show y-1≠1 by omega,show y-1≠2 by omega]
        omega

end ArmstrongInnerShell.Interface

end

section

-- EarlyRows
namespace ArmstrongInnerShell.Interface

/-- Offsets from rank n + 3, from the beginning of block one to block three. -/
def earlyInnerLow (i : ℕ) : ℕ :=
  match i with | 0 => 2 | 1 => 3 | 2 | 3 => 4 | 4 => 5 | _ => 6

def earlyOuterLow (i : ℕ) : ℕ :=
  match i with | 0 | 1 => 2 | 2 => 3 | 3 | 4 => 4 | 5 => 5 | _ => 6

def earlyInnerHigh (k i : ℕ) : ℕ :=
  match i with | 0 => k+2 | 1 => k+3 | 2 | 3 => k+4 | 4 => k+5 | _ => k+6

def earlyOuterHigh (k i : ℕ) : ℕ :=
  match i with | 0 => k+3 | 1 | 2 => k+4 | 3 => k+5 | 4 | 5 => k+6 | _ => k+7

def earlyRow (k i : ℕ) (p : Position) : Prop :=
  if p.1 then earlyInnerLow i≤p.2 ∧ p.2≤earlyInnerHigh k i
  else earlyOuterLow i≤p.2 ∧ p.2≤earlyOuterHigh k i

def earlyNext (k i : ℕ) (p : Position) : Position :=
  match i with
  | 0 => exchange 2 (k+2) p
  | 1 => exchange 4 (k+4) p
  | 3 => preSwapNext p
  | 4 => exchange 5 (k+6) p
  | _ => p

def earlyBack (k i : ℕ) (q : Position) : Position :=
  match i with
  | 0 => undoExchange 2 (k+2) q
  | 1 => undoExchange 4 (k+4) q
  | 3 => phaseOneStraightBack q
  | 4 => undoExchange 5 (k+6) q
  | _ => q

def earlyBirth (k i : ℕ) (p : Position) : Prop :=
  (i=1 ∨ i=3 ∨ i=4 ∨ i=6) ∧ p=(false,earlyOuterHigh k i)

def earlyEnd (i : ℕ) (p : Position) : Prop :=
  (i=1 ∨ i=2 ∨ i=4 ∨ i=5) ∧ p=(false,earlyOuterLow i)

theorem early_row_model (k i : ℕ) (hn : 10≤k) (hi : i≤6) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    inRow (rowBounds n (n+3+(i:ℤ))) p ↔ earlyRow k i p := by
  dsimp only
  obtain ⟨h0,h1,h2,h3⟩ := regular_row_formula (k:ℤ) 1 (by omega) (by omega)
  obtain ⟨_,h4,h5,h6⟩ := regular_row_formula (k:ℤ) 2 (by omega) (by omega)
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases p with ⟨a,y⟩
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show (3*(k:ℤ)+2)+3+↑(0:ℕ)=(3*(k:ℤ)+2)+3*1 by omega,h0]
    cases a <;> simp [inRow,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] <;> omega
  · rw [show (3*(k:ℤ)+2)+3+↑(1:ℕ)=(3*(k:ℤ)+2)+3*1+1 by omega,h1]
    cases a <;> simp [inRow,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] <;> omega
  · rw [show (3*(k:ℤ)+2)+3+↑(2:ℕ)=(3*(k:ℤ)+2)+3*1+2 by omega,h2]
    cases a <;> simp [inRow,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] <;> omega
  · rw [show (3*(k:ℤ)+2)+3+↑(3:ℕ)=(3*(k:ℤ)+2)+3*1+3 by omega,h3]
    cases a <;> simp [inRow,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] <;> omega
  · rw [show (3*(k:ℤ)+2)+3+↑(4:ℕ)=(3*(k:ℤ)+2)+3*2+1 by omega,h4]
    cases a <;> simp [inRow,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] <;> omega
  · rw [show (3*(k:ℤ)+2)+3+↑(5:ℕ)=(3*(k:ℤ)+2)+3*2+2 by omega,h5]
    cases a <;> simp [inRow,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] <;> omega
  · rw [show (3*(k:ℤ)+2)+3+↑(6:ℕ)=(3*(k:ℤ)+2)+3*2+3 by omega,h6]
    cases a <;> simp [inRow,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] <;> omega

private theorem early_decode (k i : ℕ) (hn : 10≤k) (hi : i≤6) (p : Position)
    (hp : earlyRow k i p) :
    let n := 3*k+2
    let r := n+3+i
    fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧
      layer n (rowPoint n r p)≤1 ∧ position n (rowPoint n r p)=p := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases p with ⟨a,y⟩
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;>
    simp [earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh] at hp <;>
    apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem early_bijection (k i : ℕ) (hn : 10≤k) (hi : i<6) :
    (∀ p, earlyRow k i p → ¬earlyEnd i p →
      let q := earlyNext k i p
      earlyRow k (i+1) q ∧ ¬earlyBirth k (i+1) q ∧ earlyBack k i q=p ∧ allowed (3+i) p q) ∧
    (∀ q, earlyRow k (i+1) q → ¬earlyBirth k (i+1) q →
      let p := earlyBack k i q
      earlyRow k i p ∧ ¬earlyEnd i p ∧ earlyNext k i p=q) := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  constructor
  · rintro ⟨a,y⟩ hp he
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;>
      simp [earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh,earlyNext,earlyBack,
        earlyBirth,earlyEnd,exchange,undoExchange,preSwapNext,phaseOneStraightBack,allowed] at hp he ⊢
    all_goals repeat' first
      | omega
      | split <;> try simp only [Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,↓reduceIte] at *
    all_goals simp_all
    all_goals omega
  · rintro ⟨a,y⟩ hq hb
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;>
      simp [earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh,earlyNext,earlyBack,
        earlyBirth,earlyEnd,exchange,undoExchange,preSwapNext,phaseOneStraightBack] at hq hb ⊢
    all_goals repeat' first
      | omega
      | split <;> try simp only [Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,↓reduceIte] at *
    all_goals simp_all
    all_goals omega

theorem early_literal_step (k i : ℕ) (hn : 10≤k) (hi : i<6) :
    let n : ℕ := 3*k+2
    let nz : ℤ := 3*(k:ℤ)+2
    let r := n+3+i
    let rz := nz+3+(i:ℤ)
    (∀ p, inRow (rowBounds nz rz) p → ¬earlyEnd i p →
      let q := earlyNext k i p
      inRow (rowBounds nz (rz+1)) q ∧ ¬earlyBirth k (i+1) q ∧ earlyBack k i q=p ∧
        unitStep (rowPoint n r p) (rowPoint n (r+1) q)) ∧
    (∀ q, inRow (rowBounds nz (rz+1)) q → ¬earlyBirth k (i+1) q →
      let p := earlyBack k i q
      inRow (rowBounds nz rz) p ∧ ¬earlyEnd i p ∧ earlyNext k i p=q) := by
  dsimp only
  have hs p := early_row_model k i hn (by omega) p
  have ht q := early_row_model k (i+1) hn (by omega) q
  simp only [show 3*(k:ℤ)+2+3+((i+1:ℕ):ℤ)=3*(k:ℤ)+2+3+(i:ℤ)+1 by omega] at ht
  obtain ⟨hf,hb⟩ := early_bijection k i hn hi
  constructor
  · intro p hp he
    have hp' := (hs p).mp hp
    obtain ⟨hq,hb,hi',ha⟩ := hf p hp' he
    refine ⟨(ht _).mpr hq,hb,hi',?_⟩
    apply literal_step _ _ _ _ (early_decode k i hn (by omega) _ hp')
      (by simpa only [Nat.add_assoc] using early_decode k (i+1) hn (by omega) _ hq)
    rwa [show 3*k+2+3+i-(3*k+2)=3+i by omega]
  · intro q hq hb'
    obtain ⟨hp,he,hi'⟩ := hb q ((ht q).mp hq) hb'
    exact ⟨(hs _).mpr hp,he,hi'⟩

end ArmstrongInnerShell.Interface

end

section

-- TopExchange
namespace ArmstrongInnerShell.Interface

/-- When the last outside label crosses in, it becomes the last inside
label. The outward label is inserted between the equal-length prefixes
and the outside remainder. -/
theorem top_exchange_lookup (l u h : ℕ) (hlu : l≤u) (huh : u<h)
    (innerLow outerLow innerHigh outerHigh : List ℕ) (outgoing arriving : ℕ)
    (hil : innerLow.length=u-l) (hol : outerLow.length=u-l)
    (hih : innerHigh.length=h-u-1) (hoh : outerHigh.length=h-u)
    (q : Position) (hq : target l h q) :
    labelInRows (l+1) l ((innerLow++innerHigh)++[arriving])
        (outerLow++(outgoing::outerHigh)) q =
      labelInRows l l (innerLow++(outgoing::innerHigh))
        ((outerLow++outerHigh)++[arriving]) (undoExchange u h q) := by
  rcases q with ⟨a,y⟩
  cases a
  · simp [target] at hq
    by_cases he : y=u
    · subst y
      simp only [labelInRows,undoExchange,Bool.false_eq_true,↓reduceIte]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hol,hil]
    · by_cases hy : y<u
      · simp only [labelInRows,undoExchange,Bool.false_eq_true,
          he,show ¬u<y by omega,false_and,↓reduceIte]
        rw [List.getElem?_append_left (by omega),
            List.getElem?_append_left (by simp [hol,hoh]; omega),
            List.getElem?_append_left (by omega)]
      · have hy' : u<y ∧ y≤h := by omega
        have hidx : y-l-(u-l)=(y-1-l-(u-l))+1 := by omega
        simp only [labelInRows,undoExchange,Bool.false_eq_true,he,hy',and_self,↓reduceIte]
        rw [List.getElem?_append_right (by omega),
            List.getElem?_append_left (by simp [hol,hoh]; omega),
            List.getElem?_append_right (by omega)]
        simp only [hol,hidx,List.getElem?_cons_succ]
  · simp [target] at hq
    by_cases he : y=h
    · subst y
      simp only [labelInRows,undoExchange,Bool.false_eq_true,↓reduceIte]
      rw [List.getElem?_append_right (by simp [hil,hih]; omega),
          List.getElem?_append_right (by simp [hol,hoh]; omega)]
      simp [hil,hol,hih,hoh,show h-(l+1)-(u-l+(h-u-1))=0 by omega,
        show h-l-(u-l+(h-u))=0 by omega]
    · by_cases hy : y≤u
      · simp only [labelInRows,undoExchange,he,hy,true_or,↓reduceIte,
          show y-1-l=y-(l+1) by omega]
        rw [List.getElem?_append_left (by simp [hil,hih]; omega),
            List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
      · have hy' : ¬(y≤u ∨ h<y) := by omega
        have hidx : y-l-(u-l)=(y-(l+1)-(u-l))+1 := by omega
        simp only [labelInRows,undoExchange,he,hy',↓reduceIte]
        rw [List.getElem?_append_left (by simp [hil,hih]; omega),
            List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        simp only [hil,hidx,List.getElem?_cons_succ]

end ArmstrongInnerShell.Interface

end

section

-- EarlyLabels
namespace ArmstrongInnerShell.Interface

private def earlyAs (k : ℕ) := (List.range' 3 (k-2)).map (fun i => 3*i)
private def earlyBs (k : ℕ) := (List.range' 2 (k-3)).map (fun i => 3*i+2)
private def BsTail (k : ℕ) := [terminalD k 0,3*(k-1)+2]
private def firstCs (k : ℕ) := [terminalC k 0,terminalC k 1]
private def threeCs (k : ℕ) := firstCs k ++ [terminalC k 2]

def earlyInner (k i : ℕ) : List ℕ :=
  match i with
  | 0 => seamBlockInner k
  | 1 => (6 :: 5 :: earlyBs k) ++ BsTail k
  | 2 | 3 | 4 => ((6 :: earlyBs k) ++ BsTail k) ++ [terminalD k 1]
  | _ => (earlyBs k ++ BsTail k) ++ [terminalD k 1,terminalD k 2]

def earlyOuter (k i : ℕ) : List ℕ :=
  match i with
  | 0 => seamBlockOuter k
  | 1 => (2 :: 3 :: earlyAs k) ++ (firstCs k ++ [terminalD k 1])
  | 2 => (3 :: 5 :: earlyAs k) ++ firstCs k
  | 3 => (5 :: earlyAs k) ++ threeCs k
  | 4 => (5 :: earlyAs k) ++ (threeCs k ++ [terminalD k 2])
  | 5 => (6 :: earlyAs k) ++ threeCs k
  | _ => (earlyAs k ++ threeCs k) ++ [terminalC k 3]

def earlyLabel (k i : ℕ) (p : Position) : Option ℕ :=
  labelInRows (earlyInnerLow i) (earlyOuterLow i) (earlyInner k i) (earlyOuter k i) p

private theorem initial_block_lists (k : ℕ) (hn : 10≤k) :
    seamBlockInner k=2::((6::5::earlyBs k)++[3*(k-1)+2]) ∧
    seamBlockOuter k=((3::earlyAs k)++[terminalC k 0])++[terminalD k 0,terminalC k 1] := by
  have h : List.range' 1 (k-1)=1::(List.range' 2 (k-3)++[k-1]) := by
    conv_lhs => rw [show k-1=(k-2)+1 by omega,List.range'_succ,
      show k-2=(k-3)+1 by omega,List.range'_concat]
    simp [show 2+(k-3)=k-1 by omega]
  refine ⟨by simp [seamBlockInner,h,earlyBs],?_⟩
  show (3::earlyAs k)++[3*k+2,3*k+3,3*k+5]=_
  simp [terminalC,terminalD,List.append_assoc]

private theorem zero_label_transport (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : earlyRow k 1 q) (hb : ¬earlyBirth k 1 q) :
    earlyLabel k 1 q=earlyLabel k 0 (earlyBack k 0 q) := by
  obtain ⟨hI,hO⟩ := initial_block_lists k hn
  let il := 6::5::earlyBs k
  let ol := (3::earlyAs k)++[terminalC k 0]
  have hil : il.length=k-1 := by simp [il,earlyBs]; omega
  have hol : ol.length=k := by simp [ol,earlyAs]; omega
  rcases q with ⟨a,y⟩
  by_cases hy : y=2
  · subst y
    cases a
    · simp [earlyLabel,earlyInnerLow,earlyOuterLow,earlyOuter,earlyInner,earlyBack,undoExchange,
        labelInRows,initial_block_lists k hn]
    · simp [earlyRow,earlyInnerLow] at hq
  · let i := y-3
    have he : y=2*1+1+i := by
      cases a <;> simp [earlyRow,earlyInnerLow,earlyOuterLow] at hq <;> dsimp [i] <;> omega
    have hi : i≤k := by
      cases a <;>
        simp [earlyRow,earlyInnerHigh,earlyOuterHigh,earlyBirth] at hq hb <;> dsimp [i] <;> omega
    have H := penultimate_exchange_lookup k 1 il ol 2 (terminalD k 0) (3*(k-1)+2)
      (terminalC k 1) (terminalD k 1) hil hol a i hi (by omega)
    rw [he]
    cases a <;>
      simpa [earlyLabel,earlyInnerLow,earlyOuterLow,earlyOuter,earlyInner,earlyBack,
        labelInRows,hI,hO,il,ol,BsTail,firstCs,List.append_assoc,show 3+i-2=i+1 by omega] using H

private theorem drop_outside_label (l : ℕ) (il ol : List ℕ) (head : ℕ) (p : Position) (hp : l+1≤p.2) :
    labelInRows (l+1) (l+1) il ol p=labelInRows (l+1) l il (head::ol) p := by
  rcases p with ⟨a,y⟩
  cases a
  · simp [labelInRows,show y-l=(y-(l+1))+1 by omega]
  · rfl

private theorem first_top_label (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : earlyRow k 2 q) :
    earlyLabel k 2 q=earlyLabel k 1 (earlyBack k 1 q) := by
  have ht : target 3 (k+4) q := by
    rcases q with ⟨a,y⟩
    cases a <;> simpa [target,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh,
      show ∀ z : ℕ, 3<z ↔ 4≤z from fun _ => by omega,And.comm] using hq
  have hback := ((regular_exchange 3 (k+4) 4 4 (k+4) (by omega) le_rfl (by omega) le_rfl).2 q ht).1
  have H := top_exchange_lookup 3 4 (k+4) (by omega) (by omega) [6] [3]
    (earlyBs k++BsTail k) (earlyAs k++firstCs k) 5 (terminalD k 1)
    rfl rfl (by simp [earlyBs,BsTail]; omega) (by simp [earlyAs,firstCs]; omega) q ht
  have he := drop_outside_label 2 ([6]++(5::(earlyBs k++BsTail k)))
    (([3]++(earlyAs k++firstCs k))++[terminalD k 1]) 2 _ hback.1
  exact (by simpa [earlyLabel,earlyInnerLow,earlyOuterLow,earlyInner,earlyOuter,earlyBack,earlyInner,List.append_assoc] using H.trans he)

private theorem flat_label (ilow olow : ℕ) (ins outs : List ℕ) (death birth : ℕ) (p : Position)
    (hp : olow+1≤p.2) (hq : p.2-(olow+1)<outs.length) :
    labelInRows ilow (olow+1) ins (outs++[birth]) p=
      labelInRows ilow olow ins (death::outs) p := by
  rcases p with ⟨a,y⟩
  cases a
  · simp only [labelInRows,Bool.false_eq_true,ite_false,show y-olow=y-(olow+1)+1 by omega,List.getElem?_cons_succ]
    exact List.getElem?_append_left hq
  · rfl

private theorem first_flat_label (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : earlyRow k 3 q) (hb : ¬earlyBirth k 3 q) :
    earlyLabel k 3 q=earlyLabel k 2 (earlyBack k 2 q) := by
  rcases q with ⟨a,y⟩
  cases a
  · simp [earlyRow,earlyOuterLow,earlyOuterHigh,earlyBirth] at hq hb
    have H := flat_label 4 3 (earlyInner k 2) ((5::earlyAs k)++firstCs k) 3 (terminalC k 2)
      (false,y) (by omega) (by simp [earlyAs,firstCs]; omega)
    simpa [earlyLabel,earlyInnerLow,earlyOuterLow,earlyOuter,earlyBack,earlyInner,threeCs,List.append_assoc] using H
  · simp [earlyLabel,earlyInnerLow,earlyInner,earlyBack,labelInRows]


private theorem second_straight_label (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : earlyRow k 4 q) (hb : ¬earlyBirth k 4 q) :
    earlyLabel k 4 q=earlyLabel k 3 (earlyBack k 3 q) := by
  rcases q with ⟨a,y⟩
  cases a
  · simp [earlyRow,earlyOuterLow,earlyOuterHigh,earlyBirth] at hq hb
    simp only [earlyLabel,earlyInnerLow,earlyOuterLow,earlyOuter,earlyBack,phaseOneStraightBack,
      Bool.false_eq_true,ite_false,Nat.sub_zero,labelInRows,←List.append_assoc]
    exact List.getElem?_append_left (by simp [earlyAs,threeCs,firstCs]; omega)
  · simp [earlyRow,earlyInnerLow] at hq
    simp [earlyLabel,earlyInnerLow,earlyInner,earlyBack,phaseOneStraightBack,labelInRows,
      show y-1-4=y-5 by omega]

private theorem second_top_label (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : earlyRow k 5 q) :
    earlyLabel k 5 q=earlyLabel k 4 (earlyBack k 4 q) := by
  have ht : target 5 (k+6) q := by
    rcases q with ⟨a,y⟩
    cases a <;> simpa [target,earlyRow,earlyInnerLow,earlyOuterLow,earlyInnerHigh,earlyOuterHigh,
      show ∀ z : ℕ, 5<z ↔ 6≤z from fun _ => by omega,And.comm] using hq
  have hback := ((regular_exchange 5 (k+6) 7 5 (k+6) le_rfl (by omega) (by omega) le_rfl).2 q ht).1
  have H := top_exchange_lookup 5 5 (k+6) le_rfl (by omega) [] []
    ((earlyBs k++BsTail k)++[terminalD k 1]) (earlyAs k++threeCs k) 6 (terminalD k 2)
    rfl rfl (by simp [earlyBs,BsTail]; omega) (by simp [earlyAs,threeCs,firstCs]; omega) q ht
  have he := drop_outside_label 4 (6::((earlyBs k++BsTail k)++[terminalD k 1]))
    ((earlyAs k++threeCs k)++[terminalD k 2]) 5 _ hback.1
  exact (by simpa [earlyLabel,earlyInnerLow,earlyOuterLow,earlyInner,earlyOuter,earlyBack,earlyInner,List.append_assoc] using H.trans he)

private theorem second_flat_label (k : ℕ) (hn : 10≤k) (q : Position)
    (hq : earlyRow k 6 q) (hb : ¬earlyBirth k 6 q) :
    earlyLabel k 6 q=earlyLabel k 5 (earlyBack k 5 q) := by
  rcases q with ⟨a,y⟩
  cases a
  · simp [earlyRow,earlyOuterLow,earlyOuterHigh,earlyBirth] at hq hb
    have H := flat_label 6 5 (earlyInner k 5) (earlyAs k++threeCs k) 6 (terminalC k 3)
      (false,y) (by omega) (by simp [earlyAs,threeCs,firstCs]; omega)
    simpa [earlyLabel,earlyInnerLow,earlyOuterLow,earlyOuter,earlyBack,earlyInner,List.append_assoc] using H
  · simp [earlyLabel,earlyInnerLow,earlyInner,earlyBack,labelInRows]

theorem early_label_transport (k i : ℕ) (hn : 10≤k) (hi : i<6) (q : Position)
    (hq : earlyRow k (i+1) q) (hb : ¬earlyBirth k (i+1) q) :
    earlyLabel k (i+1) q=earlyLabel k i (earlyBack k i q) := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact zero_label_transport k hn q hq hb
  · exact first_top_label k hn q hq
  · exact first_flat_label k hn q hq hb
  · exact second_straight_label k hn q hq hb
  · exact second_top_label k hn q hq
  · exact second_flat_label k hn q hq hb

theorem early_end_label (k i : ℕ) (p : Position) (he : earlyEnd i p) :
    earlyLabel k i p=some (i+1) := by
  obtain ⟨h,rfl⟩ := he
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [earlyLabel,earlyOuterLow,earlyOuter,labelInRows]


theorem early_birth_label (k i : ℕ) (hn : 10≤k) (p : Position) (he : earlyBirth k i p) :
    earlyLabel k i p=some (3*k+5+i) := by
  obtain ⟨h,rfl⟩ := he
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [earlyLabel,earlyOuterLow,earlyOuterHigh,earlyOuter,labelInRows,
      Bool.false_eq_true,ite_false]
  · rw [List.getElem?_append_right (by simp [earlyAs])]
    simp [earlyAs,firstCs,terminalC,terminalD,show k-(k-2)=2 by omega]
  · rw [List.getElem?_append_right (by simp [earlyAs])]
    simp [earlyAs,threeCs,firstCs,terminalC,show k-(k-2)=2 by omega]
  · rw [List.getElem?_append_right (by simp [earlyAs]; omega)]
    simp [earlyAs,threeCs,firstCs,terminalC,terminalD,show k+1-(k-2)=3 by omega]
  · rw [List.getElem?_append_right (by simp [earlyAs,threeCs,firstCs]; omega)]
    simp [earlyAs,threeCs,firstCs,terminalC,show k-(k-2+2)=0 by omega]

theorem early_seam_join (k : ℕ) (hn : 10≤k) (p : Position) (hp : seamRow k 4 p) :
    earlyLabel k 0 p=some (seamLabel k 4 p) :=
  seam_block_join k hn p hp


/-- Every continuing edge in the two exceptional blocks carries its label. -/
theorem early_labelled_step (k i : ℕ) (hn : 10≤k) (hi : i<6) (p : Position)
    (hp : inRow (rowBounds (3*(k:ℤ)+2) (3*(k:ℤ)+2+3+(i:ℤ))) p) (he : ¬earlyEnd i p) :
    let n := 3*k+2
    let r := n+3+i
    let q := earlyNext k i p
    earlyLabel k (i+1) q=earlyLabel k i p ∧ unitStep (rowPoint n r p) (rowPoint n (r+1) q) := by
  dsimp only
  obtain ⟨hq,hb,hi',he'⟩ := (early_literal_step k i hn hi).1 p hp he
  have ht := early_row_model k (i+1) hn (by omega) (earlyNext k i p)
  dsimp only at ht
  rw [show 3*(k:ℤ)+2+3+((i+1:ℕ):ℤ)=3*(k:ℤ)+2+3+(i:ℤ)+1 by omega] at ht
  refine ⟨?_,he'⟩
  rw [early_label_transport k i hn hi _ (ht.mp hq) hb,hi']

theorem early_regular_join (k : ℕ) (hn : 10≤k) (p : Position) :
    earlyLabel k 6 p=phaseZeroSourceLabel k 3 p := by
  obtain ⟨hi,ho⟩ := third_block_seed_lists k hn
  rcases p with ⟨a,y⟩
  cases a <;> simp [phaseZeroSourceLabel,earlyLabel,earlyInnerLow,earlyOuterLow,earlyInner,
    earlyOuter,labelInRows,hi,ho,earlyAs,earlyBs,BsTail,firstCs,threeCs,terminalC,terminalD,List.append_assoc]

end ArmstrongInnerShell.Interface

end
