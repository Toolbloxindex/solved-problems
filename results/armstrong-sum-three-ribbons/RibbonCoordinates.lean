import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import RibbonBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import RibbonInduction

section

-- ArmstrongBox
namespace ArmstrongBox

/-- Suffix-sum order on the original weight-coordinate vectors. -/
def below {d : ℕ} (v w : Fin d → ℕ) : Prop :=
  ∀ k : ℕ, (∑ i, if k ≤ i.val then v i else 0) ≤ ∑ i, if k ≤ i.val then w i else 0

def belongs {d : ℕ} (c : ℕ) (v : Fin d → ℕ) : Prop :=
  (∀ i, v i ≤ d) ∧ (∑ i, v i) = c

/-- Exactly one ribbon and offset locate each box point of the given weight.
Adjacent points are a covering pair for the suffix order. -/
def ribbonPartition (d length c : ℕ) : Prop :=
  ∃ (I : Type) (path : I → Fin length → Fin d → ℕ),
    (∀ j i, belongs c (path j i)) ∧
    (∀ j (i b : Fin length), b.val = i.val + 1 →
      path j i ≠ path j b ∧ below (path j i) (path j b) ∧
      ∀ u, below (path j i) u → below u (path j b) → u = path j i ∨ u = path j b) ∧
    ∀ v, belongs c v → ∃! loc : I × Fin length, path loc.1 loc.2 = v

end ArmstrongBox

end

section

-- SumThreeSource
namespace ArmstrongInnerShell

/-- Occupancy in a weight vector with three units. Heights are zero-based. -/
def unitsAt (p : Triple) (h : ℕ) : ℕ :=
  (if h=p.x then 1 else 0) + (if h=p.y then 1 else 0) + (if h=p.z then 1 else 0)

/-- The tilted coordinate at threshold k in Armstrong's original box. -/
def tilt {n : ℕ} (v : Fin (n+1) → ℕ) (k : ℕ) : ℕ :=
  ∑ h, if k≤h.val then v h else 0

private theorem tiltOne {n : ℕ} (a : Fin (n+1)) (k : ℕ) :
    (∑ h : Fin (n+1), if k≤h.val then (if h.val=a.val then 1 else 0) else 0 : ℕ)
      = if k≤a.val then 1 else 0 := by
  have e (h : Fin (n+1)) :
      (if k≤h.val then (if h.val=a.val then 1 else 0) else 0 : ℕ) =
      (if h=a then (if k≤a.val then 1 else 0) else 0) := by
    by_cases eq : h=a
    · subst h; simp
    · simp [eq,show h.val≠a.val from fun hval => eq (Fin.ext hval)]
  simp_rw [e]
  simp

theorem tilt_unitsAt (n : ℕ) (p : Triple) (hp : fits n p) (k : ℕ) :
    tilt (fun h : Fin (n+1) => unitsAt p h.val) k = suffixAt p k := by
  obtain ⟨hx,hy,hz⟩ := hp
  unfold tilt unitsAt suffixAt
  simp_rw [ite_add_zero, Finset.sum_add_distrib]
  rw [tiltOne (n:=n) ⟨p.x,by omega⟩,tiltOne (n:=n) ⟨p.y,by omega⟩,
      tiltOne (n:=n) ⟨p.z,by omega⟩]

private theorem peel {n s : ℕ} (v : Fin (n+1) → ℕ) (hs : ∑ i, v i = s+1) :
    ∃ (j : Fin (n+1)) (w : Fin (n+1) → ℕ), (∑ i, w i)=s ∧
      ∀ i, v i = w i + if i.val=j.val then 1 else 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, 0<v j := by
    by_contra! hn
    have hzero : ∀ i, v i=0 := fun i => Nat.eq_zero_of_le_zero (hn i)
    simp [hzero] at hs
  let w := fun i => if i=j then v i-1 else v i
  have he (i : Fin (n+1)) : v i = w i + if i=j then 1 else 0 := by
    by_cases h : i=j
    · subst i; simp only [w,ite_true]; omega
    · simp [w,h]
  refine ⟨j,w,?_,?_⟩
  · have hv : (∑ i, v i) = (∑ i, w i) + 1 := by
      calc
        _ = ∑ i, (w i + if i=j then 1 else 0) := Finset.sum_congr rfl fun i _ => he i
        _ = _ := by simp [Finset.sum_add_distrib]
    omega
  · intro i
    simpa only [Fin.ext_iff] using he i

private def atom (h i : ℕ) : ℕ := if h=i then 1 else 0

private theorem insert_pair (n a b c : ℕ) (ha : a≤n) (hbc : b≤c) (hc : c≤n) :
    ∃ p, fits n p ∧ ∀ h, unitsAt p h = atom h a + atom h b + atom h c := by
  by_cases hab : a≤b
  · exact ⟨⟨a,b,c⟩,⟨hab,hbc,hc⟩,fun _ => rfl⟩
  · by_cases hac : a≤c
    · refine ⟨⟨b,a,c⟩,⟨by change b≤a; omega,hac,hc⟩,?_⟩
      intro h
      simp [unitsAt,atom,add_comm,add_left_comm]
    · refine ⟨⟨b,c,a⟩,⟨hbc,by change c≤a; omega,ha⟩,?_⟩
      intro h
      simp [unitsAt,atom,add_comm,add_left_comm]

private theorem sort_three (n : ℕ) (a b c : Fin (n+1)) :
    ∃ p, fits n p ∧ ∀ h, unitsAt p h = atom h a.val + atom h b.val + atom h c.val := by
  by_cases hbc : b.val≤c.val
  · exact insert_pair n a b c (by omega) hbc (by omega)
  · obtain ⟨p,hp,hh⟩ := insert_pair n a c b (by omega) (by omega) (by omega)
    exact ⟨p,hp,fun h => by rw [hh h]; ac_rfl⟩

theorem unitsAt_surjective (n : ℕ) (v : Fin (n+1) → ℕ) (hv : ∑ i, v i = 3) :
    ∃ p, fits n p ∧ ∀ i : Fin (n+1), unitsAt p i.val = v i := by
  obtain ⟨a,v₂,h₂,e₂⟩ := peel (s:=2) v hv
  obtain ⟨b,v₁,h₁,e₁⟩ := peel (s:=1) v₂ h₂
  obtain ⟨c,v₀,h₀,e₀⟩ := peel (s:=0) v₁ h₁
  obtain ⟨p,hp,he⟩ := sort_three n a b c
  refine ⟨p,hp,fun i => ?_⟩
  have hle : v₀ i ≤ ∑ j, v₀ j :=
    Finset.single_le_sum (f:=v₀) (fun j _ => Nat.zero_le (v₀ j)) (Finset.mem_univ i)
  rw [he,e₂ i,e₁ i,e₀ i]
  unfold atom
  omega

private theorem suffix_thresholds (n : ℕ) (p : Triple) (hp : fits n p) (k : ℕ) :
    (3≤suffixAt p k ↔ k≤p.x) ∧ (2≤suffixAt p k ↔ k≤p.y) ∧
      (1≤suffixAt p k ↔ k≤p.z) := by
  obtain ⟨_,_,_⟩ := hp
  unfold suffixAt
  split <;> split <;> split <;> omega

theorem unitsAt_injective (n : ℕ) (p q : Triple) (hp : fits n p) (hq : fits n q)
    (he : ∀ i : Fin (n+1), unitsAt p i.val = unitsAt q i.val) : p=q := by
  have hfun := funext he
  have hs (k : ℕ) : suffixAt p k = suffixAt q k := by
    rw [←tilt_unitsAt n p hp, ←tilt_unitsAt n q hq, hfun]
  have eqs (k : ℕ) : (k≤p.x ↔ k≤q.x) ∧ (k≤p.y ↔ k≤q.y) ∧ (k≤p.z ↔ k≤q.z) := by
    obtain ⟨px,py,pz⟩ := suffix_thresholds n p hp k
    rw [hs k] at px py pz
    obtain ⟨qx,qy,qz⟩ := suffix_thresholds n q hq k
    exact ⟨px.symm.trans qx,py.symm.trans qy,pz.symm.trans qz⟩
  have hx := Nat.le_antisymm ((eqs p.x).1.mp (le_refl _)) ((eqs q.x).1.mpr (le_refl _))
  have hy := Nat.le_antisymm ((eqs p.y).2.1.mp (le_refl _)) ((eqs q.y).2.1.mpr (le_refl _))
  have hz := Nat.le_antisymm ((eqs p.z).2.2.mp (le_refl _)) ((eqs q.z).2.2.mpr (le_refl _))
  cases p
  cases q
  simp_all

theorem unitsAt_sum (n : ℕ) (p : Triple) (hp : fits n p) :
    (∑ i : Fin (n+1), unitsAt p i.val) = 3 := by
  simpa [tilt,suffixAt] using tilt_unitsAt n p hp 0

end ArmstrongInnerShell

end

section

-- SumThreeTransport
namespace ArmstrongInnerShell

/-- The box has n+1 weight coordinates, each in [0,n+1], so a=n+2. -/
def inSourceSlice (n c : ℕ) (v : Fin (n+1) → ℕ) : Prop :=
  (∀ i, v i≤n+1) ∧ (∑ i, v i)=c

def sourceStep {n : ℕ} (v w : Fin (n+1) → ℕ) : Prop :=
  ∃ k : Fin (n+1), ∀ h : ℕ, tilt w h = tilt v h + if h=k.val then 1 else 0

/-- Each point of the indicated source slice occurs at one ribbon and offset. -/
structure SourceCover (n c length : ℕ) (I : Type) where
  atPoint : I → ℕ → Fin (n+1) → ℕ
  valid : ∀ j i, i<length → inSourceSlice n c (atPoint j i)
  step : ∀ j i, i+1<length → sourceStep (atPoint j i) (atPoint j (i+1))
  unique : ∀ {j k i b}, i<length → b<length → atPoint j i=atPoint k b → j=k ∧ i=b
  complete : ∀ v, inSourceSlice n c v → ∃ j i, i<length ∧ atPoint j i=v

theorem tilt_difference {n : ℕ} (v : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    tilt v i.val = v i + tilt v (i.val+1) := by
  have he (j : Fin (n+1)) : (if i.val≤j.val then v j else 0) =
      (if j=i then v i else 0) + (if i.val+1≤j.val then v j else 0) := by
    by_cases h : j=i
    · subst j; simp
    · have hne : j.val≠i.val := fun hv => h (Fin.ext hv)
      simp only [ite_eq_right h,zero_add]
      by_cases hle : i.val≤j.val
      · simp [hle,show i.val+1≤j.val by omega]
      · simp [hle,show ¬i.val+1≤j.val by omega]
  unfold tilt
  simp_rw [he]
  simp [Finset.sum_add_distrib]

theorem tilt_injective {n : ℕ} (v w : Fin (n+1) → ℕ)
    (h : ∀ i, tilt v i=tilt w i) : v=w := by
  funext i
  have h₁ := tilt_difference v i
  rw [h,h] at h₁
  have h₂ := tilt_difference w i
  omega

/-- A single suffix increment leaves no source vertex strictly between the ends. -/
theorem sourceStep_saturated {n : ℕ} {v w : Fin (n+1) → ℕ} (s : sourceStep v w) :
    v≠w ∧ (∀ i, tilt v i≤tilt w i) ∧
      ∀ u, (∀ i, tilt v i≤tilt u i) → (∀ i, tilt u i≤tilt w i) → u=v ∨ u=w := by
  obtain ⟨k,h⟩ := s
  have atK : tilt w k.val = tilt v k.val + 1 := by simpa using h k.val
  refine ⟨fun eq => by subst w; omega, fun i => by rw [h i]; omega, ?_⟩
  intro u hlo hhi
  have middle := hlo k.val
  have upper := hhi k.val
  by_cases old : tilt u k.val=tilt v k.val
  · left
    apply tilt_injective
    intro i
    by_cases same : i=k.val
    · exact same ▸ old
    · have hi := hhi i
      rw [h i,ite_eq_right same,Nat.add_zero] at hi
      exact Nat.le_antisymm hi (hlo i)
  · right
    apply tilt_injective
    intro i
    by_cases same : i=k.val
    · subst i; omega
    · have hi := h i
      rw [ite_eq_right same,Nat.add_zero] at hi
      exact Nat.le_antisymm (hhi i) (hi ▸ hlo i)

def coverSumThree {n l : ℕ} {I : Type} (hn : 2≤n) (C : RibbonCover n l I) :
    SourceCover n 3 l I where
  atPoint j i h := unitsAt (C.atPoint j i) h.val
  valid := by
    intro j i hi
    refine ⟨fun h => ?_, unitsAt_sum n _ (C.valid j i hi)⟩
    change unitsAt (C.atPoint j i) h.val ≤ n+1
    unfold unitsAt
    split <;> split <;> split <;> omega
  step := by
    intro j i hi
    have hp := C.valid j i (by omega)
    have hq := C.valid j (i+1) hi
    obtain ⟨k,hpos,hs⟩ := unitStep_suffix (C.step j i hi)
    have bound : k≤n := by
      by_contra! hk
      have h := hs k
      obtain ⟨hxy,hyz,hz⟩ := hq
      simp [suffixAt,show ¬k≤(C.atPoint j (i+1)).x by omega,
        show ¬k≤(C.atPoint j (i+1)).y by omega,show ¬k≤(C.atPoint j (i+1)).z by omega] at h
    refine ⟨⟨k,by omega⟩, fun h => ?_⟩
    rw [tilt_unitsAt n _ hp, tilt_unitsAt n _ hq]
    exact hs h
  unique := by
    intro j k i b hi hb he
    exact C.unique hi hb (unitsAt_injective n _ _ (C.valid j i hi) (C.valid k b hb) (congrFun he))
  complete v hv := by
    obtain ⟨p,hp,he⟩ := unitsAt_surjective n v hv.2
    obtain ⟨j,i,hi,h⟩ := C.complete p hp
    exact ⟨j,i,hi,by simpa [h] using funext he⟩

end ArmstrongInnerShell

end

section

-- SourceComplement
namespace ArmstrongInnerShell

/-- Coordinate complement in the source box of side n+1. -/
def boxComplement {n : ℕ} (v : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℕ := n+1-v i

private theorem complement_twice {n : ℕ} (v : Fin (n+1) → ℕ) (hv : ∀ i, v i≤n+1) :
    boxComplement (boxComplement v) = v := by
  funext i
  have hi := hv i
  unfold boxComplement
  omega

private theorem tilt_complement_add {n : ℕ} (v : Fin (n+1) → ℕ) (hv : ∀ i, v i≤n+1) (k : ℕ) :
    tilt (boxComplement v) k + tilt v k = tilt (fun _ : Fin (n+1) => n+1) k := by
  unfold tilt
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : k≤i.val
  · simp only [ite_eq_left hi,boxComplement]
    have := hv i
    omega
  · simp [hi]

private theorem complement_slice {n c : ℕ} (v : Fin (n+1) → ℕ) (hv : inSourceSlice n c v) :
    inSourceSlice n ((n+1)*(n+1)-c) (boxComplement v) := by
  have h := tilt_complement_add v hv.1 0
  simp [tilt,hv.2] at h
  exact ⟨fun _ => Nat.sub_le _ _,by omega⟩

private theorem complement_step {n c : ℕ} (v w : Fin (n+1) → ℕ)
    (hv : inSourceSlice n c v) (hw : inSourceSlice n c w) (hs : sourceStep v w) :
    sourceStep (boxComplement w) (boxComplement v) := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k,fun i => ?_⟩
  have hv' := tilt_complement_add v hv.1 i
  have hw' := tilt_complement_add w hw.1 i
  have hs' := hk i
  omega

/-- Complement and reversal take each source ribbon to a ribbon of the same length. -/
def complementSourceCover {n c l : ℕ} {I : Type} (hc : c≤(n+1)*(n+1))
    (C : SourceCover n c l I) : SourceCover n ((n+1)*(n+1)-c) l I where
  atPoint j i := boxComplement (C.atPoint j (l-1-i))
  valid := by
    intro j i hi
    exact complement_slice _ (C.valid j _ (by omega))
  step := by
    intro j i hi
    have he : l-1-i = (l-1-(i+1))+1 := by omega
    change sourceStep (boxComplement (C.atPoint j (l-1-i))) (boxComplement (C.atPoint j (l-1-(i+1))))
    rw [he]
    exact complement_step _ _ (C.valid j _ (by omega)) (C.valid j _ (by omega)) (C.step j _ (by omega))
  unique := by
    intro j k i b hi hb he
    have h := congrArg boxComplement he
    rw [complement_twice _ (C.valid j (l-1-i) (by omega)).1,
        complement_twice _ (C.valid k (l-1-b) (by omega)).1] at h
    obtain ⟨hj,ho⟩ := C.unique (by omega) (by omega) h
    exact ⟨hj,by omega⟩
  complete v hv := by
    have h := complement_slice v hv
    have back : (n+1)*(n+1)-((n+1)*(n+1)-c)=c := by omega
    rw [back] at h
    obtain ⟨j,i,hi,he⟩ := C.complete _ h
    refine ⟨j,l-1-i,by omega,?_⟩
    change boxComplement (C.atPoint j (l-1-(l-1-i)))=v
    rw [show l-1-(l-1-i)=i by omega,he,complement_twice v hv.1]

/-- For a = 2m+1, a cover of the inner triples supplies both original source slices. -/
theorem sourceCutsOfInner {m : ℕ} {I : Type} (hm : 2≤m)
    (inner : RibbonCover (2*m-2) (2*m+1) I) :
    Nonempty (SourceCover (2*m-1) 3 (2*m+1) (I ⊕ Fin m)) ∧
    Nonempty (SourceCover (2*m-1) ((2*m)*(2*m)-3) (2*m+1) (I ⊕ Fin m)) := by
  let C := coverSumThree (show 2≤2*m-1 by omega) (adjoinHighFace m (by omega) inner)
  have e : 2*m-1+1 = 2*m := by omega
  have h : 3≤(2*m-1+1)*(2*m-1+1) := by
    rw [e]
    have lb : 2≤2*m := by omega
    exact (show 3≤2*2 by decide).trans (Nat.mul_le_mul lb lb)
  refine ⟨⟨C⟩,⟨?_⟩⟩
  simpa only [e] using complementSourceCover h C

end ArmstrongInnerShell

end

section

-- AlternatingSourceCuts
namespace ArmstrongInnerShell.Interface

/-- Both literal source cuts at the odd parameter 2m+1, with a common ribbon index type. -/
def BothSourceCuts (m : ℕ) : Prop :=
  ∃ I : Type, Nonempty (SourceCover (2*m-1) 3 (2*m+1) I) ∧
    Nonempty (SourceCover (2*m-1) ((2*m)*(2*m)-3) (2*m+1) I)

/-- A prescribed seed at width 28 supplies the two literal weight slices in each
of the two infinite residue classes a=6t+1 and a=6t+5. -/
theorem alternating_source_cuts
    (base : ∃ (I : Type) (C : RibbonCover (oldWidth 5) (oldWidth 5+3) I), OldPortPrescription C)
    (t : ℕ) (ht : 5≤t) : BothSourceCuts (3*t) ∧ BothSourceCuts (3*t+2) := by
  obtain ⟨⟨I,C,_⟩,⟨J,D,_⟩⟩ := prescribed_covers_above base t ht
  have hw : oldWidth t = 2*(3*t)-2 := by unfold oldWidth; omega
  have hl : oldWidth t+3 = 2*(3*t)+1 := by unfold oldWidth; omega
  have hs : shellWidth t = 2*(3*t+2)-2 := by unfold shellWidth; omega
  have hd : shellWidth t+3 = 2*(3*t+2)+1 := by unfold shellWidth; omega
  exact ⟨⟨_,sourceCutsOfInner (m := 3*t) (by omega) (hw ▸ hl ▸ C)⟩,
         ⟨_,sourceCutsOfInner (m := 3*t+2) (by omega) (hs ▸ hd ▸ D)⟩⟩


end ArmstrongInnerShell.Interface

end

section

-- LiteralPartition
namespace ArmstrongBox
open ArmstrongInnerShell ArmstrongInnerShell.Interface

theorem partitionOfCover {n c l : ℕ} {I : Type} (C : SourceCover n c l I) :
    ribbonPartition (n+1) l c := by
  refine ⟨I, fun j i => C.atPoint j i.val, fun j i => C.valid j i.val i.isLt, ?_, ?_⟩
  · intro j i b hb
    have hs := C.step j i.val (by omega)
    rw [← hb] at hs
    exact sourceStep_saturated hs
  · intro v hv
    obtain ⟨j,i,hi,h⟩ := C.complete _ hv
    refine ⟨(j,⟨i,hi⟩),h,?_⟩
    rintro ⟨k,b⟩ he
    obtain ⟨hj,hb⟩ := C.unique b.isLt hi (he.trans h.symm)
    exact Prod.ext hj (Fin.ext hb)

theorem partitionsOfBoth (m : ℕ) (hm : 2 ≤ m) (h : BothSourceCuts m) :
    ribbonPartition (2*m) (2*m+1) 3 ∧ ribbonPartition (2*m) (2*m+1) ((2*m)^2-3) := by
  obtain ⟨_,⟨C⟩,⟨D⟩⟩ := h
  have dim : 2*m-1+1 = 2*m := by omega
  exact ⟨by simpa only [dim] using partitionOfCover C,
    by simpa only [dim,pow_two] using partitionOfCover D⟩

/-- Split coprimality with six into the two progressions used by the construction. -/
theorem coprimeSixResidue {a : ℕ} (hc : Nat.Coprime a 6) : a%6=1 ∨ a%6=5 := by
  have h : Nat.gcd (a%6) 6 = 1 := by
    rw [←Nat.gcd_rec 6 a,Nat.gcd_comm]
    exact hc
  have ha := Nat.mod_lt a (by decide : 0<6)
  generalize a%6=r at h ha ⊢
  have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases hr with e|e|e|e|e|e <;> subst r <;> first | decide | contradiction

end ArmstrongBox

end
