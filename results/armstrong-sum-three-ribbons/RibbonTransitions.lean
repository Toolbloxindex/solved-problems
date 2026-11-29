import RibbonGeometry
import Mathlib.Data.List.Basic

section

-- InterfaceExchange
namespace ArmstrongInnerShell.Interface

abbrev Position := Bool × ℕ

def source (l h : ℕ) (p : Position) : Prop :=
  l ≤ p.2 ∧ if p.1 then p.2 < h else p.2 ≤ h

def target (l h : ℕ) (p : Position) : Prop :=
  p.2 ≤ h ∧ if p.1 then l < p.2 else l ≤ p.2

/-- Pair the endpoints left after making one crossing in each direction.
A true lane is the inner lane. -/
def exchange (u v : ℕ) (p : Position) : Position :=
  if p.1 then
    if p.2 = u then (false,u)
    else (true, if p.2 < u ∨ v ≤ p.2 then p.2+1 else p.2)
  else
    if p.2 = v then (true,v)
    else (false, if u ≤ p.2 ∧ p.2 < v then p.2+1 else p.2)

def undoExchange (u v : ℕ) (p : Position) : Position :=
  if p.1 then
    if p.2 = v then (false,v)
    else (true, if p.2 ≤ u ∨ v < p.2 then p.2-1 else p.2)
  else
    if p.2 = u then (true,u)
    else (false, if u < p.2 ∧ p.2 ≤ v then p.2-1 else p.2)

/-- An edge in the two-row coordinates. At the old rank the cutoff is
the rank minus the box width. -/
def allowed (e : ℕ) (p q : Position) : Prop :=
  if p.1 = q.1 then q.2 = p.2 ∨ q.2 = p.2+1
  else q.2=p.2 ∧ (if p.1 then p.2≤e else e<p.2)

private theorem forward (l h e u v : ℕ) (hlu : l≤u) (hue : u≤e) (hev : e<v)
    (hvh : v≤h) (p : Position) (hp : source l h p) :
    target l h (exchange u v p) ∧
    undoExchange u v (exchange u v p)=p ∧ allowed e p (exchange u v p) := by
  rcases p with ⟨b,s⟩
  cases b <;> simp only [source,target,exchange,Bool.false_eq_true,ite_false,ite_true] at hp ⊢
  all_goals split
  all_goals simp only [undoExchange,allowed,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,ite_true,Prod.mk.injEq]
  all_goals repeat' first | split | omega
  all_goals simp only [Prod.mk.injEq, true_and, and_true, true_or, or_true]
  all_goals omega

private theorem reverse (l h e u v : ℕ) (hlu : l≤u) (hue : u≤e) (hev : e<v)
    (hvh : v≤h) (p : Position) (hp : target l h p) :
    source l h (undoExchange u v p) ∧ exchange u v (undoExchange u v p)=p := by
  rcases p with ⟨b,s⟩
  cases b <;> simp only [source,target,undoExchange,Bool.false_eq_true,ite_false,ite_true] at hp ⊢
  all_goals split
  all_goals simp only [exchange,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq]
  all_goals repeat' first | split | omega
  all_goals simp only [Prod.mk.injEq, true_and, and_true]
  all_goals omega

/-- Every pair whose ordinates straddle the cutoff gives a legal bijection
for the two increasing inner intervals and unchanged outer interval. -/
theorem regular_exchange (l h e u v : ℕ) (hlu : l≤u) (hue : u≤e) (hev : e<v)
    (hvh : v≤h) :
    (∀ p, source l h p → target l h (exchange u v p) ∧
      undoExchange u v (exchange u v p)=p ∧ allowed e p (exchange u v p)) ∧
    (∀ p, target l h p → source l h (undoExchange u v p) ∧
      exchange u v (undoExchange u v p)=p) :=
  ⟨forward l h e u v hlu hue hev hvh, reverse l h e u v hlu hue hev hvh⟩

def layer (n : ℕ) (p : Triple) : ℕ := min p.x (n-p.z)

def position (n : ℕ) (p : Triple) : Position := (decide (layer n p=1), p.y)

/-- Inside the two layers the ordinate rule is equivalent to a literal
cover move of sorted triples at successive ranks. -/
theorem unitStep_iff_allowed (n : ℕ) (p q : Triple) (hp : fits n p) (hq : fits n q)
    (hpl : layer n p≤1) (hql : layer n q≤1) (hr : q.rank=p.rank+1) :
    unitStep p q ↔ allowed (p.rank-n) (position n p) (position n q) := by
  rcases hp with ⟨hpx,hpy,hpz⟩
  rcases hq with ⟨hqx,hqy,hqz⟩
  unfold unitStep allowed position
  by_cases h₁ : layer n p=1 <;> by_cases h₂ : layer n q=1
  all_goals simp only [h₁,h₂,decide_true,decide_false, Bool.false_eq_true,Bool.true_eq_false,
    ite_true,ite_false]
  all_goals simp only [layer, Triple.rank] at *
  all_goals
    by_cases hm : p.x≤n-p.z <;> by_cases hk : q.x≤n-q.z
    · rw [Nat.min_eq_left hm] at h₁ hpl
      rw [Nat.min_eq_left hk] at h₂ hql
      omega
    · rw [Nat.min_eq_left hm] at h₁ hpl
      rw [Nat.min_eq_right (by omega : n-q.z≤q.x)] at h₂ hql
      omega
    · rw [Nat.min_eq_right (by omega : n-p.z≤p.x)] at h₁ hpl
      rw [Nat.min_eq_left hk] at h₂ hql
      omega
    · rw [Nat.min_eq_right (by omega : n-p.z≤p.x)] at h₁ hpl
      rw [Nat.min_eq_right (by omega : n-q.z≤q.x)] at h₂ hql
      omega

end ArmstrongInnerShell.Interface

end

section

-- TwoLayerRows
namespace ArmstrongInnerShell.Interface

/-- The unrestricted coefficient of the two progressions of steps two and three. -/
def unrestricted (s : ℤ) : ℤ :=
  if s < 0 then 0 else (s+2)/2-(s+2)/3

/-- Inclusion and exclusion for the old coefficients at depth d. -/
def oldPortCount (n r d : ℤ) : ℤ :=
  let v := r-d
  unrestricted (v-4) - unrestricted (v-n-2) - unrestricted (v-n-1) +
    unrestricted (v-2*n+1)

def upperRow (n r d : ℤ) : ℤ :=
  (if (r-d)/2≤n-d then (r-d)/2 else n-d) - oldPortCount n r d

def lowerRow (n r d : ℤ) : ℤ := n - upperRow n (3*n-r) d

private theorem neighbor_counts (x : ℤ) (hx : 0≤x) :
    unrestricted (x-2)+unrestricted (x-1)=(x+2)/3 := by
  unfold unrestricted
  split <;> split
  all_goals try simp only [show x-2+2=x by omega, show x-1+2=x+1 by omega]
  all_goals try omega
  have hr : x%6=0 ∨ x%6=1 ∨ x%6=2 ∨ x%6=3 ∨ x%6=4 ∨ x%6=5 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr <;> omega

theorem upperRow_middle (n r d : ℤ)
    (hn : 14≤n) (hd : 0≤d) (hd' : d≤1) (hl : n+3≤r) (hu : r≤2*n-3) :
    upperRow n r d = 1+(r-d-2)/3+(r-d-n+2)/3 := by
  have ha : ¬r-d-4<0 := by omega
  have hb : r-d-2*n+1<0 := by omega
  have hclip : (r-d)/2≤n-d := by omega
  have hp : 0≤r-d-n := by omega
  have hc := neighbor_counts (r-d-n) hp
  unfold upperRow oldPortCount
  dsimp only
  rw [ite_eq_left hclip]
  rw [show unrestricted (r-d-4)=(r-d-2)/2-(r-d-2)/3 by
    simp [unrestricted,ha,show r-d-4+2=r-d-2 by omega],
    show unrestricted (r-d-2*n+1)=0 by simp [unrestricted,hb]]
  omega

def rowBounds (n r : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((lowerRow n r 0, upperRow n r 0), (lowerRow n r 1, upperRow n r 1))

theorem regular_row_formula (k j : ℤ) (hj : 1≤j) (hk : j+3≤k) :
    let n := 3*k+2
    let b := n+3*j
    rowBounds n b = ((2*j,k+1+2*j),(2*j,k+2*j)) ∧
    rowBounds n (b+1) = ((2*j,k+2+2*j),(2*j+1,k+1+2*j)) ∧
    rowBounds n (b+2) = ((2*j+1,k+2+2*j),(2*j+2,k+2+2*j)) ∧
    rowBounds n (b+3) = ((2*j+2,k+3+2*j),(2*j+2,k+2+2*j)) := by
  dsimp only [rowBounds,lowerRow]
  repeat rw [upperRow_middle _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [Prod.mk.injEq]
  omega

/-- Exchanging the top ordinate for its successor and deleting that new
birth leaves the same continuation interval as deleting the ordinary birth. -/
theorem deleted_raised_top (l h y : ℤ) :
    (((l≤y ∧ y≤h) ∧ y≠h) ∨ y=h+1) ∧ y≠h+1 ↔ l≤y ∧ y<h := by
  omega

/-- At a required end at the lowest outer position, the departing label
originated at a lowest position in one of the two rows. -/
theorem exchange_to_outer_bottom (l h e u v : ℕ) (hlu : l≤u) (hue : u≤e) (hev : e<v)
    (hvh : v≤h) (p : Position) (hp : source l h p) :
    exchange u v p=(false,l) ↔ p=(if u=l then (true,l) else (false,l)) := by
  obtain ⟨hf,hr⟩ := regular_exchange l h e u v hlu hue hev hvh
  have ht : target l h (false,l) := by
    unfold target
    simp
    omega
  have hundo : undoExchange u v (false,l)=(if u=l then (true,l) else (false,l)) := by
    unfold undoExchange
    simp only [ite_false, Bool.false_eq_true]
    by_cases hu : u=l
    · simp [hu]
    · have hl : ¬l=u := Ne.symm hu
      have hn : ¬(u<l ∧ l≤v) := by omega
      simp [hu,hl,hn]
  rw [← hundo]
  constructor
  · intro he
    have hback := (hf p hp).2.1
    rwa [he,eq_comm] at hback
  · intro he
    rw [he,(hr (false,l) ht).2]

/-- The first point restored in the inner row by the inherited swap
has a unique predecessor when the preceding inner row ends at n-6. -/
theorem inherited_birth_predecessor (n : ℕ) (hn : 6≤n) (p : Triple)
    (hp : fits n p) (hrow : layer n p=1 → p.y≤n-6)
    (hedge : unitStep p ⟨1,n-4,n-4⟩) : p=⟨0,n-4,n-4⟩ := by
  rcases p with ⟨x,y,z⟩
  simp only [fits] at hp
  simp only [unitStep] at hedge
  rcases hedge with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩
  · have hx' : x=0 := by omega
    change n-4=y at hy
    change n-4=z at hz
    rw [hx',←hy,←hz]
  · have hl : layer n ⟨x,y,z⟩=1 := by
      change min x (n-z)=1
      rw [Nat.min_eq_left (by omega)]
      omega
    have h := hrow hl
    change y≤n-6 at h
    omega
  · omega

end ArmstrongInnerShell.Interface

end

section

-- BlockHead
namespace ArmstrongInnerShell.Interface

/-- The three low source positions needed to check the next two ends.
The cutoff lies above the lowest position, as it does in every regular block. -/
theorem low_two_exchange_preimages (l e u v : ℕ)
    (hlu : l≤u) (hle : l+1≤e) (hue : u≤e) (hev : e<v) :
    undoExchange u v (false,l)=(if u=l then (true,l) else (false,l)) ∧
    undoExchange u v (false,l+1)=
      (if u=l then (false,l) else if u=l+1 then (true,l+1) else (false,l+1)) ∧
    undoExchange u v (true,l+1)=
      (if u=l then (true,l+1) else (true,l)) := by
  have hv : l+1<v := by omega
  by_cases hu : u=l
  · subst u
    simp [undoExchange,show l+1≠v by omega,Nat.le_of_lt hv,show ¬v<l+1 by omega]
  · by_cases hu' : u=l+1
    · subst u
      simp [undoExchange,show ¬l+1<l by omega,show l+1≠v by omega]
    · have hlt : l+1<u := by omega
      simp [undoExchange,hu,hu',Ne.symm hu,Ne.symm hu',
        show l+1≠v by omega,show ¬u<l by omega,show ¬u<l+1 by omega,Nat.le_of_lt hlt]

/-- The three candidate arrangements of the first-step low positions.
The remaining incoming ordinate is irrelevant to the two next ends. -/
def twoEndsPossible {α : Type} (O₀ O₁ I₀ I₁ B A : α) : Prop :=
  (B=I₀ ∧ (A=O₀ ∨ A=I₁)) ∨
    (B=O₀ ∧ (A=O₁ ∨ A=I₀ ∨ A=I₁))

theorem two_ends_head_condition {α : Type} (O₀ O₁ I₀ I₁ B A : α) :
    twoEndsPossible O₀ O₁ I₀ I₁ B A ↔
      (B=O₀ ∧ (A=O₁ ∨ A=I₀)) ∨
      (B=I₀ ∧ (A=O₀ ∨ A=I₁)) ∨
      (B=O₀ ∧ (A=I₁ ∨ A=I₀)) := by
  unfold twoEndsPossible
  constructor
  · rintro (h | ⟨hb,ha | ha | ha⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨hb,Or.inl ha⟩
    · exact Or.inl ⟨hb,Or.inr ha⟩
    · exact Or.inr (Or.inr ⟨hb,Or.inl ha⟩)
  · rintro (⟨hb,ha | ha⟩ | h | ⟨hb,ha | ha⟩)
    · exact Or.inr ⟨hb,Or.inl ha⟩
    · exact Or.inr ⟨hb,Or.inr (Or.inl ha)⟩
    · exact Or.inl h
    · exact Or.inr ⟨hb,Or.inr (Or.inr ha)⟩
    · exact Or.inr ⟨hb,Or.inr (Or.inl ha)⟩

end ArmstrongInnerShell.Interface

end

section

-- RegularMembership
namespace ArmstrongInnerShell.Interface

/-- Late labels of the first type retained at the entrance of block j. -/
def keepsC (k j s : ℤ) : Prop :=
  s%2=1 ∧ 3≤s ∧ s<j ∧ 2*j≤k+s+1

/-- Late labels of the second type retained at the entrance of block j. -/
def keepsD (k j s : ℤ) : Prop :=
  0≤s ∧ s<j ∧ (s≤2 ∨ (s%2=1 ∧ s+1<j) ∨ (s%2=0 ∧ k+s<2*j))

theorem keepsC_next (k j s : ℤ) (hk : k%2=0) (hj : 3≤j) (hr : j≤k-4) :
    keepsC k (j+1) s ↔
      (keepsC k j s ∧ s≠2*j-k-1) ∨ (s=j ∧ j%2=1) := by
  unfold keepsC
  omega

theorem keepsD_next (k j s : ℤ) (hk : k%2=0) (hj : 3≤j) (hr : j≤k-4) :
    keepsD k (j+1) s ↔
      keepsD k j s ∨ (s=j-1 ∧ j%2=0) ∨ (s=2*j-k ∧ 4≤s) := by
  unfold keepsD
  omega

theorem keepsC_terminal (k s : ℤ) (hk : k%2=0) (hn : 10≤k) :
    keepsC k (k-3) s ↔ s=k-7 ∨ s=k-5 := by
  unfold keepsC
  omega

theorem keepsD_terminal (k s : ℤ) (hk : k%2=0) (hn : 10≤k) :
    keepsD k (k-3) s ↔ 0≤s ∧ s≤k-5 ∧ s≠k-6 := by
  unfold keepsD
  omega

/-- The labels below the phase-one incoming label, after phase zero. -/
theorem phase_one_lower_C (k j s c : ℤ) (hk : k%2=0) (hr : j≤k-4)
    (hs : s=2*j-k-1) (hmin : 3≤s) (hc : c≤s+1) :
    (keepsC k j c ∨ (c=j ∧ j%2=1)) ↔ c=s := by
  unfold keepsC
  omega

theorem phase_one_lower_D (k j s d : ℤ) (hk : k%2=0) (hr : j≤k-4)
    (hs : s=2*j-k-1) (hmin : 3≤s) (hd : d≤s+1) :
    (keepsD k j d ∨ (d=j-1 ∧ j%2=0)) ↔ 0≤d ∧ d≤s := by
  unfold keepsD
  omega

/-- The phase-one switch removes the temporary label at the dividing index
and adds the following late label at the immediately adjacent index. -/
theorem temporary_switch_indices (k j s : ℤ)
    (hk : k%2=0) (hr : j≤k-4) (hs : s=2*j-k-1) (hmin : 3≤s) :
    keepsC k j s ∧ ¬keepsC k (j+1) s ∧
    ¬keepsD k j (s+1) ∧ keepsD k (j+1) (s+1) ∧
    (∀ d, 0≤d → d≤s → keepsD k j d) ∧
    k-j+s+1=j ∧ k-j+1+(2*s+3)-(s+2)=j+1 := by
  unfold keepsC keepsD
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (intro d hd hd')
  all_goals omega

end ArmstrongInnerShell.Interface

end

section

-- PhaseOneSlots
namespace ArmstrongInnerShell.Interface

private def insideC (k j i : ℕ) : Prop :=
  keepsC k j i ∨ (i=j ∧ j%2=1)

private def insideD (k j i : ℕ) : Prop :=
  keepsD k j i ∨ (i=j-1 ∧ j%2=0)

private instance (k j i : ℕ) : Decidable (insideC k j i) := by
  unfold insideC keepsC
  infer_instance

private instance (k j i : ℕ) : Decidable (insideD k j i) := by
  unfold insideD keepsD
  infer_instance

private def inside (k j : ℕ) (innerOrder : Bool) (t : ℕ) : Bool :=
  if t%2=(if innerOrder then 0 else 1)
    then decide (insideD k j (t/2)) else decide (insideC k j (t/2))

private def innerLabel (k t : ℕ) : ℕ :=
  3*k+2+3*(t/2)+(if t%2=0 then 1 else 0)

private def outerLabel (k t : ℕ) : ℕ :=
  3*k+2+3*(t/2)+t%2

private def innerPrefix (k j : ℕ) : List ℕ :=
  ((List.range' j (k-1-j)).map (fun i => 3*i+2)) ++ [3*k+3,3*(k-1)+2]

private def outerPrefix (k j : ℕ) : List ℕ :=
  (List.range' j (k-j+1)).map (fun i => 3*i)

/-- At phase one the early inner block keeps the actual order
\(B_j,\ldots,B_{k-2},D_0,B_{k-1}\). The remaining inner labels
use an ordinate key that puts \(D_i\) before \(C_i\). -/
def phaseOneInner (k j : ℕ) : List ℕ :=
  innerPrefix k j ++ ((List.range' 2 (2*j)).filter (inside k j true)).map (innerLabel k)

/-- After deleting the phase-zero death, the outer row begins with
\(A_j,\ldots,A_k\). The late outer labels are in birth order. -/
def phaseOneOuter (k j : ℕ) : List ℕ :=
  outerPrefix k j ++ ((List.range' 0 (2*j+2)).filter (fun t => !(inside k j false t))).map (outerLabel k)

private theorem lowerC (k j s i : ℕ) (hk : k%2=0) (h : j+4≤k)
    (hs : 2*j=k+s+1) (hmin : 3≤s) (hi : i≤s+1) :
    insideC k j i ↔ i=s := by
  unfold insideC
  have hh := phase_one_lower_C (k:ℤ) (j:ℤ) (s:ℤ) (i:ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmod : (j:ℤ)%2=1 ↔ j%2=1 := by omega
  have hcast : (i:ℤ)=(j:ℤ) ↔ i=j := by omega
  have hcast' : (i:ℤ)=(s:ℤ) ↔ i=s := by omega
  rwa [hmod,hcast,hcast'] at hh

private theorem lowerD (k j s i : ℕ) (hk : k%2=0) (h : j+4≤k)
    (hs : 2*j=k+s+1) (hmin : 3≤s) (hi : i≤s+1) :
    insideD k j i ↔ i≤s := by
  unfold insideD
  have hj : 1≤j := by omega
  have hh := phase_one_lower_D (k:ℤ) (j:ℤ) (s:ℤ) (i:ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmod : (j:ℤ)%2=0 ↔ j%2=0 := by omega
  have hcast : (i:ℤ)=(j:ℤ)-1 ↔ i=j-1 := by omega
  have hcast' : (0:ℤ)≤(i:ℤ) ∧ (i:ℤ)≤(s:ℤ) ↔ i≤s := by omega
  rwa [hmod,hcast,hcast'] at hh

private theorem boundary_of_range_filter (p : ℕ → Bool) (a m b : ℕ)
    (hab : a≤b) (hb : b<a+m) (hp : p b=true) :
    ((List.range' a m).filter p)[((List.range' a (b-a)).filter p).length]? = some b := by
  have he : List.range' a m =
      List.range' a (b-a) ++ b :: List.range' (b+1) (a+m-b-1) := by
    have hlen : m=b-a+(a+m-b-1+1) := by omega
    conv_lhs => rw [hlen]
    rw [← List.range'_append_1, show a+(b-a)=b by omega]
    rw [List.range'_succ]
  rw [he,List.filter_append,List.filter_cons,hp]
  simp

private theorem even_block_length (a m : ℕ) (ha : a%2=0) :
    ((List.range' a (2*m)).filter (fun t => decide (t%2=0))).length=m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2*(m+1)=2*m+2 by omega, ← List.range'_append_1]
      simp [List.range'_succ,ih,show (a+2*m)%2=0 by omega,
        show (a+2*m+1)%2=1 by omega]

private theorem inside_before_C (k j s : ℕ) (hk : k%2=0) (h : j+4≤k)
    (hs : 2*j=k+s+1) (hmin : 3≤s) :
    ((List.range' 2 (2*s+1-2)).filter (inside k j true)).length=s := by
  have he : (List.range' 2 (2*s+1-2)).filter (inside k j true) =
      (List.range' 2 (2*s+1-2)).filter (fun t => decide (t%2=0)) := by
    apply List.filter_congr
    intro t ht
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
    have hb : t/2≤s := by omega
    by_cases hpar : t%2=0
    · have hd := (lowerD k j s (t/2) hk h hs hmin (by omega)).mpr hb
      simp [inside,hpar,hd]
    · have hc : ¬insideC k j (t/2) := by
        rw [lowerC k j s _ hk h hs hmin (by omega)]
        omega
      simp [inside,hpar,hc]
  rw [he,show 2*s+1-2=2*(s-1)+1 by omega,List.range'_1_concat]
  simp [even_block_length,show (2+2*(s-1))%2=0 by omega]
  omega

private theorem outside_before_D (k j s : ℕ) (hk : k%2=0) (h : j+4≤k)
    (hs : 2*j=k+s+1) (hmin : 3≤s) :
    ((List.range' 0 (2*s+3)).filter (fun t => !(inside k j false t))).length=s+1 := by
  have he : (List.range' 0 (2*s+3)).filter (fun t => !(inside k j false t)) =
      (List.range' 0 (2*s+3)).filter (fun t => decide (t%2=0 ∧ t≠2*s)) := by
    apply List.filter_congr
    intro t ht
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
    have hb : t/2≤s+1 := by omega
    by_cases hpar : t%2=1
    · have hd := (lowerD k j s (t/2) hk h hs hmin hb).mpr (by omega)
      simp [inside,hpar,hd]
    · have hc := lowerC k j s (t/2) hk h hs hmin hb
      have ht₀ : t%2=0 := by omega
      simp [inside,hc,ht₀,show t/2=s ↔ t=2*s by omega]
  have hprefix : (List.range' 0 (2*s)).filter (fun t => decide (t%2=0 ∧ t≠2*s)) =
      (List.range' 0 (2*s)).filter (fun t => decide (t%2=0)) := by
    apply List.filter_congr
    intro t ht
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
    simp [show t≠2*s by omega]
  rw [he, ← List.range'_append_1 (s:=0) (m:=2*s) (n:=3),
    List.filter_append,List.length_append,hprefix,even_block_length 0 s (by decide)]
  have hl : List.range' (2*s) 3=[2*s,2*s+1,2*s+2] := by
    simp [List.range'_succ,Nat.add_assoc]
  rw [Nat.zero_add,hl]
  simp [show (2*s+1)%2=1 by omega,show (2*s+2)%2=0 by omega]

/-- The actual points at the two adjacent slots carry the prescribed
\(C_s,D_{s+1}\) birth labels. -/
theorem phase_one_slots (k j s : ℕ) (hk : k%2=0) (hr : j+4≤k)
    (hs : 2*j=k+s+1) (hmin : 3≤s) :
    (phaseOneInner k j)[j]? = some (3*k+2+3*s) ∧
    (phaseOneOuter k j)[j+1]? = some (3*k+2+3*(s+1)+1) := by
  have hc := (lowerC k j s s hk hr hs hmin (by omega)).mpr rfl
  have hd : ¬insideD k j (s+1) := by
    rw [lowerD k j s _ hk hr hs hmin (by omega)]
    omega
  have hci : inside k j true (2*s+1)=true := by
    simp [inside,hc,show (2*s+1)%2=1 by omega,show (2*s+1)/2=s by omega]
  have hdo : !(inside k j false (2*s+3))=true := by
    simp [inside,hd,show (2*s+3)%2=1 by omega,show (2*s+3)/2=s+1 by omega]
  have hinner := boundary_of_range_filter (inside k j true) 2 (2*j) (2*s+1)
    (by omega) (by omega) hci
  rw [inside_before_C k j s hk hr hs hmin] at hinner
  have houter := boundary_of_range_filter (fun t => !(inside k j false t)) 0 (2*j+2) (2*s+3)
    (by omega) (by omega) hdo
  simp only [Nat.sub_zero] at houter
  rw [outside_before_D k j s hk hr hs hmin] at houter
  constructor
  · unfold phaseOneInner innerPrefix
    rw [List.getElem?_append_right (by simp; omega),List.getElem?_map]
    simp only [List.length_append,List.length_map,List.length_range',List.length_cons,List.length_nil]
    rw [show j-(k-1-j+(0+1+1))=s by omega,hinner]
    simp [innerLabel,show (2*s+1)%2=1 by omega,show (2*s+1)/2=s by omega]
  · unfold phaseOneOuter outerPrefix
    rw [List.getElem?_append_right (by simp; omega),List.getElem?_map]
    simp only [List.length_map,List.length_range']
    rw [show j+1-(k-j+1)=s+1 by omega,houter]
    simp [outerLabel,show (2*s+3)%2=1 by omega,show (2*s+3)/2=s+1 by omega]

/-- Membership in the inner layer at the entrance to the regular block. -/
private def before (k j : ℕ) (innerOrder : Bool) (t : ℕ) : Bool := by
  let ic : Decidable (keepsC (k:ℤ) (j:ℤ) (↑(t/2):ℤ)) := by unfold keepsC; infer_instance
  let id : Decidable (keepsD (k:ℤ) (j:ℤ) (↑(t/2):ℤ)) := by unfold keepsD; infer_instance
  exact if t%2=(if innerOrder then 0 else 1)
    then @decide _ id else @decide _ ic

/-- Inner labels by increasing ordinate before phase zero. -/
def phaseZeroInner (k j : ℕ) : List ℕ :=
  (3*(j-1)+2) :: (innerPrefix k j ++
    ((List.range' 2 (2*j-2)).filter (before k j true)).map (innerLabel k))

/-- Outer labels by increasing ordinate before phase zero. -/
def phaseZeroOuter (k j : ℕ) : List ℕ :=
  outerPrefix k j ++
    ((List.range' 0 (2*j+1)).filter (fun t => !(before k j false t))).map (outerLabel k)

private theorem zero_mask_agrees (k j t : ℕ) (b : Bool)
    (hc : t/2≠j) (hd : t/2≠j-1 ∨ j%2≠0) :
    inside k j b t = before k j b t := by
  have h₁ : ¬(t/2=j-1 ∧ j%2=0) := by omega
  have h₂ : ¬(t/2=j ∧ j%2=1) := by omega
  by_cases hbit : t%2=(if b then 0 else 1)
  · simp only [inside,before,insideD,hbit,ite_true]
    exact decide_eq_decide.mpr (by simp [h₁])
  · simp only [inside,before,insideC,hbit,ite_false]
    exact decide_eq_decide.mpr (by simp [h₂])

private theorem zero_odd_masks (k j : ℕ) (hj : j%2=1) :
    (∀ t<2*j, ∀ b, inside k j b t=before k j b t) ∧
    inside k j true (2*j)=false ∧ inside k j true (2*j+1)=true ∧
    before k j false (2*j)=false ∧ inside k j false (2*j)=true ∧
    inside k j false (2*j+1)=false := by
  refine ⟨fun t ht b => zero_mask_agrees k j t b (by omega) (by omega),?_,?_,?_,?_,?_⟩
  all_goals simp [inside,before,insideC,insideD,keepsC,keepsD,hj,
    show (j:ℤ)%2=1 by omega, show (2*j)/2=j by omega,
    show (2*j+1)/2=j by omega, show (2*j)%2=0 by omega,
    show (2*j+1)%2=1 by omega]

private theorem zero_even_masks (k j : ℕ) (hj : 3≤j) (hk : j+4≤k) (he : j%2=0) :
    (∀ t<2*j-2, ∀ b, inside k j b t=before k j b t) ∧
    before k j true (2*j-2)=false ∧ before k j true (2*j-1)=true ∧
    inside k j true (2*j-2)=true ∧ inside k j true (2*j-1)=true ∧
    inside k j true (2*j)=false ∧ inside k j true (2*j+1)=false ∧
    before k j false (2*j-2)=true ∧ before k j false (2*j-1)=false ∧
    before k j false (2*j)=false ∧
    inside k j false (2*j-2)=true ∧ inside k j false (2*j-1)=true ∧
    inside k j false (2*j)=false ∧ inside k j false (2*j+1)=false := by
  have hpar : ((j-1:ℕ):ℤ)%2=1 := by omega
  have hlarge : (3:ℤ)≤((j-1:ℕ):ℤ) := by omega
  have hlt : ((j-1:ℕ):ℤ)<(j:ℤ) := by omega
  have hsum : 2*(j:ℤ)≤(k:ℤ)+((j-1:ℕ):ℤ)+1 := by omega
  refine ⟨fun t ht b => zero_mask_agrees k j t b (by omega) (by omega),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [inside,before,insideC,insideD,keepsC,keepsD,he,hpar,hlarge,hlt,hsum,
    show (j:ℤ)%2=0 by omega, show (2*j)/2=j by omega,
    show (2*j+1)/2=j by omega, show (2*j)%2=0 by omega,
    show (2*j+1)%2=1 by omega, show (2*j-2)/2=j-1 by omega,
    show (2*j-1)/2=j-1 by omega, show (2*j-2)%2=0 by omega,
    show (2*j-1)%2=1 by omega]
  all_goals omega

private theorem split_inner_odd (j : ℕ) (hj : 1≤j) :
    List.range' 2 (2*j)=List.range' 2 (2*j-2) ++ [2*j,2*j+1] := by
  have he : List.range' (2+(2*j-2)) 2=[2*j,2*j+1] := by
    simp [List.range'_succ,show 2+(2*j-2)=2*j by omega]
  rw [← he,List.range'_append_1,show 2*j-2+2=2*j by omega]

private theorem split_inner_even (j : ℕ) (hj : 2≤j) :
    List.range' 2 (2*j-2)=List.range' 2 (2*j-4) ++ [2*j-2,2*j-1] ∧
    List.range' 2 (2*j)=List.range' 2 (2*j-4) ++ [2*j-2,2*j-1,2*j,2*j+1] := by
  have hcut : 2+(2*j-4)=2*j-2 := by omega
  constructor
  · have he : List.range' (2+(2*j-4)) 2=[2*j-2,2*j-1] := by
      simp [List.range'_succ,hcut,show 2*j-2+1=2*j-1 by omega]
    rw [←he,List.range'_append_1,show 2*j-4+2=2*j-2 by omega]
  · have he : List.range' (2+(2*j-4)) 4=[2*j-2,2*j-1,2*j,2*j+1] := by
      simp [List.range'_succ,hcut,show 2*j-2+1=2*j-1 by omega,
        show 2*j-1+1=2*j by omega]
    rw [←he,List.range'_append_1,show 2*j-4+4=2*j by omega]

private theorem split_outer_even (j : ℕ) (hj : 2≤j) :
    List.range' 0 (2*j+1)=List.range' 0 (2*j-2) ++ [2*j-2,2*j-1,2*j] ∧
    List.range' 0 (2*j+2)=List.range' 0 (2*j-2) ++ [2*j-2,2*j-1,2*j,2*j+1] := by
  constructor
  · have he : List.range' (0+(2*j-2)) 3=[2*j-2,2*j-1,2*j] := by
      simp [List.range'_succ,show 2*j-2+1=2*j-1 by omega,show 2*j-1+1=2*j by omega]
    rw [← he,List.range'_append_1,show 2*j-2+3=2*j+1 by omega]
  · have he : List.range' (0+(2*j-2)) 4=[2*j-2,2*j-1,2*j,2*j+1] := by
      simp [List.range'_succ,show 2*j-2+1=2*j-1 by omega,show 2*j-1+1=2*j by omega]
    rw [← he,List.range'_append_1,show 2*j-2+4=2*j+2 by omega]

/-- In an odd block the entering C_j is at the outer maximum and is
appended inside. The new D_j replaces it outside after the end is deleted. -/
theorem phase_zero_odd_lists (k j : ℕ) (hj : 3≤j) (ho : j%2=1) :
    let n := 3*k+2
    ∃ inner outer : List ℕ,
      phaseZeroInner k j = (3*(j-1)+2)::inner ∧
      phaseZeroOuter k j = outer++[n+3*j] ∧
      phaseOneInner k j = inner++[n+3*j] ∧
      phaseOneOuter k j = outer++[n+3*j+1] := by
  dsimp only
  rcases zero_odd_masks k j ho with ⟨ha,hb,hc,hd,he,hf⟩
  refine ⟨innerPrefix k j ++ ((List.range' 2 (2*j-2)).filter (before k j true)).map
      (innerLabel k),
    outerPrefix k j ++ ((List.range' 0 (2*j)).filter (fun t => !(before k j false t))).map
      (outerLabel k),rfl,?_,?_,?_⟩
  · simp [phaseZeroOuter,List.range'_1_concat (s:=0) (n:=2*j),hd,outerLabel,
      show (2*j)/2=j by omega,List.append_assoc]
  · unfold phaseOneInner
    rw [split_inner_odd j (by omega),List.filter_append]
    have h : (List.range' 2 (2*j-2)).filter (inside k j true) =
        (List.range' 2 (2*j-2)).filter (before k j true) := by
      apply List.filter_congr
      intro t ht
      obtain ⟨i,hi,hr⟩ := List.mem_range'.mp ht
      exact ha t (by omega) true
    rw [h]
    simp [hb,hc,innerLabel,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega,
      List.append_assoc]
  · unfold phaseOneOuter
    rw [show 2*j+2=(2*j+1)+1 by omega,List.range'_1_concat (s:=0) (n:=2*j+1),
      List.range'_1_concat (s:=0) (n:=2*j),List.filter_append,List.filter_append]
    have h : (List.range' 0 (2*j)).filter (fun t => !(inside k j false t)) =
        (List.range' 0 (2*j)).filter (fun t => !(before k j false t)) := by
      apply List.filter_congr
      intro t ht
      obtain ⟨i,hi,hr⟩ := List.mem_range'.mp ht
      rw [ha t (by omega) false]
    rw [h]
    simp [he,hf,outerLabel,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega,
      List.append_assoc]

/-- In an even block D_{j-1} leaves the penultimate outer slot and
enters immediately before C_{j-1} in the inner row. -/
theorem phase_zero_even_lists (k j : ℕ) (hj : 3≤j) (hk : j+4≤k) (he : j%2=0) :
    let n := 3*k+2
    ∃ inner outer : List ℕ,
      phaseZeroInner k j = (3*(j-1)+2)::(inner++[n+3*(j-1)]) ∧
      phaseZeroOuter k j = outer++[n+3*(j-1)+1,n+3*j] ∧
      phaseOneInner k j = inner++[n+3*(j-1)+1,n+3*(j-1)] ∧
      phaseOneOuter k j = outer++[n+3*j,n+3*j+1] := by
  dsimp only
  rcases zero_even_masks k j hj hk he with
    ⟨ha,hb,hc,hd,hf,hg,hh,hi,hl,hm,hn,hp,hq,hr⟩
  obtain ⟨hs₁,hs₂⟩ := split_inner_even j (by omega)
  obtain ⟨ht₁,ht₂⟩ := split_outer_even j (by omega)
  have hin : (List.range' 2 (2*j-4)).filter (inside k j true) =
      (List.range' 2 (2*j-4)).filter (before k j true) := by
    apply List.filter_congr
    intro t ht
    obtain ⟨i,hi',hr'⟩ := List.mem_range'.mp ht
    exact ha t (by omega) true
  have hout : (List.range' 0 (2*j-2)).filter (fun t => !(inside k j false t)) =
      (List.range' 0 (2*j-2)).filter (fun t => !(before k j false t)) := by
    apply List.filter_congr
    intro t ht
    obtain ⟨i,hi',hr'⟩ := List.mem_range'.mp ht
    rw [ha t (by omega) false]
  refine ⟨innerPrefix k j ++ ((List.range' 2 (2*j-4)).filter (before k j true)).map
      (innerLabel k),
    outerPrefix k j ++ ((List.range' 0 (2*j-2)).filter (fun t => !(before k j false t))).map
      (outerLabel k),?_,?_,?_,?_⟩
  · unfold phaseZeroInner
    rw [hs₁,List.filter_append]
    simp [hb,hc,innerLabel,show (2*j-1)/2=j-1 by omega,show (2*j-1)%2=1 by omega,
      List.append_assoc]
  · unfold phaseZeroOuter
    rw [ht₁,List.filter_append]
    simp [hi,hl,hm,outerLabel,show (2*j-1)/2=j-1 by omega,
      show (2*j-1)%2=1 by omega,show (2*j)/2=j by omega,show (2*j)%2=0 by omega,
      List.append_assoc]
  · unfold phaseOneInner
    rw [hs₂,List.filter_append,hin]
    simp [hd,hf,hg,hh,innerLabel,show (2*j-2)/2=j-1 by omega,
      show (2*j-1)/2=j-1 by omega,show (2*j-2)%2=0 by omega,
      show (2*j-1)%2=1 by omega,List.append_assoc]
  · unfold phaseOneOuter
    rw [ht₂,List.filter_append,hout]
    simp [hn,hp,hq,hr,outerLabel,show (2*j)/2=j by omega,
      show (2*j)%2=0 by omega,show (2*j+1)/2=j by omega,
      show (2*j+1)%2=1 by omega,List.append_assoc]

private theorem zero_first_keys (k j : ℕ) (hj : 3≤j) (lane : Bool) :
    ((List.range' 2 4).filter (before k j lane)).length=2 := by
  have ha : (1:ℤ)<(j:ℤ) := by omega
  have hb : (2:ℤ)<(j:ℤ) := by omega
  cases lane <;> simp [List.range'_succ,before,keepsC,keepsD,ha,hb]

private theorem zero_key_pair (k j i : ℕ) (hi : 3≤i) (ho : i%2=1)
    (hj : i+1<j) (lane : Bool) :
    ((List.range' (2*i) 4).filter (before k j lane)).length=2 := by
  have hd : keepsD (k:ℤ) (j:ℤ) (i:ℤ) := by unfold keepsD; omega
  have hnc : ¬keepsC (k:ℤ) (j:ℤ) (↑(i+1):ℤ) := by unfold keepsC; omega
  have h₀ : (2*i)/2=i := by omega
  have h₁ : (2*i+1)/2=i := by omega
  have h₂ : (2*i+2)/2=i+1 := by omega
  have h₃ : (2*i+3)/2=i+1 := by omega
  have hp₀ : (2*i)%2=0 := by omega
  have hp₁ : (2*i+1)%2=1 := by omega
  have hp₂ : (2*i+2)%2=0 := by omega
  have hp₃ : (2*i+3)%2=1 := by omega
  have hlist : List.range' (2*i) 4=[2*i,2*i+1,2*i+2,2*i+3] := by
    simp [List.range'_succ,Nat.add_assoc]
  rw [hlist]
  by_cases hc : keepsC (k:ℤ) (j:ℤ) (i:ℤ)
  · have hnd : ¬keepsD (k:ℤ) (j:ℤ) (↑(i+1):ℤ) := by
      unfold keepsD keepsC at *
      omega
    cases lane <;>
      simp only [List.filter_cons,List.filter_nil,List.length_cons,
        before,h₀,h₁,h₂,h₃,hp₀,hp₁,hp₂,hp₃, hc,hnd,hd,hnc,
        Bool.false_eq_true,ite_false,ite_true,decide_true,decide_false] <;> simp
  · have hd' : keepsD (k:ℤ) (j:ℤ) (↑(i+1):ℤ) := by
      unfold keepsD keepsC at *
      omega
    cases lane <;>
      simp only [List.filter_cons,List.filter_nil,List.length_cons,
        before,h₀,h₁,h₂,h₃,hp₀,hp₁,hp₂,hp₃, hc,hd',hd,hnc,
        Bool.false_eq_true,ite_false,ite_true,decide_true,decide_false] <;> simp

private theorem zero_key_pairs (k j p : ℕ) (hj : 3+2*p≤j) (lane : Bool) :
    ((List.range' 6 (4*p)).filter (before k j lane)).length=2*p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 4*(p+1)=4*p+4 by omega,← List.range'_append_1,List.filter_append,List.length_append,
      ih (by omega),show 6+4*p=2*(3+2*p) by omega,
      zero_key_pair k j (3+2*p) (by omega) (by omega) (by omega)]
    omega

/-- Each odd/even pair of late indices contributes two inner labels.
If there is a last unpaired odd index, it contributes just its C label. -/
private theorem zero_kept_count (k j : ℕ) (hj : 3≤j) (hr : j+4≤k) (lane : Bool) :
    ((List.range' 2 (2*j-2)).filter (before k j lane)).length=j-1 := by
  let p := (j-3)/2
  have hp : 3+2*p≤j := by omega
  by_cases he : j%2=0
  · have hlen : 2*j-2=4+(4*p+2) := by omega
    rw [hlen,← List.range'_append_1 (s:=2),List.filter_append,List.length_append,
      zero_first_keys k j hj lane]
    rw [← List.range'_append_1 (s:=6) (m:=4*p),List.filter_append,List.length_append,
      zero_key_pairs k j p hp lane]
    have hlast : List.range' (6+4*p) 2 = [2*j-2,2*j-1] := by
      simp [List.range'_succ,show 6+4*p=2*j-2 by omega,show 2*j-2+1=2*j-1 by omega]
    rcases zero_even_masks k j hj hr he with
      ⟨_,ha,hb,_,_,_,_,hc,hd,_,_,_,_,_⟩
    rw [hlast]
    cases lane <;> simp [ha,hb,hc,hd] <;> omega
  · have hlen : 2*j-2=4+4*p := by omega
    rw [hlen,← List.range'_append_1 (s:=2),List.filter_append,List.length_append,
      zero_first_keys k j hj lane,zero_key_pairs k j p hp lane]
    omega

private theorem filter_complement_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (fun a => !p a)).length+(l.filter p).length=l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

/-- The canonical entrance lists fill the two source intervals exactly. -/
theorem phase_zero_row_lengths (k j : ℕ) (hj : 3≤j) (hr : j+4≤k) :
    (phaseZeroInner k j).length=k+1 ∧ (phaseZeroOuter k j).length=k+2 := by
  constructor
  · simp only [phaseZeroInner,innerPrefix,List.length_cons,List.length_append,List.length_map,
      List.length_range',List.length_nil,zero_kept_count k j hj hr]
    omega
  · have hall : ((List.range' 0 (2*j+1)).filter (before k j false)).length=j := by
      have hprefix : List.range' 0 (2*j)=[0,1]++List.range' 2 (2*j-2) := by
        calc
          List.range' 0 (2*j) = List.range' 0 (2+(2*j-2)) := by congr 1; omega
          _ = [0,1]++List.range' 2 (2*j-2) := by
            rw [← List.range'_append_1 (s:=0)]
            rfl
      have hzero : before k j false 0=false := by simp [before,keepsC]
      have hone : before k j false 1=true := by
        simp [before,keepsD,show 0<j by omega]
      have hlast : before k j false (2*j)=false := by
        simp [before,keepsC,show (2*j)/2=j by omega,show (2*j)%2=0 by omega]
      rw [List.range'_1_concat (s:=0) (n:=2*j),hprefix,List.filter_append,List.filter_append,
        List.length_append,List.length_append,zero_kept_count k j hj hr]
      simp [hzero,hone,hlast]
      omega
    have hcomp := filter_complement_length (before k j false) (List.range' 0 (2*j+1))
    rw [hall,List.length_range'] at hcomp
    simp only [phaseZeroOuter,outerPrefix,List.length_append,List.length_map,List.length_range']
    omega

/-- Inner list after the phase-one matching. -/
def phaseTwoInner (k j : ℕ) : List ℕ :=
  innerPrefix k j ++ ((List.range' 2 (2*j)).filter (before k (j+1) true)).map (innerLabel k)

/-- Outer list after the phase-one matching, including the end of A_j. -/
def phaseTwoOuter (k j : ℕ) : List ℕ :=
  outerPrefix k j ++ ((List.range' 0 (2*j+2)).filter (fun t => !(before k (j+1) false t))).map
    (outerLabel k)

private theorem nextC (k j i : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k) :
    keepsC (k:ℤ) (↑(j+1):ℤ) (i:ℤ) ↔
      (keepsC (k:ℤ) (j:ℤ) (i:ℤ) ∧ (i:ℤ)≠2*(j:ℤ)-k-1) ∨ (i=j ∧ j%2=1) := by
  have e := keepsC_next (k:ℤ) (j:ℤ) (i:ℤ) (by omega) (by omega) (by omega)
  have hcast : (↑(j+1):ℤ)=(j:ℤ)+1 := by omega
  rw [hcast]
  have heq : ((i:ℤ)=(j:ℤ) ∧ (j:ℤ)%2=1) ↔ i=j ∧ j%2=1 := by omega
  rwa [heq] at e

private theorem nextD (k j i : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k) :
    keepsD (k:ℤ) (↑(j+1):ℤ) (i:ℤ) ↔
      insideD k j i ∨ ((i:ℤ)=2*(j:ℤ)-k ∧ 4≤i) := by
  have e := keepsD_next (k:ℤ) (j:ℤ) (i:ℤ) (by omega) (by omega) (by omega)
  have hcast : (↑(j+1):ℤ)=(j:ℤ)+1 := by omega
  rw [hcast,e]
  unfold insideD
  have heq : ((i:ℤ)=(j:ℤ)-1 ∧ (j:ℤ)%2=0) ↔ i=j-1 ∧ j%2=0 := by omega
  rw [heq]
  have hb : (4:ℤ)≤(i:ℤ) ↔ 4≤i := by omega
  rw [hb]
  exact or_assoc.symm

private theorem nextC_active (k j s i : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hs : 2*j=k+s+1) :
    keepsC (k:ℤ) (↑(j+1):ℤ) (i:ℤ) ↔ insideC k j i ∧ i≠s := by
  have he : 2*(j:ℤ)-k-1=(s:ℤ) := by omega
  have hjne : j≠s := by omega
  rw [nextC k j i hk hj hr,he]
  unfold insideC
  have hc : (i:ℤ)≠(s:ℤ) ↔ i≠s := by omega
  rw [hc]
  by_cases hij : i=j
  · subst i
    simp [hjne]
  · simp [hij]

private theorem nextD_active (k j s i : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hs : 2*j=k+s+1) (hm : 3≤s) :
    keepsD (k:ℤ) (↑(j+1):ℤ) (i:ℤ) ↔ insideD k j i ∨ i=s+1 := by
  rw [nextD k j i hk hj hr]
  have h : ((i:ℤ)=2*(j:ℤ)-k ∧ 4≤i) ↔ i=s+1 := by omega
  rw [h]

private theorem next_mask_inactive (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hm : 2*j<k+4) (b : Bool) (t : ℕ) :
    before k (j+1) b t = inside k j b t := by
  by_cases hp : t%2=(if b then 0 else 1)
  · simp only [inside,before,hp,ite_true]
    apply decide_eq_decide.mpr
    rw [nextD k j (t/2) hk hj hr]
    have he : ¬((↑(t/2):ℤ)=2*(j:ℤ)-k ∧ 4≤t/2) := by omega
    exact or_iff_left he
  · simp only [inside,before,hp,ite_false]
    apply decide_eq_decide.mpr
    rw [nextC k j (t/2) hk hj hr]
    unfold insideC
    have he : keepsC (k:ℤ) (j:ℤ) (↑(t/2):ℤ) → (↑(t/2):ℤ)≠2*(j:ℤ)-k-1 := by
      unfold keepsC
      omega
    exact or_congr (and_iff_left_of_imp he) Iff.rfl

/-- With no renewal, the phase-one matching preserves both label lists. -/
theorem phase_one_inactive_lists (k j : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hm : 2*j<k+4) :
    phaseTwoInner k j=phaseOneInner k j ∧ phaseTwoOuter k j=phaseOneOuter k j := by
  have hi : before k (j+1) true=inside k j true :=
    funext (next_mask_inactive k j hk hj hr hm true)
  have ho : before k (j+1) false=inside k j false :=
    funext (next_mask_inactive k j hk hj hr hm false)
  simp [phaseTwoInner,phaseOneInner,phaseTwoOuter,phaseOneOuter,hi,ho]

private theorem next_mask_active_elsewhere (k j s : ℕ) (hk : k%2=0) (hj : 3≤j)
    (hr : j+4≤k) (hs : 2*j=k+s+1) (hm : 3≤s) (b : Bool) (t : ℕ)
    (hC : t≠2*s+(if b then 1 else 0)) (hD : t≠2*(s+1)+(if b then 0 else 1)) :
    before k (j+1) b t = inside k j b t := by
  by_cases hp : t%2=(if b then 0 else 1)
  · simp only [inside,before,hp,ite_true]
    apply decide_eq_decide.mpr
    rw [nextD_active k j s (t/2) hk hj hr hs hm]
    have h : t/2≠s+1 := by cases b <;> simp_all <;> omega
    exact or_iff_left h
  · simp only [inside,before,hp,ite_false]
    apply decide_eq_decide.mpr
    rw [nextC_active k j s (t/2) hk hj hr hs]
    have h : t/2≠s := by cases b <;> simp_all <;> omega
    exact and_iff_left h

private theorem active_inner_keys (k j s : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hs : 2*j=k+s+1) (hm : 3≤s) :
    ([2*s+1,2*s+2].filter (inside k j true)).map (innerLabel k)=[3*k+2+3*s] ∧
    ([2*s+1,2*s+2].filter (before k (j+1) true)).map (innerLabel k)=[3*k+2+3*(s+1)+1] := by
  have hC := (lowerC k j s s hk hr hs hm (by omega)).2 rfl
  have hD : ¬insideD k j (s+1) := by
    rw [lowerD k j s _ hk hr hs hm (by omega)]
    omega
  have hNC : ¬keepsC (k:ℤ) (↑(j+1):ℤ) (s:ℤ) := by
    rw [nextC_active k j s s hk hj hr hs]
    simp
  have hND : keepsD (k:ℤ) (↑(j+1):ℤ) (↑(s+1):ℤ) :=
    (nextD_active k j s _ hk hj hr hs hm).2 (Or.inr rfl)
  have h₀ : (2*s+1)/2=s := by omega
  have h₁ : (2*s+2)/2=s+1 := by omega
  have h₂ : (2*s+1)%2=1 := by omega
  have h₃ : (2*s+2)%2=0 := by omega
  simp only [List.filter_cons,List.filter_nil,inside,before,
    h₀,h₁,h₂,h₃,ite_true,hC,hD,hNC,hND,decide_true,decide_false]
  simp [innerLabel,h₀,h₁,h₂,h₃]

private theorem active_outer_keys (k j s : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hs : 2*j=k+s+1) (hm : 3≤s) :
    ([2*s,2*s+1,2*s+2,2*s+3].filter (fun t => !(inside k j false t))).map (outerLabel k)=
      [3*k+2+3*(s+1),3*k+2+3*(s+1)+1] ∧
    ([2*s,2*s+1,2*s+2,2*s+3].filter (fun t => !(before k (j+1) false t))).map (outerLabel k)=
      [3*k+2+3*s,3*k+2+3*(s+1)] ∧
    ([2*s,2*s+1,2*s+2].filter (fun t => !(inside k j false t))).length=1 := by
  have hc := (lowerC k j s s hk hr hs hm (by omega)).2 rfl
  have hd := (lowerD k j s s hk hr hs hm (by omega)).2 (by omega)
  have hc' : ¬insideC k j (s+1) := by
    rw [lowerC k j s _ hk hr hs hm (by omega)]; omega
  have hd' : ¬insideD k j (s+1) := by
    rw [lowerD k j s _ hk hr hs hm (by omega)]; omega
  have nc : ¬keepsC (k:ℤ) (↑(j+1):ℤ) (s:ℤ) := by rw [nextC_active k j s s hk hj hr hs]; simp
  have nd : keepsD (k:ℤ) (↑(j+1):ℤ) (s:ℤ) :=
    (nextD_active k j s s hk hj hr hs hm).2 (Or.inl hd)
  have nc' : ¬keepsC (k:ℤ) (↑(j+1):ℤ) (↑(s+1):ℤ) := by
    rw [nextC_active k j s _ hk hj hr hs]; simp [hc']
  have nd' : keepsD (k:ℤ) (↑(j+1):ℤ) (↑(s+1):ℤ) :=
    (nextD_active k j s _ hk hj hr hs hm).2 (Or.inr rfl)
  have h₀ : (2*s)/2=s := by omega
  have h₁ : (2*s+1)/2=s := by omega
  have h₂ : (2*s+2)/2=s+1 := by omega
  have h₃ : (2*s+3)/2=s+1 := by omega
  have p₀ : (2*s)%2=0 := by omega
  have p₁ : (2*s+1)%2=1 := by omega
  have p₂ : (2*s+2)%2=0 := by omega
  have p₃ : (2*s+3)%2=1 := by omega
  simp only [List.filter_cons,List.filter_nil,inside,before,
    h₀,h₁,h₂,h₃,p₀,p₁,p₂,p₃,ite_true,ite_false,Bool.false_eq_true,
    hc,hd,hc',hd',nc,nd,nc',nd',decide_true,decide_false]
  simp [outerLabel,h₀,h₂,h₃,p₀,p₂,p₃]

private theorem split_at_key_block (a m b : ℕ) (keys : List ℕ)
    (hab : a≤b) (hcap : b+keys.length≤a+m) (hkeys : List.range' b keys.length=keys) :
    List.range' a m =
      List.range' a (b-a) ++ keys ++ List.range' (b+keys.length) (a+m-(b+keys.length)) := by
  have hb : a+(b-a)=b := by omega
  have hm : b-a+keys.length+(a+m-(b+keys.length))=m := by omega
  have hstart : a+(b-a+keys.length)=b+keys.length := by omega
  conv_lhs => rw [←hm]
  rw [←List.range'_append_1,hstart,←List.range'_append_1,hb,hkeys]


/-- The renewal changes one inner position and the two adjacent outer
positions. Both common prefixes have length j. -/
theorem phase_one_active_lists (k j s : ℕ) (hk : k%2=0) (hj : 3≤j) (hr : j+4≤k)
    (hs : 2*j=k+s+1) (hm : 3≤s) :
    let n := 3*k+2
    (∃ pre post : List ℕ, pre.length=j ∧
      phaseOneInner k j=pre++[n+3*s]++post ∧
      phaseTwoInner k j=pre++[n+3*(s+1)+1]++post) ∧
    (∃ pre post : List ℕ, pre.length=j ∧
      phaseOneOuter k j=pre++[n+3*(s+1),n+3*(s+1)+1]++post ∧
      phaseTwoOuter k j=pre++[n+3*s,n+3*(s+1)]++post) := by
  dsimp only
  have changeMask := next_mask_active_elsewhere k j s hk hj hr hs hm
  constructor
  · let pre := List.range' 2 (2*s+1-2)
    let post := List.range' (2*s+3) (2+2*j-(2*s+3))
    have hpart : List.range' 2 (2*j)=pre++[2*s+1,2*s+2]++post := by
      apply split_at_key_block 2 (2*j) (2*s+1) [2*s+1,2*s+2] (by omega)
      · simp
        omega
      · simp [List.range'_succ]
    have hp : pre.filter (before k (j+1) true)=pre.filter (inside k j true) := by
      apply List.filter_congr
      intro t ht
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
      exact changeMask true t (by simp; omega) (by simp; omega)
    have hq : post.filter (before k (j+1) true)=post.filter (inside k j true) := by
      apply List.filter_congr
      intro t ht
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
      exact changeMask true t (by simp; omega) (by simp; omega)
    have hlen : (pre.filter (inside k j true)).length=s := inside_before_C k j s hk hr hs hm
    obtain ⟨h₁,h₂⟩ := active_inner_keys k j s hk hj hr hs hm
    refine ⟨innerPrefix k j ++ (pre.filter (inside k j true)).map (innerLabel k),
      (post.filter (inside k j true)).map (innerLabel k),?_,?_,?_⟩
    · simp only [innerPrefix,List.length_append,List.length_map,List.length_range',
        List.length_cons,List.length_nil,hlen]
      omega
    · simp only [phaseOneInner,hpart,List.filter_append,List.map_append,h₁,List.append_assoc]
    · simp only [phaseTwoInner,hpart,List.filter_append,List.map_append,hp,hq,h₂,List.append_assoc]
  · let pre := List.range' 0 (2*s)
    let post := List.range' (2*s+4) (2*j+2-(2*s+4))
    have hkeys : List.range' (2*s) 4=[2*s,2*s+1,2*s+2,2*s+3] := by
      simp [List.range'_succ,Nat.add_assoc]
    have hpart : List.range' 0 (2*j+2)=pre++[2*s,2*s+1,2*s+2,2*s+3]++post := by
      have hp := split_at_key_block 0 (2*j+2) (2*s) [2*s,2*s+1,2*s+2,2*s+3]
        (by omega) (by simp; omega) hkeys
      simpa [pre,post] using hp
    have hp : (pre.filter (fun t => !(before k (j+1) false t))) =
        pre.filter (fun t => !(inside k j false t)) := by
      apply List.filter_congr
      intro t ht
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
      rw [changeMask false t (by simp; omega) (by simp; omega)]
    have hq : (post.filter (fun t => !(before k (j+1) false t))) =
        post.filter (fun t => !(inside k j false t)) := by
      apply List.filter_congr
      intro t ht
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
      rw [changeMask false t (by simp; omega) (by simp; omega)]
    obtain ⟨h₁,h₂,h₃⟩ := active_outer_keys k j s hk hj hr hs hm
    have hlen : (pre.filter (fun t => !(inside k j false t))).length=s := by
      have hpre : List.range' 0 (2*s+3)=pre++[2*s,2*s+1,2*s+2] := by
        rw [←List.range'_append_1 (s:=0) (m:=2*s) (n:=3)]
        simp [pre,List.range'_succ,Nat.add_assoc]
      have hc := outside_before_D k j s hk hr hs hm
      rw [hpre,List.filter_append,List.length_append,h₃] at hc
      omega
    refine ⟨outerPrefix k j ++ (pre.filter (fun t => !(inside k j false t))).map (outerLabel k),
      (post.filter (fun t => !(inside k j false t))).map (outerLabel k),?_,?_,?_⟩
    · simp only [outerPrefix,List.length_append,List.length_map,List.length_range',hlen]
      omega
    · simp only [phaseOneOuter,hpart,List.filter_append,List.map_append,h₁,List.append_assoc]
    · simp only [phaseTwoOuter,hpart,List.filter_append,List.map_append,hp,hq,h₂,List.append_assoc]

/-- Removing A_j from the second transition and appending the new birth
produces the exact outer entrance; the inner list is already correct. -/
theorem phase_two_next_lists (k j : ℕ) (hr : j+4≤k) :
    phaseTwoInner k j=phaseZeroInner k (j+1) ∧
    (phaseTwoOuter k j).head?=some (3*j) ∧
    (phaseTwoOuter k j).tail++[3*k+2+3*(j+1)]=phaseZeroOuter k (j+1) := by
  have hIP : innerPrefix k j=(3*j+2)::innerPrefix k (j+1) := by
    unfold innerPrefix
    rw [show k-1-j=(k-1-(j+1))+1 by omega,List.range'_succ]
    rfl
  have hOP : outerPrefix k j=(3*j)::outerPrefix k (j+1) := by
    unfold outerPrefix
    rw [show k-j+1=(k-(j+1)+1)+1 by omega,List.range'_succ]
    rfl
  have hlen : 2*(j+1)-2=2*j := by omega
  have hn : before k (j+1) false (2*j+2)=false := by
    simp [before,keepsC,show (2*j+2)%2=0 by omega,show (2*j+2)/2=j+1 by omega]
  constructor
  · simp [phaseTwoInner,phaseZeroInner,hIP,hlen]
  · constructor
    · simp [phaseTwoOuter,hOP]
    · unfold phaseZeroOuter
      rw [List.range'_1_concat (s:=0) (n:=2*(j+1)),List.filter_append,List.map_append]
      simp [phaseTwoOuter,hOP,hn,outerLabel,show (2*j+2)%2=0 by omega,
        show (2*j+2)/2=j+1 by omega,show 2*(j+1)=2*j+2 by omega,List.append_assoc]

/-- The first and second kinds of late shell birth, in rank coordinates. -/
def terminalC (k i : ℕ) : ℕ := 3*k+2+3*i

def terminalD (k i : ℕ) : ℕ := terminalC k i+1

/-- Common lower portions of the terminal lists. The inner list includes
the original inversion D_0 before B_{k-1}. -/
def terminalInnerPrefix (k : ℕ) : List ℕ :=
  [3*(k-3)+2,3*(k-2)+2,terminalD k 0,3*(k-1)+2] ++
    (List.range' 1 (k-7)).map (terminalD k)

def terminalOuterPrefix (k : ℕ) : List ℕ :=
  [3*(k-3),3*(k-2),3*(k-1),3*k] ++ (List.range (k-7)).map (terminalC k)

private theorem entry_key_pairs (a m : ℕ) :
    List.range' (2*a) (2*m) =
      (List.range' a m).flatMap (fun i => [2*i,2*i+1]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,←List.range'_append_1 (s:=2*a) (m:=2*m) (n:=2),
      List.range'_1_concat (s:=a) (n:=m),List.flatMap_append,ih,List.flatMap_singleton]
    congr 1
    rw [show 2*a+2*m=2*(a+m) by omega]
    rfl

private theorem terminal_keepsC (k i : ℕ) (hk : k%2=0) (hn : 10≤k) :
    keepsC (k:ℤ) (↑(k-3):ℤ) (i:ℤ) ↔ i=k-7 ∨ i=k-5 := by
  have h := keepsC_terminal (k:ℤ) (i:ℤ) (by omega) (by omega)
  have hj : (↑(k-3):ℤ)=(k:ℤ)-3 := by omega
  have ha : (i:ℤ)=(k:ℤ)-7 ↔ i=k-7 := by omega
  have hb : (i:ℤ)=(k:ℤ)-5 ↔ i=k-5 := by omega
  rwa [hj,←ha,←hb]

private theorem terminal_keepsD (k i : ℕ) (hk : k%2=0) (hn : 10≤k) :
    keepsD (k:ℤ) (↑(k-3):ℤ) (i:ℤ) ↔ i≤k-5 ∧ i≠k-6 := by
  have h := keepsD_terminal (k:ℤ) (i:ℤ) (by omega) (by omega)
  have hj : (↑(k-3):ℤ)=(k:ℤ)-3 := by omega
  rw [hj,h]
  omega

private theorem terminal_inner_pair (k i : ℕ) (hk : k%2=0) (hn : 10≤k) :
    (([2*i,2*i+1].filter (before k (k-3) true)).map (innerLabel k)) =
      (if i≤k-5 ∧ i≠k-6 then [terminalD k i] else []) ++
      (if i=k-7 ∨ i=k-5 then [terminalC k i] else []) := by
  have he : (2*i)%2=0 := by omega
  have ho : (2*i+1)%2=1 := by omega
  have hx : (2*i)/2=i := by omega
  have hy : (2*i+1)/2=i := by omega
  have hd := terminal_keepsD k i hk hn
  have hc := terminal_keepsC k i hk hn
  have bit0 : before k (k-3) true (2*i)=decide (i≤k-5 ∧ i≠k-6) := by
    simp only [before,he,ite_true]
    apply decide_eq_decide.mpr
    rwa [hx]
  have bit1 : before k (k-3) true (2*i+1)=decide (i=k-7 ∨ i=k-5) := by
    simp only [before,ho,ite_true]
    apply decide_eq_decide.mpr
    rwa [hy]
  by_cases hD : i≤k-5 ∧ i≠k-6 <;> by_cases hC : i=k-7 ∨ i=k-5 <;>
    simp [bit0,bit1,hD,hC,innerLabel,terminalC,terminalD,he,ho,hx,hy]

private theorem terminal_outer_pair (k i : ℕ) (hk : k%2=0) (hn : 10≤k) :
    (([2*i,2*i+1].filter (fun t => !(before k (k-3) false t))).map (outerLabel k)) =
      (if i=k-7 ∨ i=k-5 then [] else [terminalC k i]) ++
      (if i≤k-5 ∧ i≠k-6 then [] else [terminalD k i]) := by
  have he : (2*i)%2=0 := by omega
  have ho : (2*i+1)%2=1 := by omega
  have hx : (2*i)/2=i := by omega
  have hy : (2*i+1)/2=i := by omega
  have hd := terminal_keepsD k i hk hn
  have hc := terminal_keepsC k i hk hn
  have bit0 : before k (k-3) false (2*i)=decide (i=k-7 ∨ i=k-5) := by
    simp only [before,he,Bool.false_eq_true,ite_false]
    apply decide_eq_decide.mpr
    rwa [hx]
  have bit1 : before k (k-3) false (2*i+1)=decide (i≤k-5 ∧ i≠k-6) := by
    simp only [before,ho,Bool.false_eq_true,ite_false,ite_true]
    apply decide_eq_decide.mpr
    rwa [hy]
  by_cases hD : i≤k-5 ∧ i≠k-6 <;> by_cases hC : i=k-7 ∨ i=k-5 <;>
    simp [bit0,bit1,hD,hC,outerLabel,terminalC,terminalD,he,ho,hx,hy]

private theorem terminal_tail_range (a m k : ℕ) (hk : a+m=k-7) (hn : 10≤k) :
    List.range' a (m+4)=List.range' a m++[k-7,k-6,k-5,k-4] := by
  rw [←List.range'_append_1,hk]
  simp [List.range'_succ,show k-7+1=k-6 by omega,show k-6+1=k-5 by omega,
    show k-5+1=k-4 by omega]

/-- The regular recurrence reaches these two exact lists at rank 2n-11. -/
theorem terminal_closed_entrance (k : ℕ) (hk : k%2=0) (hn : 10≤k) :
    phaseZeroInner k (k-3)=(3*(k-4)+2)::
      (terminalInnerPrefix k++[terminalC k (k-7),terminalD k (k-5),terminalC k (k-5)]) ∧
    phaseZeroOuter k (k-3)=terminalOuterPrefix k++
      [terminalC k (k-6),terminalD k (k-6),terminalC k (k-4),terminalD k (k-4),terminalC k (k-3)] := by
  have hinner : List.range' 2 (2*(k-3)-2)=
      (List.range' 1 (k-4)).flatMap (fun i => [2*i,2*i+1]) := by
    simpa only [show 2*(k-3)-2=2*(k-4) by omega] using entry_key_pairs 1 (k-4)
  have houter : List.range' 0 (2*(k-3)+1)=
      ((List.range' 0 (k-3)).flatMap (fun i => [2*i,2*i+1]))++[2*(k-3)] := by
    rw [List.range'_1_concat (s:=0) (n:=2*(k-3))]
    simpa using congrArg (· ++ [2*(k-3)]) (entry_key_pairs 0 (k-3))
  have hpreD : ((List.range' 1 (k-8)).flatMap (fun i =>
      ([2*i,2*i+1].filter (before k (k-3) true)).map (innerLabel k))) =
      (List.range' 1 (k-8)).map (terminalD k) := by
    rw [List.map_eq_flatMap]
    apply List.flatMap_congr
    intro i hi
    obtain ⟨t,ht,he⟩ := List.mem_range'.mp hi
    simp [terminal_inner_pair k i hk hn,show i≤k-5 by omega,show i≠k-6 by omega,
      show i≠k-7 by omega,show i≠k-5 by omega]
  have hpreC : ((List.range' 0 (k-7)).flatMap (fun i =>
      ([2*i,2*i+1].filter (fun t => !(before k (k-3) false t))).map (outerLabel k))) =
      (List.range' 0 (k-7)).map (terminalC k) := by
    rw [List.map_eq_flatMap]
    apply List.flatMap_congr
    intro i hi
    obtain ⟨t,ht,he⟩ := List.mem_range'.mp hi
    simp [terminal_outer_pair k i hk hn,show i≤k-5 by omega,show i≠k-6 by omega,
      show i≠k-7 by omega,show i≠k-5 by omega]
  have hd : List.range' 1 (k-4)=List.range' 1 (k-8)++[k-7,k-6,k-5,k-4] := by
    simpa only [show k-8+4=k-4 by omega] using terminal_tail_range 1 (k-8) k (by omega) hn
  have hc : List.range' 0 (k-3)=List.range' 0 (k-7)++[k-7,k-6,k-5,k-4] := by
    simpa only [show k-7+4=k-3 by omega] using terminal_tail_range 0 (k-7) k (by omega) hn
  have hlast : before k (k-3) false (2*(k-3))=false := by
    have hh : ¬keepsC (k:ℤ) (↑(k-3):ℤ) (↑(k-3):ℤ) := by
      rw [terminal_keepsC k (k-3) hk hn]
      omega
    simp only [before,show 2*(k-3)%2=0 by omega,show 2*(k-3)/2=k-3 by omega,
      Bool.false_eq_true,ite_false,hh,decide_false]
    rfl

  have hD₀ : k-7≤k-5 ∧ k-7≠k-6 := by omega
  have hD₂ : k-5≤k-5 ∧ k-5≠k-6 := by omega
  have hD₃ : ¬k≤k-5+4 := by omega
  have hC₁ : ¬(k-6=k-7 ∨ k-6=k-5) := by omega
  have hC₃ : ¬(k-4=k-7 ∨ k-4=k-5) := by omega
  have hpreI : innerPrefix k (k-3)=[3*(k-3)+2,3*(k-2)+2,3*k+3,3*(k-1)+2] := by
    simp [innerPrefix,show k-1-(k-3)=2 by omega,List.range'_succ,show k-3+1=k-2 by omega]
  have hpreO : outerPrefix k (k-3)=[3*(k-3),3*(k-2),3*(k-1),3*k] := by
    simp [outerPrefix,show k-(k-3)+1=4 by omega,List.range'_succ,show k-3+1=k-2 by omega,
      show k-2+1=k-1 by omega,show k-1+1=k by omega]
  have hdl : (List.range' 1 (k-7)).map (terminalD k)=
      (List.range' 1 (k-8)).map (terminalD k)++[terminalD k (k-7)] := by
    have h := List.range'_1_concat (s:=1) (n:=k-8)
    rw [show k-8+1=k-7 by omega, show 1+(k-8)=k-7 by omega] at h
    rw [h,List.map_append]
    rfl
  have hlabel : outerLabel k (2*(k-3))=terminalC k (k-3) := by
    simp [outerLabel,terminalC,show 2*(k-3)/2=k-3 by omega,show 2*(k-3)%2=0 by omega]
  constructor
  · unfold phaseZeroInner
    rw [show k-3-1=k-4 by omega,hinner,List.filter_flatMap,List.map_flatMap,hd,List.flatMap_append,hpreD]
    simp [List.flatMap_cons,terminal_inner_pair,terminalInnerPrefix,hpreI,hdl,terminalD,terminalC,
      hk,hn,hD₀,hD₂,hD₃,hC₁,hC₃,List.append_assoc]
  · unfold phaseZeroOuter
    rw [houter,List.filter_append,List.map_append,List.filter_flatMap,List.map_flatMap,hc,
      List.flatMap_append,hpreC]
    simp [List.flatMap_cons,terminal_outer_pair,terminalOuterPrefix,hpreO,hk,hn,hlast,hlabel,
      hD₀,hD₂,hD₃,hC₁,hC₃,List.range_eq_range',List.append_assoc]

theorem third_block_seed_lists (k : ℕ) (hn : 10≤k) :
    phaseZeroInner k 3 =
      (((List.range' 2 (k-3)).map (fun i => 3*i+2)) ++ [3*k+3,3*(k-1)+2]) ++
        [3*k+6,3*k+9] ∧
    phaseZeroOuter k 3 =
      ((List.range' 3 (k-2)).map (fun i => 3*i)) ++ [3*k+2,3*k+5,3*k+8,3*k+11] := by
  have h : List.range' 2 (k-3)=2::List.range' 3 (k-4) := by
    conv_lhs => rw [show k-3=(k-4)+1 by omega,List.range'_succ]
  have hi : List.range' 2 (2*3-2)=[2,3,4,5] := rfl
  have ho : List.range' 0 (2*3+1)=[0,1,2,3,4,5,6] := rfl
  simp [phaseZeroInner,phaseZeroOuter,innerPrefix,outerPrefix,h,hi,ho,before,keepsC,keepsD,
    innerLabel,outerLabel,List.append_assoc,show k-1-3=k-4 by omega,show k-3+1=k-2 by omega]

end ArmstrongInnerShell.Interface

end

section

-- PhaseOneEdges
namespace ArmstrongInnerShell.Interface

/-- Reconstruct the unique sorted triple at this rank, layer and ordinate. -/
def rowPoint (n r : ℕ) (p : Position) : Triple :=
  let d := if p.1 then 1 else 0
  let z := min (n-d) (r-p.2-d)
  ⟨r-p.2-z,p.2,z⟩

theorem rowPoint_fits (n r : ℕ) (p : Position)
    (hy₀ : (if p.1 then 1 else 0)≤p.2)
    (hy₁ : p.2≤n-(if p.1 then 1 else 0))
    (hr₀ : 2*p.2+(if p.1 then 1 else 0)≤r)
    (hr₁ : r≤n-(if p.1 then 1 else 0)+2*p.2) :
    fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧
      layer n (rowPoint n r p)≤1 ∧ position n (rowPoint n r p)=p := by
  rcases p with ⟨b,y⟩
  change (if b then 1 else 0) ≤ y at hy₀
  change y ≤ n-(if b then 1 else 0) at hy₁
  change 2*y+(if b then 1 else 0) ≤ r at hr₀
  change r ≤ n-(if b then 1 else 0)+2*y at hr₁
  let d : ℕ := if b then 1 else 0
  change d≤y at hy₀
  change y≤n-d at hy₁
  change 2*y+d≤r at hr₀
  change r≤n-d+2*y at hr₁
  have hd : d≤1 := by cases b <;> decide
  let z := min (n-d) (r-y-d)
  have hz : y≤z ∧ z≤n-d ∧ z≤r-y-d := by
    dsimp [z]
    omega
  have hnd : d≤n := by
    cases b
    · simp [d]
    · dsimp [d] at hy₀ hy₁ ⊢
      omega
  have hmin : min (r-y-z) (n-z)=d := by
    by_cases h : n-d≤r-y-d
    · dsimp [z]
      rw [Nat.min_eq_left h]
      rw [Nat.min_eq_right (by omega)]
      omega
    · dsimp [z]
      rw [Nat.min_eq_right (by omega : r-y-d≤n-d)]
      rw [Nat.min_eq_left (by omega)]
      omega
  change fits n ⟨r-y-z,y,z⟩ ∧ (r-y-z)+y+z=r ∧
    min (r-y-z) (n-z)≤1 ∧ (decide (min (r-y-z) (n-z)=1),y)=(b,y)
  have hfit : r-y-z≤y ∧ y≤z ∧ z≤n := by omega
  refine ⟨hfit,by omega,hmin ▸ hd,?_⟩
  rw [hmin]
  cases b <;> rfl

/-- The two coordinates recover every literal point of the two layers. -/
theorem rowPoint_inverse (n : ℕ) (p : Triple) (hp : fits n p) (hl : layer n p≤1) :
    rowPoint n p.rank (position n p)=p := by
  rcases p with ⟨x,y,z⟩
  change x≤y ∧ y≤z ∧ z≤n at hp
  change min x (n-z)≤1 at hl
  let d : ℕ := if decide (min x (n-z)=1) then 1 else 0
  change (let zz := min (n-d) (x+y+z-y-d)
          Triple.mk (x+y+z-y-zz) y zz) = ⟨x,y,z⟩
  have hd : d=min x (n-z) := by
    by_cases h : min x (n-z)=1
    · simp [d,h]
    · simp [d,show min x (n-z)=0 by omega]
  have hz : min (n-min x (n-z)) (x+y+z-y-min x (n-z))=z := by
    by_cases h : x≤n-z
    · rw [Nat.min_eq_left h,Nat.min_eq_right (by omega)]
      omega
    · rw [Nat.min_eq_right (by omega : n-z≤x),Nat.min_eq_left (by omega)]
      omega
  dsimp only
  rw [hd,hz]
  congr 1
  omega

/-- Membership in the interval of the indicated layer. -/
def inRow (bounds : (ℤ × ℤ) × (ℤ × ℤ)) (p : Position) : Prop :=
  let interval := if p.1 then bounds.2 else bounds.1
  interval.1≤(p.2:ℤ) ∧ (p.2:ℤ)≤interval.2

/-- Delete the outer minimum from the row at \(b+1\). The full target
row at \(b+2\) already has the exchange target intervals. -/
theorem phase_one_row_membership (k j : ℕ) (hj : 1≤j) (hr : j+3≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    let b : ℤ := n+3*(j:ℤ)
    (inRow (rowBounds n (b+1)) p ∧ p≠(false,2*j) ↔ source (2*j+1) (k+2+2*j) p) ∧
    (inRow (rowBounds n (b+2)) p ↔ target (2*j+1) (k+2+2*j) p) := by
  dsimp only
  obtain ⟨_,h1,h2,_⟩ := regular_row_formula (k:ℤ) (j:ℤ) (by omega) (by omega)
  rw [h1,h2]
  rcases p with ⟨b,y⟩
  cases b <;> simp [inRow,source,target] <;> omega

/-- The endpoint-adjusted source of phase one covers both intervals. -/
private theorem phaseOne_source (k j : ℕ) (hr : j+3≤k) (p : Position)
    (hp : source (2*j+1) (k+2+2*j) p) :
    fits (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+1) p) ∧
      (rowPoint (3*k+2) (3*k+2+3*j+1) p).rank=3*k+2+3*j+1 ∧
      layer (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+1) p)≤1 ∧
      position (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+1) p)=p := by
  rcases p with ⟨b,y⟩
  cases b <;>
    simp only [source,Bool.false_eq_true,ite_false,ite_true] at hp <;>
    apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem phaseOne_target (k j : ℕ) (hr : j+3≤k) (p : Position)
    (hp : target (2*j+1) (k+2+2*j) p) :
    fits (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+2) p) ∧
      (rowPoint (3*k+2) (3*k+2+3*j+2) p).rank=3*k+2+3*j+2 ∧
      layer (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+2) p)≤1 ∧
      position (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+2) p)=p := by
  rcases p with ⟨b,y⟩
  cases b <;>
    simp only [target,Bool.false_eq_true,ite_false,ite_true] at hp <;>
    apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Two continuing points in the same layer preserve their ordinate
order. The unit-step bound gives weak order, and the inverse excludes ties. -/
theorem exchange_preserves_layer_order (l h e u v : ℕ)
    (hlu : l≤u) (hue : u≤e) (hev : e<v) (hvh : v≤h) (p q : Position)
    (hp : source l h p) (hq : source l h q)
    (hb : p.1=q.1) (horder : p.2<q.2)
    (hpstay : p.1=(exchange u v p).1) (hqstay : q.1=(exchange u v q).1) :
    (exchange u v p).2<(exchange u v q).2 := by
  have he := (regular_exchange l h e u v hlu hue hev hvh).1
  have ha := (he p hp).2.2
  have h'a := (he q hq).2.2
  simp only [allowed,hpstay,ite_true] at ha
  simp only [allowed,hqstay,ite_true] at h'a
  have hne : (exchange u v p).2 ≠ (exchange u v q).2 := by
    intro hsame
    have heq : exchange u v p=exchange u v q := by
      apply Prod.ext
      · exact hpstay.symm.trans (hb.trans hqstay)
      · exact hsame
    have hpq := (he p hp).2.1
    rw [heq,(he q hq).2.1] at hpq
    exact (Nat.ne_of_lt horder) (congrArg Prod.snd hpq.symm)
  omega

/-- The next early outer label is kept at the bottom for its own end. -/
theorem phase_one_outer_min (k j : ℕ) (hj : 1≤j) (hr : j+4≤k) (p : Position)
    (hp : source (2*j+1) (k+2+2*j) p) :
    exchange (3*j+1) (3*j+2) p=(false,2*j+1) ↔ p=(false,2*j+1) := by
  have h := exchange_to_outer_bottom (2*j+1) (k+2+2*j) (3*j+1) (3*j+1) (3*j+2)
    (by omega) le_rfl (by omega) (by omega) p hp
  rw [ite_eq_right (show 3*j+1≠2*j+1 by omega)] at h
  exact h


/-- The phase-one exchange at the two adjacent slots is a bijection
of the endpoint-adjusted rows, and every matched pair is a literal cover move. -/
theorem phase_one_edges (k j : ℕ) (hr : j+3≤k) :
    let n := 3*k+2
    let r := n+3*j+1
    let l := 2*j+1
    let h := k+2+2*j
    let u := 3*j+1
    let v := 3*j+2
    (∀ p, source l h p →
      target l h (exchange u v p) ∧
      undoExchange u v (exchange u v p)=p ∧
      unitStep (rowPoint n r p) (rowPoint n (r+1) (exchange u v p))) ∧
    (∀ q, target l h q →
      source l h (undoExchange u v q) ∧ exchange u v (undoExchange u v q)=q) := by
  dsimp
  have he := regular_exchange (2*j+1) (k+2+2*j) (3*j+1) (3*j+1) (3*j+2)
    (by omega) le_rfl (by omega) (by omega)
  refine ⟨?_,he.2⟩
  intro p hp
  obtain ⟨hq,hh,ha⟩ := he.1 p hp
  obtain ⟨hpFit,hpRank,hpLayer,hpPos⟩ := phaseOne_source k j hr p hp
  obtain ⟨hqFit,hqRank,hqLayer,hqPos⟩ :=
    phaseOne_target k j hr _ hq
  refine ⟨hq,hh,(unitStep_iff_allowed _ _ _ hpFit hqFit hpLayer hqLayer (by omega)).mpr ?_⟩
  rw [hpPos,hqPos, hpRank,show 3*k+2+3*j+1-(3*k+2)=3*j+1 by omega]
  exact ha

/-- The departing label takes a final-coordinate step, and the entering
label takes a first-coordinate step. The four points are displayed literally. -/
theorem phase_one_crossing_points (k j : ℕ) (hr : j+4≤k) :
    let n := 3*k+2
    let r := n+3*j+1
    let u := 3*j+1
    let v := 3*j+2
    rowPoint n r (true,u)=⟨1,u,n-1⟩ ∧
    rowPoint n (r+1) (exchange u v (true,u))=⟨1,u,n⟩ ∧
    rowPoint n r (false,v)=⟨0,v,n-1⟩ ∧
    rowPoint n (r+1) (exchange u v (false,v))=⟨1,v,n-1⟩ := by
  dsimp [rowPoint]
  simp only [exchange,Bool.false_eq_true,ite_true,ite_false]
  repeat' constructor
  all_goals simp only [Triple.mk.injEq, true_and]
  all_goals repeat' first | rw [Nat.min_eq_left (by omega)] | rw [Nat.min_eq_right (by omega)]
  all_goals omega

/-- Birth label at an ordinate of the continuing phase-one source. -/
def phaseOneSourceLabel (k j : ℕ) (p : Position) : Option ℕ :=
  (if p.1 then phaseOneInner k j else phaseOneOuter k j)[p.2-(2*j+1)]?

/-- The actual source labels select the two literal moves of the
regular exchange. Here the preceding block invariant supplies the
phase-one lists, including the one early inversion. -/
theorem phase_one_labelled_exchange (k j s : ℕ) (hk : k%2=0) (hr : j+4≤k)
    (hs : 2*j=k+s+1) (hmin : 3≤s) :
    let n := 3*k+2
    let r := n+3*j+1
    let u := 3*j+1
    let v := 3*j+2
    phaseOneSourceLabel k j (true,u)=some (n+3*s) ∧
    phaseOneSourceLabel k j (false,v)=some (n+3*(s+1)+1) ∧
    unitStep (rowPoint n r (true,u)) (rowPoint n (r+1) (exchange u v (true,u))) ∧
    unitStep (rowPoint n r (false,v)) (rowPoint n (r+1) (exchange u v (false,v))) := by
  obtain ⟨hu,hv⟩ := phase_one_slots k j s hk hr hs hmin
  have edges := (phase_one_edges k j (by omega)).1
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · simpa [phaseOneSourceLabel,show 3*j+1-(2*j+1)=j by omega] using hu
  · simpa [phaseOneSourceLabel,show 3*j+2-(2*j+1)=j+1 by omega] using hv
  · exact (edges (true,3*j+1) (by simp [source]; omega)).2.2
  · exact (edges (false,3*j+2) (by simp [source]; omega)).2.2

end ArmstrongInnerShell.Interface

end

section

-- PhaseZeroEdges
namespace ArmstrongInnerShell.Interface

/-- The outer maximum in odd blocks and its predecessor in even blocks. -/
def phaseZeroIncoming (k j : ℕ) : ℕ :=
  k+1+2*j-(if j%2=0 then 1 else 0)

private theorem phase_zero_incoming_bounds (k j : ℕ) (hr : j+4≤k) :
    3*j<phaseZeroIncoming k j ∧ phaseZeroIncoming k j≤k+1+2*j := by
  unfold phaseZeroIncoming
  split <;> omega

/-- Reserve the upper outer birth at rank b+1. The remaining positions
are exactly the target of the usual exchange from rank b. -/
theorem phase_zero_row_membership (k j : ℕ) (hj : 1≤j) (hr : j+3≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    let b : ℤ := n+3*(j:ℤ)
    (inRow (rowBounds n b) p ↔ source (2*j) (k+1+2*j) p) ∧
    (inRow (rowBounds n (b+1)) p ∧ p≠(false,k+2+2*j) ↔
      target (2*j) (k+1+2*j) p) := by
  dsimp only
  obtain ⟨h₀,h₁,_,_⟩ := regular_row_formula (k:ℤ) (j:ℤ) (by omega) (by omega)
  rw [h₀,h₁]
  rcases p with ⟨b,y⟩
  cases b <;> simp [inRow,source,target] <;> omega

/-- An exchange with the required endpoints gives a bijection and every
matched pair decodes to a literal unit step. -/
theorem phase_zero_edges_at (k j v : ℕ) (hj : 1≤j)
    (hv₁ : 3*j<v) (hv₂ : v≤k+1+2*j) :
    let n := 3*k+2
    let b := n+3*j
    let l := 2*j
    let h := k+1+2*j
    (∀ p, source l h p →
      target l h (exchange l v p) ∧ undoExchange l v (exchange l v p)=p ∧
      unitStep (rowPoint n b p) (rowPoint n (b+1) (exchange l v p))) ∧
    (∀ q, target l h q →
      source l h (undoExchange l v q) ∧ exchange l v (undoExchange l v q)=q) := by
  dsimp
  have he := regular_exchange (2*j) (k+1+2*j) (3*j) (2*j) v le_rfl (by omega) hv₁ hv₂
  refine ⟨?_,he.2⟩
  intro p hp
  obtain ⟨hq,hback,ha⟩ := he.1 p hp
  have decode₀ (p : Position) (hp : source (2*j) (k+1+2*j) p) :=
    show fits (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j) p) ∧
      (rowPoint (3*k+2) (3*k+2+3*j) p).rank=3*k+2+3*j ∧
      layer (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j) p)≤1 ∧
      position (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j) p)=p by
      rcases p with ⟨a,y⟩
      cases a <;>
        simp only [source,Bool.false_eq_true,ite_false,ite_true] at hp <;>
        apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have decode₁ (q : Position) (hq : target (2*j) (k+1+2*j) q) :=
    show fits (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+1) q) ∧
      (rowPoint (3*k+2) (3*k+2+3*j+1) q).rank=3*k+2+3*j+1 ∧
      layer (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+1) q)≤1 ∧
      position (3*k+2) (rowPoint (3*k+2) (3*k+2+3*j+1) q)=q by
      rcases q with ⟨a,y⟩
      cases a <;>
        simp only [target,Bool.false_eq_true,ite_false,ite_true] at hq <;>
        apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  obtain ⟨hpFit,hpRank,hpLayer,hpPos⟩ := decode₀ p hp
  obtain ⟨hqFit,hqRank,hqLayer,hqPos⟩ := decode₁ _ hq
  refine ⟨hq,hback,(unitStep_iff_allowed _ _ _ hpFit hqFit hpLayer hqLayer (by omega)).mpr ?_⟩
  rw [hpPos,hqPos,hpRank,show 3*k+2+3*j-(3*k+2)=3*j by omega]
  exact ha

/-- The regular first matching selects its incoming ordinate by parity. -/
theorem phase_zero_edges (k j : ℕ) (hj : 1≤j) (hr : j+4≤k) :
    let n := 3*k+2
    let b := n+3*j
    let l := 2*j
    let h := k+1+2*j
    let v := phaseZeroIncoming k j
    (∀ p, source l h p →
      target l h (exchange l v p) ∧ undoExchange l v (exchange l v p)=p ∧
      unitStep (rowPoint n b p) (rowPoint n (b+1) (exchange l v p))) ∧
    (∀ q, target l h q →
      source l h (undoExchange l v q) ∧ exchange l v (undoExchange l v q)=q) := by
  obtain ⟨hv₁,hv₂⟩ := phase_zero_incoming_bounds k j hr
  exact phase_zero_edges_at k j (phaseZeroIncoming k j) hj hv₁ hv₂

/-- B_{j-1} takes a final-coordinate step to the outer minimum at
its required end rank. The new D_j occupies the reserved outer maximum. -/
theorem phase_zero_end_and_birth (k j : ℕ) (hj : 1≤j) (hr : j+4≤k) :
    let n := 3*k+2
    let b := n+3*j
    let l := 2*j
    let v := phaseZeroIncoming k j
    rowPoint n b (true,l)=⟨j+1,2*j,n-1⟩ ∧
    rowPoint n (b+1) (exchange l v (true,l))=⟨j+1,2*j,n⟩ ∧
    b+1=(3*(j-1)+2)+(n+2) ∧
    rowPoint n (b+1) (false,k+2+2*j)=⟨0,k+2+2*j,2*k+1+j⟩ := by
  dsimp [rowPoint]
  simp only [exchange,Bool.false_eq_true,ite_true,ite_false]
  repeat' constructor
  all_goals try simp only [Triple.mk.injEq,true_and]
  all_goals repeat' first | rw [Nat.min_eq_left (by omega)] | rw [Nat.min_eq_right (by omega)]
  all_goals omega

/-- The incoming label takes a first-coordinate step at the selected
outer ordinate and lands at the same ordinate in the inner row. -/
theorem phase_zero_incoming_edge (k j : ℕ) (hr : j+4≤k) :
    let n := 3*k+2
    let b := n+3*j
    let v := phaseZeroIncoming k j
    rowPoint n b (false,v)=⟨0,v,b-v⟩ ∧
    rowPoint n (b+1) (exchange (2*j) v (false,v))=⟨1,v,b-v⟩ := by
  dsimp [rowPoint]
  simp only [exchange,Bool.false_eq_true,ite_true,ite_false]
  unfold phaseZeroIncoming
  split
  all_goals repeat' constructor
  all_goals simp only [Triple.mk.injEq,true_and]
  all_goals (rw [Nat.min_eq_right (by omega)]; omega)

end ArmstrongInnerShell.Interface

end

section

-- PhaseZeroLabels
namespace ArmstrongInnerShell.Interface

/-- Label at the b-row ordinate, before the first exchange. -/
def phaseZeroSourceLabel (k j : ℕ) (p : Position) : Option ℕ :=
  (if p.1 then phaseZeroInner k j else phaseZeroOuter k j)[p.2-2*j]?

private theorem phase_zero_odd_order (k j : ℕ) (hj : 3≤j) (ho : j%2=1)
    (hI : (phaseZeroInner k j).length=k+1) (hO : (phaseZeroOuter k j).length=k+2)
    (lane : Bool) (i : ℕ) (hi : i≤k) :
    let q : Position := (lane,2*j+1+i)
    phaseOneSourceLabel k j q =
      phaseZeroSourceLabel k j (undoExchange (2*j) (phaseZeroIncoming k j) q) := by
  obtain ⟨inner,outer,hI₀,hO₀,hI₁,hO₁⟩ := phase_zero_odd_lists k j hj ho
  have hinner : inner.length=k := by
    rw [hI₀,List.length_cons] at hI
    omega
  have houter : outer.length=k+1 := by
    rw [hO₀,List.length_append] at hO
    simp only [List.length_cons,List.length_nil] at hO
    omega
  have hv : phaseZeroIncoming k j=k+1+2*j := by
    simp [phaseZeroIncoming,ho]
  have hy : 2*j+1+i-1-2*j=i := by omega
  have hsucc : 2*j+1+i-2*j=i+1 := by omega
  have hpos : 2*j+1+i-(2*j+1)=i := by omega
  have hn : 2*j+1+i≠2*j := by omega
  have hstay : 2*j<2*j+1+i ∧ 2*j+1+i≤k+1+2*j := by omega
  dsimp only
  rw [hv]
  cases lane
  · simp only [undoExchange,Bool.false_eq_true,ite_false,ite_true,true_and,hn,hstay]
    simp only [phaseOneSourceLabel,phaseZeroSourceLabel,Bool.false_eq_true,ite_false,
      hpos,hy,hO₁,hO₀]
    rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  · by_cases hit : i=k
    · subst i
      have hh : 2*j+1+k=k+1+2*j := by omega
      simp only [undoExchange,ite_true,hh]
      simp only [phaseOneSourceLabel,phaseZeroSourceLabel,Bool.false_eq_true,ite_false,ite_true,
        show k+1+2*j-(2*j+1)=k by omega,
        show k+1+2*j-2*j=k+1 by omega,hI₁,hO₀]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hinner,houter]
    · have hne : 2*j+1+i≠k+1+2*j := by omega
      have hstay : ¬ (2*j+1+i≤2*j ∨ k+1+2*j<2*j+1+i) := by omega
      simp only [undoExchange,ite_true,hne,hstay,ite_false]
      simp only [phaseOneSourceLabel,phaseZeroSourceLabel,ite_true,hpos,hsucc,hI₀,hI₁]
      rw [List.getElem?_append_left (by omega)]
      rfl

/-- Label at the ordinate of a row, using the lower end of its own layer. -/
def labelInRows (innerLo outerLo : ℕ) (inner outer : List ℕ) (p : Position) : Option ℕ :=
  (if p.1 then inner else outer)[p.2-(if p.1 then innerLo else outerLo)]?

/-- Reusable list rule when the inner minimum leaves and the penultimate
outer label enters. The arriving outside list has already lost the end
and received the new maximum birth. -/
theorem penultimate_exchange_lookup (k j : ℕ) (inner outer : List ℕ)
    (ending incoming innerTop outerTop birth : ℕ)
    (hinner : inner.length=k-1) (houter : outer.length=k)
    (lane : Bool) (i : ℕ) (hi : i≤k) (hk : 0<k) :
    let q : Position := (lane,2*j+1+i)
    labelInRows (2*j+1) (2*j+1) (inner++[incoming,innerTop]) (outer++[outerTop,birth]) q =
      labelInRows (2*j) (2*j) (ending::(inner++[innerTop])) (outer++[incoming,outerTop])
        (undoExchange (2*j) (k+2*j) q) := by
  have hy : 2*j+1+i-1-2*j=i := by omega
  have hsucc : 2*j+1+i-2*j=i+1 := by omega
  have hpos : 2*j+1+i-(2*j+1)=i := by omega
  have hn : 2*j+1+i≠2*j := by omega
  dsimp only
  cases lane
  · by_cases hit : i=k
    · subst i
      have hcheck : ¬ (2*j<2*j+1+k ∧ 2*j+1+k≤k+2*j) := by omega
      simp only [undoExchange,Bool.false_eq_true,ite_false,hn,hcheck,
        labelInRows,hpos,hsucc]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [houter]
    · have hcheck : 2*j<2*j+1+i ∧ 2*j+1+i≤k+2*j := by omega
      simp only [undoExchange,Bool.false_eq_true,ite_false,ite_true,true_and,hn,hcheck,
        labelInRows,hpos,hy]
      rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  · by_cases hit : i+1=k
    · have hh : 2*j+1+i=k+2*j := by omega
      simp only [undoExchange,ite_true,hh]
      simp only [labelInRows,Bool.false_eq_true,ite_false,ite_true,
        show k+2*j-(2*j+1)=k-1 by omega,
        show k+2*j-2*j=k by omega]
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      simp [hinner,houter]
    · by_cases htop : i=k
      · subst i
        have hne : 2*j+1+k≠k+2*j := by omega
        have hcheck : 2*j+1+k≤2*j ∨ k+2*j<2*j+1+k := by omega
        simp only [undoExchange,ite_true,ite_false,hne,hcheck,
          labelInRows,hpos,hy]
        rw [List.getElem?_cons,ite_eq_right (show k≠0 by omega)]
        rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        simp [hinner,show k-(k-1)=1 by omega,show k-1-(k-1)=0 by omega]
      · have hne : 2*j+1+i≠k+2*j := by omega
        have hcheck : ¬ (2*j+1+i≤2*j ∨ k+2*j<2*j+1+i) := by omega
        simp only [undoExchange,ite_true,ite_false,hne,hcheck,
          labelInRows,hpos,hsucc]
        rw [List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]

private theorem phase_zero_even_order (k j : ℕ) (hj : 3≤j) (hr : j+4≤k) (he : j%2=0)
    (hI : (phaseZeroInner k j).length=k+1) (hO : (phaseZeroOuter k j).length=k+2)
    (lane : Bool) (i : ℕ) (hi : i≤k) :
    let q : Position := (lane,2*j+1+i)
    phaseOneSourceLabel k j q =
      phaseZeroSourceLabel k j (undoExchange (2*j) (phaseZeroIncoming k j) q) := by
  obtain ⟨inner,outer,hI₀,hO₀,hI₁,hO₁⟩ := phase_zero_even_lists k j hj hr he
  have hinner : inner.length=k-1 := by
    rw [hI₀,List.length_cons,List.length_append] at hI
    simp only [List.length_cons,List.length_nil] at hI
    omega
  have houter : outer.length=k := by
    rw [hO₀,List.length_append] at hO
    simp only [List.length_cons,List.length_nil] at hO
    omega
  have hv : phaseZeroIncoming k j=k+2*j := by
    simp [phaseZeroIncoming,he]
  dsimp only
  rw [hv]
  unfold phaseOneSourceLabel phaseZeroSourceLabel
  rw [hI₀,hI₁,hO₀,hO₁]
  simpa [labelInRows] using penultimate_exchange_lookup k j inner outer
    (3*(j-1)+2) (3*k+2+3*(j-1)+1) (3*k+2+3*(j-1)) (3*k+2+3*j) (3*k+2+3*j+1)
    hinner houter lane i hi (by omega)

/-- For every continuing phase-one position, its label in the pinned lists
is exactly the label at the inverse of the phase-zero literal exchange.
The two canonically sized entrance lists label the source rows. -/
theorem phase_zero_transport (k j : ℕ) (hj : 3≤j) (hr : j+4≤k)
    (q : Position) (hq : target (2*j) (k+1+2*j) q) (hend : q≠(false,2*j)) :
    phaseOneSourceLabel k j q =
      phaseZeroSourceLabel k j (undoExchange (2*j) (phaseZeroIncoming k j) q) := by
  obtain ⟨hI,hO⟩ := phase_zero_row_lengths k j hj hr
  rcases q with ⟨lane,y⟩
  have hy : 2*j+1≤y := by
    cases lane
    · have hne : y≠2*j := fun h => hend (by simp [h])
      simp [target] at hq
      omega
    · simp [target] at hq
      omega
  let i := y-(2*j+1)
  have hi : i≤k := by have := hq.1; omega
  have hpos : y=2*j+1+i := by omega
  rw [hpos]
  by_cases hEven : j%2=0
  · exact phase_zero_even_order k j hj hr hEven hI hO lane i hi
  · exact phase_zero_odd_order k j hj (by omega) hI hO lane i hi

/-- The deleted target position pulls its label from the inner minimum. -/
theorem phase_zero_end_label (k j : ℕ) :
    phaseZeroSourceLabel k j (undoExchange (2*j) (phaseZeroIncoming k j) (false,2*j)) =
      some (3*(j-1)+2) := by
  simp [undoExchange,phaseZeroSourceLabel,phaseZeroInner]

/-- The last position of the phase-one outer list is the new birth. -/
theorem phase_zero_birth_label (k j : ℕ) (hj : 3≤j) (hr : j+4≤k) :
    phaseOneSourceLabel k j (false,k+2+2*j)=some (3*k+2+3*j+1) := by
  have hO := (phase_zero_row_lengths k j hj hr).2
  have hidx : k+2+2*j-(2*j+1)=k+1 := by omega
  simp only [phaseOneSourceLabel,Bool.false_eq_true,ite_false,hidx]
  by_cases he : j%2=0
  · obtain ⟨inner,outer,_,ho,_,hn⟩ := phase_zero_even_lists k j hj hr he
    have hlen : outer.length=k := by
      rw [ho,List.length_append] at hO
      simp only [List.length_cons,List.length_nil] at hO
      omega
    rw [hn,List.getElem?_append_right (by omega)]
    simp [hlen]
  · obtain ⟨inner,outer,_,ho,_,hn⟩ := phase_zero_odd_lists k j hj (by omega)
    have hlen : outer.length=k+1 := by
      rw [ho,List.length_append] at hO
      simp only [List.length_cons,List.length_nil] at hO
      omega
    rw [hn,List.getElem?_append_right (by omega)]
    simp [hlen]

/-- The bridge uses C_j in the odd block and D_{j-1} in the even block,
sending it from the computed outer slot to the same inner ordinate. -/
theorem phase_zero_entering_label (k j : ℕ) (hj : 3≤j) (hr : j+4≤k) :
    let v := phaseZeroIncoming k j
    let c := if j%2=0 then 3*k+2+3*(j-1)+1 else 3*k+2+3*j
    phaseZeroSourceLabel k j (false,v)=some c ∧
      phaseOneSourceLabel k j (true,v)=some c := by
  dsimp only
  let v := phaseZeroIncoming k j
  have hv : 2*j<v ∧ v≤k+1+2*j := by
    unfold v phaseZeroIncoming
    split <;> omega
  have hq : target (2*j) (k+1+2*j) (true,v) := hv.elim fun hl hu => ⟨hu,hl⟩
  have ht := phase_zero_transport k j hj hr (true,v) hq (by simp)
  change phaseOneSourceLabel k j (true,v) =
    phaseZeroSourceLabel k j (undoExchange (2*j) v (true,v)) at ht
  rw [show undoExchange (2*j) v (true,v)=(false,v) by simp [undoExchange]] at ht
  have hO := (phase_zero_row_lengths k j hj hr).2
  have hl : phaseZeroSourceLabel k j (false,v)=some
      (if j%2=0 then 3*k+2+3*(j-1)+1 else 3*k+2+3*j) := by
    by_cases he : j%2=0
    · obtain ⟨_,outer,_,ho,_,_⟩ := phase_zero_even_lists k j hj hr he
      have hlen : outer.length=k := by
        rw [ho,List.length_append] at hO
        simp only [List.length_cons,List.length_nil] at hO
        omega
      have hidx : v-2*j=k := by simp [v,phaseZeroIncoming,he]
      simp only [phaseZeroSourceLabel,Bool.false_eq_true,ite_false,he,ite_true,hidx,ho]
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]
    · have ho' : j%2=1 := by omega
      obtain ⟨_,outer,_,ho,_,_⟩ := phase_zero_odd_lists k j hj ho'
      have hlen : outer.length=k+1 := by
        rw [ho,List.length_append] at hO
        simp only [List.length_cons,List.length_nil] at hO
        omega
      have hidx : v-2*j=k+1 := by simp [v,phaseZeroIncoming,he]
      simp only [phaseZeroSourceLabel,Bool.false_eq_true,ite_false,he,hidx,ho]
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]
  exact ⟨hl,ht.trans hl⟩

end ArmstrongInnerShell.Interface

end

section

-- RegularAdvanceEdges
namespace ArmstrongInnerShell.Interface

/-- The no-crossing inverse at phase one reverses the inner ordinate increase. -/
def phaseOneStraightBack (q : Position) : Position :=
  (q.1,q.2-(if q.1 then 1 else 0))

theorem literal_step (n r : ℕ) (p q : Position)
    (hp : fits n (rowPoint n r p) ∧ (rowPoint n r p).rank=r ∧
      layer n (rowPoint n r p)≤1 ∧ position n (rowPoint n r p)=p)
    (hq : fits n (rowPoint n (r+1) q) ∧ (rowPoint n (r+1) q).rank=r+1 ∧
      layer n (rowPoint n (r+1) q)≤1 ∧ position n (rowPoint n (r+1) q)=q)
    (hedge : allowed (r-n) p q) :
    unitStep (rowPoint n r p) (rowPoint n (r+1) q) := by
  apply (unitStep_iff_allowed n _ _ hp.1 hq.1 hp.2.2.1 hq.2.2.1 (by rw [hp.2.1,hq.2.1])).mpr
  rw [hp.2.1,hp.2.2.2,hq.2.2.2]
  exact hedge

/-- Without a renewal, both layer lists retain their order, and each
target point has the indicated literal predecessor. -/
theorem phase_one_straight_edge (k j : ℕ) (hr : j+4≤k) (q : Position)
    (hq : target (2*j+1) (k+2+2*j) q) :
    let n := 3*k+2
    let r := n+3*j+1
    source (2*j+1) (k+2+2*j) (phaseOneStraightBack q) ∧
      unitStep (rowPoint n r (phaseOneStraightBack q)) (rowPoint n (r+1) q) := by
  dsimp only
  rcases q with ⟨z,y⟩
  cases z
  · have hb : phaseOneStraightBack (false,y)=(false,y) := by simp [phaseOneStraightBack]
    rw [hb]
    simp only [target,Bool.false_eq_true,ite_false] at hq
    refine ⟨by simpa [source] using hq.symm, literal_step _ _ _ _ ?_ ?_ (by simp [allowed])⟩
    all_goals apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false] <;> omega
  · have hb : phaseOneStraightBack (true,y)=(true,y-1) := rfl
    rw [hb]
    simp only [target,ite_true] at hq
    refine ⟨by simp [source]; omega, literal_step _ _ _ _ ?_ ?_ (by simp [allowed]; omega)⟩
    all_goals apply rowPoint_fits <;> simp only [ite_true] <;> omega

/-- After reserving the old end and the new birth, phase two has the
same interval in both ranks and layers. -/
theorem phase_two_row_membership (k j : ℕ) (hj : 1≤j) (hr : j+3≤k) (p : Position) :
    let n : ℤ := 3*(k:ℤ)+2
    let b : ℤ := n+3*(j:ℤ)
    (inRow (rowBounds n (b+2)) p ∧ p≠(false,2*j+1) ↔ 2*j+2≤p.2 ∧ p.2≤k+2+2*j) ∧
    (inRow (rowBounds n (b+3)) p ∧ p≠(false,k+3+2*j) ↔ 2*j+2≤p.2 ∧ p.2≤k+2+2*j) := by
  dsimp only
  obtain ⟨_,_,h₂,h₃⟩ := regular_row_formula (k:ℤ) (j:ℤ) (by omega) (by omega)
  rw [h₂,h₃]
  rcases p with ⟨z,y⟩
  cases z <;> simp [inRow] <;> omega

/-- Flat matching at phase two is a literal edge for every remaining position. -/
theorem phase_two_straight_edge (k j : ℕ) (hr : j+3≤k) (p : Position)
    (hl : 2*j+2≤p.2) (hh : p.2≤k+2+2*j) :
    let n := 3*k+2
    let r := n+3*j+2
    unitStep (rowPoint n r p) (rowPoint n (r+1) p) := by
  dsimp only
  apply literal_step
  · rcases p with ⟨z,y⟩
    cases z <;> apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  · rcases p with ⟨z,y⟩
    cases z <;> apply rowPoint_fits <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  · simp [allowed]

/-- The outgoing A_j and incoming C_{j+1} occupy the two reserved outer points. -/
theorem phase_two_end_and_birth (k j : ℕ) (hr : j+4≤k) :
    let n := 3*k+2
    let b := n+3*j
    rowPoint n (b+2) (false,2*j+1)=⟨j+1,2*j+1,n⟩ ∧
    b+2=3*j+(n+2) ∧
    rowPoint n (b+3) (false,k+3+2*j)=⟨0,k+3+2*j,2*k+2+j⟩ ∧
    b+3=n+3*(j+1) := by
  dsimp [rowPoint]
  repeat' constructor
  all_goals try simp only [Triple.mk.injEq,true_and]
  all_goals repeat' first | rw [Nat.min_eq_left (by omega)] | rw [Nat.min_eq_right (by omega)]
  all_goals omega

end ArmstrongInnerShell.Interface

end
