module

public import ErdosSzekeresFourthRoot.Dyadic

/-! A cumulative error bound with a local mass estimate. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {m n h l k r D dx dy i j K e d χ B a H : ℕ} {M N : Mask}
    {s : Bits} {T : ℝ}

def blank : Mask := ⟨fun _ => 0,fun _ => 0⟩
theorem blank_fits (n : ℕ) : Mask.Fits n 0 blank :=
  ⟨0,0,rfl,⟨monotone_const,monotone_const,⟨rfl,monotone_const,by simp [blank,Mask.total]⟩,rfl,rfl⟩⟩

def stack (M N : Mask) : Mask :=
  ⟨fun i => M.pos i + N.pos (M.idx i), fun i => M.neg i + N.neg (M.idx i)⟩

theorem stack_total (M N : Mask) (i : ℕ) :
    (stack M N).total i = M.total i + N.total (M.idx i) := by
  unfold Mask.total stack
  dsimp
  omega

theorem stack_lift (M N : Mask) (w : Walk) : (stack M N).lift w = M.lift (N.lift w) := by
  funext i
  have he : (stack M N).idx i = N.idx (M.idx i) := by
    rw [Mask.idx,stack_total,← Nat.sub_sub]
    rfl
  simp only [Mask.lift,he]
  simp only [stack]
  omega

theorem stack_fits (hM : M.Fits m d) (hN : N.Fits (m-d) e) :
    (stack M N).Fits m (d+e) := by
  obtain ⟨a,b,rfl,hm⟩ := hM
  obtain ⟨c,f,rfl,hn⟩ := hN
  have he : M.idx m = m-(a+b) := by rw [Mask.idx,Mask.total,hm.endP,hm.endN]
  refine ⟨a+c,b+f,by omega,?_,?_,?_,?_,?_⟩
  · intro i j h
    exact Nat.add_le_add (hm.plus h) (hn.plus (hm.idx_mono h))
  · intro i j h
    exact Nat.add_le_add (hm.minus h) (hn.minus (hm.idx_mono h))
  · constructor
    · rw [stack_total,hm.stair.start,show M.idx 0 = 0 by simp [Mask.idx],hn.stair.start]
    · intro i j h
      rw [stack_total,stack_total]
      exact Nat.add_le_add (hm.stair.mono h) (hn.stair.mono (hm.idx_mono h))
    intro i j h
    rw [stack_total,stack_total]
    have := hn.stair.pace _ _ (hm.idx_mono h)
    have := hm.idx_eq i
    have := hm.idx_eq j
    omega
  · simp [stack,he,hm.endP,hn.endP]
  simp [stack,he,hm.endN,hn.endN]

theorem shift_sum (F : ℕ → ℕ) (d k N : ℕ) (hm : Monotone F) (hb : ∀ i, F i ≤ d) :
    ∑ i ∈ range N, (F (i+k) - F i) ≤ k*d := by
  have h : ∑ i ∈ range N, (F (i+k) - F i) + ∑ i ∈ range N, F i =
      ∑ i ∈ range N, F (k+i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.sub_add_cancel (hm (Nat.le_add_right _ _)),add_comm i]
  have h1 := sum_range_add F k N
  have h2 := sum_range_add F N k
  rw [add_comm N] at h2
  have h3 : ∑ i ∈ range k, F (N+i) ≤ k*d :=
    (sum_le_sum (s := range k) (fun i _ => hb (N+i))).trans (by simp)
  omega

def mass (m B : ℕ) (M : Mask) (i j : ℕ) :=
  M.total (min m (j+6*B)) - M.total (i-6*B)

theorem mass_sum (hf : M.Fits m d) (B u r N : ℕ) (hr : 0 < r) (hu : u ≤ B) :
    r * ∑ j ∈ range N, mass m B M (j*r-u) ((j+1)*r) ≤ (2*r + 13*B)*d := by
  obtain ⟨a,b,rfl,hl⟩ := hf
  let F := fun j => M.total (min m (j*r-u-6*B))
  let k := 2+13*B/r
  have h1 : k*r ≤ 2*r+13*B := by
    unfold k
    rw [add_mul]
    have := Nat.div_mul_le_self (13*B) r
    omega
  have h2 : r+13*B ≤ k*r := by
    have := Nat.lt_mul_div_succ (13*B) hr
    rw [mul_comm r,add_mul,one_mul] at this
    unfold k
    rw [add_mul]
    omega
  have hm : Monotone F := by
    intro i j hij
    apply hl.stair.mono
    have := Nat.mul_le_mul_right r hij
    omega
  have hb (j) : F j ≤ a+b := by
    apply (hl.stair.mono (min_le_left _ _)).trans
    rw [Mask.total,hl.endP,hl.endN]
  have he (j : ℕ) : mass m B M (j*r-u) ((j+1)*r) ≤ F (j+k) - F j := by
    apply tsub_le_tsub
    · apply hl.stair.mono
      rw [add_mul,one_mul,add_mul]
      omega
    exact hl.stair.mono (min_le_right _ _)
  apply (Nat.mul_le_mul_left r ((sum_le_sum (s := range N) (fun i _ => he i)).trans
    (shift_sum F _ _ _ hm hb))).trans
  rw [← mul_assoc,mul_comm r k]
  exact Nat.mul_le_mul_right _ h1

abbrev Profile := ℕ → ℕ → ℕ

def update (m d B a : ℕ) (M : Mask) (E : Profile) : Profile :=
  fun i j => E (i-d) j + 2*a + mass m B M i j

def Sparse (χ e A : ℕ) (T : ℝ) (E : Profile) :=
  ∀ r N u : ℕ, 0 < r → N*r ≤ 2*χ → (u:ℝ)+e ≤ T →
    r * ∑ j ∈ range N, E (j*r-u) ((j+1)*r) ≤ 10*χ*A + 2*e*r

variable {E : Profile} {A : ℕ}

theorem sparse_zero (χ e : ℕ) (T : ℝ) : Sparse χ e 0 T (fun _ _ => 0) := by
  intro r N u _ _ _
  simp

theorem Sparse.step (hs : Sparse χ e A T E) (hf : M.Fits m d)
    (hB : T ≤ B) (ha : 13*B*d ≤ 6*χ*a) :
    Sparse χ (e+d) (A+a) T (update m d B a M E) := by
  intro r N u hr hn hu
  push_cast at hu
  have hu' : u ≤ B := by exact_mod_cast (show (u:ℝ) ≤ B by linarith)
  have h1 := hs r N (u+d) hr hn (by push_cast; linarith)
  have h2 := mass_sum hf B u r N hr hu'
  unfold update
  simp only [Nat.sub_sub,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]
  have h3 := Nat.mul_le_mul_right (2*a) hn
  linarith

def table (h ε : ℕ) (E : Profile) (u : Node) :=
  min ε (E (Node.left h u) (Node.right h u))

theorem Sparse.table_bound (hs : Sparse χ e A T E) (he : (e:ℝ) ≤ T) (hm : m ≤ 2*χ)
    (hh : 0 < h) (h' : e ≤ 12*h) (l ε : ℕ) :
    TableBound m h l (table h ε E) (10*(χ:ℝ)*A) := by
  intro k _
  let r := width h (k+1)
  have hr : 0 < r := hh.trans_le (width_pos hh (k+1))
  have h1 := hs r (m/r) 0 hr ((Nat.div_mul_le_self _ _).trans hm) (by simpa using he)
  have h2 : r * ∑ j ∈ range (m/r), table h ε E (k,j) ≤ 10*χ*A + 24*h*r := by
    refine le_trans (Nat.mul_le_mul_left r (sum_le_sum ?_)) (h1.trans ?_)
    · intro j _
      unfold table Node.left Node.right
      simp only [Nat.sub_zero,add_mul,one_mul]
      exact min_le_right _ _
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hx : (r:ℝ) * (∑ j ∈ range (m/r), (table h ε E (k,j):ℝ)) ≤
      10*χ*(A:ℝ)+24*h*r := by exact_mod_cast h2
  change _ ≤ 10*χ*(A:ℝ)/(r:ℝ) + _
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  unfold r at *
  linarith

theorem table_uniform (hh : 0 < h) (m l ε : ℕ) :
    TableBound m h l (fun _ => ε) ((m:ℝ)*ε) := by
  intro k _
  rw [sum_const,nsmul_eq_mul,card_range]
  have hr := hh.trans_le (width_pos hh (k+1))
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact_mod_cast Nat.mul_le_mul_right ε (Nat.div_mul_le_self m (width h (k+1)))

end ES
