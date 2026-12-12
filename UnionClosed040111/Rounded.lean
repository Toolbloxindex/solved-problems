module

public import UnionClosed040111.Channel

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β J : Type*} [Fintype α] [Fintype β] [Fintype J]

def memberLaw (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : Dist Bool :=
  coin (1-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

lemma member_false {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : (memberLaw x h).p false = x := by
  change 1-(1-x) = x
  ring

lemma by_false {A B : Dist Bool} (h : A.p false = B.p false) : A = B := by
  ext i
  cases i
  · exact h
  · rw [bool_complement,bool_complement] at h
    linarith

def stateBits : State → Bool × Bool
  | none => (true,true)
  | some true => (true,false)
  | some false => (false,true)

def decode {J : Type*} (p : One (Record J)) : Bool × Bool :=
  if p.2 then stateBits p.1.1.1 else (false,false)

lemma decode_join {J : Type*} (p : One (Record J)) :
    ((decode p).1 || (decode p).2) = p.2 := by
  rcases p with ⟨⟨⟨_|(_|_),_⟩,_⟩,_|_⟩ <;> rfl

lemma state_decode {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (p : Bool → Dist State) (hp : recovers x y p) (g : Bool × Bool → ℝ) :
    x*y*g (false,false) + (1-x*y)*avg (Dist.mix labels p) (fun s => g (stateBits s)) =
      avg ((memberLaw x hx).prod (memberLaw y hy)) g := by
  simp only [avg,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,Dist.prod_p,
    stateBits]
  have h1 := hp none
  have h2 := hp (some true)
  have h3 := hp (some false)
  simp only [stateProb] at h1 h2 h3
  simp only [memberLaw,coin,↓reduceIte,Bool.false_eq_true]
  linarith [congrArg (fun z : ℝ => z*g (true,true)) h1,
    congrArg (fun z : ℝ => z*g (true,false)) h2,congrArg (fun z : ℝ => z*g (false,true)) h3]

def flag (x : β → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (j : β × β) :=
  memberLaw (x j.1*x j.2) ⟨mul_nonneg (hx j.1).1 (hx j.2).1,
    (mul_le_of_le_one_left (hx j.2).1 (hx j.1).2).trans (hx j.2).2⟩

def rounded (r : α → Dist β) (x : β → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (t : α × α) : Dist ((β × β) × Bool) :=
  (Dist.jointOfCond ((r t.1).prod (r t.2)) (flag x hx)).swap

omit [Fintype α] in
lemma rounded_avg (r : α → Dist β) (x : β → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (t : α × α) (g : (β × β) × Bool → ℝ) :
    avg (rounded r x hx t) g =
      avg ((r t.1).prod (r t.2)) (fun j => avg (flag x hx j) (fun a => g (j,a))) := by
  rw [rounded,← Dist.map_swap_eq_swap,avg_map,avg_joint]
  rfl

lemma event_entropy (D : Dist α) (f : α → ℝ) (r : α → Dist β) (x : β → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hr : ∀ i, avg (r i) x = f i) :
    avg (D.prod D) (fun t => entropy (event (rounded r x hx) t)) =
      avg (D.prod D) (fun t => binEntropy (f t.1*f t.2)) := by
  apply avg_congr
  intro t _
  have he : event (rounded r x hx) t = Dist.mix ((r t.1).prod (r t.2)) (flag x hx) := by
    rw [← Dist.jointOfCond_fst]
    rfl
  have hh : (event (rounded r x hx) t).p false = f t.1*f t.2 := by
    rw [he,Dist.mix_p]
    simp [flag,memberLaw,coin]
    rw [← hr,← hr,← avg_separate]
    rfl
  rw [entropy_bool,← binEntropy_one_sub,← bool_complement,hh]

omit [Fintype α] in
lemma readout (X : α → Dist (J × Bool)) (P : Policy J) (t : α)
    (g : Bool × Bool → ℝ) :
    avg (realSite X P t) (fun z => g (decode z)) =
      avg (X t) (fun p => if p.2 then
        avg (Dist.mix labels (P.actual p.1)) (fun s => g (stateBits s)) else g (false,false)) := by
  rw [avg_cond (X t)]
  unfold realSite oneSite event
  rw [avg_joint]
  apply avg_congr
  intro a _
  cases a
  · simp only [decode,Bool.false_eq_true,↓reduceIte,avg_const]
  · simp only [avg_joint,decode,channel,Bool.false_and,Bool.false_eq_true,↓reduceIte,avg_mix]
    let F := fun z : Bool × J => avg (P.actual z.2 z.1) (fun s => g (stateBits s))
    exact (avg_prod labels ((X t).condFst true) F).symm.trans
      (avg_prod_rev labels ((X t).condFst true) F)

lemma mix_arms (X Y : Dist α) (p q : α → Dist Bool) (g : Bool × Bool → ℝ) :
    avg (X.prod Y) (fun t => avg ((p t.1).prod (q t.2)) g) =
      avg ((Dist.mix X p).prod (Dist.mix Y q)) g := by
  rw [avg_prod,avg_prod _ (Dist.mix Y q),avg_mix]
  apply avg_congr
  intro i _
  simp only [avg_prod,avg_mix]
  let F := fun z : α × Bool => avg (q z.1) (fun b => g (z.2,b))
  exact (avg_prod Y (p i) F).symm.trans (avg_prod_rev Y (p i) F)

omit [Fintype α] in
theorem one_copy (r : α → Dist β) (x : β → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (P : Policy (β × β)) (ha : ∀ j : β × β, recovers (x j.1) (x j.2) (P.actual j))
    (p : α → Dist Bool) (hr : ∀ i, avg (r i) x = (p i).p false) (t : α × α) :
    (realSite (rounded r x hx) P t).map decode = (p t.1).prod (p t.2) := by
  let d := fun k => memberLaw (x k) (hx k)
  have hh (i) : Dist.mix (r i) d = p i := by
    apply by_false
    rw [Dist.mix_p,← hr]
    simp only [d,member_false,avg]
  apply avg_ext
  intro g
  rw [avg_map,readout,rounded_avg,← hh t.1,← hh t.2,← mix_arms]
  apply avg_congr
  intro j _
  rw [avg,Fintype.sum_bool,add_comm]
  simp only [flag,memberLaw,coin,sub_sub_cancel,↓reduceIte,Bool.false_eq_true]
  exact state_decode (hx j.1) (hx j.2) (P.actual j) (ha j) g

lemma presence_avg (D : Dist α) (r : α → Dist β) (x : β → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (f : β × β → ℝ) :
    avg (D.prod D) (fun t => avg (rounded r x hx t) (fun z => if z.2 then f z.1 else 0)) =
      avg ((Dist.mix D r).prod (Dist.mix D r)) (fun z => (1-x z.1*x z.2)*f z) := by
  rw [mix_product]
  apply avg_congr
  intro t _
  rw [rounded_avg]
  apply avg_congr
  intro j _
  rw [avg,Fintype.sum_bool]
  simp [flag,memberLaw,coin]

end
end UnionClosed040111
