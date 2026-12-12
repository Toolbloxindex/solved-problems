module

public import UnionClosed040111.Local
public import UnionClosed040111.Gain
public import UnionClosed040111.GridLaw

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma joint_ac (X : Dist α) (p q : α → Dist β) (h : ∀ a, AbsCont (p a) (q a)) :
    AbsCont (Dist.jointOfCond X p) (Dist.jointOfCond X q) := by
  rintro ⟨b,a⟩ hh
  change 0 < X.p a*(p a).p b at hh
  exact mul_pos (pos_of_mul_pos_left hh ((p a).nonneg _))
    (h a b (pos_of_mul_pos_right hh (X.nonneg _)))

lemma joint_kl (X : Dist α) (p q : α → Dist β) (h : ∀ a, AbsCont (p a) (q a)) :
    kl (Dist.jointOfCond X p) (Dist.jointOfCond X q) = avg X (fun a => kl (p a) (q a)) := by
  have he : kl X X = 0 := by
    rw [kl,← avg_const X 0]
    exact avg_congr _ fun i hi => by rw [div_self hi.ne',log_one]
  rw [kl_chain (joint_ac X p q h),Dist.jointOfCond_snd,Dist.jointOfCond_snd,he,zero_add]
  apply avg_congr
  intro i hi
  rw [Dist.jointOfCond_condFst_of_pos X p hi,Dist.jointOfCond_condFst_of_pos X q hi]

lemma div_decomp (X : Dist (β × α)) (q : α → Dist β)
    (h : ∀ a, 0 < X.snd.p a → AbsCont (X.condFst a) (q a)) :
    avg X.snd (fun a => kl (X.condFst a) (q a)) =
      entropy X.snd - entropy X - avg X (fun p => log ((q p.2).p p.1)) := by
  rw [entropy_chain X,avg_cond X]
  rw [show ∀ x y z : ℝ, x-(x+y)-z = -1*y-z by intros; ring,
    ← avg_mul,← avg_sub]
  apply avg_congr
  intro a ha
  rw [kl_eq (h a ha),neg_one_mul]

lemma avg_joint_map (X : Dist α) (Y : α → Dist β) (f : α → β → γ) :
    (Dist.jointOfCond X Y).map (fun p => f p.2 p.1) =
      Dist.mix X (fun i => (Y i).map (f i)) := by
  apply avg_ext
  intro g
  rw [avg_map,avg_mix,avg_joint]
  simp only [avg_map]

lemma reorder (X : Dist α) (Y : Dist β) (p : α → β → Dist γ) :
    (Dist.jointOfCond X (fun a => Dist.jointOfCond Y (p a))).map
      (fun z => ((z.1.1,z.2),z.1.2)) =
      Dist.jointOfCond Y (fun b => Dist.jointOfCond X (fun a => p a b)) := by
  apply avg_ext
  intro g
  rw [avg_map]
  simp only [avg_joint]
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

lemma transpose_prod (X : Dist α) (Y : Dist β) (p : α → Dist γ) (q : β → Dist δ) :
    ((Dist.jointOfCond X p).prod (Dist.jointOfCond Y q)).map
      (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))) =
      Dist.jointOfCond (X.prod Y) (fun u => (p u.1).prod (q u.2)) := by
  apply avg_ext
  intro g
  rw [avg_map]
  simp only [avg_prod,avg_joint]
  apply avg_congr
  intro a _
  let f := fun z : β × γ => avg (q z.1) (fun d => g ((z.2,d),(a,z.1)))
  exact (avg_prod_rev Y (p a) f).symm.trans (avg_prod Y (p a) f)

abbrev One (R : Type*) := (R × Bool) × Bool
abbrev Both (R : Type*) := One (R × R)

def leftObs {R : Type*} (p : Both R) : One R := ((p.1.1.1,p.1.2),p.2)
def rightObs {R : Type*} (p : Both R) : One R := ((p.1.1.2,p.1.2),p.2)

variable {T R : Type*} [Fintype R]

def oneSite (event : T → Dist Bool) (p : T → Bool → Bool → Dist R) (t : T) : Dist (One R) :=
  Dist.jointOfCond (event t) fun a => Dist.jointOfCond labels (p t a)

def tensor (q : T → Bool → Bool → Dist R) (v : T × T) (a : Bool) :=
  Dist.jointOfCond labels fun l => (q v.1 a l).prod (q v.2 a l)

def logOne (q : T → Bool → Bool → Dist R) (t : T) (s : One R) :=
  log ((Dist.jointOfCond labels (q t s.2)).p s.1)

def logLabel (s : One R) := log (labels.p s.1.2)

lemma log_one_avg (event : T → Dist Bool) (p q : T → Bool → Bool → Dist R)
    (h : ∀ t a l, AbsCont (p t a l) (q t a l)) (t : T) :
    avg (oneSite event p t) (logOne q t) =
      entropy (event t) - entropy (oneSite event p t) -
        kl (oneSite event p t) (oneSite event q t) := by
  have hc := div_decomp (oneSite event p t) (fun a => Dist.jointOfCond labels (q t a))
    (by
      unfold oneSite
      rw [Dist.jointOfCond_snd]
      intro a ha
      rw [Dist.jointOfCond_condFst_of_pos _ _ ha]
      exact joint_ac labels _ _ (h t a))
  have hk := joint_kl (event t) _ _ (fun a => joint_ac labels _ _ (h t a))
  have h1 : (oneSite event p t).snd = event t := Dist.jointOfCond_snd _ _
  rw [h1] at hc
  have he : avg (event t) (fun a =>
      kl ((oneSite event p t).condFst a) (Dist.jointOfCond labels (q t a))) =
      kl (oneSite event p t) (oneSite event q t) := by
    unfold oneSite
    rw [hk]
    apply avg_congr
    intro a ha
    rw [Dist.jointOfCond_condFst_of_pos _ _ ha]
  rw [he] at hc
  unfold logOne
  linarith

lemma log_label_avg (event : T → Dist Bool) (p : T → Bool → Bool → Dist R) (t : T) :
    avg (oneSite event p t) logLabel = -entropy labels := by
  simp only [oneSite,logLabel,avg_joint,avg_const,entropy_eq,neg_neg]

end
end UnionClosed040111
