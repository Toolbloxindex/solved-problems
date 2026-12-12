module

public import UnionClosed040111.Accounting
public import UnionClosed040111.LowStrategy

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {T J : Type*} [Fintype J]

abbrev Record (J : Type*) := State × J

def observe {J : Type*} (p : (Record J × Record J) × Bool) : Outcome × J × J :=
  (omitIndex (p.1.1.1,p.1.2.1),p.1.1.2,p.1.2.2)

def channel (X : T → Dist (J × Bool)) (P : Policy J) (tilt : Bool)
    (t : T) (a l : Bool) : Dist (Record J) :=
  Dist.jointOfCond ((X t).condFst a)
    (fun j => if tilt && a then P.target j l else P.actual j l)

lemma channel_ac (X : T → Dist (J × Bool)) (P : Policy J) (t : T) (a l : Bool) :
    AbsCont (channel X P false t a l) (channel X P true t a l) := by
  apply joint_ac
  intro j
  cases a
  · exact fun _ h => h
  · exact P.ac j l

lemma map_pair_channels (X Y : Dist J) (P : Policy J) (l : Bool) :
    ((Dist.jointOfCond X (fun j => P.target j l)).prod
      (Dist.jointOfCond Y (fun j => P.target j l))).map (fun p => observe (p,l)) =
      Dist.jointOfCond (X.prod Y) (fun u => ((P.target u.1 l).prod (P.target u.2 l)).map omitIndex) := by
  rw [← map_joint_fibre (X.prod Y) (fun u => (P.target u.1 l).prod (P.target u.2 l)) omitIndex,
    ← transpose_prod X Y (fun j => P.target j l) (fun j => P.target j l),Dist.map_comp]
  rfl

lemma tensor_projection (X : T → Dist (J × Bool)) (P : Policy J) (v : T × T) :
    (tensor (channel X P true) v true).map observe =
      Dist.jointOfCond (((X v.1).condFst true).prod ((X v.2).condFst true))
        (fun k => outcomeLaw (P.target k.1) (P.target k.2)) := by
  let x := (X v.1).condFst true
  let y := (X v.2).condFst true
  let g := fun k : J × J => fun l => ((P.target k.1 l).prod (P.target k.2 l)).map omitIndex
  have he (l) : ((channel X P true v.1 true l).prod
      (channel X P true v.2 true l)).map (fun p => observe (p,l)) =
      Dist.jointOfCond (x.prod y) (fun k => g k l) := map_pair_channels x y P l
  apply avg_ext
  intro f
  rw [avg_map,tensor,avg_joint,avg_joint]
  have h1 (l) : avg ((channel X P true v.1 true l).prod (channel X P true v.2 true l))
      (fun p => f (observe (p,l))) =
      avg (x.prod y) (fun k => avg (g k l) (fun o => f (o,k))) := by
    rw [← avg_map _ (fun p => observe (p,l)) f,he,avg_joint]
  simp only [h1,outcomeLaw,avg_mix]
  let F := fun z : Bool × J × J => avg (g z.2 z.1) (fun o => f (o,z.2))
  exact (avg_prod labels (x.prod y) F).symm.trans (avg_prod_rev labels (x.prod y) F)

lemma tensor_valid (X : T → Dist (J × Bool)) (P : Policy J)
    (v : T × T) (k : J × J)
    (h : 0 < ((tensor (channel X P true) v true).map observe).snd.p k) :
    universal (((tensor (channel X P true) v true).map observe).condFst k)
      (P.rate k.1 k.2) := by
  rw [tensor_projection,Dist.jointOfCond_snd] at h
  rw [tensor_projection,Dist.jointOfCond_condFst_of_pos _ _ h]
  exact P.valid _ _

def event (X : T → Dist (J × Bool)) (t : T) := (X t).snd

def realSite (X : T → Dist (J × Bool)) (P : Policy J) :=
  oneSite (event X) (channel X P false)

def siteCost (P : Policy J) (j : J) := avg labels fun l => kl (P.actual j l) (P.target j l)

lemma one_kl (X : T → Dist (J × Bool)) (P : Policy J) (t : T) :
    kl (realSite X P t) (oneSite (event X) (channel X P true) t) =
      avg (X t) (fun v => if v.2 then siteCost P v.1 else 0) := by
  have hh (a l : Bool) : kl (channel X P false t a l) (channel X P true t a l) =
      avg ((X t).condFst a)
        (fun j => if a then kl (P.actual j l) (P.target j l) else 0) := by
    cases a
    · simp only [Bool.false_eq_true,↓reduceIte,avg_const]
      change kl (channel X P false t false l) (channel X P false t false l) = 0
      rw [kl,← avg_const (channel X P false t false l) 0]
      exact avg_congr _ fun _ hi => by rw [div_self hi.ne',log_one]
    · exact joint_kl ((X t).condFst true) _ _ (fun j => P.ac j l)
  have hc := channel_ac X P t
  unfold realSite oneSite
  rw [joint_kl _ _ _ (fun a => joint_ac labels _ _ (hc a)),avg_cond (X t)]
  apply avg_congr
  intro a _
  rw [joint_kl _ _ _ (hc a)]
  simp only [hh]
  cases a
  · simp [avg_const]
  · let f := fun z : Bool × J => kl (P.actual z.2 z.1) (P.target z.2 z.1)
    exact (avg_prod labels ((X t).condFst true) f).symm.trans
      (avg_prod_rev labels ((X t).condFst true) f)

lemma site_label (X : T → Dist (J × Bool)) (P : Policy J) (t : T) :
    (realSite X P t).map (fun c => c.1.2) = labels := by
  apply avg_ext
  intro g
  simp only [avg_map,realSite,oneSite,avg_joint,avg_const]

lemma site_joint (X : T → Dist (J × Bool)) (P : Policy J) (t : T) :
    (realSite X P t).map (fun c => (c.1.1.2,c.2)) = X t := by
  apply avg_ext
  intro g
  rw [avg_map,avg_cond (X t)]
  simp only [realSite,oneSite,event,channel,avg_joint,avg_const]

lemma channel_cost [Fintype T] (X : T → Dist (J × Bool)) (P : Policy J)
    (D : Dist T) (V : Dist (T × T)) (Z : T × T → Dist (Both (Record J)))
    (h : Matched D (event X) (channel X P false) V Z) :
    6 * avg D (fun t => entropy (event X t)) -
      6 * avg D (fun t => avg (X t) (fun p => if p.2 then siteCost P p.1 else 0)) +
      4 * avg (Dist.jointOfCond V Z) (fun z =>
        reward observe (fun k : J × J => P.rate k.1 k.2) z.1) ≤
    3 * (2 * avg D (fun t => entropy (realSite X P t)) -
      avg V (fun v => entropy (Z v)) - entropy labels) +
      ∑ j, avg V (fun v => entropy ((Z v).map (omitBit observe j))) := by
  have hh := h.site_cost (channel_ac X P) observe (fun k : J × J => P.rate k.1 k.2)
    (fun v k hk => tensor_valid X P v k hk)
  simp only [← one_kl]
  exact hh

end
end UnionClosed040111
