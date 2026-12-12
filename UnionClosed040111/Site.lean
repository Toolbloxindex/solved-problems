module

public import UnionClosed040111.Rounded
public import UnionClosed040111.Dependent

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ J : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype J]

abbrev Stage (J : Type) := One (Record J)
abbrev Double (J : Type) := Both (Record J)

def siteEntropy (D : Dist α) (p : α → Dist Bool) := avg D (fun i => entropy (p i))

def Conditioned (Z : Dist (α × β)) (f : α → γ) :=
  avg Z.snd (fun b => entropy ((Z.condFst b).map f))

lemma conditioned_eq (Z : Dist (α × β)) (f : α → γ) :
    Conditioned Z f = entropy (Z.map (fun p => (f p.1,p.2))) - entropy Z.snd := by
  rw [entropy_chain (Z.map _)]
  have he : (Z.map (fun p => (f p.1,p.2))).snd = Z.snd := by
    rw [← Dist.map_snd_eq_snd,Dist.map_comp,← Dist.map_snd_eq_snd Z]
    rfl
  simp only [he,Dist.condFst_map_left,Conditioned]
  ring

lemma conditioned_id (Z : Dist (α × β)) :
    Conditioned Z id = entropy Z - entropy Z.snd := by
  rw [conditioned_eq]
  have h : (fun p : α × β => (id p.1,p.2)) = id := rfl
  rw [h,Dist.map_id]

def charge (b : J → J → ℝ) (z : Double J) :=
  if z.2 then b z.1.1.1.2 z.1.1.2.2 else 0

def SiteBound (D : Dist α) (p : α → Dist Bool) (Y : α × α → Dist (Stage J)) : Prop :=
  ∀ (Z : Dist (Double J × ((α × α) × (α × α)))),
    Z.map (fun z => (leftObs z.1,z.2.1)) = Dist.jointOfCond (D.prod D) Y →
    Z.map (fun z => (rightObs z.1,z.2.2)) = Dist.jointOfCond (D.prod D) Y →
    ∀ (γ : Type) [Fintype γ] (μ : Dist (J × γ)) (w : γ → ℝ), (∀ c, 0 ≤ w c) →
    (∀ b : J → J → ℝ, avg μ.condIndepCopy (fun z => w z.2*b z.1.1 z.1.2) =
      avg Z (fun z => charge b z.1)) →
    7*(1+1/10000000)*siteEntropy D p ≤
      3*(2*avg (D.prod D) (fun t => entropy (Y t))-Conditioned Z id-entropy labels) +
        ∑ j : Fin 4, Conditioned Z (omitBit observe j)

def ValidSite (D : Dist α) (p : α → Dist Bool) (Y : α × α → Dist (Stage J)) :=
  (∀ t, (Y t).map decode = (p t.1).prod (p t.2)) ∧
  (∀ t, (Y t).map (fun c => c.1.2) = labels) ∧ SiteBound D p Y

lemma charge_left (Z : Dist (Double J × (β × β))) (D : Dist β) (Y : β → Dist (Stage J))
    (hl : Z.map (fun z => (leftObs z.1,z.2.1)) = Dist.jointOfCond D Y)
    (μ : Dist (J × γ)) (w : γ → ℝ)
    (hc : ∀ b : J → J → ℝ, avg μ.condIndepCopy (fun z => w z.2*b z.1.1 z.1.2) =
      avg Z (fun z => charge b z.1)) (a : J → ℝ) :
    avg μ (fun z => w z.2*a z.1) =
      avg D (fun t => avg (Y t) (fun s => if s.2 then a s.1.1.2 else 0)) := by
  let f := fun z : Stage J × β => if z.1.2 then a z.1.1.1.2 else 0
  rw [← Dist.condIndepCopy_map_fst μ,avg_map]
  refine (hc (fun j _ => a j)).trans ?_
  change avg Z (fun z => f (leftObs z.1,z.2.1)) = _
  rw [← avg_map Z (fun z => (leftObs z.1,z.2.1)) f,hl,avg_joint]

lemma siteEntropy_eq (D : Dist α) (p : α → Dist Bool) :
    siteEntropy D p = avg D (fun i => binEntropy ((p i).p false)) := by
  simp only [siteEntropy,entropy_bool,bool_complement,binEntropy_one_sub]

theorem qualify_site (D : Dist α) (p : α → Dist Bool) (r : α → Dist β)
    (x : β → ℝ) (P : Policy (β × β)) (u : ℝ)
    (hu : avg (D.prod D) (fun t => binEntropy ((p t.1).p false*(p t.2).p false)) = u)
    (hq : Qualifies.{0,0,0} D (fun a => (p a).p false) (siteEntropy D p) u r x P) :
    ValidSite D p (realSite (rounded r x hq.1) P) := by
  let X := rounded r x hq.1
  let Y := realSite X P
  refine ⟨one_copy r x hq.1 P hq.2.2.1 p hq.2.1,site_label X P,?_⟩
  intro Z h1 h2 γ _ μ w hw hc
  have hm : Matched (D.prod D) (event X) (channel X P false) Z.snd Z.condFst := by
    constructor
    · rw [joint_cond]
      exact h1
    · rw [joint_cond]
      exact h2
  have hμ (a : β × β → ℝ) : avg μ (fun z => w z.2*a z.1) =
      avg ((Dist.mix D r).prod (Dist.mix D r)) (fun j => (1-x j.1*x j.2)*a j) := by
    rw [charge_left Z (D.prod D) Y h1 μ w hc a,← presence_avg D r x hq.1]
    apply avg_congr
    intro t _
    have hh := avg_map (Y t) (fun c => (c.1.1.2,c.2))
      (fun z => if z.2 then a z.1 else 0)
    unfold Y at hh
    rw [site_joint] at hh
    exact hh.symm
  have hs := hq.2.2.2 γ μ w hw hμ
  have ha := channel_cost X P (D.prod D) Z.snd Z.condFst hm
  rw [joint_cond] at ha
  have he : avg (D.prod D) (fun t => entropy (event X t)) = u :=
    (event_entropy D _ r x hq.1 hq.2.1).trans hu
  have hd : avg (D.prod D) (fun t => avg (X t) (fun z => if z.2 then siteCost P z.1 else 0)) =
      avg ((Dist.mix D r).prod (Dist.mix D r)) (levelCost x P) :=
    presence_avg D r x hq.1 (siteCost P)
  have hb : siteBonus P μ w = avg Z (fun z =>
      reward observe (fun k : (β × β) × (β × β) => P.rate k.1 k.2) z.1) := hc P.rate
  rw [he,hd,← hb] at ha
  simp only [Conditioned,Dist.map_id]
  unfold X at ha
  linarith only [ha,hs]

structure Space where
  carrier : Type
  finite : Fintype carrier
attribute [instance] Space.finite

theorem choose_site (D : Dist α) (p : α → Dist Bool)
    (hm : 59889/100000 ≤ avg D (fun i => (p i).p false)) :
    ∃ (J : Space) (Y : α × α → Dist (Stage J.carrier)), ValidSite D p Y := by
  let f := fun i => (p i).p false
  let e := siteEntropy D p
  let u := avg (D.prod D) (fun t => binEntropy (f t.1*f t.2))
  have hf (i) : f i ∈ Set.Icc (0:ℝ) 1 := ⟨(p i).nonneg _,(p i).p_le_one _⟩
  have he : avg D (fun i => binEntropy (f i)) = e := (siteEntropy_eq D p).symm
  rcases le_total e (3/10000) with hl|hl
  · have hn : 0 ≤ e := he ▸ avg_positive D fun i => binEntropy_nonneg (hf i).1 (hf i).2
    obtain ⟨P,hP⟩ := low_strategy.{0,0} D f hf hn hl hm he (u := u) rfl
    exact ⟨⟨α × α,inferInstance⟩,_,qualify_site D p _ _ P u rfl hP⟩
  · have hu : e ≤ log 2 := by
      rw [← he,← avg_const D (log 2)]
      exact avg_mono _ fun _ => binEntropy_le_log_two
    obtain ⟨b,r,P,hP⟩ := high_strategy.{0,0} D f hf hl hu hm he (u := u) rfl
    exact ⟨⟨Nodes b,inferInstance⟩,_,qualify_site D p r _ P u rfl hP⟩

end
end UnionClosed040111
