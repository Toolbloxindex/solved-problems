module

public import UnionClosed040111.Tensor

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {T R J : Type*} [Fintype T] [Fintype R] [Fintype J]

structure Matched (X : Dist T) (E : T → Dist Bool) (p : T → Bool → Bool → Dist R)
    (V : Dist (T × T)) (Z : T × T → Dist (Both R)) : Prop where
  left : (Dist.jointOfCond V Z).map (fun z => (leftObs z.1,z.2.1)) =
    Dist.jointOfCond X (oneSite E p)
  right : (Dist.jointOfCond V Z).map (fun z => (rightObs z.1,z.2.2)) =
    Dist.jointOfCond X (oneSite E p)

namespace Matched
variable {X : Dist T} {E : T → Dist Bool} {p : T → Bool → Bool → Dist R}
    {V : Dist (T × T)} {Z : T × T → Dist (Both R)}

lemma supports (h : Matched X E p V Z) {q : T → Bool → Bool → Dist R}
    (hac : ∀ t a l, AbsCont (p t a l) (q t a l)) (v : T × T) (hv : 0 < V.p v)
    (z : Both R) (hz : 0 < (Z v).p z) :
    0 < labels.p z.1.2 ∧ 0 < (q v.1 z.2 z.1.2).p z.1.1.1 ∧
      0 < (q v.2 z.2 z.1.2).p z.1.1.2 := by
  have hh : 0 < (Dist.jointOfCond V Z).p (z,v) := mul_pos hv hz
  have h1 := map_pos_at _ (fun z => (leftObs z.1,z.2.1)) _ hh
  have h2 := map_pos_at _ (fun z => (rightObs z.1,z.2.2)) _ hh
  rw [h.left] at h1
  rw [h.right] at h2
  have hs (t) (s : One R) (hp : 0 < (Dist.jointOfCond X (oneSite E p)).p (s,t)) :
      0 < labels.p s.1.2 ∧ 0 < (q t s.2 s.1.2).p s.1.1 := by
    have hu : 0 < (oneSite E p t).p s := pos_of_mul_pos_right hp (X.nonneg t)
    have hl : 0 < labels.p s.1.2 * (p t s.2 s.1.2).p s.1.1 :=
      pos_of_mul_pos_right hu ((E t).nonneg s.2)
    exact ⟨pos_of_mul_pos_left hl ((p t s.2 s.1.2).nonneg _),
      hac _ _ _ _ (pos_of_mul_pos_right hl (labels.nonneg _))⟩
  exact ⟨(hs _ _ h1).1,(hs _ _ h1).2,(hs _ _ h2).2⟩

lemma ac (h : Matched X E p V Z) {q : T → Bool → Bool → Dist R}
    (hac : ∀ t a l, AbsCont (p t a l) (q t a l)) (v : T × T) (hv : 0 < V.p v)
    (a : Bool) (ha : 0 < (Z v).snd.p a) :
    AbsCont ((Z v).condFst a) (tensor q v a) := by
  intro s hs
  have hp := mul_pos ha hs
  rw [Dist.mul_condFst_p] at hp
  have hh := h.supports hac v hv _ hp
  exact mul_pos hh.1 (mul_pos hh.2.1 hh.2.2)

lemma expand (h : Matched X E p V Z) {q : T → Bool → Bool → Dist R}
    (hac : ∀ t a l, AbsCont (p t a l) (q t a l)) (v : T × T) (hv : 0 < V.p v)
    (z : Both R) (hz : 0 < (Z v).p z) :
    log ((tensor q v z.2).p z.1) = logOne q v.1 (leftObs z) +
      logOne q v.2 (rightObs z) - logLabel (leftObs z) := by
  obtain ⟨hl,ha,hb⟩ := h.supports hac v hv z hz
  simp only [tensor,Dist.jointOfCond,Dist.prod,logOne,logLabel,leftObs,rightObs]
  rw [log_mul hl.ne' (mul_pos ha hb).ne',log_mul ha.ne' hb.ne',log_mul hl.ne' ha.ne',
    log_mul hl.ne' hb.ne']
  ring

def penalty (q : T → Bool → Bool → Dist R) (Z : T × T → Dist (Both R)) (v : T × T) :=
  avg (Z v).snd (fun a => kl ((Z v).condFst a) (tensor q v a))

lemma cross (h : Matched X E p V Z) {q : T → Bool → Bool → Dist R}
    (hac : ∀ t a l, AbsCont (p t a l) (q t a l)) :
    avg V (fun v => avg (Z v) (fun z => log ((tensor q v z.2).p z.1))) =
      2 * avg X (fun t => entropy (E t) - entropy (oneSite E p t) -
        kl (oneSite E p t) (oneSite E q t)) + entropy labels := by
  let G := fun z : One R × T => logOne q z.2 z.1
  let L := fun z : One R × T => logLabel z.1
  let A := Dist.jointOfCond V Z
  let B := Dist.jointOfCond X (oneSite E p)
  let f := fun z : Both R × T × T => (leftObs z.1,z.2.1)
  let g := fun z : Both R × T × T => (rightObs z.1,z.2.2)
  calc
    _ = avg A (fun z => G (f z) + G (g z) - L (f z)) := by
      rw [avg_joint]
      exact avg_congr _ fun v hv => avg_congr _ fun z hz => h.expand hac v hv z hz
    _ = avg B G + avg B G - avg B L := by
      have h1 : A.map f = B := h.left
      have h2 : A.map g = B := h.right
      rw [avg_sub,avg_add,← avg_map A f G,← avg_map A g G,← avg_map A f L,h1,h2]
    _ = _ := by
      unfold B G L
      simp only [avg_joint,log_one_avg E p q hac,log_label_avg,avg_const]
      ring

theorem accounting (h : Matched X E p V Z) {q : T → Bool → Bool → Dist R}
    (hac : ∀ t a l, AbsCont (p t a l) (q t a l)) :
    avg V (penalty q Z) =
      avg V (fun v => entropy (Z v).snd) - avg V (fun v => entropy (Z v)) -
      (2*(avg X (fun t => entropy (E t)) - avg X (fun t => entropy (oneSite E p t)) -
        avg X (fun t => kl (oneSite E p t) (oneSite E q t))) + entropy labels) := by
  have hh := h.cross hac
  rw [avg_sub X,avg_sub X] at hh
  rw [← hh,← avg_sub,← avg_sub]
  exact avg_congr _ fun v hv => div_decomp (Z v) (tensor q v) (h.ac hac v hv)

theorem site_cost (h : Matched X E p V Z) {q : T → Bool → Bool → Dist R}
    (hac : ∀ t a l, AbsCont (p t a l) (q t a l))
    (F : (R × R) × Bool → Outcome × J) (B : J → ℝ)
    (hp : ∀ v b, 0 < ((tensor q v true).map F).snd.p b → ∀ r,
      AbsCont r (((tensor q v true).map F).condFst b) → ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      post t r (((tensor q v true).map F).condFst b) (B b)) :
    6 * avg X (fun t => entropy (E t)) -
        6 * avg X (fun t => kl (oneSite E p t) (oneSite E q t)) +
        4 * avg (Dist.jointOfCond V Z) (fun z => reward F B z.1) ≤
      3 * (2 * avg X (fun t => entropy (oneSite E p t)) -
        avg V (fun v => entropy (Z v)) - entropy labels) +
      ∑ j, avg V (fun v => entropy ((Z v).map (omitBit F j))) := by
  have hh := avg_mono_supp V fun v hv =>
    local_posterior (Z v) (tensor q v) F B (h.ac hac v hv) (hp v)
  rw [avg_add,avg_mul,avg_mul,avg_add,avg_sum,avg_mul] at hh
  rw [avg_joint]
  have hc := h.accounting hac
  unfold penalty at hc
  linarith only [hh,hc]

end Matched
end
end UnionClosed040111
