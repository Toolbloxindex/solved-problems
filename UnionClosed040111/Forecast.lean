module

public import UnionClosed040111.Site

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β : Type} [Fintype α] [Fintype β]

lemma entropy_prod (D : Dist α) (E : Dist β) :
    entropy (D.prod E) = entropy D + entropy E := by
  rw [entropy,H_prod,add_mul]; rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def phase (e : ι ≃ Fin n) (X : Dist (Word ι)) (i : ι) :=
  X.map (fun x => (x i,past e false i x))

def history (e : ι ≃ Fin n) (i : ι) (p : Pair ι) : Pair ι :=
  (past e false i p.1,past e false i p.2)

def bits (i : ι) (p : Pair ι) := (p.1 i,p.2 i)
def inputAt (e : ι ≃ Fin n) (i : ι) (p : Pair ι) := (bits i p,history e i p)

lemma forecasts_mean (e : ι ≃ Fin n) (X : Dist (Word ι)) (i : ι) :
    avg (phase e X i).snd (fun a => ((phase e X i).condFst a).p false) =
      (X.map (fun x => x i)).p false := by
  rw [avg,Dist.sum_condFst_p,← Dist.map_fst_eq_fst,phase,Dist.map_comp]
  rfl

lemma forecasts_entropy (e : ι ≃ Fin n) (X : Dist (Word ι)) :
    entropy X = ∑ i, siteEntropy (phase e X i).snd (phase e X i).condFst := by
  have hh := word_chain X e false id
  rw [Dist.map_id] at hh
  rw [hh]
  apply sum_congr rfl
  intro i _
  rw [conditional_avg,siteEntropy,← Dist.map_snd_eq_snd,phase,Dist.map_comp]
  rfl

def rearrange (p : (Bool × Word ι) × (Bool × Word ι)) :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

lemma input_prod (e : ι ≃ Fin n) (X : Dist (Word ι)) (i : ι) :
    (X.prod X).map (inputAt e i) = ((phase e X i).prod (phase e X i)).map rearrange := by
  rw [phase,← Dist.prod_map,Dist.map_comp]
  rfl

lemma input_law (e : ι ≃ Fin n) (X : Dist (Word ι)) (i : ι) :
    (X.prod X).map (inputAt e i) =
      Dist.jointOfCond ((phase e X i).snd.prod (phase e X i).snd)
        (fun t => ((phase e X i).condFst t.1).prod ((phase e X i).condFst t.2)) := by
  rw [input_prod,← transpose_prod _ _ (phase e X i).condFst (phase e X i).condFst,joint_cond]
  rfl

lemma input_entropy (e : ι ≃ Fin n) (X : Dist (Word ι)) (i : ι) :
    entropy ((X.prod X).map (inputAt e i)) =
      entropy ((phase e X i).snd.prod (phase e X i).snd) +
        2*siteEntropy (phase e X i).snd (phase e X i).condFst := by
  rw [input_prod,entropy_map_eq _ _ (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
    (fun _ _ => rfl),entropy_prod,entropy_prod,entropy_chain (phase e X i),siteEntropy]
  ring

structure Choice (e : ι ≃ Fin n) (X : Dist (Word ι)) where
  J : ι → Space
  Y : ∀ i, Pair ι → Dist (Stage (J i).carrier)
  ok : ∀ i, ValidSite (phase e X i).snd (phase e X i).condFst (Y i)

theorem choices (e : ι ≃ Fin n) (X : Dist (Word ι))
    (hm : ∀ i, 59889/100000 ≤ (X.map (fun x => x i)).p false) : Nonempty (Choice e X) := by
  have h (i) := choose_site (phase e X i).snd (phase e X i).condFst
    (by rw [forecasts_mean]; exact hm i)
  choose J Y hY using h
  exact ⟨⟨J,Y,hY⟩⟩

namespace Choice
variable {e : ι ≃ Fin n} {X : Dist (Word ι)} (C : Choice e X)

abbrev S (i : ι) := Stage (C.J i).carrier
abbrev B (i : ι) := Double (C.J i).carrier
abbrev All := ∀ i, C.S i

def D (i : ι) := (phase e X i).snd.prod (phase e X i).snd
def single (i : ι) : Dist (C.S i × Pair ι) := Dist.jointOfCond ((phase e X i).snd.prod
  (phase e X i).snd) (C.Y i)
def prior (i : ι) := (C.single i).map (fun z => (z.1,decode z.1,z.2))

lemma prior_snd (i : ι) : (C.prior i).snd = (X.prod X).map (inputAt e i) := by
  rw [prior,← Dist.map_snd_eq_snd,Dist.map_comp,input_law]
  change (C.single i).map (fun z => (decode z.1,z.2)) = _
  rw [single,map_joint_fibre]
  simp only [(C.ok i).1]

lemma prior_entropy (i : ι) :
    entropy (C.prior i) = entropy ((phase e X i).snd.prod (phase e X i).snd) +
      avg ((phase e X i).snd.prod (phase e X i).snd) (fun t => entropy (C.Y i t)) := by
  rw [prior,entropy_map_eq _ _ (fun z => (z.1,z.2.2)) (fun _ _ => rfl),single,entropy_joint]

def root : Dist (C.All × Pair ι) :=
  link (A := C.S) (X.prod X) (inputAt e) C.prior

theorem root_law :
    C.root.snd = X.prod X ∧
    (∀ i, C.root.map (fun p => (p.1 i,inputAt e i p.2)) = C.prior i) ∧
    entropy C.root = ∑ i, avg ((phase e X i).snd.prod (phase e X i).snd)
      (fun t => entropy (C.Y i t)) := by
  obtain ⟨h1,h2,h3⟩ := link_law (A := C.S) (X.prod X) (inputAt e) C.prior C.prior_snd
  refine ⟨h1,h2,?_⟩
  rw [root,h3,entropy_prod,forecasts_entropy e X]
  simp only [prior_entropy,input_entropy,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

end Choice
end
end UnionClosed040111
