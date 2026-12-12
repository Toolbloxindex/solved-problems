module

public import UnionClosed040111.Forecast

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

lemma conditional_marginal {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (X : Dist α) (f : α → β) (g : α → γ) :
    conditional X f g ≤ entropy (X.map f) := by
  have hh := H_cond_le (X.map (fun x => (f x,g x)))
  rw [← Dist.map_fst_eq_fst,Dist.map_comp] at hh
  exact mul_le_mul_of_nonneg_right hh (log_nonneg (by norm_num))

namespace Choice
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {e : ι ≃ Fin n} {X : Dist (Word ι)} (C : Choice e X)

def words (u : C.All) : Pair ι :=
  (fun i => (decode (u i)).1,fun i => (decode (u i)).2)

def lab (u : C.All) : Word ι := fun i => (u i).1.2

def common (u : C.All) : Pair ι := (join (C.words u),C.lab u)

lemma presence (u : C.All) (i : ι) : (C.common u).1 i = (u i).2 :=
  decode_join (u i)

def M := C.root.fst
def mu := C.M.map (fun u => (C.words u,C.lab u))
def W := C.M.map (fun u => (u,C.common u))
def R := C.W.condIndepCopy

lemma reconstruct (z : C.All × Pair ι) (hz : 0 < C.root.p z) : C.words z.1 = z.2 := by
  have hh (i : ι) : decode (z.1 i) = bits i z.2 := by
    have hp := map_pos_at C.root (fun p => (p.1 i,inputAt e i p.2)) z hz
    rw [C.root_law.2.1 i,prior] at hp
    obtain ⟨p,_,he⟩ := map_preimage_pos _ _ _ hp
    have h1 : p.1 = z.1 i := congrArg Prod.fst he
    rw [← h1]
    exact congrArg (fun t => t.2.1) he
  exact Prod.ext (funext fun i => congrArg Prod.fst (hh i))
    (funext fun i => congrArg Prod.snd (hh i))

theorem input_marginal : C.mu.fst = X.prod X := by
  rw [mu,← Dist.map_fst_eq_fst,Dist.map_comp,M,← Dist.map_fst_eq_fst,Dist.map_comp,
    ← C.root_law.1,← Dist.map_snd_eq_snd]
  exact Dist.map_congr_on_supp C.reconstruct

theorem shared_law : C.W.map (fun p => (C.words p.1,p.2)) = shared C.mu := by
  rw [W,Dist.map_comp,shared,mu,Dist.map_comp]
  rfl

theorem single_entropy : entropy C.W =
    ∑ i, avg ((phase e X i).snd.prod (phase e X i).snd) (fun t => entropy (C.Y i t)) := by
  rw [W,entropy_map_eq _ _ Prod.fst (fun _ _ => rfl),M,← Dist.map_fst_eq_fst,
    entropy_map_eq _ _ (fun u => (u,C.words u)) (fun a ha => Prod.ext rfl (C.reconstruct a ha)),
    C.root_law.2.2]

lemma single_law (i : ι) :
    C.M.map (fun u => (u i,history e i (C.words u))) = C.single i := by
  have h := congrArg (fun Z : Dist (C.S i × (Bool × Bool) × Pair ι) =>
    Z.map (fun p => (p.1,p.2.2))) (C.root_law.2.1 i)
  rw [Dist.map_comp,prior,Dist.map_comp] at h
  have hh : C.root.map (fun p => (p.1 i,history e i p.2)) = C.single i := by
    exact h.trans (Dist.map_id _)
  rw [M,← Dist.map_fst_eq_fst,Dist.map_comp,← hh]
  apply Dist.map_congr_on_supp
  intro p hp
  change (p.1 i,history e i (C.words p.1)) = _
  rw [C.reconstruct p hp]

lemma label_law (i : ι) : C.M.map (fun u => C.lab u i) = labels := by
  have hh := congrArg (fun Z : Dist (C.S i × Pair ι) => Z.map (fun z => z.1.1.2))
    (C.single_law i)
  rw [Dist.map_comp] at hh
  refine hh.trans ?_
  apply avg_ext
  intro f
  rw [avg_map,single,avg_joint]
  have h (t) : avg (C.Y i t) (fun s => f s.1.2) = avg labels f := by
    rw [← avg_map (C.Y i t) (fun s => s.1.2) f,(C.ok i).2.1 t]
  simp only [h,avg_const]

theorem label_entropy : entropy C.W.snd.snd ≤ ∑ _i : ι, entropy labels := by
  have hh : C.W.snd.snd = C.M.map C.lab := by
    simp only [W,← Dist.map_snd_eq_snd,Dist.map_comp]
    rfl
  rw [hh,word_chain C.M e false C.lab]
  apply sum_le_sum
  intro i _
  exact (conditional_marginal _ _ _).trans_eq (congrArg entropy (C.label_law i))

end Choice
end
end UnionClosed040111
