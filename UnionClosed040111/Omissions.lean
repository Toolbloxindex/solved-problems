module

public import UnionClosed040111.Labels
public import UnionClosed040111.Posterior
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def arms : Fin 4 ≃ Bool × Bool where
  toFun i := match i.val with
    | 0 => (true,true)
    | 1 => (true,false)
    | 2 => (false,true)
    | _ => (false,false)
  invFun p := match p with
    | (true,true) => 0
    | (true,false) => 1
    | (false,true) => 2
    | (false,false) => 3
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨_|_,_|_⟩ <;> rfl

def omitIndex : State × State → Outcome
  | (some a,some b) => some (arms.symm (a,b))
  | _ => none

def outcomeLaw (p q : Bool → Dist State) :=
  Dist.mix labels fun b => ((p b).prod (q b)).map omitIndex

lemma omit_eq (s : State × State) (i : Fin 4) :
    omitIndex s = some i ↔ s = (some (arms i).1,some (arms i).2) := by
  rcases s with ⟨_|a,_|b⟩ <;> simp [omitIndex,Equiv.symm_apply_eq,Prod.ext_iff]

lemma outcome_mass (p q : Bool → Dist State) (i : Fin 4) :
    (outcomeLaw p q).p (some i) = avg labels (fun b =>
      (p b).p (some (arms i).1)*(q b).p (some (arms i).2)) := by
  classical
  rw [outcomeLaw,Dist.mix_p,avg]
  refine sum_congr rfl fun b _ => ?_
  rw [Dist.map_p,sum_filter]
  simp [omit_eq,Dist.prod_p]

lemma total_outcome (p q : Bool → Dist State) :
    total (outcomeLaw p q) = avg labels (fun b =>
      ((p b).p (some true)+(p b).p (some false))*((q b).p (some true)+(q b).p (some false))) := by
  simp only [total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,outcome_mass,← avg_add]
  apply avg_congr
  intro b _
  simp [arms]
  ring

lemma outcome_ext {p q : Dist Outcome} (h : ∀ i, p.p (some i) = q.p (some i)) : p = q := by
  ext i
  cases i with
  | none =>
    have hp := p.sum_eq_one
    have hq := q.sum_eq_one
    rw [Fintype.sum_option] at hp hq
    simp only [h] at hp
    linarith
  | some i => exact h i

def indexPerm (e f : Equiv.Perm Bool) (swap : Bool) : Equiv.Perm (Fin 4) :=
  (arms.trans ((e.prodCongr f).trans
    (if swap then Equiv.prodComm _ _ else Equiv.refl _))).trans arms.symm

def relabel (e : Equiv.Perm Bool) (p : Bool → Dist State) (b : Bool) :=
  (p b).map (Option.map e)

lemma option_inj {α : Type*} (e : Equiv.Perm α) :
    Function.Injective (Option.map e) := by
  rintro (_|a) (_|b) h <;> simp_all

lemma option_mass {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (X : Dist (Option α)) (i : α) : (X.map (Option.map e)).p (some (e i)) = X.p (some i) :=
  X.map_p_injective (option_inj e) (some i)

lemma outcome_perm (p q : Bool → Dist State) (e f : Equiv.Perm Bool) (swap : Bool) :
    (outcomeLaw p q).map (Option.map (indexPerm e f swap)) =
      if swap then outcomeLaw (relabel f q) (relabel e p)
      else outcomeLaw (relabel e p) (relabel f q) := by
  apply outcome_ext
  intro j
  obtain ⟨i,rfl⟩ := (indexPerm e f swap).surjective j
  rw [option_mass,outcome_mass]
  cases swap <;> simp only [Bool.false_eq_true,↓reduceIte,outcome_mass]
  · have he : arms (indexPerm e f false i) = (e (arms i).1,f (arms i).2) := by
      simp [indexPerm]; rfl
    simp only [he,relabel,option_mass]
  · have he : arms (indexPerm e f true i) = (f (arms i).2,e (arms i).1) := by
      simp [indexPerm]; rfl
    simp only [he,relabel,option_mass]
    apply avg_congr
    intro b _
    ring

lemma post_perm (e : Equiv.Perm (Fin 4)) {p q : Dist Outcome} {t B : ℝ} (h : post t p q B) :
    post t (p.map (Option.map e)) (q.map (Option.map e)) B := by
  have hh : kl (p.map (Option.map e)) (q.map (Option.map e)) = kl p q := by
    rw [kl,avg_map]
    simp only [Dist.map_p_injective _ (option_inj e)]
    rfl
  unfold post
  rw [hh,← Equiv.sum_comp e]
  simp only [option_mass]
  exact h

end
end UnionClosed040111
