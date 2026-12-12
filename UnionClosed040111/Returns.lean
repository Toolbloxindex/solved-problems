module

public import UnionClosed040111.Prefixes

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def selectBit (b : Bool) (x : Bool × Bool) := if b then x.1 else x.2

omit [Fintype ι] [DecidableEq ι] in
lemma arm_apply (b : Bool) (x : Pair ι) (i : ι) :
    arm b x i = selectBit b (bits i x) := by
  cases b <;> rfl

/-- State indices name the omitted member, while true in arm selects the first. -/
lemma omitted_pair {J : Type} (j : Fin 4) (s : Double J) :
    omitBit observe j s = !(selectBit (!(arms j).1) (decode (leftObs s)) ||
      selectBit (!(arms j).2) (decode (rightObs s))) := by
  rcases s with ⟨⟨⟨⟨_|(_|_),_⟩,⟨_|(_|_),_⟩⟩,_⟩,_|_⟩ <;> fin_cases j <;> rfl

def invert (w : Word ι) : Word ι := fun i => !(w i)

lemma invert_entropy (D : Dist (Word ι)) : entropy (D.map invert) = entropy D := by
  apply entropy_map_eq D invert invert
  intro w _
  funext i
  simp [invert]

def crossWord (a b : Bool) (v : Pair ι × Pair ι) := join (arm a v.1,arm b v.2)

omit [Fintype ι] [DecidableEq ι] in
lemma cross_history (e : ι ≃ Fin n) (i : ι) (a b : Bool) (p q : Pair ι) :
    past e false i (invert (crossWord a b (history e i p,history e i q))) =
      past e false i (invert (crossWord a b (p,q))) := by
  funext k
  by_cases hk : (e k).val < (e i).val
  · simp [past,mask,hk,invert,crossWord,join,arm_apply,bits,history]
  · simp [past,mask,hk]

lemma sum_arms (f : Bool → Bool → ℝ) :
    ∑ j : Fin 4, f (!(arms j).1) (!(arms j).2) = ∑ a : Bool, ∑ b : Bool, f a b := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fintype.sum_bool]
  change f false false + (f false true + (f true false + f true true)) =
    f true true + f true false + (f false true + f false false)
  ring

namespace Choice
variable {e : ι ≃ Fin n} {X : Dist (Word ι)} (C : Choice e X)

def ret (a b : Bool) (z : C.Samples) := crossWord a b (C.words z.1.1,C.words z.1.2)
def out (j : Fin 4) (z : C.Samples) : Word ι := fun i => omitBit observe j (C.fuse z i)

lemma out_eq (j : Fin 4) (z : C.Samples) (hz : 0 < C.R.p z) :
    C.out j z = invert (C.ret (!(arms j).1) (!(arms j).2) z) := by
  funext i
  simp only [out,omitted_pair,C.right_eq z hz i,invert,ret,crossWord,join,arm_apply]
  rfl

lemma out_entropy (j : Fin 4) :
    entropy (C.R.map (C.out j)) =
      entropy (C.R.map (C.ret (!(arms j).1) (!(arms j).2))) := by
  rw [← invert_entropy (C.R.map (C.ret _ _)),Dist.map_comp]
  exact congrArg entropy (Dist.map_congr_on_supp (C.out_eq j))

lemma one_return (j : Fin 4) :
    ∑ i, Conditioned (C.Z i) (omitBit observe j) ≤ entropy (C.R.map (C.out j)) := by
  rw [word_chain C.R e false (C.out j)]
  apply sum_le_sum
  intro i _
  rw [Z,conditioned_map C.R (fun p => C.fuse p i) (C.V i)]
  apply conditional_le (fun v => past e false i (invert
    (crossWord (!(arms j).1) (!(arms j).2) v)))
  intro z hz
  rw [C.out_eq j z hz]
  exact cross_history e i _ _ _ _

theorem return_entropy :
    (∑ i, ∑ j : Fin 4, Conditioned (C.Z i) (omitBit observe j)) ≤
      ∑ a : Bool, ∑ b : Bool, entropy (C.R.map (C.ret a b)) := by
  rw [sum_comm,← sum_arms (fun a b => entropy (C.R.map (C.ret a b)))]
  exact sum_le_sum (fun j _ => (C.one_return j).trans_eq (C.out_entropy j))

end Choice
end
end UnionClosed040111
