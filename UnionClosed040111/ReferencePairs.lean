module

public import UnionClosed040111.Exact
public import UnionClosed040111.Omissions

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 240000

def universal (y : Dist Outcome) (B : ℝ) :=
  ∀ r : Dist Outcome, AbsCont r y → ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → post t r y B

lemma universal_map {y : Dist Outcome} {B : ℝ} (h : universal y B) (e : Equiv.Perm (Fin 4)) :
    universal (y.map (Option.map e)) B := by
  intro r hr t ht
  have hh := hr.push (Option.map e.symm)
  have he : Option.map e.symm ∘ Option.map e = id := by
    funext x
    cases x <;> simp
  rw [Dist.map_comp,he,Dist.map_id] at hh
  have h' := post_perm e (h _ hh t ht)
  have he' : Option.map e ∘ Option.map e.symm = id := by
    funext x
    cases x <;> simp
  rwa [Dist.map_comp,he',Dist.map_id] at h'

namespace Cert

lemma common_le {p q : ℕ} (hp : Good p) (hq : Good q) :
    common p q*N^2 ≤ baseDen := by
  have h1 := Nat.mul_le_mul hp.1 hq.1
  have h2 := Nat.mul_le_mul hp.2.1 hq.2.1
  unfold baseDen common
  rw [show 5*N^4 = (4*(N*N)+N*N)*N^2 by ring, mul_assoc 4]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2)

def orientedNum (x : ℕ) (b : Bool) := if b then x else N-x

lemma oriented_eq {x : ℕ} (h : x ≤ N) (b : Bool) :
    (refCoin x h).p b = (orientedNum x b:ℝ)/N := by
  cases b
  · have hn := (Nat.cast_pos (α := ℝ)).mpr N_pos
    change 1-(x:ℝ)/N = (↑(N-x):ℝ)/N
    rw [Nat.cast_sub h,sub_div,div_self hn.ne']
  · rfl

lemma unit_mass {p q : ℕ} (hp : Good p) (hq : Good q) (i : Fin 4) :
    (outcomeLaw (reference p hp) (reference q hq)).p (some i) =
      (probs p q (some i):ℝ)/baseDen := by
  have he : probs p q (some i) = common p q * orientedNum (entry p 2) (arms i).1 *
      orientedNum (entry q 2) (arms i).2 := by fin_cases i <;> rfl
  rw [outcome_mass,avg,Fintype.sum_bool,he]
  simp only [reference,splitLaw,labels,coin,↓reduceIte,Bool.false_eq_true,oriented_eq,
    baseDen,common,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  change 4/5 * ((↑(entry p 0) / (N:ℝ) * _) * (↑(entry q 0) / (N:ℝ) * _)) +
    (1-4/5) * ((↑(entry p 1) / (N:ℝ) * _) * (↑(entry q 1) / (N:ℝ) * _)) = _
  ring


end Cert
end
end UnionClosed040111
