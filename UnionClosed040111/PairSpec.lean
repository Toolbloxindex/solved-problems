module

public import UnionClosed040111.ReferencePairs

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 130000
namespace Cert

lemma bot_mass {D n v a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hv : v*n^2 ≤ D) (hd : 0 < D)
    {y : Dist Outcome} (hy : ∀ i, y.p (some i) =
      (vec (v*a*b) (v*a*(n-b)) (v*(n-a)*b) (v*(n-a)*(n-b)) i:ℝ)/D) :
    y.p none = (↑(D-v*n^2):ℝ)/D := by
  have hh := y.sum_eq_one
  rw [Fintype.sum_option] at hh
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hh
  change y.p none + (y.p (some 0) + (y.p (some 1) +
    (y.p (some 2) + y.p (some 3)))) = 1 at hh
  simp only [hy] at hh
  change y.p none + ((↑(v*a*b):ℝ)/D + ((↑(v*a*(n-b)):ℝ)/D +
    ((↑(v*(n-a)*b):ℝ)/D + (↑(v*(n-a)*(n-b)):ℝ)/D))) = 1 at hh
  rw [Nat.cast_sub hv]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha,Nat.cast_sub hb] at hh ⊢
  field_simp at hh ⊢
  linarith

theorem normalized_pair {p q : ℕ} (hp : Good p) (hq : Good q) :
    Normalized (outcomeLaw (reference p hp) (reference q hq)) baseDen (probs p q) := by
  rintro (_|i)
  · have hd : 0 < baseDen := Nat.mul_pos (by decide : 0 < 5) (Nat.pow_pos N_pos)
    have hu := unit_mass hp hq
    simp only [probs,five] at hu ⊢
    have hh := bot_mass (D := baseDen) (n := N) (v := common p q)
      (y := outcomeLaw (reference p hp) (reference q hq)) hp.2.2 hq.2.2
      (common_le hp hq) hd hu
    exact hh
  · exact unit_mass hp hq i

lemma reference_post {b : Band} (h : Verified b) (i j : Fin b.refs)
    (hi : Good (refAt b i)) (hj : Good (refAt b j)) :
    universal (outcomeLaw (reference (refAt b i) hi) (reference (refAt b j) hj))
      (requested (refAt b i) (refAt b j)) := by
  rcases le_total i.val j.val with hle|hle
  · exact pair_posterior h i j hle j.isLt (outcomeLaw (reference _ hi) (reference _ hj)) (normalized_pair hi hj)
  · have hu : universal (outcomeLaw (reference (refAt b j) hj) (reference (refAt b i) hi))
        (requested (refAt b j) (refAt b i)) :=
      pair_posterior h j i hle i.isLt (outcomeLaw (reference _ hj) (reference _ hi)) (normalized_pair hj hi)
    have h' := universal_map hu (indexPerm (Equiv.refl _) (Equiv.refl _) true)
    have hr (p : Bool → Dist State) : relabel (Equiv.refl _) p = p := by
      funext a
      rw [relabel,show Option.map (Equiv.refl Bool) = id by funext x; cases x <;> rfl,Dist.map_id]
    rw [outcome_perm,ite_eq_left rfl,hr,hr] at h'
    rw [show requested (refAt b i) (refAt b j) = requested (refAt b j) (refAt b i) by
      unfold requested; ring]
    exact h'

end Cert
end
end UnionClosed040111
