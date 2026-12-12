module

public import PFRLogM.Inverse.Twist
public import PFRLogM.Inverse.Symmetry

@[expose] public section

/-!
The derivative of the quadratic phase gives the symmetric part of the linear
map. On each translate of the radical the remaining skew term is a fixed
character. Averaging over translates lets us use one such character throughout.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def quadPart (M : MatrixMap p n) (x : V p n) := dot (M x) x / 2

def chirp (f : V p n → ℂ) (M : MatrixMap p n) (x : V p n) := f x * expc (quadPart M x)

def offset (M : MatrixMap p n) (w z x : V p n) := expc (dot w x - skew M x z / 2)

theorem half_expand (hp : 3 ≤ p) (M : MatrixMap p n) (w z h x : V p n)
    (hs : ∀ x, skew M x (h-z) = 0) :
    quadPart M (x+h) + -quadPart M x + (dot w x - skew M x z / 2)
      = dot (M h+w) x + quadPart M h := by
  have he : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hx := hs x
  rw [skew_sub,sub_eq_zero] at hx
  rw [← hx]
  simp only [quadPart,map_add,dot_add,dot_add',skew]
  field_simp
  ring

theorem twist_rad (hp : 3 ≤ p) (f : V p n → ℂ) (M : MatrixMap p n) (w z h : V p n) :
    rad M (h-z) * bias f h (M h+w) ≤ twist (chirp f M) (offset M w z) h := by
  unfold rad
  split
  · rename_i hs
    have he (x : V p n) : deriv (chirp f M) h x * offset M w z x =
        deriv f h x * χ (M h+w) x * expc (quadPart M h) := by
      simp only [deriv,chirp,offset,map_mul,expc_conj,χ]
      conv_rhs => rw [mul_assoc,← expc_add,← half_expand hp M w z h x hs,expc_add,expc_add]
      ring
    simp only [one_mul,twist,he,← Finset.expect_mul,norm_mul,norm_expc,mul_one,bias,ft,le_refl]
  · rw [zero_mul]
    exact sq_nonneg _

theorem phase_sq (hp : 3 ≤ p) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (M : MatrixMap p n)
    (w : V p n) : ∃ u, (linearMean f M w)^3 ≤ ‖ft (chirp f M) u‖^2 := by
  have hn : 0 ≤ linearMean f M w := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have he : (linearMean f M w)^3 ≤
      𝔼 z, 𝔼 h, rad M (h-z) * bias f h (M h+w) := by
    rw [Finset.expect_comm,pow_succ]
    refine (mul_le_mul_of_nonneg_right (symmetry hf M w) hn).trans ?_
    rw [linearMean,Finset.mul_expect]
    apply Finset.expect_le_expect
    intro h _
    rw [← Finset.expect_mul]
    have he : 𝔼 z, rad M (h-z) = 𝔼 z, rad M z :=
      Fintype.expect_equiv (Equiv.subLeft h) _ _ (fun _ => rfl)
    rw [he]
  obtain ⟨z,_,hz⟩ := Finset.exists_le_of_le_expect univ_nonempty he
  have hg (x : V p n) : ‖chirp f M x‖ ≤ 1 := by simpa [chirp] using hf x
  have ho (x y : V p n) : offset M w z (x+y) = offset M w z x * offset M w z y := by
    rw [offset,offset,offset,← expc_add,dot_add',skew_add]
    congr 1
    ring
  obtain ⟨u,hu⟩ := twist_bound hg _ ho (fun _ => norm_expc _)
  exact ⟨u,hz.trans ((Finset.expect_le_expect fun h _ => twist_rad hp f M w z h).trans hu)⟩

end
end PFRLogM.Inverse
