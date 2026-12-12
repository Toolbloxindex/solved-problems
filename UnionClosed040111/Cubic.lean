module

public import UnionClosed040111.Posterior
public import UnionClosed040111.ExpBounds
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace UnionClosed040111.Cert
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def vec (a b c d : ℕ) (i : Fin 4) : ℕ := match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def five (z a b c d : ℕ) : Outcome → ℕ
  | none => z
  | some i => vec a b c d i

def Normalized (p : Dist Outcome) (d : ℕ) (m : Outcome → ℕ) :=
  ∀ j, p.p j = (m j : ℝ) / d

def oddsLaw (o r : ℕ) (h : 0 < o) : Dist Bool where
  p b := (if b then (o:ℝ) else r) / ↑(o+r)
  nonneg b := by split <;> positivity
  sum_eq_one := by
    have hp : (0:ℝ) < ↑(o+r) := by positivity
    rw [Fintype.sum_bool]
    change (o:ℝ)/↑(o+r) + (r:ℝ)/↑(o+r) = 1
    rw [← add_div,← Nat.cast_add,div_self hp.ne']

def model (o r s t u : ℕ) (h : 0 < o) :=
  ((oddsLaw o r h).prod (oddsLaw o s h)).prod ((oddsLaw o t h).prod (oddsLaw o u h))

def denom (o r s t u : ℕ) := (o+r)*(o+s)*(o+t)*(o+u)
def unitNum (o r s t u : ℕ) := vec (o^3*r) (o^3*s) (o^3*t) (o^3*u)

lemma model_masses (o r s t u : ℕ) (h : 0 < o) :
    let μ := (model o r s t u h).map outcome
    let d := denom o r s t u
    μ.p none = (↑(o^4) : ℝ) / d ∧
    ∀ j, μ.p (some (some j)) = (unitNum o r s t u j : ℝ) / d := by
  classical
  dsimp only
  constructor
  · rw [Dist.map_p,sum_filter]
    simp [Fintype.sum_prod_type, outcome, model,
      Dist.prod_p, oddsLaw, denom, div_mul_div_comm]
    ring
  · intro j
    fin_cases j <;>
      rw [Dist.map_p,sum_filter] <;>
      simp [Fintype.sum_prod_type, outcome, model,
        Dist.prod_p, oddsLaw, denom, unitNum, vec, div_mul_div_comm] <;> ring

def failNum (d q : ℕ) (m : Fin 4 → ℕ) := d-(q+m 0+m 1+m 2+m 3)
def miss (d q : ℕ) (m : Fin 4 → ℕ) (j : Fin 4) := d-(q+m j)
def weight (d q : ℕ) (m : Fin 4 → ℕ) (i : Outcome) :=
  ∏ j : Fin 4, if i = some j then q+m j else miss d q m j

def numAt (d q : ℕ) (m : Fin 4 → ℕ) : Outcome → ℕ
  | none => failNum d q m
  | some j => m j

structure Masses (μ : Dist Six) (d q : ℕ) (m : Fin 4 → ℕ) : Prop where
  hd : 0 < d
  hq : 0 < q
  sum_le : q+m 0+m 1+m 2+m 3 ≤ d
  gap : ∀ j, q + m j < d
  top : μ.p none = (q:ℝ)/d
  unit : ∀ j, μ.p (some (some j)) = (m j:ℝ)/d
  product_eq : (∏ j, (q + m j)) = d*q^3

namespace Masses
variable {μ : Dist Six} {d q : ℕ} {m : Fin 4 → ℕ}
lemma bit_eq (h : Masses μ d q m) (j : Fin 4) :
    bitMass μ j = (↑(q+m j):ℝ)/d := by
  rw [bitMass,bit_prob,h.top,h.unit,← add_div,Nat.cast_add]

lemma bit_range (h : Masses μ d q m) (j : Fin 4) :
    bitMass μ j ∈ Set.Ioo (0:ℝ) 1 := by
  rw [h.bit_eq]
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr h.hd
  exact ⟨div_pos (Nat.cast_pos.mpr (by have := h.hq; omega)) hp,
    (div_lt_one hp).mpr (by exact_mod_cast h.gap j)⟩

lemma product (h : Masses μ d q m) : gMass μ none = μ.p none^3 := by
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.hd.ne'
  change (∏ j, bitMass μ j) = _
  simp only [h.bit_eq, h.top, prod_div_distrib, ← Nat.cast_prod, h.product_eq,
    prod_const,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  field_simp

lemma bottom (h : Masses μ d q m) (i : Outcome) :
    μ.p (some i) = (numAt d q m i:ℝ)/d := by
  cases i with
  | some j => exact h.unit j
  | none =>
    have he := μ.sum_eq_one
    rw [Fintype.sum_option,Fintype.sum_option,h.top] at he
    simp only [h.unit, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at he
    change (q:ℝ)/d + (μ.p (some none) + ((m 0:ℝ)/d + ((m 1:ℝ)/d + ((m 2:ℝ)/d + (m 3:ℝ)/d)))) = 1 at he
    have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.hd.ne'
    change μ.p (some none) = (failNum d q m:ℝ)/d
    rw [failNum,Nat.cast_sub h.sum_le]
    push_cast
    field_simp at he ⊢
    linarith

lemma g_eq (h : Masses μ d q m) (i : Outcome) :
    gMass μ (some i) = (weight d q m i:ℝ)/(d:ℝ)^4 := by
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.hd.ne'
  have he (j : Fin 4) : (μ.map (bit j)).p (bit j (some i)) =
      (↑(if i = some j then q+m j else miss d q m j):ℝ)/d := by
    by_cases hj : i = some j
    · simp only [hj,bit,decide_true,↓reduceIte]
      exact h.bit_eq j
    · have hbit : bit j (some i) = false := by simp [bit,hj]
      rw [hbit, bool_complement, ite_eq_right hj,miss,Nat.cast_sub (h.gap j).le,sub_div,
        div_self hd]
      exact congrArg (fun z => 1-z) (h.bit_eq j)
  simp only [gMass,he,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,weight,
    Nat.cast_prod]

end Masses

theorem cube_scale (a E v d Y m g : ℕ) (b : ℝ) (hv : 0 < v) (hd : 0 < d)
    (hs : 0 < a) (he : a * exp (4*b) ≤ (E:ℝ))
    (hc : E*Y^3*g ≤ a*v^3*d*m^3) :
    exp (4*b)*((Y:ℝ)/v)^3*((g:ℝ)/(d:ℝ)^4) ≤ ((m:ℝ)/d)^3 := by
  have hp : (0:ℝ) < a := by positivity
  have hh : (E:ℝ)*(Y:ℝ)^3*g ≤ (a:ℝ)*(v:ℝ)^3*d*(m:ℝ)^3 := by exact_mod_cast hc
  field_simp
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (Y:ℝ)^3*g by positivity)]

theorem cubic_sound {e v z a b c d o r s t u : ℕ} (h : cubic e v z a b c d o r s t u = true)
    (hv : 0 < v) (y : Dist Outcome) (hy : Normalized y v (five z a b c d))
    (B : ℝ) (he : (S:ℝ)*exp (4*B) ≤ e)
    (x : Dist Outcome) (hac : AbsCont x y) (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    post τ x y B := by
  simp only [cubic,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.add_eq,Nat.mul_eq,
    Nat.pow_eq,Nat.sub_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ho,hp⟩,hw⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  let D := denom o r s t u
  let m := unitNum o r s t u
  let μ := (model o r s t u ho).map outcome
  have hd : 0 < D := by unfold D denom; positivity
  have gap (j : Fin 4) : o^4 + m j < D := by
    have hs : ∀ a b : ℕ, 0 < a*b ↔ 0 < a ∧ 0 < b :=
      fun _ _ => ⟨fun h => ⟨Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩,
        fun h => Nat.mul_pos h.1 h.2⟩
    rw [hs,hs,hs] at hw
    fin_cases j <;> unfold D m denom unitNum <;> simp [vec] <;> omega
  have hm : Masses μ D (o^4) m := by
    refine ⟨hd,by positivity,hp,gap,(model_masses _ _ _ _ _ ho).1,
      (model_masses _ _ _ _ _ ho).2,?_⟩
    simp [Fin.prod_univ_succ,m,unitNum,vec,D,denom]
    ring
  apply cubic_posterior (oddsLaw o r ho) (oddsLaw o s ho) (oddsLaw o t ho)
    (oddsLaw o u ho) y B μ rfl hm.bit_range hm.product _ x hac τ hτ
  intro i _
  rw [hy i,hm.g_eq,hm.bottom]
  apply cube_scale S e v D _ _ _ B hv hd (by decide) he
  cases i with
  | none =>
    simp [weight,Fin.prod_univ_succ,miss,numAt,failNum,five]
    simpa [m,unitNum,vec,D,denom,mul_assoc,mul_left_comm,mul_comm] using! h0
  | some j =>
    fin_cases j <;> simp [weight,Fin.prod_univ_succ,miss,numAt,five,vec]
    · simpa [m,unitNum,vec,D,denom,mul_assoc,mul_left_comm,mul_comm] using! h1
    · simpa [m,unitNum,vec,D,denom,mul_assoc,mul_left_comm,mul_comm] using! h2
    · simpa [m,unitNum,vec,D,denom,mul_assoc,mul_left_comm,mul_comm] using! h3
    · simpa [m,unitNum,vec,D,denom,mul_assoc,mul_left_comm,mul_comm] using! h4

end
end UnionClosed040111.Cert
