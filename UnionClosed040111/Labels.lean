module

public import UnionClosed040111.Split
public import UnionClosed040111.Rounding

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def stateProb (x y : ℝ) : State → ℝ
  | none => (1-x)*(1-y)
  | some true => (1-x)*y
  | some false => x*(1-y)

def recovers (x y : ℝ) (p : Bool → Dist State) :=
  ∀ s, (1-x*y)*(Dist.mix labels p).p s = stateProb x y s

def divergenceCost (x y : ℝ) (p ρ : Bool → Dist State) :=
  (1-x*y)*avg labels (fun b => kl (p b) (ρ b))

lemma recover_split {x y : ℝ} (p d : Dist Bool) (q : Dist Bool)
    (ht : (1-x*y)*(4/5*p.p true+1/5*q.p true) = (1-x)*y + x*(1-y))
    (hd : ((1-x)*y + x*(1-y))*d.p true = (1-x)*y) :
    recovers x y (fun b => splitLaw (if b then p else q) d) := by
  intro s
  rw [Dist.mix_p,Fintype.sum_bool]
  cases s with
  | none =>
    simp [labels,coin,splitLaw,stateProb,bool_complement]
    linarith
  | some i =>
    have hh := congrArg (fun z : ℝ => z*d.p true) ht
    cases i <;> simp [labels,coin,splitLaw,stateProb,bool_complement] <;> linarith

namespace Cert

def Good (r : ℕ) := entry r 0 ≤ N ∧ entry r 1 ≤ N ∧ entry r 2 ≤ N

lemma good_of_feasible {r : ℕ} (h : feasible r = true) : Good r := by
  simp only [feasible,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨h.1.1.2,h.1.1.1.trans h.1.1.2,h.2⟩

def reference (r : ℕ) (h : Good r) (b : Bool) :=
  splitLaw (if b then refCoin (entry r 0) h.1 else refCoin (entry r 1) h.2.1)
    (refCoin (entry r 2) h.2.2)

lemma weighted_split {r : ℕ} (h : Good r) {a z u v m : ℕ}
    (huv : u+v=5*z) (ha : a ≤ z) (hu : u ≤ 4*m) (hv : v ≤ m)
    (hc : admissible a z (entry r 2) = true)
    (hf : admissible u (4*m) (entry r 0) = true)
    (hg : admissible v m (entry r 1) = true) :
    ∃ (p : Bool → Dist State), (∀ b, AbsCont (p b) (reference r h b)) ∧
      (∀ s : Bool, (m:ℝ)*(Dist.mix labels p).p (some s) =
        if s then (a:ℝ) else ↑(z-a)) ∧
      5*(m:ℝ)*avg labels (fun b => kl (p b) (reference r h b)) =
        5*countKL a z (entry r 2) + countKL u (4*m) (entry r 0) + countKL v m (entry r 1) := by
  let d := actualCoin a z (entry r 2) ha h.2.2
  let e := refCoin (entry r 2) h.2.2
  let f := actualCoin u (4*m) (entry r 0) hu h.1
  let g := actualCoin v m (entry r 1) hv h.2.1
  have hd : AbsCont d e := coin_ac ha _ hc
  have h1 : AbsCont f (refCoin (entry r 0) h.1) := coin_ac hu _ hf
  have h2 : AbsCont g (refCoin (entry r 1) h.2.1) := coin_ac hv _ hg
  have he : (u:ℝ)+v=5*z := by exact_mod_cast huv
  have h3 : 4*(m:ℝ)*f.p true = u := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ratio_true hu h.1
  have h4 : (m:ℝ)*g.p true = v := ratio_true hv _
  have h5 : 4*(m:ℝ)*f.p true + (m:ℝ)*g.p true = 5*z := by linarith
  refine ⟨fun b => splitLaw (if b then f else g) d,?_,?_,?_⟩
  · intro b
    cases b
    · exact split_ac h2 hd
    · exact split_ac h1 hd
  · intro s
    rw [Dist.mix_p,Fintype.sum_bool]
    have hh := congrArg (fun t : ℝ => t*d.p s) h5
    have h6 : (z:ℝ)*d.p s = if s then (a:ℝ) else ↑(z-a) := by
      cases s
      · exact ratio_false ha _
      · exact ratio_true ha _
    simp only [labels,coin,splitLaw,↓reduceIte,Bool.false_eq_true]
    linarith
  · rw [avg,Fintype.sum_bool]
    change 5*(m:ℝ)*(4/5*kl (splitLaw f d) (splitLaw _ e) +
      (1-4/5)*kl (splitLaw g d) (splitLaw _ e)) = _
    simp only [↓reduceIte,Bool.false_eq_true]
    rw [split_kl h1 hd,split_kl h2 hd,← coin_kl ha h.2.2,← coin_kl hu h.1,← coin_kl hv h.2.1]
    have hh := congrArg (fun t : ℝ => t*kl d e) h5
    push_cast
    unfold f g d e at *
    linarith

theorem grid_split {b : Band} (h : Verified b) {i j k u : ℕ}
    (hi : i < b.nodes) (hj : j < b.nodes) (hk : k < b.refs)
    (hc : checkGrid b (node b i) (node b j) (refAt b k) u = true) :
    let x := node b i
    let y := node b j
    let r := refAt b k
    ∃ (hr : Good r) (p : Bool → Dist State), recovers (coord x) (coord y) p ∧
      (∀ l, AbsCont (p l) (reference r hr l)) ∧
      divergenceCost (coord x) (coord y) p (reference r hr) = cost x y r u := by
  let x := node b i
  let y := node b j
  let r := refAt b k
  let m := N^2 - xVal x*xVal y
  let a := xVal y * (N-xVal x)
  let z := a + xVal x * (N-xVal y)
  let v := 5*z-u
  have hx : xVal x ≤ N := node_le h hi
  have hy : xVal y ≤ N := node_le h hj
  have hr : Good r := good_of_feasible ((shape_spec h).2.2.2 k hk)
  simp only [checkGrid,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,
    Nat.mul_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hu,hu'⟩,hv⟩,h1⟩,h2⟩,h3⟩,_⟩ := hc
  have huv : u+v=5*z := Nat.add_sub_of_le hu'
  obtain ⟨p,hp,hs,hk'⟩ := weighted_split hr huv (a := a) (by unfold z; omega) hu hv h1 h2 h3
  have hn : (0:ℝ) < N := by exact_mod_cast N_pos
  have hm : (m:ℝ) = (N:ℝ)^2*(1-coord x*coord y) := by
    have ht : xVal x*xVal y ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul hx hy
    unfold m coord
    rw [Nat.cast_sub ht,Nat.cast_pow,Nat.cast_mul]
    field_simp
  have ht := hs true
  have hf := hs false
  rw [hm,ite_eq_left rfl] at ht
  rw [hm,ite_eq_right (by decide : ¬ false = true),show z-a=xVal x*(N-xVal y) from
    Nat.add_sub_cancel_left _ _] at hf
  have htp : (1-coord x*coord y)*(Dist.mix labels p).p (some true) = (1-coord x)*coord y := by
    apply mul_left_cancel₀ (pow_pos hn 2).ne'
    rw [← mul_assoc,ht]
    unfold coord a
    rw [Nat.cast_mul,Nat.cast_sub hx]
    field_simp
  have hfp : (1-coord x*coord y)*(Dist.mix labels p).p (some false) = coord x*(1-coord y) := by
    apply mul_left_cancel₀ (pow_pos hn 2).ne'
    rw [← mul_assoc,hf]
    unfold coord
    rw [Nat.cast_mul,Nat.cast_sub hy]
    field_simp
  refine ⟨hr,p,?_,hp,?_⟩
  · rintro (_|(_|_))
    · have hsum := (Dist.mix labels p).sum_eq_one
      rw [Fintype.sum_option,Fintype.sum_bool] at hsum
      change (1-coord x*coord y)*(Dist.mix labels p).p none = (1-coord x)*(1-coord y)
      linarith [congrArg (fun t : ℝ => (1-coord x*coord y)*t) hsum]
    · exact hfp
    · exact htp
  · rw [hm] at hk'
    change divergenceCost (coord x) (coord y) p (reference r hr) = cost x y r u
    unfold divergenceCost cost
    apply (eq_div_iff (by positivity)).mpr
    convert hk' using 1
    ring

end Cert
end
end UnionClosed040111
