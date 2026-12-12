module

public import ErdosSzekeresFourthRoot.Accounting

/-! Excess scales and rounded parameters. -/

@[expose] public section
noncomputable section
namespace ES
open Real

variable {χ l e E e₀ d h H a B : ℕ} {v z z' : ℝ}

def excess (v : ℝ) (l : ℕ) := ⌈600*v⌉₊ + 32768*l^3
def cutoff (v : ℝ) := v^2/100
def exceptional (v : ℝ) (l : ℕ) := v^2 + 10000*(l:ℝ)^3
def scale (e₀ E : ℕ) := √((E:ℝ)/e₀)

structure Base (χ l e₀ : ℕ) (v : ℝ) : Prop where
  large : 20 ≤ l
  positive : 0 < v
  fourth : v^4 = χ
  size : 4*χ ≤ 2^l
  pad : 32768*l^3 ≤ e₀
  first : 600*v ≤ e₀
  below : e₀ < χ-2

namespace Base
variable (G : Base χ l e₀ v)
include G

theorem one : 1 ≤ e₀ := by
  have hh := Nat.pow_le_pow_left G.large 3
  have := G.pad
  omega

theorem lpos : 0 < l := lt_of_lt_of_le (by decide) G.large

theorem chi : 0 < χ := by have := G.below; omega

theorem scaled (he : e₀ ≤ E) : 1 ≤ scale e₀ E ∧ (e₀:ℝ)*(scale e₀ E)^2 = E := by
  have hp := G.one
  have hp' : (0:ℝ) < e₀ := by exact_mod_cast hp
  unfold scale
  rw [sq_sqrt (by positivity)]
  constructor
  · rw [le_sqrt (by norm_num) (by positivity),one_pow,le_div_iff₀ hp',one_mul]
    exact_mod_cast he
  field_simp

end Base

theorem scale_ratio (hz : 1 ≤ z) (hz' : 1 ≤ z') (h : 4*z^2 ≤ 3*z'^2) :
    8 / z' ≤ 7 / z ∧ 3 / z'^3 ≤ 2 / z^3 ∧ 4 / z'^4 ≤ 3 / z^4 := by
  have h0 : 0 < z := by linarith
  have h0' : 0 < z' := by linarith
  constructor
  · rw [div_le_div_iff₀ h0' h0]
    nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) h 3
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    linarith [show 0 ≤ z^6 by positivity]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 ≤ z^4 by positivity]

structure Round (χ l e₀ e E d h H a B : ℕ) (v : ℝ) : Prop extends Base χ l e₀ v where
  lower : e₀ ≤ e
  prior : e < χ-2
  next : E = (4*e+2)/3
  diff : e+d = E
  node : h = (E+11)/12
  coarse : H = h/(2048*l^2)
  fine : a = min H ⌈112*(scale e₀ E)^3⌉₊
  mesh : B = ⌈(χ:ℝ)*a/E⌉₊

namespace Round
variable (R : Round χ l e₀ e E d h H a B v)
include R

theorem prev : 1 ≤ e := R.toBase.one.trans R.lower

theorem bounds : e₀ ≤ E ∧ 4*e ≤ 3*E ∧ 3*E ≤ 4*χ ∧ 3*d ≤ E ∧
    E ≤ 12*h ∧ 2048*l^3 ≤ h ∧ 4*χ ≥ χ+E+1 := by
  have := R.prev
  have h3 : 1 ≤ l^3 := Nat.one_le_pow _ _ R.toBase.lpos
  have := R.next
  have := R.prior
  have := R.diff
  have := R.node
  have := R.lower
  have := R.pad
  omega

theorem Epos : 0 < E := R.toBase.one.trans R.bounds.1

theorem base_scale : 1 ≤ scale e₀ E ∧ (e₀:ℝ)*(scale e₀ E)^2 = E :=
  R.toBase.scaled R.bounds.1

theorem ratios : 8 / scale e₀ E ≤ 7 / scale e₀ e ∧
    3 / scale e₀ E ^ 3 ≤ 2 / scale e₀ e ^ 3 ∧ 4 / scale e₀ E ^ 4 ≤ 3 / scale e₀ e ^ 4 := by
  obtain ⟨hz,he⟩ := R.toBase.scaled R.lower
  obtain ⟨hz',he'⟩ := R.base_scale
  have hp : (0:ℝ) < e₀ := by exact_mod_cast R.toBase.one
  apply scale_ratio hz hz'
  apply le_of_mul_le_mul_left _ hp
  have h4 : 4*(e:ℝ) ≤ 3*E := by exact_mod_cast R.bounds.2.1
  linarith

theorem coarse_bounds : 0 < H ∧ H*(2048*l^2) ≤ h ∧ h ≤ H*(3072*l^2) := by
  obtain ⟨_,_,_,_,_,hw,_⟩ := R.bounds
  have hl := R.large
  have hl0 := R.toBase.lpos
  have hs : 0 < 2048*l^2 := by positivity
  have hl3 : 20*l^2 ≤ l^3 := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ hl).trans_eq (Nat.mul_comm _ _)
  have he := Nat.lt_mul_div_succ h hs
  rw [← R.coarse, mul_comm,add_mul,one_mul] at he
  have hH : 2 ≤ H := by
    by_contra! h
    have := Nat.mul_le_mul_right (2048*l^2) h.le
    linarith
  refine ⟨by omega,by rw [R.coarse]; exact Nat.div_mul_le_self _ _,?_⟩
  have := Nat.mul_le_mul_right (l^2) hH
  linarith

theorem fine_bounds : 0 < a ∧ a ≤ H ∧ (a:ℝ) ≤ 113*(scale e₀ E)^3 ∧
    (a = H ∨ 112*(scale e₀ E)^3 ≤ a) := by
  have hz := R.base_scale.1
  have hz3 : 1 ≤ scale e₀ E ^ 3 := one_le_pow₀ hz
  have hp : 0 < 112 * (scale e₀ E)^3 := by linarith
  have h1 := Nat.le_ceil (112*(scale e₀ E)^3)
  have h2 := Nat.ceil_lt_add_one hp.le
  rw [R.fine]
  have h3 : 0 < ⌈112*(scale e₀ E)^3⌉₊ := Nat.ceil_pos.mpr hp
  refine ⟨lt_min R.coarse_bounds.1 h3,min_le_left _ _,?_,?_⟩
  · exact (Nat.cast_le.mpr (min_le_right _ _)).trans (by linarith)
  rcases min_choice H ⌈112*(scale e₀ E)^3⌉₊ with he|he
  · exact Or.inl he
  exact Or.inr (he.symm ▸ h1)

theorem mesh_bounds : 0 < B ∧ (χ:ℝ)*a ≤ (B:ℝ)*E ∧ B*E ≤ χ*a+E := by
  have hχ := R.toBase.chi
  have ha := R.fine_bounds.1
  have he := R.Epos
  have hp : 0 < (χ:ℝ)*a/E := by positivity
  rw [R.mesh]
  refine ⟨Nat.ceil_pos.mpr hp,(div_le_iff₀ (by positivity)).mp (Nat.le_ceil _),?_⟩
  have hu := Nat.ceil_lt_add_one hp.le
  have hh : ((⌈(χ:ℝ)*a/E⌉₊:ℕ):ℝ)*E ≤ (χ:ℝ)*a+E := by
    have := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg E (α := ℝ))
    rw [add_mul,div_mul_cancel₀ _ (by positivity : (E:ℝ) ≠ 0),one_mul] at this
    exact this
  exact_mod_cast hh

theorem error {ε : ℕ} (hε : 1920*l^2*ε ≤ e) :
    1920*l^2*(ε+3*H) ≤ E := by
  have hn := R.node
  have h12 : 12*h ≤ E+11 := by omega
  have hs := R.coarse_bounds.2.1
  have he := R.bounds.2.1
  have hh : 2048*l^3 ≤ h := R.bounds.2.2.2.2.2.1
  have h3 : 1 ≤ l^3 := Nat.one_le_pow _ _ R.toBase.lpos
  linarith

end Round
end ES
