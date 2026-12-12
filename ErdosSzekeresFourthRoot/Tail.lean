module

public import ErdosSzekeresFourthRoot.Fair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A finite range tail

For the running rise we stop the hyperbolic cosine potential when the rise
reaches the threshold. Reflection to zero can only decrease this potential.
The two equiprobable next steps are paired by toggling a single bit.
-/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

private theorem inc_zero {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f := f) (f' := g) (convex_Ici (0:ℝ))
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).hasDerivWithinAt) (fun z hz => hg z (interior_subset hz))
  exact hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) hx hx

private theorem sh_le {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have hd : ∀ z, HasDerivAt (fun t => t * cosh t - sinh t)
      (1 * cosh z + z * sinh z - cosh z) z :=
    fun z => ((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z)
  have := inc_zero hd (fun z hz => by
    linarith [mul_nonneg hz (sinh_nonneg_iff.mpr hz)]) hx
  simpa [sub_nonneg] using this

theorem cosh_bound {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp (x^2/2) := by
  have hd : ∀ z, HasDerivAt (fun t => -(exp (-(t^2/2)) * cosh t))
      (exp (-(z^2/2)) * (z * cosh z - sinh z)) z := by
    intro z
    have h := ((((hasDerivAt_id' z).mul (hasDerivAt_id' z)).div_const 2).neg.exp.mul (hasDerivAt_cosh z)).neg
    simp only [sq]
    convert h using 1
    simp only [Pi.neg_apply,Pi.mul_apply]
    ring
  have h := inc_zero hd (fun z hz => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (sh_le hz))) hx
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,neg_zero,exp_zero,cosh_zero,one_mul,
    neg_le_neg_iff,exp_neg,inv_mul_eq_div] at h
  exact (div_le_one (exp_pos _)).mp h

variable {m i j n r : ℕ} {a b θ : ℝ} {s t : Bits}

def value (s : Bits) (i : ℕ) : ℝ := 2 * (ones s i : ℝ) - i

def stepSign (s : Bits) (i : ℕ) : ℝ := if i ∈ s then 1 else -1

theorem value_step (s : Bits) (i : ℕ) : value s (i+1) = value s i + stepSign s i := by
  unfold value stepSign
  rw [ones_succ]
  split <;> push_cast <;> ring

def rise (b : ℝ) (i : ℕ) (s : Bits) : ℕ → ℝ
  | 0 => 0
  | n+1 => max 0 (rise b i s n + b * stepSign s (i+n))

def reached (b a : ℝ) (i n : ℕ) (s : Bits) := ∃ j ≤ n, a ≤ rise b i s j

def stake (b a θ : ℝ) (i n : ℕ) (s : Bits) :=
  if reached b a i n s then exp (θ*a) / 2 else cosh (θ * rise b i s n)

theorem rise_nonneg (b : ℝ) (i : ℕ) (s : Bits) (n : ℕ) : 0 ≤ rise b i s n := by
  cases n
  · simp [rise]
  exact le_max_left _ _

theorem rise_bound (b : ℝ) (h1 : i ≤ j) (h2 : j ≤ i+n) :
    b * (value s (i+n) - value s j) ≤ rise b i s n := by
  induction n with
  | zero =>
    rw [show i+0=j by omega]
    simp [rise]
  | succ n ih =>
    by_cases he : j = i+(n+1)
    · rw [← he,sub_self,mul_zero]
      exact rise_nonneg _ _ _ _
    rw [rise,← add_assoc,value_step]
    apply le_max_of_le_right
    linarith [ih (by omega)]

theorem rise_flip (b : ℝ) (h : i+n ≤ j) : rise b i (flipAt j s) n = rise b i s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : i+n ≠ j := by omega
    rw [rise,rise,ih (by omega)]
    by_cases he : j ∈ s <;> simp [stepSign,flipAt,he,hn]

theorem stake_step (hθ : 0 ≤ θ) (hn : ¬reached b a i n s) :
    stake b a θ i (n+1) s ≤ cosh (θ * (rise b i s n + b * stepSign s (i+n))) := by
  have hm : cosh (θ * rise b i s (n+1)) ≤
      cosh (θ * (rise b i s n + b * stepSign s (i+n))) := by
    rw [rise]
    rcases le_total 0 (rise b i s n + b * stepSign s (i+n)) with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,mul_zero,cosh_zero]
    exact one_le_cosh _
  apply le_trans _ hm
  unfold stake
  split
  · rename_i h
    obtain ⟨j,hj,hv⟩ := h
    have he : j = n+1 := by
      by_contra he
      exact hn ⟨j,by omega,hv⟩
    subst j
    rw [cosh_eq]
    have := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hθ)
    linarith [exp_pos (-(θ * rise b i s (n+1)))]
  exact le_rfl

theorem stake_nn (b a θ : ℝ) (i n : ℕ) (s : Bits) : 0 ≤ stake b a θ i n s := by
  unfold stake
  split <;> positivity

theorem stake_pair (hb : b = 1 ∨ b = -1) (hθ : 0 ≤ θ) :
    stake b a θ i (n+1) s + stake b a θ i (n+1) (flipAt (i+n) s) ≤
      2 * cosh θ * stake b a θ i n s := by
  have he : reached b a i n (flipAt (i+n) s) ↔ reached b a i n s := by
    unfold reached
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [rise_flip b (by omega)]
  by_cases hn : reached b a i n s
  · have hl : ∀ s, reached b a i n s → reached b a i (n+1) s := by
      rintro s ⟨j,hj,hv⟩
      exact ⟨j,by omega,hv⟩
    simp only [stake,hl s hn,hl _ (he.mpr hn),hn,ite_true]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_cosh θ) (exp_pos (θ*a)).le]
  refine (add_le_add (stake_step hθ hn) (stake_step hθ (mt he.mp hn))).trans ?_
  have hsign : stepSign (flipAt (i+n) s) (i+n) = -stepSign s (i+n) := by
    by_cases hh : i+n ∈ s <;> simp [flipAt,hh,stepSign]
  rw [stake,ite_eq_right hn,rise_flip b le_rfl,hsign,mul_neg,← sub_eq_add_neg,
    mul_add,mul_sub,cosh_add,cosh_sub]
  have hc : cosh (θ * (b * stepSign s (i+n))) = cosh θ := by
    rcases hb with rfl|rfl <;> unfold stepSign <;> split <;> simp
  rw [hc]
  exact le_of_eq (by ring)

theorem stake_mean (hb : b = 1 ∨ b = -1) (ha : 0 < a) (hθ : 0 ≤ θ) (hm : i+n ≤ m) :
    mean m (stake b a θ i n) ≤ exp (n * (θ^2/2)) := by
  induction n with
  | zero =>
    have h : stake b a θ i 0 = fun _ => 1 := by
      funext s
      simp [stake,reached,rise,ha.not_ge]
    rw [h,mean_const]
    simp
  | succ n ih =>
    have hx := mean_mono (m := m) (fun s _ =>
      stake_pair (s := s) (i := i) (a := a) (n := n) hb hθ)
    rw [mean_add,mean_flip (by omega),mean_mul] at hx
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,mul_comm]
    refine le_trans (b := cosh θ * mean m (stake b a θ i n)) (by linarith) ?_
    have h0 := mean_mono (m := m) (fun s _ => stake_nn b a θ i n s)
    rw [mean_const] at h0
    exact mul_le_mul (cosh_bound hθ) (ih (by omega)) h0 (exp_pos _).le

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def Swing (i j : ℕ) (a : ℝ) (s : Bits) :=
  ∃ k l, i ≤ k ∧ k ≤ l ∧ l ≤ j ∧ a ≤ |value s l - value s k|

theorem Swing.reach (h : Swing i (i+n) a s) :
    reached 1 a i n s ∨ reached (-1) a i n s := by
  obtain ⟨k,l,hi,hk,hl,ha⟩ := h
  have he : i+(l-i) = l := by omega
  rcases le_total (value s k) (value s l) with hv|hv
  · rw [abs_of_nonneg (sub_nonneg.mpr hv)] at ha
    have := rise_bound (s := s) (1:ℝ) hi (n := l-i) (by omega)
    rw [he,one_mul] at this
    exact Or.inl ⟨l-i,by omega,ha.trans this⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hv)] at ha
  have := rise_bound (s := s) (-1:ℝ) hi (n := l-i) (by omega)
  rw [he,neg_one_mul] at this
  exact Or.inr ⟨l-i,by omega,ha.trans this⟩

theorem range_tail (ha : 0 < a) (hm : i+n ≤ m) (hr : 0 < r) (hn : n ≤ r) :
    mean m (fun s => flag (Swing i (i+n) a s)) ≤ min 1 (4 * exp (-(a^2/(2*r)))) := by
  apply le_min
  · refine (mean_mono (g := fun _ => 1) ?_).trans_eq (mean_const m 1)
    intro s _
    unfold flag
    split <;> norm_num
  let θ := a / r
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hF (s : Bits) : exp (θ*a) / 2 * flag (Swing i (i+n) a s) ≤
      stake 1 a θ i n s + stake (-1) a θ i n s := by
    have h1 := stake_nn 1 a θ i n s
    have h2 := stake_nn (-1) a θ i n s
    unfold flag
    split
    · rename_i h
      rw [mul_one]
      rcases h.reach with h'|h'
      · rw [stake,ite_eq_left h']
        exact le_add_of_nonneg_right h2
      have he : stake (-1) a θ i n s = exp (θ*a) / 2 := by rw [stake,ite_eq_left h']
      rw [he]
      exact le_add_of_nonneg_left h1
    rw [mul_zero]
    exact add_nonneg h1 h2
  have hx := mean_mono (m := m) (fun s _ => hF s)
  rw [mean_mul,mean_add] at hx
  have hu : exp ((n:ℝ) * (θ^2/2)) ≤ exp (θ*a) * exp (-(a^2/(2*r))) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    refine le_trans (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ r by exact_mod_cast hn)
      (by positivity : 0 ≤ θ^2/2)) ?_
    unfold θ
    apply le_of_eq
    field_simp
    ring
  have h1 := (stake_mean (b := 1) (Or.inl rfl) ha hθ hm).trans hu
  have h2 := (stake_mean (b := -1) (Or.inr rfl) ha hθ hm).trans hu
  apply le_of_mul_le_mul_left _ (show 0 < exp (θ*a) / 2 by positivity)
  linarith

theorem value_local (he : ∀ z ∈ Ico i j, z ∈ s ↔ z ∈ t) {k l : ℕ}
    (hi : i ≤ k) (hk : k ≤ l) (hl : l ≤ j) :
    value s l - value s k = value t l - value t k := by
  induction l, hk using Nat.le_induction with
  | base => simp
  | succ l h ih =>
    have hh := he l (mem_Ico.mpr ⟨hi.trans h,hl⟩)
    have hu : stepSign s l = stepSign t l := by simp [stepSign,hh]
    rw [value_step,value_step,hu]
    linarith [ih (by omega)]

theorem swing_local (he : ∀ z ∈ Ico i j, z ∈ s ↔ z ∈ t) :
    Swing i j a s ↔ Swing i j a t := by
  constructor
  · rintro ⟨k,l,hi,hk,hl,h⟩
    exact ⟨k,l,hi,hk,hl,by rw [← value_local he hi hk hl]; exact h⟩
  rintro ⟨k,l,hi,hk,hl,h⟩
  exact ⟨k,l,hi,hk,hl,by rw [value_local he hi hk hl]; exact h⟩

end ES
