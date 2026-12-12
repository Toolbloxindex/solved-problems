module

public import ErdosSzekeresFourthRoot.Tail

/-!
# Combining finite exponential moments

We keep a tangent-line inequality valid at every real t. It adds across
layers. After padding with constant layers, taking t equal to the combined
centered log cost yields the finite Hölder bound.
-/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

variable {m : ℕ} {q j k a b : ℝ} {f g : Random} {α : Type}

def Moment (m : ℕ) (q j b : ℝ) (f : Random) :=
  ∃ R : Random, mean m R ≤ j ∧
    ∀ s ∈ Words m, ∀ t : ℝ, exp t * (j + q * (f s - b) - j*t) ≤ R s

namespace Moment

theorem single (h : mean m (fun s => exp (q * f s)) ≤ exp (q*b)) :
    Moment m q 1 b f := by
  refine ⟨fun s => exp (-(q*b)) * exp (q*f s), ?_,?_⟩
  · rw [mean_mul,exp_neg,inv_mul_eq_div]
    exact (div_le_one (exp_pos _)).mpr h
  intro s _ t
  dsimp only
  rw [← exp_add]
  calc
    _ = exp t * (-(q*b)+q*f s-t + 1) := by ring
    _ ≤ exp t * exp (-(q*b)+q*f s-t) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem const (m : ℕ) (q b : ℝ) : Moment m q 0 b (fun _ => b) := by
  refine ⟨fun _ => 0,(mean_const _ _).le,?_⟩
  intros
  simp

theorem add (h : Moment m q j a f) (h' : Moment m q k b g) :
    Moment m q (j+k) (a+b) (fun s => f s + g s) := by
  obtain ⟨R,hr,ht⟩ := h
  obtain ⟨S,hs,hu⟩ := h'
  refine ⟨fun s => R s + S s,?_,?_⟩
  · rw [mean_add]
    exact add_le_add hr hs
  intro s e t
  linarith only [ht s e t, hu s e t]

theorem sum (I : Finset α) (j b : α → ℝ) (f : α → Random)
    (h : ∀ i ∈ I, Moment m q (j i) (b i) (f i)) :
    Moment m q (∑ i ∈ I, j i) (∑ i ∈ I, b i) (fun s => ∑ i ∈ I, f i s) := by
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using const m q 0
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun _ he => h _ (mem_insert_of_mem he)))

theorem mono (hq : 0 ≤ q) (h : Moment m q j a f) (hab : a ≤ b)
    (hg : ∀ s ∈ Words m, g s ≤ f s) : Moment m q j b g := by
  obtain ⟨R,hr,ht⟩ := h
  refine ⟨R,hr,?_⟩
  intro s hs t
  refine le_trans ?_ (ht s hs t)
  have he := mul_le_mul_of_nonneg_left (sub_le_sub (hg s hs) hab) hq
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

theorem finish (h : Moment m q j b f) (hq : 0 < q) (hj : j ≤ q) :
    mean m (fun s => exp (f s)) ≤ exp b := by
  obtain ⟨R,hr,ht⟩ := h
  have he : mean m (fun s => exp (f s - b)) ≤ 1 := by
    have hu : ∀ s ∈ Words m, q * exp (f s - b) ≤ R s + (q-j) := by
      intro s hs
      have hh := ht s hs (f s - b)
      have hd : exp (f s - b) * (1-(f s - b)) ≤ 1 := by
        have hn := add_one_le_exp (-(f s - b))
        have hh' := mul_le_mul_of_nonneg_left hn (exp_pos (f s - b)).le
        rw [← exp_add,add_neg_cancel,exp_zero] at hh'
        linarith only [hh']
      linarith only [hh,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hj)]
    have hmean := mean_mono hu
    rw [mean_mul,mean_add,mean_const] at hmean
    exact le_of_mul_le_mul_left (by linarith) hq
  have he' : (fun s => exp (f s - b)) = fun s => exp (-b) * exp (f s) := by
    funext s
    rw [← exp_add,sub_eq_neg_add]
  rw [he',mean_mul,exp_neg,inv_mul_eq_div] at he
  exact (div_le_one (exp_pos _)).mp he

end Moment

theorem moment_independent (m : ℕ) (I : Finset α) (T : α → Bits) (f : α → Random)
    (b : α → ℝ) (hdep : ∀ i ∈ I, Depends (T i) (f i))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j))
    (h : ∀ i ∈ I, mean m (fun s => exp (q * f i s)) ≤ exp (q * b i)) :
    Moment m q 1 (∑ i ∈ I, b i) (fun s => ∑ i ∈ I, f i s) := by
  apply Moment.single
  simp_rw [mul_sum,Real.exp_sum]
  rw [mean_prod m I T (fun i s => exp (q*f i s)) _ hdis]
  · exact Finset.prod_le_prod₀ (fun i _ => by
      unfold mean
      exact div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)) h
  intro i hi s t ht
  simp only [hdep i hi s t ht]

theorem mean_flag {E : Bits → Prop} (hu : mean m (fun s => flag (E s)) ≤ a)
    (hb : 0 ≤ b) :
    mean m (fun s => exp (if E s then b else 0)) ≤ exp (a * (exp b - 1)) := by
  have he : (fun s => exp (if E s then b else 0)) =
      fun s => 1 + (exp b - 1) * flag (E s) := by
    funext s
    unfold flag
    split <;> simp
  rw [he,mean_add,mean_const,mean_mul]
  have hn := sub_nonneg.mpr (one_le_exp_iff.mpr hb)
  linarith [mul_le_mul_of_nonneg_left hu hn,add_one_le_exp (a * (exp b - 1))]

end ES
