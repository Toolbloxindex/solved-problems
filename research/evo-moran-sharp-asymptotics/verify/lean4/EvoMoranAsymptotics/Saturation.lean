module

public import EvoMoranAsymptotics.Ancestry

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

def damping (L x : ℝ) := L / (L+x)
def sat (L x : ℝ) := L * x / (L+x)
def factorD (δ L x : ℝ) := (1+δ) * damping L x ^ 2

variable {x y L δ s : ℝ}

lemma damping_pos (hl : 0 < L) (hx : 0 ≤ x) : 0 < damping L x :=
  div_pos hl (by positivity)

lemma damping_le (hl : 0 < L) (hx : 0 ≤ x) : damping L x ≤ 1 :=
  (div_le_one (by positivity : 0 < L+x)).mpr (by linarith)

lemma damping_half (hl : 0 < L) (hx : 0 ≤ x) (h : x ≤ L) : 1/2 ≤ damping L x := by
  rw [damping,le_div_iff₀ (by positivity)]
  linarith

lemma damping_control (hl : 0 < L) (hx : 0 ≤ x) : damping L x * x ≤ L := by
  rw [damping,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

lemma sat_change (hl : 0 < L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sat L y - sat L x = damping L x * damping L y * (y-x) := by
  unfold sat damping
  field_simp
  ring

lemma damping_shift (hl : 0 < L) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < δ) (e : y-x ≤ δ*L) :
    damping L x ≤ (1+δ) * damping L y := by
  unfold damping
  field_simp
  linarith [mul_nonneg hd.le hx]

lemma sat_event (hl : 0 < L) (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {g d : ℝ} (hg : 0 ≤ g) (hd' : 0 ≤ d) (bg : g ≤ δ*L) (bd : d ≤ δ*L)
    (e : y - x = g - d) :
    damping L x ^ 2 * g / (1+δ) - factorD δ L x * d ≤ sat L y - sat L x := by
  have a := damping_shift hl hx hy hd (by linarith)
  have b := damping_shift hl hy hx hd (by linarith)
  have hp := damping_pos hl hx
  rw [sat_change hl hx hy,e,mul_sub,factorD]
  apply sub_le_sub
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg hp.le hg)]
  · linarith only [mul_le_mul_of_nonneg_right b (mul_nonneg hp.le hd')]

lemma sat_pair (hl : 0 < L) (hd : 0 < δ) (hr : 1 ≤ r) (hs : s * (1+δ)^2 ≤ r)
    (hx : 0 ≤ x) {g d : ℝ} (hg : 0 ≤ g) (hd' : 0 ≤ d) (bg : g ≤ δ*L)
    (bd : d ≤ δ*L) (hdx : d ≤ x) :
    factorD δ L x * (s*g-d) ≤
      sat L (x+g-d) - sat L x + (r-1) * (sat L (x+g) - sat L x) := by
  have a := sat_event hl hd hx (by linarith : 0 ≤ x+g-d) hg hd' bg bd (by ring)
  have b := sat_event hl hd hx (by positivity : 0 ≤ x+g) hg (le_refl 0) bg
    (by positivity) (by ring)
  have c : factorD δ L x * (s*g) ≤ r * (damping L x ^ 2 * g / (1+δ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),factorD]
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg (damping L x)) hg)]
  linarith only [c,a,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hr)]

end EvoMoranAsymptotics
