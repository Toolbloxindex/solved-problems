module

public import EvoMoranAsymptotics.Saturation
public import EvoMoranAsymptotics.DualLabels

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

def marksWeight (y : Fin n → ℝ) (A : Marks n) : ℝ := ∑ v ∈ A.val, y v
def availableWeight (y : Fin n → ℝ) (A : Marks n) (v : Fin n) : ℝ :=
  if v ∈ A.val then 0 else y v

lemma mw_nonneg {y : Fin n → ℝ} (hy : 0 ≤ y) (A : Marks n) : 0 ≤ marksWeight y A :=
  sum_nonneg fun _ _ => hy _

lemma mark_changes (y : Fin n → ℝ) {v w : Fin n} (A : Marks n) (hw : w ∈ A.val) (e : v ≠ w) :
    marksWeight y (replaceMark A v w) = marksWeight y A + availableWeight y A v - y w ∧
    marksWeight y (branchMark A v w) = marksWeight y A + availableWeight y A v := by
  simp only [replaceMark,branchMark,ite_eq_left hw,marksWeight,availableWeight]
  have z := sum_erase_add _ y hw
  by_cases hv : v ∈ A.val
  · rw [ite_eq_left hv,insert_eq_of_mem hv,insert_eq_of_mem (mem_erase.mpr ⟨e,hv⟩)]
    constructor <;> linarith
  · rw [ite_eq_right hv,sum_insert hv,sum_insert (by simp [hv])]
    constructor <;> linarith

variable {L δ s : ℝ} {y : Fin n → ℝ}

def satDrift (G : Graph n) (r L : ℝ) (y : Fin n → ℝ) (A : Marks n) :=
  ∑ B, markedStep G r A B * (sat L (marksWeight y B) - sat L (marksWeight y A))

lemma sat_drift (hl : 0 < L) (hd : 0 < δ) (hr : 1 ≤ r) (hs : s * (1+δ)^2 ≤ r)
    (hy : 0 ≤ y) (hb : ∀ v, y v ≤ δ*L) (A : Marks n) :
    factorD δ L (marksWeight y A) *
      (∑ w ∈ A.val, (s * incoming G (availableWeight y A) w - theta G w * y w)) ≤
      satDrift G r L y A := by
  unfold satDrift
  rw [marked_mean G r A (fun B => sat L (marksWeight y B) - sat L (marksWeight y A))]
  conv_rhs => rw [sum_comm]
  have f : ∀ g : Fin n → ℝ, ∑ w ∈ A.val, g w = ∑ w, if w ∈ A.val then g w else 0 := by
    intro g
    rw [← sum_filter]
    simp
  rw [f,mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : w ∈ A.val
  · rw [ite_eq_left hw,incoming,theta,mul_sum,sum_mul,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun v _ => ?_
    by_cases e : v = w
    · subst v
      simp [arrow]
    obtain ⟨a,b⟩ := mark_changes y A hw e
    rw [a,b]
    have p : 0 ≤ availableWeight y A v := by
      unfold availableWeight
      split
      · exact le_rfl
      · exact hy _
    have c := sat_pair hl hd hr hs (mw_nonneg hy A) p (hy w)
      (by unfold availableWeight; split; · positivity
          exact hb _) (hb _) (single_le_sum (f := y) (fun _ _ => hy _) hw)
    apply le_trans _ (mul_le_mul_of_nonneg_left c (arrow_nonneg G v w))
    exact le_of_eq (by ring)
  · simp [hw,branchMark,replaceMark]

lemma unavailable (G : Graph n) (y : Fin n → ℝ) (A : Marks n) (w : Fin n) :
    incoming G y w - incoming G (availableWeight y A) w =
      ∑ v ∈ A.val, arrow G v w * y v := by
  unfold incoming
  rw [← sum_sub_distrib]
  conv_rhs =>
    rw [show A.val = univ.filter (fun v => v ∈ A.val) by ext; simp, sum_filter]
  exact sum_congr rfl fun v _ => by by_cases h : v ∈ A.val <;> simp [availableWeight,h]

end EvoMoranAsymptotics
