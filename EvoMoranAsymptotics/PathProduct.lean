module

public import EvoMoranAsymptotics.Density

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Path

def fees (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | j, k+1 => f j (k+1) + fees f (j+1) k

variable {q L : ℝ} {t : Fin n → ℝ} {v u : Fin n}

lemma cost_pos (h : Valid G) (t : Fin n → ℝ) (v u : Fin n) : 0 < cost G t v u :=
  mul_pos (div_pos (h.deg_pos _) (h.deg_pos _)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

lemma cost_log (h : Valid G) {z : ℝ} (hz : 0 < z) (v u : Fin n) (t : Fin n → ℝ) :
    1 + log z + log (deg G v) - log (deg G u) + log (max 1 (t u)) ≤ z * cost G t v u := by
  have a := log_le_sub_one_of_pos (mul_pos hz (cost_pos h t v u))
  rw [log_mul hz.ne' (cost_pos h t v u).ne', cost, log_mul
    (div_pos (h.deg_pos _) (h.deg_pos _)).ne'
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne',
    log_div (h.deg_pos _).ne' (h.deg_pos _).ne'] at a
  unfold cost
  linarith

lemma drops (ht : 0 ≤ t) (hq : 1 < q) (e : 0 < out G q t v u) :
    q * t u < t v ∧ 0 < t v := by
  have a : q * t u < t v := by
    by_contra hn
    rw [out,ite_eq_right hn] at e
    exact (lt_irrefl _) e
  exact ⟨a,(mul_nonneg (zero_lt_one.trans hq).le (ht _)).trans_lt a⟩

abbrev route (G : Graph n) (q : ℝ) (t : Fin n → ℝ) (L : ℝ) :=
  Escape (fun u => t u = 0 ∧ deg G u < L) (out G q t) (cost G t) (stretch q t)

/-- Weighted path telescoping with an arbitrary positive scale z. The index j
records how many previous steps must pay for each remaining label drop. -/
theorem telescope (h : Valid G) (hq : 1 < q) (ht : ∀ i, t i = 0 ∨ 1 ≤ t i)
    {f : ℕ → ℕ → ℝ} (hf : ∀ j k a, q < a → f j k ≤ j * log a + k * log (Gamma q a))
    {x : ℝ} (path : route G q t L v x) (hv : 0 < t v) :
    0 < x ∧ ∃ k : ℕ, ∀ j : ℕ, ∀ z : ℝ, 0 < z →
      ((k:ℝ)+1) * (1 + log z) + log (deg G v) - log L + fees f j k ≤
        z * x + j * log (t v) := by
  have nn : 0 ≤ t := fun i => show 0 ≤ t i from by rcases ht i with e|e <;> linarith
  induction path with
  | stop he => exact (hv.ne' he.1).elim
  | @move u v x e p ih =>
    have vp := (ht v).resolve_left hv.ne'
    have gp := lt_of_lt_of_le (zero_lt_one.trans hq) (stretch_ge hq t v u)
    by_cases zero : t u = 0
    · have a : x = 0 ∧ deg G u < L := by
        cases p with
        | stop hend => exact ⟨rfl,hend.2⟩
        | move e _ => exact ((drops nn hq e).2.ne' zero).elim
      rw [a.1,mul_zero,add_zero]
      refine ⟨cost_pos h t v u,0,fun j z hz => ?_⟩
      have b := cost_log h hz v u t
      simp only [zero,max_eq_left zero_le_one,log_one] at b
      rw [fees,Nat.cast_zero]
      linarith only [b,log_le_log (h.deg_pos u) a.2.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (log_nonneg vp)]
    · have up := (ht u).resolve_left zero
      have hu := zero_lt_one.trans_le up
      obtain ⟨xp,k,ind⟩ := ih hu
      refine ⟨add_pos (cost_pos h t v u) (mul_pos gp xp),k+1,fun j z hz => ?_⟩
      have a := (lt_div_iff₀ hu).mpr (drops nn hq e).1
      have b := hf j (k+1) _ a
      rw [log_div hv.ne' hu.ne', ← show stretch q t v u = Gamma q (t v / t u) by
        rw [stretch,ite_eq_left ⟨(drops nn hq e).1,hu⟩]] at b
      have c := ind (j+1) (z * stretch q t v u) (mul_pos hz gp)
      rw [log_mul hz.ne' gp.ne'] at c
      have d := cost_log h hz v u t
      rw [max_eq_right up] at d
      rw [fees]
      push_cast at b c ⊢
      linarith only [b,c,d]

theorem product_bound (h : Valid G) (hq : 1 < q) (ht : ∀ i, t i = 0 ∨ 1 ≤ t i)
    {f : ℕ → ℕ → ℝ} (hf : ∀ j k a, q < a → f j k ≤ j * log a + k * log (Gamma q a))
    {x B : ℝ} (path : route G q t L v x) (hv : 0 < t v) (hb : x ≤ B) :
    ∃ k : ℕ, log (deg G v) - log L ≤
      ((k:ℝ)+1) * log (B / (k+1)) - fees f 0 k := by
  obtain ⟨px,k,a⟩ := telescope h hq ht hf path hv
  have p := px.trans_le hb
  refine ⟨k,?_⟩
  have e := a 0 ((k+1)/B) (by positivity)
  have z := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((k:ℝ)+1)/B)
  rw [div_mul_cancel₀ _ p.ne'] at z
  rw [Nat.cast_zero,log_div (by positivity) p.ne'] at e
  rw [log_div p.ne' (by positivity)]
  linarith
end Path

end EvoMoranAsymptotics
