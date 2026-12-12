module

public import EvoMoranAsymptotics.LayerOrder

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Construction

def C (h : ℕ) := 24 * (h+1)^2
def K (h : ℕ) := factor h (C h)
def cost (h : ℕ) :=
  (h+2) * (2 * (K h * 2^(h+2)) * C h ^ h * (2 * (h+1))^(h+1))
def threshold (h : ℕ) := h+1 + cost h
def start (h : ℕ) := K h * threshold h ^ (h+2)

lemma cpos (h : ℕ) : 0 < C h := by unfold C; positivity
lemma kpos (h : ℕ) : 0 < K h := by unfold K factor; have := cpos h; positivity

lemma choose_B {h : ℕ} (hs : start h ≤ n) :
    ∃ B, threshold h ≤ B ∧ K h * B^(h+2) ≤ n ∧ n < K h * (B+1)^(h+2) := by
  let s := (range (n+1)).filter (fun b => K h * b^(h+2) ≤ n)
  have mem (b : ℕ) (e : K h * b^(h+2) ≤ n) : b ∈ s := by
    have le : b ≤ b^(h+2) := Nat.le_self_pow (by omega) _
    have := (le.trans (Nat.le_mul_of_pos_left _ (kpos h))).trans e
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩
  have a := mem _ hs
  have z : s.Nonempty := ⟨_,a⟩
  refine ⟨s.max' z,le_max' _ _ a,(mem_filter.mp (s.max'_mem z)).2,?_⟩
  exact lt_of_not_ge fun e => (Nat.lt_succ_self _).not_ge (le_max' _ _ (mem _ e))

lemma control_M {h B M H : ℕ} (hb : 0 < B) (hn : n < K h * (B+1)^(h+2))
    (eq : n = M * unitSize h B (C h) + H) :
    M ≤ K h * 2^(h+2) * B^2 := by
  have e : B^h ≤ unitSize h B (C h) := (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_right _ (cpos h)) h).trans (size_bounds hb).1
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < B^h)
  calc
    _ ≤ M * unitSize h B (C h) := Nat.mul_le_mul_left _ e
    _ ≤ n := by omega
    _ ≤ K h * (2*B)^(h+2) := hn.le.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by rw [mul_pow,pow_add B]; ring

/-- All choices in this description depend only on the two integers h and n. -/
def Fits (h n : ℕ) (G : Graph n) : Prop :=
  ∃ (B M : ℕ) (L : Layers n), G = L.graph ∧ L.h = h ∧ Scaled L B (C h) M ∧
    threshold h ≤ B ∧ K h * B^(h+2) ≤ n ∧ n < K h * (B+1)^(h+2) ∧
    n = M * unitSize h B (C h) + L.size (h+1)

lemma fits_exists {h : ℕ} (hs : start h ≤ n) : ∃ G, Fits h n G := by
  obtain ⟨B,hb,lo,hi⟩ := choose_B hs
  have bh : h+1 ≤ B := le_trans (Nat.le_add_right _ (cost h)) hb
  obtain ⟨M,H,ml,a,b,eq⟩ := fill bh (cpos h) lo
  obtain ⟨L,hl,p⟩ := layer_data (by omega : 0 < B) (cpos h) ml a b eq
  have sizes : ∑ i ∈ range (L.h+2), L.size i = n := by
    have e := Fintype.card_congr L.coord
    simp only [Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range L.size] at e
    exact e.symm
  rw [hl,sum_range_succ] at sizes
  have e : ∑ i ∈ range (h+1), L.size i = M * unitSize h B (C h) := by
    rw [unitSize,mul_sum]
    refine sum_congr rfl fun i hi' => ?_
    have := mem_range.mp hi'
    rw [p.rows _ (by omega),hl,mul_assoc]
  rw [e] at sizes
  exact ⟨_,B,M,L,rfl,hl,p,hb,lo,hi,sizes.symm⟩

lemma fits_bound {h : ℕ} (hg : Fits h n G) (hh : 1 ≤ h) (hn : 2 ≤ n) :
    G.Connected ∧ ∃ B : ℕ, 1 < B ∧ B^(h+2) ≤ n ∧
      (n:ℝ) * rho G (h+1) ≤ (B:ℝ)^4 := by
  obtain ⟨B,M,L,rfl,e,p,hb,lo,hi,eq⟩ := hg
  have bp : 1 < B := by unfold threshold at hb; omega
  have mp := control_M (by omega : 0 < B) hi eq
  refine ⟨L.connected,B,bp,(Nat.le_mul_of_pos_left _ (kpos _)).trans lo,?_⟩
  have z := p.finite_bound hn (by omega) (by exact_mod_cast (show 1 < h+1 by omega) :
      1 < (h:ℝ)+1) (by norm_cast)
  rw [e] at z
  apply z.trans
  norm_cast
  calc
    _ ≤ (h+2) * (2 * (K h * 2^(h+2) * B^2) * C h ^ h * (B * (2*(h+1))^(h+1))) := by
      gcongr
    _ = cost h * B^3 := by unfold cost; ring
    _ ≤ B * B^3 := Nat.mul_le_mul_right _ (by unfold threshold at hb; omega)
    _ = B^4 := by ring

end Construction

end EvoMoranAsymptotics
