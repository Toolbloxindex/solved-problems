module

public import RefinedBMV.KernelRule
public import RefinedBMV.SplitM3
public import RefinedBMV.UpperAnchorZ

@[expose] public section

/-!
# Positivity of the Lower-Anchor Kernel `X` (Section 7, Proposition 7.1) and All `n >= 4, m = 3`

This file formalizes Section 7 of the paper:
- A lightweight exact differentiation engine (`polySW`, `ratSW`, `diffTerms`, `hasDerivAt_ratSW`)
  for rational functions of `(s, w = s^p)` on `(0, infty)`.
- **Case 1 (`4 <= n <= 12`, `c = 0`)**: Congruence `Q(s, t) = T_X(s, t) / (N (st)^{p-1})`,
  nonnegative jump `2 w j_Q >= 0`, increasing `I'` via `2 s^2 w I'' >= 0`, and two applications
  of Lemma 4.1(i).
- **Case 2 (`n >= 13`, `c = 19 / (200 p)`)**: Twice-congruent reductions `X -> Q -> R_1`,
  exact Table 2 positive expansions for `U_0` and `U_1` (with square completion `D_*(w)`),
  exact factorization of `U_2 >= 0`, and three applications of Lemma 4.1(i).
- **Proposition 7.1** (`X_ker_isPSDKernel`): `X_ker n` is PSD on `[1, infty)` for every `n >= 4`.
- **Full `(n, 3)` trace inequality** (`bmv_n3`): for every `n >= 4`, every finite dimension,
  and all `A, B >= 0`, `Tr((A^{n/3} B)^3) <= A_{n, 3}(A, B)`.
-/

namespace RefinedBMV

noncomputable section

open scoped BigOperators Topology ComplexOrder
open Set

/-! ### Exact differentiation engine for rational functions of `(s, w = s^p)` -/

/-- Polynomial in `(s, w)` given by a list of `(coeff, deg_s, deg_w)` triples. -/
def polySW (s w : ℝ) (terms : List (ℝ × ℕ × ℕ)) : ℝ :=
  (terms.map fun t => t.1 * s ^ t.2.1 * w ^ t.2.2).sum

/-- Rational function `polySW s (s^p) terms / (s^a * (s^p)^b)` of `(s, w = s^p)`. -/
def ratSW (p s : ℝ) (a b : ℕ) (terms : List (ℝ × ℕ × ℕ)) : ℝ :=
  polySW s (s ^ p) terms / (s ^ a * (s ^ p) ^ b)

/-- Formal logarithmic derivative operator `s * d/ds` on `ratSW p s a b terms`:
replaces `c` by `c * ((i - a) + (j - b) * p)`. -/
def diffTerms (p : ℝ) (a b : ℕ) (terms : List (ℝ × ℕ × ℕ)) : List (ℝ × ℕ × ℕ) :=
  terms.map fun t => (t.1 * (((t.2.1 : ℝ) - (a : ℝ)) + ((t.2.2 : ℝ) - (b : ℝ)) * p), t.2.1, t.2.2)

/-- Scale all coefficients in a term list by `c`. -/
def scaleTerms (c : ℝ) (terms : List (ℝ × ℕ × ℕ)) : List (ℝ × ℕ × ℕ) :=
  terms.map fun t => (c * t.1, t.2.1, t.2.2)

/-- Shift exponents `(i, j) ↦ (i + di, j + dj)` in a term list. -/
def shiftTerms (di dj : ℕ) (terms : List (ℝ × ℕ × ℕ)) : List (ℝ × ℕ × ℕ) :=
  terms.map fun t => (t.1, t.2.1 + di, t.2.2 + dj)

lemma polySW_nil (s w : ℝ) : polySW s w [] = 0 := rfl

lemma polySW_cons (s w : ℝ) (t : ℝ × ℕ × ℕ) (ts : List (ℝ × ℕ × ℕ)) :
    polySW s w (t :: ts) = t.1 * s ^ t.2.1 * w ^ t.2.2 + polySW s w ts := rfl

lemma polySW_append (s w : ℝ) (ts1 ts2 : List (ℝ × ℕ × ℕ)) :
    polySW s w (ts1 ++ ts2) = polySW s w ts1 + polySW s w ts2 := by
  unfold polySW; rw [List.map_append, List.sum_append]

lemma ratSW_single_eq_rpow (p : ℝ) (a b : ℕ) (t : ℝ × ℕ × ℕ) {x : ℝ} (hx : 0 < x) :
    t.1 * x ^ t.2.1 * (x ^ p) ^ t.2.2 / (x ^ a * (x ^ p) ^ b) =
      t.1 * x ^ (((t.2.1 : ℝ) - (a : ℝ)) + ((t.2.2 : ℝ) - (b : ℝ)) * p) := by
  have hpow : ∀ k : ℕ, (x ^ p) ^ k = x ^ ((k : ℝ) * p) := fun k => by
    rw [← Real.rpow_natCast (x ^ p) k, ← Real.rpow_mul hx.le, mul_comm]
  rw [hpow t.2.2, hpow b, ← Real.rpow_natCast x t.2.1, ← Real.rpow_natCast x a]
  rw [mul_assoc, ← Real.rpow_add hx, ← Real.rpow_add hx, mul_div_assoc, ← Real.rpow_sub hx]
  congr 2; ring

/-- Exact derivative of a single `ratSW` term at `s > 0`. -/
lemma hasDerivAt_ratSW_single (p : ℝ) (a b : ℕ) (t : ℝ × ℕ × ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x => t.1 * x ^ t.2.1 * (x ^ p) ^ t.2.2 / (x ^ a * (x ^ p) ^ b))
      ((t.1 * (((t.2.1 : ℝ) - (a : ℝ)) + ((t.2.2 : ℝ) - (b : ℝ)) * p)) *
        s ^ t.2.1 * (s ^ p) ^ t.2.2 / (s ^ (a + 1) * (s ^ p) ^ b)) s := by
  set α : ℝ := ((t.2.1 : ℝ) - (a : ℝ)) + ((t.2.2 : ℝ) - (b : ℝ)) * p
  have hd : HasDerivAt (fun x => t.1 * x ^ α) (t.1 * (α * s ^ (α - 1))) s :=
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).const_mul t.1
  have heq : (fun x => t.1 * x ^ t.2.1 * (x ^ p) ^ t.2.2 / (x ^ a * (x ^ p) ^ b)) =ᶠ[𝓝 s]
      (fun x => t.1 * x ^ α) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx => ratSW_single_eq_rpow p a b t hx
  have hd' := hd.congr_of_eventuallyEq heq
  convert hd' using 1
  have h1 := ratSW_single_eq_rpow p (a + 1) b (t.1 * α, t.2.1, t.2.2) hs
  dsimp only at h1
  rw [h1]
  have hexp : ((t.2.1 : ℝ) - ((a + 1 : ℕ) : ℝ)) + ((t.2.2 : ℝ) - (b : ℝ)) * p = α - 1 := by
    simp only [α]; push_cast; ring
  rw [hexp]; ring

/-- **Master differentiation lemma for `ratSW`**: for every term list and every `s > 0`,
`d/ds (ratSW p s a b terms) = ratSW p s (a + 1) b (diffTerms p a b terms)`. -/
lemma hasDerivAt_ratSW (p : ℝ) (a b : ℕ) (terms : List (ℝ × ℕ × ℕ)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x => ratSW p x a b terms)
      (ratSW p s (a + 1) b (diffTerms p a b terms)) s := by
  induction terms with
  | nil =>
    have h0 : (fun x => ratSW p x a b []) = fun _ => 0 := funext fun x => by
      simp [ratSW, polySW]
    rw [h0]
    simpa [ratSW, polySW, diffTerms] using hasDerivAt_const s (0 : ℝ)
  | cons t ts ih =>
    have h1 := hasDerivAt_ratSW_single p a b t hs
    have hsum := h1.add ih
    convert hsum using 1
    · funext x
      simp only [ratSW, polySW_cons, Pi.add_apply, add_div]
    · simp only [ratSW, polySW_cons, diffTerms, List.map_cons, add_div]

/-- Continuity of `ratSW` on `[1, R]`. -/
lemma continuousOn_ratSW (p : ℝ) (a b : ℕ) (terms : List (ℝ × ℕ × ℕ)) (R : ℝ) :
    ContinuousOn (fun s => ratSW p s a b terms) (Icc 1 R) := fun _ hs =>
  (hasDerivAt_ratSW p a b terms (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt

/-! ### Exact `ratSW` representations of `W, V, J, F` -/

/-- 6-term polynomial list for `W(s) = (1/2) (s - 1) (w - 1)^2`. -/
def W_terms : List (ℝ × ℕ × ℕ) :=
  [(-1 / 2, 0, 0), (1, 0, 1), (-1 / 2, 0, 2), (1 / 2, 1, 0), (-1, 1, 1), (1 / 2, 1, 2)]

/-- 10-term polynomial list for `V(s)`. -/
def V_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  [(1 / (2 * p), 1, 0), (-1 / (2 * p), 1, 2), (-1 / (2 * p), 2, 0), (1 / (2 * p), 2, 2),
   (-1, 0, 1), (1 / 2, 1, 0), (1, 1, 1), (1 / 2, 1, 2), (-1 / 2, 2, 0), (-1 / 2, 2, 2)]

/-- 8-term polynomial list for `16 * w^4 * J(s)`, scaled by `1 / 16` so `J(s) = ratSW p s 0 4 J_terms`. -/
def J_terms : List (ℝ × ℕ × ℕ) :=
  [(1 / 16, 1, 0), (-18 / 16, 1, 2), (33 / 16, 1, 4), (-16 / 16, 1, 6),
   (-1 / 16, 2, 0), (18 / 16, 2, 2), (-33 / 16, 2, 4), (16 / 16, 2, 6)]

/-- 6-term polynomial list for `F_m3 n s`. -/
def F_terms (n : ℕ) : List (ℝ × ℕ × ℕ) :=
  [(1, 0, 0), (-((n : ℝ) + 2), 1, 3), (((n : ℝ) + 1), 2, 3),
   (-NVal n, 0, 2), (2 * NVal n, 1, 2), (-NVal n, 2, 2)]

lemma W_m3_eq_ratSW (n : ℕ) (s : ℝ) :
    W_m3 n s = ratSW (pVal n) s 0 0 W_terms := by
  unfold W_m3 ratSW W_terms polySW
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one, div_one]
  ring

lemma V_m3_eq_ratSW (n : ℕ) {s : ℝ} (hs : 0 < s) :
    V_m3 n s = ratSW (pVal n) s 0 0 (V_terms (pVal n)) := by
  unfold V_m3 ratSW V_terms polySW
  have h2p1 : s ^ (2 * pVal n + 1) = s * (s ^ pVal n) ^ 2 := by
    rw [Real.rpow_add hs, Real.rpow_one, mul_comm 2 (pVal n), Real.rpow_mul hs.le, Real.rpow_two]
    ring
  rw [h2p1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one, div_one]
  ring

lemma J_m3_eq_ratSW (n : ℕ) {s : ℝ} (hs : 0 < s) :
    J_m3 n s = ratSW (pVal n) s 0 4 J_terms := by
  unfold J_m3 ratSW J_terms polySW deltaVal
  have hw0 : 0 < s ^ pVal n := Real.rpow_pos_of_pos hs _
  have hmp : s ^ (-pVal n) = (s ^ pVal n)⁻¹ := Real.rpow_neg hs.le _
  have hm2p : s ^ (-(2 * pVal n)) = ((s ^ pVal n) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hs.le, mul_comm 2 (pVal n), Real.rpow_mul hs.le, Real.rpow_two]
  rw [hmp, hm2p]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul]
  field_simp [hw0.ne']
  ring

lemma F_m3_eq_ratSW (n : ℕ) {s : ℝ} (hs : 0 < s) :
    F_m3 n s = ratSW (pVal n) s 0 0 (F_terms n) := by
  unfold F_m3 ratSW F_terms polySW
  have hsn : s ^ n = (s ^ pVal n) ^ 3 := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_natCast (s ^ pVal n) 3, ← Real.rpow_mul hs.le]
    congr 1; rw [mul_comm, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, three_mul_pVal]
  have hsn1 : s ^ (n + 1) = s * (s ^ pVal n) ^ 3 := by rw [pow_succ, hsn]; ring
  have hsn2 : s ^ (n + 2) = s ^ 2 * (s ^ pVal n) ^ 3 := by rw [pow_add, hsn]; ring
  have hs2p : s ^ (2 * pVal n) = (s ^ pVal n) ^ 2 := by
    rw [mul_comm 2 (pVal n), Real.rpow_mul hs.le, Real.rpow_two]
  rw [hsn1, hsn2, hs2p]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one, div_one]
  ring

/-- Shorthands for `W', V', J'` via `ratSW`. -/
def W1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 0 (diffTerms (pVal n) 0 0 W_terms)
def V1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 0 (diffTerms (pVal n) 0 0 (V_terms (pVal n)))
def J1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 4 (diffTerms (pVal n) 0 4 J_terms)
def F1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 0 (diffTerms (pVal n) 0 0 (F_terms n))

lemma hasDerivAt_W_m3 (n : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (W_m3 n) (W1_fn n s) s := by
  have h := hasDerivAt_ratSW (pVal n) 0 0 W_terms hs
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => W_m3_eq_ratSW n x)

lemma hasDerivAt_V_m3 (n : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (V_m3 n) (V1_fn n s) s := by
  have h := hasDerivAt_ratSW (pVal n) 0 0 (V_terms (pVal n)) hs
  exact h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx => V_m3_eq_ratSW n hx)

lemma hasDerivAt_J_m3 (n : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (J_m3 n) (J1_fn n s) s := by
  have h := hasDerivAt_ratSW (pVal n) 0 4 J_terms hs
  exact h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx => J_m3_eq_ratSW n hx)

lemma hasDerivAt_F_m3 (n : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (F_m3 n) (F1_fn n s) s := by
  have h := hasDerivAt_ratSW (pVal n) 0 0 (F_terms n) hs
  exact h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx => F_m3_eq_ratSW n hx)

/-- Diagonal derivative identity: `F'(s) = 2 N ((p + 1) w W(s) + p (w / s) V(s))`. -/
lemma F1_eq_WV {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    F1_fn n s = 2 * NVal n * ((pVal n + 1) * s ^ pVal n * W_m3 n s +
      pVal n * (s ^ pVal n / s) * V_m3 n s) := by
  rw [W_m3_eq_ratSW, V_m3_eq_ratSW n hs]
  unfold F1_fn ratSW F_terms W_terms V_terms diffTerms polySW
  have hpne : pVal n ≠ 0 := (pVal_pos hn).ne'
  have hn3p : (n : ℝ) = 3 * pVal n := (three_mul_pVal n).symm
  have hN : NVal n = (3 * pVal n + 1) * (3 * pVal n + 2) / 2 := NVal_eq_pVal n
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [hn3p, hN]
  field_simp [hs.ne', hpne]
  ring

/-- Endpoint zeros at `s = 1` for `F, W, V, J, W', V', J'`. -/
lemma X_endpoint_zeros {n : ℕ} (hn : 1 ≤ n) :
    F_m3 n 1 = 0 ∧ W_m3 n 1 = 0 ∧ V_m3 n 1 = 0 ∧ J_m3 n 1 = 0 ∧
    W1_fn n 1 = 0 ∧ V1_fn n 1 = 0 ∧ J1_fn n 1 = 0 := by
  have hpne : pVal n ≠ 0 := (pVal_pos hn).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold F_m3; simp; ring
  · unfold W_m3; simp
  · unfold V_m3; simp
  · unfold J_m3; simp
  · unfold W1_fn ratSW diffTerms W_terms polySW; simp; ring
  · unfold V1_fn ratSW diffTerms V_terms polySW; simp; field_simp [hpne]; ring
  · unfold J1_fn ratSW diffTerms J_terms polySW; simp; ring

/-- General left-rule reduction of `X_ker n` to its mixed partial `T_X` on `[1, R]`:
if `T_X` (symmetric, continuous, PSD on `[1, R]`) equals `∂_s ∂_t X_up(s, t)` on `1 <= s <= t <= R`,
then `X_ker n` is PSD on `[1, R]`! -/
lemma X_ker_isPSDKernel_of_TX {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    {TX : ℝ → ℝ → ℝ}
    (hTX_symm : ∀ s t, TX s t = TX t s)
    (hTX_cont : ContinuousOn (fun p : ℝ × ℝ => TX p.1 p.2) (Icc 1 R ×ˢ Icc 1 R))
    (hTX_psd : IsPSDKernel (Icc 1 R) TX)
    (hTX_eq : ∀ s ∈ Icc 1 R, ∀ t ∈ Icc s R,
      TX s t = NVal n * (W1_fn n s * (pVal n + 1) * t ^ pVal n +
        V1_fn n s * pVal n * t ^ (pVal n - 1) -
        cVal n * J1_fn n s * pVal n * (t ^ (pVal n - 1) - s ^ (4 * pVal n / 5) * t ^ (pVal n / 5 - 1)) +
        cVal n * J_m3 n s * (4 * pVal n / 5) * pVal n * s ^ (4 * pVal n / 5 - 1) * t ^ (pVal n / 5 - 1))) :
    IsPSDKernel (Icc 1 R) (X_ker n) := by
  have hp : 0 < pVal n := pVal_pos hn
  let d1X : ℝ → ℝ → ℝ := fun s t =>
    F1_fn n s + NVal n * (W1_fn n s * (t ^ (pVal n + 1) - s ^ (pVal n + 1)) -
      W_m3 n s * (pVal n + 1) * s ^ pVal n +
      V1_fn n s * (t ^ pVal n - s ^ pVal n) - V_m3 n s * pVal n * s ^ (pVal n - 1) -
      cVal n * J1_fn n s * Phi_m3 n s t -
      cVal n * J_m3 n s * (-4 * pVal n * s ^ (4 * pVal n / 5 - 1) * t ^ (pVal n / 5) +
        4 * pVal n * s ^ (pVal n - 1)))
  let d2X : ℝ → ℝ → ℝ := fun s t =>
    NVal n * (W_m3 n s * (pVal n + 1) * t ^ pVal n + V_m3 n s * pVal n * t ^ (pVal n - 1) -
      cVal n * J_m3 n s * (pVal n * t ^ (pVal n - 1) - pVal n * s ^ (4 * pVal n / 5) * t ^ (pVal n / 5 - 1)))
  have hj0 : ∀ u ∈ Icc 1 R, d1X u u - d2X u u = 0 := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    simp only [d1X, d2X, sub_self, mul_zero, Phi_m3_diag n hu0]
    rw [F1_eq_WV hn hu0]
    have h1 : u ^ (pVal n - 1) = u ^ pVal n / u := by rw [Real.rpow_sub hu0, Real.rpow_one]
    have h2a : -4 * pVal n * u ^ (4 * pVal n / 5 - 1) * u ^ (pVal n / 5) = -4 * pVal n * (u ^ pVal n / u) := by
      rw [mul_assoc, ← Real.rpow_add hu0, ← h1]; congr 2; ring
    have h2b : pVal n * u ^ (4 * pVal n / 5) * u ^ (pVal n / 5 - 1) = pVal n * (u ^ pVal n / u) := by
      rw [mul_assoc, ← Real.rpow_add hu0, ← h1]; congr 2; ring
    rw [h2a, h2b, h1]; ring
  refine isPSDKernel_of_left_int_rule hR (Q_up := X_up n) (d1Q := d1X) (d2Q := d2X) (T := TX)
    (hQ_left := fun _ _ => by
      rcases X_endpoint_zeros hn with ⟨hF, hW, hV, hJ, _, _, _⟩
      unfold X_up; rw [hF, hW, hV, hJ]; ring)
    (hd2_left := fun _ _ => by
      rcases X_endpoint_zeros hn with ⟨_, hW, hV, hJ, _, _, _⟩
      simp only [d2X, hW, hV, hJ]; ring)
    (hderiv_Q := fun t _ u hu => by
      have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      have hF := hasDerivAt_F_m3 n hu0
      have hW := (hasDerivAt_W_m3 n hu0).mul
        ((hasDerivAt_const u (t ^ (pVal n + 1))).sub
          (Real.hasDerivAt_rpow_const (p := pVal n + 1) (Or.inl hu0.ne')))
      have hV := (hasDerivAt_V_m3 n hu0).mul
        ((hasDerivAt_const u (t ^ pVal n)).sub
          (Real.hasDerivAt_rpow_const (p := pVal n) (Or.inl hu0.ne')))
      have hPhi : HasDerivAt (fun x => Phi_m3 n x t)
          (-4 * pVal n * u ^ (4 * pVal n / 5 - 1) * t ^ (pVal n / 5) +
            4 * pVal n * u ^ (pVal n - 1)) u := by
        unfold Phi_m3
        have h1 := ((Real.hasDerivAt_rpow_const (p := 4 * pVal n / 5) (Or.inl hu0.ne')).const_mul 5).mul_const
          (t ^ (pVal n / 5))
        have h2 := (Real.hasDerivAt_rpow_const (p := pVal n) (Or.inl hu0.ne')).const_mul 4
        have hd := ((hasDerivAt_const u (t ^ pVal n)).sub h1).add h2
        convert hd using 1; ring
      have hJ := ((hasDerivAt_J_m3 n hu0).const_mul (cVal n)).mul hPhi
      have hd := hF.add (((hW.add hV).sub hJ).const_mul (NVal n))
      convert hd using 1
      · funext x; unfold X_up; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      · have he1 : pVal n + 1 - 1 = pVal n := by ring
        rw [he1]; simp only [d1X, Pi.sub_apply]; ring)
    (hderiv_d1 := fun u hu v hv => by
      have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one (hu.1.trans hv.1)
      have hW := ((Real.hasDerivAt_rpow_const (p := pVal n + 1) (Or.inl hv0.ne')).sub_const (u ^ (pVal n + 1))).const_mul (W1_fn n u)
      have hV := ((Real.hasDerivAt_rpow_const (p := pVal n) (Or.inl hv0.ne')).sub_const (u ^ pVal n)).const_mul (V1_fn n u)
      have hPhi : HasDerivAt (fun y => Phi_m3 n u y)
          (pVal n * v ^ (pVal n - 1) - pVal n * u ^ (4 * pVal n / 5) * v ^ (pVal n / 5 - 1)) v := by
        unfold Phi_m3
        have h1 := Real.hasDerivAt_rpow_const (p := pVal n) (Or.inl hv0.ne')
        have h2 := (Real.hasDerivAt_rpow_const (p := pVal n / 5) (Or.inl hv0.ne')).const_mul
          (5 * u ^ (4 * pVal n / 5))
        have hd := (h1.sub h2).add (hasDerivAt_const v (4 * u ^ pVal n))
        convert hd using 1; ring
      have hJ1 := hPhi.const_mul (cVal n * J1_fn n u)
      have hJ2 := (((Real.hasDerivAt_rpow_const (p := pVal n / 5) (Or.inl hv0.ne')).const_mul
        (-4 * pVal n * u ^ (4 * pVal n / 5 - 1))).add
        (hasDerivAt_const v (4 * pVal n * u ^ (pVal n - 1)))).const_mul (cVal n * J_m3 n u)
      have hd := (hasDerivAt_const v (F1_fn n u)).add
        ((((((hW.sub (hasDerivAt_const v (W_m3 n u * (pVal n + 1) * u ^ pVal n))).add hV).sub
          (hasDerivAt_const v (V_m3 n u * pVal n * u ^ (pVal n - 1)))).sub hJ1).sub hJ2).const_mul
          (NVal n))
      convert hd using 1
      rw [hTX_eq u hu v hv]
      have he1 : pVal n + 1 - 1 = pVal n := by ring
      rw [he1]; ring)
    (hderiv_d2 := fun u hu v hv => by
      have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv.1
      have hW := ((hasDerivAt_W_m3 n hv0).mul_const (pVal n + 1)).mul_const (u ^ pVal n)
      have hV := ((hasDerivAt_V_m3 n hv0).mul_const (pVal n)).mul_const (u ^ (pVal n - 1))
      have hJ := ((hasDerivAt_J_m3 n hv0).const_mul (cVal n)).mul
        ((hasDerivAt_const v (pVal n * u ^ (pVal n - 1))).sub
          (((Real.hasDerivAt_rpow_const (p := 4 * pVal n / 5) (Or.inl hv0.ne')).const_mul (pVal n)).mul_const
            (u ^ (pVal n / 5 - 1))))
      have hd := ((hW.add hV).sub hJ).const_mul (NVal n)
      convert hd using 1
      simp only [Pi.sub_apply]
      rw [hTX_eq v ⟨hv.1, hv.2.trans hu.2⟩ u ⟨hv.2, hu.2⟩]; ring)
    (hT_symm := hTX_symm)
    (hT_cont := hTX_cont)
    (hj_cont := continuousOn_const.congr hj0)
    (hT_psd := hTX_psd)
    (hj_nn := fun u hu => by rw [hj0 u hu])

/-! ### Case 1: `4 <= n <= 12` (`p <= 4`, `c = 0`) -/

/-- `I(s) = (s / w) * (p + 1) * W'(s)` as a `ratSW` term list (denominator `w`). -/
def I_c0_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  scaleTerms (p + 1) (diffTerms p 0 0 W_terms)

/-- `H(s) = (s / w) * (p * V'(s) + (p + 1) * s * W'(s))` as a `ratSW` term list (denominator `w`). -/
def H_c0_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  scaleTerms p (diffTerms p 0 0 (V_terms p)) ++
  scaleTerms (p + 1) (shiftTerms 1 0 (diffTerms p 0 0 W_terms))

def I_c0 (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 0 1 (I_c0_terms (pVal n))
def H_c0 (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 0 1 (H_c0_terms (pVal n))
def I1_c0 (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 1 (diffTerms (pVal n) 0 1 (I_c0_terms (pVal n)))
def I2_c0 (n : ℕ) (s : ℝ) : ℝ :=
  ratSW (pVal n) s 2 1 (diffTerms (pVal n) 1 1 (diffTerms (pVal n) 0 1 (I_c0_terms (pVal n))))
def H1_c0 (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 1 (diffTerms (pVal n) 0 1 (H_c0_terms (pVal n)))

lemma X_ker_isPSDKernel_le12 {n : ℕ} (hn : 4 ≤ n) (hn12 : n ≤ 12) {R : ℝ} (hR : 1 ≤ R) :
    IsPSDKernel (Icc 1 R) (X_ker n) := by
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < pVal n := pVal_pos hn1
  have hp4 : pVal n ≤ 4 := by
    unfold pVal
    have : (n : ℝ) ≤ 12 := by exact_mod_cast hn12
    linarith
  have hc0 : cVal n = 0 := by unfold cVal; simp [hn12]
  -- Exact algebraic identities for Case 1:
  have hI_val1 : I_c0 n 1 = 0 ∧ H_c0 n 1 = 0 ∧ I1_c0 n 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold I_c0 I_c0_terms ratSW scaleTerms diffTerms W_terms polySW; simp; ring
    · unfold H_c0 H_c0_terms ratSW scaleTerms shiftTerms diffTerms V_terms W_terms polySW
      simp; field_simp [hp.ne']; ring
    · unfold I1_c0 I_c0_terms ratSW scaleTerms diffTerms W_terms polySW; simp; ring
  have hI2_nn : ∀ s ∈ Icc 1 R, 0 ≤ I2_c0 n s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    set w := s ^ pVal n
    have hw1 : 1 ≤ w := Real.one_le_rpow hs.1 hp.le
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw1
    have hid : 2 * s ^ 2 * w * I2_c0 n s =
        pVal n * (pVal n + 1) * (2 * (pVal n) ^ 2 * (s - 1) * w ^ 2 +
          3 * pVal n * s * w ^ 2 + pVal n * s + 2 * pVal n * w ^ 2 + s * (w ^ 2 - 1)) := by
      unfold I2_c0 I_c0_terms ratSW scaleTerms diffTerms W_terms polySW
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      change 2 * s ^ 2 * w * (_ / (s ^ 2 * w)) = _
      field_simp [hs0.ne', hw0.ne']
      ring
    have hnn : 0 ≤ 2 * s ^ 2 * w * I2_c0 n s := by
      rw [hid]
      have hs1 : 0 ≤ s - 1 := sub_nonneg.mpr hs.1
      have hw2 : 0 ≤ w ^ 2 - 1 := by nlinarith
      positivity
    exact nonneg_of_mul_nonneg_right hnn (by positivity)
  have hI1_mono : MonotoneOn (I1_c0 n) (Icc 1 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 R)
      (continuousOn_ratSW _ _ _ _ R)
      (fun s hs => (hasDerivAt_ratSW _ _ _ _ (lt_of_lt_of_le zero_lt_one (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        unfold I1_c0
        rw [(hasDerivAt_ratSW _ _ _ _ (lt_of_lt_of_le zero_lt_one (interior_subset hs).1)).deriv]
        exact hI2_nn s (interior_subset hs))
  have hI1_nn : ∀ s ∈ Icc 1 R, 0 ≤ I1_c0 n s := fun s hs => by
    rw [← hI_val1.2.2]; exact hI1_mono ⟨le_rfl, hR⟩ hs hs.1
  -- Kernel `Q_c0(s, t) = H(s) + (t - s) * I(s)` on `s <= t`
  let Q_up : ℝ → ℝ → ℝ := fun s t => H_c0 n s + (t - s) * I_c0 n s
  let d1Q : ℝ → ℝ → ℝ := fun s t => H1_c0 n s - I_c0 n s + (t - s) * I1_c0 n s
  let d2Q : ℝ → ℝ → ℝ := fun s _t => I_c0 n s
  let TQ : ℝ → ℝ → ℝ := fun s t => I1_c0 n (min s t)
  have hTQ_cont : ContinuousOn (fun p : ℝ × ℝ => TQ p.1 p.2) (Icc 1 R ×ˢ Icc 1 R) :=
    (continuousOn_ratSW _ _ _ _ R).comp (continuous_fst.min continuous_snd).continuousOn fun p hp =>
      ⟨le_min hp.1.1 hp.2.1, min_le_of_left_le hp.1.2⟩
  have hjQ_nn : ∀ s ∈ Icc 1 R, 0 ≤ d1Q s s - d2Q s s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    set w := s ^ pVal n
    have hw1 : 1 ≤ w := Real.one_le_rpow hs.1 hp.le
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw1
    have hid : 2 * w * (d1Q s s - d2Q s s) =
        (pVal n + 1) * (w ^ 2 - 1) * ((4 - pVal n) * (s - 1) + 3) := by
      simp only [d1Q, d2Q, sub_self, zero_mul, add_zero]
      unfold H1_c0 I_c0 H_c0_terms I_c0_terms ratSW scaleTerms shiftTerms diffTerms V_terms W_terms polySW
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      change 2 * w * (_ / (s * w) - _ / (1 * w) - _ / (1 * w)) = _
      field_simp [hs0.ne', hw0.ne', hp.ne']
      ring
    have hnn : 0 ≤ 2 * w * (d1Q s s - d2Q s s) := by
      rw [hid]
      have hs1 : 0 ≤ s - 1 := sub_nonneg.mpr hs.1
      have hw2 : 0 ≤ w ^ 2 - 1 := by nlinarith
      have h4p : 0 ≤ 4 - pVal n := by linarith
      positivity
    exact nonneg_of_mul_nonneg_right hnn (by positivity)
  have hQ_psd : IsPSDKernel (Icc 1 R) (fun s t => if s ≤ t then Q_up s t else Q_up t s) :=
    isPSDKernel_of_left_int_rule hR (Q_up := Q_up) (d1Q := d1Q) (d2Q := d2Q) (T := TQ)
      (hQ_left := fun _ _ => by simp only [Q_up, hI_val1.1, hI_val1.2.1]; ring)
      (hd2_left := fun _ _ => by simp only [d2Q, hI_val1.1])
      (hderiv_Q := fun t _ u hu => by
        have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have h1 := hasDerivAt_ratSW (pVal n) 0 1 (H_c0_terms (pVal n)) hu0
        have h2 := ((hasDerivAt_id u).const_sub t).mul (hasDerivAt_ratSW (pVal n) 0 1 (I_c0_terms (pVal n)) hu0)
        have hd := h1.add h2
        convert hd using 1
        · funext x; simp only [Q_up, H_c0, I_c0, Pi.add_apply, Pi.mul_apply, id_eq]
        · simp only [d1Q, H1_c0, I_c0, I1_c0, id_eq]; ring)
      (hderiv_d1 := fun u _ v hv => by
        have hd := (hasDerivAt_const v (H1_c0 n u - I_c0 n u)).add
          (((hasDerivAt_id v).sub_const u).mul_const (I1_c0 n u))
        convert hd using 1
        · funext y; simp only [d1Q, Pi.add_apply, id_eq]
        · simp only [TQ, min_eq_left hv.1]; ring)
      (hderiv_d2 := fun u _ v hv => by
        have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv.1
        have hd := hasDerivAt_ratSW (pVal n) 0 1 (I_c0_terms (pVal n)) hv0
        convert hd using 1
        · funext x; rfl
        · simp only [TQ, I1_c0, min_eq_left hv.2])
      (hT_symm := fun u v => by simp only [TQ, min_comm])
      (hT_cont := hTQ_cont)
      (hj_cont := by
        have hrew : (fun u => d1Q u u - d2Q u u) = fun u => H1_c0 n u - 2 * I_c0 n u :=
          funext fun u => by simp only [d1Q, d2Q]; ring
        rw [hrew]
        exact (continuousOn_ratSW _ _ _ _ R).sub (continuousOn_const.mul (continuousOn_ratSW _ _ _ _ R)))
      (hT_psd := isPSDKernel_min_of_mono hI1_nn hI1_mono)
      (hj_nn := hjQ_nn)
  -- Undo congruence `T_X(s, t) = N * (s * t)^{p - 1} * Q_c0(s, t)`
  let TX : ℝ → ℝ → ℝ := fun s t =>
    NVal n * (s ^ (pVal n - 1) * t ^ (pVal n - 1) * (if s ≤ t then Q_up s t else Q_up t s))
  have hQ_cont : ContinuousOn (fun p : ℝ × ℝ => if p.1 ≤ p.2 then Q_up p.1 p.2 else Q_up p.2 p.1)
      (Icc 1 R ×ˢ Icc 1 R) := by
    have hrew : ∀ p ∈ Icc 1 R ×ˢ Icc 1 R,
        (if p.1 ≤ p.2 then Q_up p.1 p.2 else Q_up p.2 p.1) = Q_up (min p.1 p.2) (max p.1 p.2) := by
      intro p _
      rcases le_total p.1 p.2 with h | h
      · simp [h]
      · by_cases heq : p.1 = p.2
        · simp [heq]
        · have hlt : p.2 < p.1 := lt_of_le_of_ne h (Ne.symm heq)
          simp [not_le.mpr hlt, min_eq_right h, max_eq_left h]
    have hmin_c : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := continuous_fst.min continuous_snd
    have hmax_c : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    have hmin_m : ∀ p ∈ Icc 1 R ×ˢ Icc 1 R, min p.1 p.2 ∈ Icc 1 R := fun p hp =>
      ⟨le_min hp.1.1 hp.2.1, min_le_of_left_le hp.1.2⟩
    refine (((continuousOn_ratSW _ _ _ _ R).comp hmin_c.continuousOn hmin_m).add
      ((hmax_c.sub hmin_c).continuousOn.mul
        ((continuousOn_ratSW _ _ _ _ R).comp hmin_c.continuousOn hmin_m))).congr hrew
  have hTX_cont : ContinuousOn (fun p : ℝ × ℝ => TX p.1 p.2) (Icc 1 R ×ˢ Icc 1 R) := by
    have hr1 : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ (pVal n - 1)) (Icc 1 R ×ˢ Icc 1 R) :=
      fun p hp => (Real.continuousAt_rpow_const p.1 _
        (Or.inl (lt_of_lt_of_le zero_lt_one hp.1.1).ne')).comp_continuousWithinAt continuousWithinAt_fst
    have hr2 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (pVal n - 1)) (Icc 1 R ×ˢ Icc 1 R) :=
      fun p hp => (Real.continuousAt_rpow_const p.2 _
        (Or.inl (lt_of_lt_of_le zero_lt_one hp.2.1).ne')).comp_continuousWithinAt continuousWithinAt_snd
    exact continuousOn_const.mul ((hr1.mul hr2).mul hQ_cont)
  refine X_ker_isPSDKernel_of_TX hn1 hR (TX := TX)
    (hTX_symm := fun s t => by
      simp only [TX]
      rcases lt_trichotomy s t with h | rfl | h
      · simp only [h.le, not_le.mpr h, ↓reduceIte]; ring
      · ring
      · simp only [h.le, not_le.mpr h, ↓reduceIte]; ring)
    (hTX_cont := hTX_cont)
    (hTX_psd := isPSDKernel_smul (NVal_pos n).le
      (isPSDKernel_congr (fun s => s ^ (pVal n - 1)) hQ_psd))
    (hTX_eq := fun s hs t ht => by
      have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hs.1.trans ht.1)
      simp only [TX, ht.1, ↓reduceIte, hc0, zero_mul, sub_zero, add_zero]
      congr 1
      have hsp1 : s ^ (pVal n - 1) = s ^ pVal n / s := by rw [Real.rpow_sub hs0, Real.rpow_one]
      have htp1 : t ^ (pVal n - 1) = t ^ pVal n / t := by rw [Real.rpow_sub ht0, Real.rpow_one]
      have hw0 : 0 < s ^ pVal n := Real.rpow_pos_of_pos hs0 _
      rw [hsp1, htp1]
      simp only [Q_up]
      unfold H_c0 I_c0 W1_fn V1_fn H_c0_terms I_c0_terms ratSW scaleTerms shiftTerms diffTerms V_terms W_terms polySW
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      field_simp [hs0.ne', ht0.ne', hw0.ne', hp.ne']
      ring)

/-! ### Case 2: `n >= 13` (`p > 4`, `c = 19 / (200 p)`) -/

/-- Term list for `A(s) = (19 / 200) * (s * J'(s) + (4p/5) * J(s))` (denominator `w^4`). -/
def A_c_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  scaleTerms (19 / 200) (diffTerms p 0 4 J_terms ++ scaleTerms (4 * p / 5) J_terms)

/-- Term list for `B(s) = p * s * V'(s) - (19 / 200) * s * J'(s)` (denominator `w^4`). -/
def B_c_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  scaleTerms p (shiftTerms 0 4 (diffTerms p 0 0 (V_terms p))) ++
  scaleTerms (-19 / 200) (diffTerms p 0 4 J_terms)

/-- Term list for `C(s) = (p + 1) * s * W'(s)` (denominator `1`). -/
def C_c_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  scaleTerms (p + 1) (diffTerms p 0 0 W_terms)

/-- Term list for `B1(s) = (s * B'(s) - (p / 5) * B(s)) / w` (denominator `w^5`). -/
def B1_c_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  diffTerms p 0 4 (B_c_terms p) ++ scaleTerms (-p / 5) (B_c_terms p)

/-- Term list for `C1(s) = ((4p + 5) / (4p)) * (s * C'(s) - (p / 5) * C(s)) / w` (denominator `w`). -/
def C1_c_terms (p : ℝ) : List (ℝ × ℕ × ℕ) :=
  scaleTerms ((4 * p + 5) / (4 * p)) (diffTerms p 0 0 (C_c_terms p) ++ scaleTerms (-p / 5) (C_c_terms p))

def A_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 0 4 (A_c_terms (pVal n))
def A1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 4 (diffTerms (pVal n) 0 4 (A_c_terms (pVal n)))
def B_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 0 4 (B_c_terms (pVal n))
def B1_deriv_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 4 (diffTerms (pVal n) 0 4 (B_c_terms (pVal n)))
def C_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 0 0 (C_c_terms (pVal n))
def C_deriv_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 0 (diffTerms (pVal n) 0 0 (C_c_terms (pVal n)))
def B1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 0 5 (B1_c_terms (pVal n))
def B1_1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 5 (diffTerms (pVal n) 0 5 (B1_c_terms (pVal n)))
def C1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 0 1 (C1_c_terms (pVal n))
def C1_1_fn (n : ℕ) (s : ℝ) : ℝ := ratSW (pVal n) s 1 1 (diffTerms (pVal n) 0 1 (C1_c_terms (pVal n)))
def C1_2_fn (n : ℕ) (s : ℝ) : ℝ :=
  ratSW (pVal n) s 2 1 (diffTerms (pVal n) 1 1 (diffTerms (pVal n) 0 1 (C1_c_terms (pVal n))))

/-- Exact Table 2 positive polynomial for `U_0` in `(a, b, r) = (s - 1, w^2 - 1, p - 1)`. -/
def table2_U0 (a b r : ℝ) : ℝ :=
  b * (60000 + 30000 * r) +
  b ^ 2 * (124275 + 64275 * r) +
  b ^ 3 * (64560 + 34560 * r) +
  a * (b * (77100 + 44200 * r + 7100 * r ^ 2) +
       b ^ 2 * (156765 + 84980 * r + 8215 * r ^ 2) +
       b ^ 3 * (79152 + 39184 * r + 32 * r ^ 2))

/-- Exact Table 2 positive polynomial for `U_1` in `(a, b, r) = (s - 1, w^2 - 1, p - 1)`. -/
def table2_U1 (a b r : ℝ) : ℝ :=
  (181800 + 255600 * r + 73800 * r ^ 2) +
  b * (621540 + 795180 * r + 239640 * r ^ 2) +
  b ^ 2 * (700758 + 824016 * r + 245283 * r ^ 2) +
  b ^ 3 * (258624 + 277216 * r + 73952 * r ^ 2) +
  a * ((143600 + 183200 * r + 39600 * r ^ 2) +
       b * (529280 + 625360 * r + 170080 * r ^ 2) +
       b ^ 2 * (625366 + 684932 * r + 196166 * r ^ 2) +
       b ^ 3 * (232960 + 225824 * r + 54704 * r ^ 2))

/-- Exact cubic square-completion polynomial `D_*(w)`. -/
def Dstar (w : ℝ) : ℝ :=
  128 * w ^ 2 * (w ^ 2 - 25 / 4) ^ 2 + 17572 * w ^ 2 - 7980

lemma Dstar_pos {w : ℝ} (hw : 1 ≤ w) : 0 < Dstar w := by
  unfold Dstar
  have h1 : 0 ≤ 128 * w ^ 2 * (w ^ 2 - 25 / 4) ^ 2 := by positivity
  have h2 : 1 ≤ w ^ 2 := by nlinarith
  linarith

/-- Exact algebraic identity certifying `U_0 >= 0` via Table 2. -/
lemma U0_eq_table2 {n : ℕ} (hn : 13 ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    let p := pVal n
    let w := s ^ p
    let l := p / 5
    20000 * w ^ 4 * (A1_fn n s + 3 * l * A_fn n s / s + B1_deriv_fn n s -
      5 * l * B_fn n s / s + s * C_deriv_fn n s - (5 * l + 1) * C_fn n s) =
      table2_U0 (s - 1) (w ^ 2 - 1) (p - 1) := by
  intro p w l
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hpne : pVal n ≠ 0 := (pVal_pos (by omega)).ne'
  have hwne : s ^ pVal n ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  unfold A1_fn A_fn B1_deriv_fn B_fn C_deriv_fn C_fn A_c_terms B_c_terms C_c_terms
    ratSW scaleTerms shiftTerms diffTerms V_terms W_terms J_terms polySW table2_U0
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  change 20000 * w ^ 4 * (_ / (s * w ^ 4) + 3 * l * (_ / (1 * w ^ 4)) / s +
    _ / (s * w ^ 4) - 5 * l * (_ / (1 * w ^ 4)) / s + s * (_ / (s * 1)) -
    (5 * l + 1) * (_ / (1 * 1))) = _
  simp only [l, w, p]
  field_simp [hs0.ne', hwne, hpne]
  ring

/-- Exact algebraic identity certifying `16000 w^5 j_{R1} >= 0` via `D_*(w)` and Table 2. -/
lemma U1_eq_table2 {n : ℕ} (hn : 13 ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    let p := pVal n
    let w := s ^ p
    16000 * w ^ 5 * (B1_1_fn n s + s * C1_1_fn n s - C1_fn n s) =
      p ^ 3 * (s - 1) * Dstar w + table2_U1 (s - 1) (w ^ 2 - 1) (p - 1) := by
  intro p w
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hpne : pVal n ≠ 0 := (pVal_pos (by omega)).ne'
  have hwne : s ^ pVal n ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  unfold B1_1_fn C1_1_fn C1_fn B1_c_terms C1_c_terms B_c_terms C_c_terms
    ratSW scaleTerms shiftTerms diffTerms V_terms W_terms J_terms polySW Dstar table2_U1
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  change 16000 * w ^ 5 * (_ / (s * w ^ 5) + s * (_ / (s * w)) - _ / (1 * w)) = _
  simp only [w, p]
  field_simp [hs0.ne', hwne, hpne]
  ring

/-- Exact algebraic identity certifying `40 s^2 w C1''(s) = U_2 >= 0`. -/
lemma U2_eq_factor {n : ℕ} (hn : 13 ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    let p := pVal n
    let w := s ^ p
    40 * s ^ 2 * w * C1_2_fn n s =
      (p + 1) * (4 * p + 5) *
        (18 * p ^ 3 * (s - 1) * w ^ 2 + p ^ 2 * s * (37 * w ^ 2 - 1) +
         18 * p ^ 2 * w ^ 2 + 24 * p * s * w ^ 2 + 6 * p * s + 5 * s * (w ^ 2 - 1)) := by
  intro p w
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hpne : pVal n ≠ 0 := (pVal_pos (by omega)).ne'
  have hwne : s ^ pVal n ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  unfold C1_2_fn C1_c_terms C_c_terms ratSW scaleTerms diffTerms W_terms polySW
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  change 40 * s ^ 2 * w * (_ / (s ^ 2 * w)) = _
  simp only [w, p]
  field_simp [hs0.ne', hwne, hpne]
  ring

/-- Case 2 (`n >= 13`, `p > 4`): `X_ker n` is PSD on `[1, R]` for all `R >= 1`. -/
lemma X_ker_isPSDKernel_ge13 {n : ℕ} (hn : 13 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    IsPSDKernel (Icc 1 R) (X_ker n) := by
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < pVal n := pVal_pos hn1
  have hp1 : 1 ≤ pVal n := by
    unfold pVal
    have : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc : cVal n = 19 / (200 * pVal n) := by
    unfold cVal
    have hnot : ¬ n ≤ 12 := by omega
    simp [hnot]
  set p := pVal n
  have hpne : pVal n ≠ 0 := hp.ne'
  set l := p / 5
  have hl : 0 < l := by positivity
  -- Step 1: Endpoint values at `s = 1`
  have hend1 : A_fn n 1 = 0 ∧ B_fn n 1 = 0 ∧ C_fn n 1 = 0 ∧
      B1_fn n 1 = 0 ∧ C1_fn n 1 = 0 ∧
      C1_1_fn n 1 = (3 / 4) * p * (p + 1) * (4 * p + 5) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold A_fn A_c_terms ratSW scaleTerms diffTerms J_terms polySW; simp; ring
    · unfold B_fn B_c_terms ratSW scaleTerms shiftTerms diffTerms V_terms J_terms polySW
      simp; field_simp [hpne]; ring
    · unfold C_fn C_c_terms ratSW scaleTerms diffTerms W_terms polySW; simp; ring
    · unfold B1_fn B1_c_terms B_c_terms ratSW scaleTerms shiftTerms diffTerms V_terms J_terms polySW
      simp; field_simp [hpne]; ring
    · unfold C1_fn C1_c_terms C_c_terms ratSW scaleTerms diffTerms W_terms polySW
      simp; field_simp [hpne]; ring
    · unfold C1_1_fn C1_c_terms C_c_terms ratSW scaleTerms diffTerms W_terms polySW
      simp only [p]; simp; field_simp [hpne]; ring
  -- Step 2: `C1' >= 0` is weakly increasing on `[1, R]`
  have hC1_2_nn : ∀ s ∈ Icc 1 R, 0 ≤ C1_2_fn n s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    set w := s ^ p
    have hw1 : 1 ≤ w := Real.one_le_rpow hs.1 hp.le
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw1
    have hEq := U2_eq_factor hn hs.1
    dsimp only at hEq
    have hnn : 0 ≤ 40 * s ^ 2 * w * C1_2_fn n s := by
      rw [hEq]
      have hs1 : 0 ≤ s - 1 := sub_nonneg.mpr hs.1
      have hw2 : 0 ≤ w ^ 2 - 1 := by nlinarith
      have h37 : 0 ≤ 37 * w ^ 2 - 1 := by nlinarith
      positivity
    exact nonneg_of_mul_nonneg_right hnn (by positivity)
  have hC1_1_mono : MonotoneOn (C1_1_fn n) (Icc 1 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 R)
      (continuousOn_ratSW _ _ _ _ R)
      (fun s hs => (hasDerivAt_ratSW _ _ _ _ (lt_of_lt_of_le zero_lt_one (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        unfold C1_1_fn
        rw [(hasDerivAt_ratSW _ _ _ _ (lt_of_lt_of_le zero_lt_one (interior_subset hs).1)).deriv]
        exact hC1_2_nn s (interior_subset hs))
  have hC1_1_nn : ∀ s ∈ Icc 1 R, 0 ≤ C1_1_fn n s := fun s hs => by
    have h1 : 0 ≤ C1_1_fn n 1 := by rw [hend1.2.2.2.2.2]; positivity
    exact h1.trans (hC1_1_mono ⟨le_rfl, hR⟩ hs hs.1)
  -- Step 3: `R1(s, t) = B1(s) + t * C1(s)` is PSD on `[1, R]`
  let R1_up : ℝ → ℝ → ℝ := fun s t => B1_fn n s + t * C1_fn n s
  let R1_ker : ℝ → ℝ → ℝ := fun s t => if s ≤ t then R1_up s t else R1_up t s
  let d1R1 : ℝ → ℝ → ℝ := fun s t => B1_1_fn n s + t * C1_1_fn n s
  let d2R1 : ℝ → ℝ → ℝ := fun s _t => C1_fn n s
  let TR1 : ℝ → ℝ → ℝ := fun s t => C1_1_fn n (min s t)
  have hTR1_cont : ContinuousOn (fun p : ℝ × ℝ => TR1 p.1 p.2) (Icc 1 R ×ˢ Icc 1 R) :=
    (continuousOn_ratSW _ _ _ _ R).comp (continuous_fst.min continuous_snd).continuousOn fun p hp =>
      ⟨le_min hp.1.1 hp.2.1, min_le_of_left_le hp.1.2⟩
  have hjR1_nn : ∀ s ∈ Icc 1 R, 0 ≤ d1R1 s s - d2R1 s s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    set w := s ^ p
    have hw1 : 1 ≤ w := Real.one_le_rpow hs.1 hp.le
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw1
    have hEq := U1_eq_table2 hn hs.1
    dsimp only at hEq
    have hnn : 0 ≤ 16000 * w ^ 5 * (d1R1 s s - d2R1 s s) := by
      simp only [d1R1, d2R1]
      rw [hEq]
      have ha : 0 ≤ s - 1 := sub_nonneg.mpr hs.1
      have hb : 0 ≤ w ^ 2 - 1 := by nlinarith
      have hr : 0 ≤ p - 1 := by linarith
      have hD := (Dstar_pos hw1).le
      unfold table2_U1
      positivity
    exact nonneg_of_mul_nonneg_right hnn (by positivity)
  have hR1_psd : IsPSDKernel (Icc 1 R) R1_ker :=
    isPSDKernel_of_left_int_rule hR (Q_up := R1_up) (d1Q := d1R1) (d2Q := d2R1) (T := TR1)
      (hQ_left := fun _ _ => by simp only [R1_up, hend1.2.2.2.1, hend1.2.2.2.2.1]; ring)
      (hd2_left := fun _ _ => by simp only [d2R1, hend1.2.2.2.2.1])
      (hderiv_Q := fun t _ u hu => by
        have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have h1 := hasDerivAt_ratSW p 0 5 (B1_c_terms p) hu0
        have h2 := (hasDerivAt_ratSW p 0 1 (C1_c_terms p) hu0).const_mul t
        have hd := h1.add h2
        convert hd using 1
        · funext x; simp only [R1_up, B1_fn, C1_fn, Pi.add_apply, p]
        · simp only [d1R1, B1_1_fn, C1_1_fn, p])
      (hderiv_d1 := fun u _ v hv => by
        have hd := (hasDerivAt_const v (B1_1_fn n u)).add ((hasDerivAt_id v).mul_const (C1_1_fn n u))
        convert hd using 1
        · funext y; simp only [d1R1, Pi.add_apply, id_eq]
        · simp only [TR1, min_eq_left hv.1]; ring)
      (hderiv_d2 := fun u _ v hv => by
        have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv.1
        have hd := hasDerivAt_ratSW p 0 1 (C1_c_terms p) hv0
        convert hd using 1
        · funext x; simp only [d2R1, C1_fn, p]
        · simp only [TR1, C1_1_fn, min_eq_left hv.2, p])
      (hT_symm := fun u v => by simp only [TR1, min_comm])
      (hT_cont := hTR1_cont)
      (hj_cont := ((continuousOn_ratSW _ _ _ _ R).add
        (continuousOn_id.mul (continuousOn_ratSW _ _ _ _ R))).sub (continuousOn_ratSW _ _ _ _ R))
      (hT_psd := isPSDKernel_min_of_mono hC1_1_nn hC1_1_mono)
      (hj_nn := hjR1_nn)
  -- Step 4: `Q_c(s, t) = e^3 A(s) + e^{-1} f^4 (B(s) + t C(s))` is PSD on `[1, R]`
  let Q_up : ℝ → ℝ → ℝ := fun s t =>
    s ^ (3 * l) * A_fn n s + s ^ (-l) * t ^ (4 * l) * (B_fn n s + t * C_fn n s)
  let Q_ker : ℝ → ℝ → ℝ := fun s t => if s ≤ t then Q_up s t else Q_up t s
  let d1Q : ℝ → ℝ → ℝ := fun s t =>
    s ^ (3 * l) * (A1_fn n s + 3 * l * A_fn n s / s) +
    s ^ (-l) * t ^ (4 * l) * ((B1_deriv_fn n s - l * B_fn n s / s) + t * (C_deriv_fn n s - l * C_fn n s / s))
  let d2Q : ℝ → ℝ → ℝ := fun s t =>
    s ^ (-l) * t ^ (4 * l) * (4 * l * B_fn n s / t + (4 * l + 1) * C_fn n s)
  let TQ : ℝ → ℝ → ℝ := fun s t =>
    4 * l * ((s ^ (4 * l) / s) * (t ^ (4 * l) / t) * R1_ker s t)
  have hR1_cont : ContinuousOn (fun p : ℝ × ℝ => R1_ker p.1 p.2) (Icc 1 R ×ˢ Icc 1 R) := by
    have hrew : ∀ p ∈ Icc 1 R ×ˢ Icc 1 R, R1_ker p.1 p.2 = R1_up (min p.1 p.2) (max p.1 p.2) := by
      intro p _
      simp only [R1_ker]
      rcases le_total p.1 p.2 with h | h
      · simp [h]
      · by_cases heq : p.1 = p.2
        · simp [heq]
        · have hlt : p.2 < p.1 := lt_of_le_of_ne h (Ne.symm heq)
          simp [not_le.mpr hlt, min_eq_right h, max_eq_left h]
    have hmin_c : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := continuous_fst.min continuous_snd
    have hmax_c : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    have hmin_m : ∀ p ∈ Icc 1 R ×ˢ Icc 1 R, min p.1 p.2 ∈ Icc 1 R := fun p hp =>
      ⟨le_min hp.1.1 hp.2.1, min_le_of_left_le hp.1.2⟩
    refine (((continuousOn_ratSW _ _ _ _ R).comp hmin_c.continuousOn hmin_m).add
      (hmax_c.continuousOn.mul ((continuousOn_ratSW _ _ _ _ R).comp hmin_c.continuousOn hmin_m))).congr hrew
  have hrpow_cont_fst : ∀ α : ℝ, ContinuousOn (fun p : ℝ × ℝ => p.1 ^ α) (Icc 1 R ×ˢ Icc 1 R) := fun α p hp =>
    (Real.continuousAt_rpow_const p.1 α (Or.inl (lt_of_lt_of_le zero_lt_one hp.1.1).ne')).comp_continuousWithinAt
      continuousWithinAt_fst
  have hrpow_cont_snd : ∀ α : ℝ, ContinuousOn (fun p : ℝ × ℝ => p.2 ^ α) (Icc 1 R ×ˢ Icc 1 R) := fun α p hp =>
    (Real.continuousAt_rpow_const p.2 α (Or.inl (lt_of_lt_of_le zero_lt_one hp.2.1).ne')).comp_continuousWithinAt
      continuousWithinAt_snd
  have hrpow_cont_1d : ∀ α : ℝ, ContinuousOn (fun s : ℝ => s ^ α) (Icc 1 R) := fun α s hs =>
    (Real.continuousAt_rpow_const s α (Or.inl (lt_of_lt_of_le zero_lt_one hs.1).ne')).continuousWithinAt
  have hTQ_cont : ContinuousOn (fun p : ℝ × ℝ => TQ p.1 p.2) (Icc 1 R ×ˢ Icc 1 R) :=
    continuousOn_const.mul ((((hrpow_cont_fst _).div continuousOn_fst fun p hp =>
      (lt_of_lt_of_le zero_lt_one hp.1.1).ne').mul
      ((hrpow_cont_snd _).div continuousOn_snd fun p hp =>
        (lt_of_lt_of_le zero_lt_one hp.2.1).ne')).mul hR1_cont)
  have hTQ_psd : IsPSDKernel (Icc 1 R) TQ :=
    isPSDKernel_smul (by positivity : 0 ≤ 4 * l)
      (isPSDKernel_congr (fun s => s ^ (4 * l) / s) hR1_psd)
  have hjQ_eq : ∀ s ∈ Icc 1 R, d1Q s s - d2Q s s =
      s ^ (3 * l) * (A1_fn n s + 3 * l * A_fn n s / s + B1_deriv_fn n s -
        5 * l * B_fn n s / s + s * C_deriv_fn n s - (5 * l + 1) * C_fn n s) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have hpow : s ^ (-l) * s ^ (4 * l) = s ^ (3 * l) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    simp only [d1Q, d2Q, hpow]
    field_simp [hs0.ne']
    ring
  have hjQ_nn : ∀ s ∈ Icc 1 R, 0 ≤ d1Q s s - d2Q s s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    set w := s ^ p
    have hw1 : 1 ≤ w := Real.one_le_rpow hs.1 hp.le
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw1
    rw [hjQ_eq s hs]
    have hU0 := U0_eq_table2 hn hs.1
    dsimp only at hU0
    have hnn : 0 ≤ 20000 * w ^ 4 * (A1_fn n s + 3 * l * A_fn n s / s + B1_deriv_fn n s -
        5 * l * B_fn n s / s + s * C_deriv_fn n s - (5 * l + 1) * C_fn n s) := by
      rw [hU0]
      have ha : 0 ≤ s - 1 := sub_nonneg.mpr hs.1
      have hb : 0 ≤ w ^ 2 - 1 := by nlinarith
      have hr : 0 ≤ p - 1 := by linarith
      unfold table2_U0; positivity
    exact mul_nonneg (Real.rpow_pos_of_pos hs0 _).le
      (nonneg_of_mul_nonneg_right hnn (by positivity))
  -- Identities linking `B1, C1` with `B, B', C, C'`
  have hB1_eq : ∀ s > 0, B1_fn n s = (s * B1_deriv_fn n s - l * B_fn n s) / s ^ p := by
    intro s hs0
    have hw0 : 0 < s ^ p := Real.rpow_pos_of_pos hs0 _
    unfold B1_fn B1_deriv_fn B_fn B1_c_terms ratSW
    rw [polySW_append]
    have hsc : polySW s (s ^ p) (scaleTerms (-p / 5) (B_c_terms p)) =
        (-p / 5) * polySW s (s ^ p) (B_c_terms p) := by
      unfold scaleTerms polySW
      induction B_c_terms p with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring
    rw [hsc]
    simp only [pow_zero, pow_one, one_mul, l]
    field_simp [hs0.ne', hw0.ne']
    ring
  have hC1_eq : ∀ s > 0, C1_fn n s = ((4 * l + 1) / (4 * l * s ^ p)) * (s * C_deriv_fn n s - l * C_fn n s) := by
    intro s hs0
    have hw0 : 0 < s ^ p := Real.rpow_pos_of_pos hs0 _
    unfold C1_fn C_deriv_fn C_fn C1_c_terms ratSW
    have hsc1 : ∀ c ts, polySW s (s ^ p) (scaleTerms c ts) = c * polySW s (s ^ p) ts := fun c ts => by
      unfold scaleTerms polySW
      induction ts with
      | nil => simp
      | cons t ts' ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring
    rw [hsc1, polySW_append, hsc1]
    have hwne : s ^ pVal n ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    simp only [pow_zero, pow_one, one_mul, mul_one, l, p]
    field_simp [hs0.ne', hwne, hpne]
    ring
  have hQ_psd : IsPSDKernel (Icc 1 R) Q_ker :=
    isPSDKernel_of_left_int_rule hR (Q_up := Q_up) (d1Q := d1Q) (d2Q := d2Q) (T := TQ)
      (hQ_left := fun _ _ => by simp only [Q_up, hend1.1, hend1.2.1, hend1.2.2.1]; ring)
      (hd2_left := fun _ _ => by simp only [d2Q, hend1.2.1, hend1.2.2.1]; ring)
      (hderiv_Q := fun t _ u hu => by
        have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have hA := (Real.hasDerivAt_rpow_const (p := 3 * l) (Or.inl hu0.ne')).mul
          (hasDerivAt_ratSW p 0 4 (A_c_terms p) hu0)
        have hBC := ((hasDerivAt_ratSW p 0 4 (B_c_terms p) hu0).add
          ((hasDerivAt_ratSW p 0 0 (C_c_terms p) hu0).const_mul t))
        have h2 := ((Real.hasDerivAt_rpow_const (p := -l) (Or.inl hu0.ne')).mul_const (t ^ (4 * l))).mul hBC
        have hd := hA.add h2
        convert hd using 1
        · funext x; simp only [Q_up, A_fn, B_fn, C_fn, Pi.add_apply, Pi.mul_apply, p]
        · simp only [d1Q, A_fn, A1_fn, B_fn, B1_deriv_fn, C_fn, C_deriv_fn, Pi.add_apply, p]
          have he1 : u ^ (3 * l - 1) = u ^ (3 * l) / u := by rw [Real.rpow_sub hu0, Real.rpow_one]
          have he2 : u ^ (-l - 1) = u ^ (-l) / u := by rw [Real.rpow_sub hu0, Real.rpow_one]
          rw [he1, he2]
          field_simp [hu0.ne']
          ring)
      (hderiv_d1 := fun u hu v hv => by
        have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one (hu.1.trans hv.1)
        have h1 := hasDerivAt_const v (u ^ (3 * l) * (A1_fn n u + 3 * l * A_fn n u / u))
        have h2a := (Real.hasDerivAt_rpow_const (p := 4 * l) (Or.inl hv0.ne')).const_mul (u ^ (-l))
        have h2b := (hasDerivAt_const v (B1_deriv_fn n u - l * B_fn n u / u)).add
          ((hasDerivAt_id v).mul_const (C_deriv_fn n u - l * C_fn n u / u))
        have hd := h1.add (h2a.mul h2b)
        convert hd using 1
        · funext y; simp only [d1Q, Pi.add_apply, Pi.mul_apply, id_eq]
        · simp only [TQ, R1_ker, R1_up, hv.1, ↓reduceIte, Pi.add_apply, id_eq]
          rw [hB1_eq u hu0, hC1_eq u hu0]
          have he1 : v ^ (4 * l - 1) = v ^ (4 * l) / v := by rw [Real.rpow_sub hv0, Real.rpow_one]
          have he2 : u ^ (-l) = u ^ (4 * l) / u ^ p := by
            rw [← Real.rpow_sub hu0]; congr 1; simp only [l]; ring
          rw [he1, he2]
          have hw0 : 0 < u ^ p := Real.rpow_pos_of_pos hu0 _
          field_simp [hu0.ne', hv0.ne', hw0.ne', hl.ne']
          ring)
      (hderiv_d2 := fun u hu v hv => by
        have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv.1
        have h1 := (Real.hasDerivAt_rpow_const (p := -l) (Or.inl hv0.ne')).mul_const (u ^ (4 * l))
        have h2 := (((hasDerivAt_ratSW p 0 4 (B_c_terms p) hv0).const_mul (4 * l)).div_const u).add
          ((hasDerivAt_ratSW p 0 0 (C_c_terms p) hv0).const_mul (4 * l + 1))
        have hd := h1.mul h2
        convert hd using 1
        · funext x; simp only [d2Q, B_fn, C_fn, Pi.add_apply, Pi.mul_apply, p]
        · simp only [TQ, R1_ker, R1_up, hv.2, ↓reduceIte, Pi.add_apply]
          rw [hB1_eq v hv0, hC1_eq v hv0]
          have he1 : v ^ (-l - 1) = v ^ (4 * l) / (v * v ^ p) := by
            rw [← Real.rpow_one_add' hv0.le (by positivity : (1 : ℝ) + p ≠ 0), ← Real.rpow_sub hv0]
            congr 1; simp only [l]; ring
          have he2 : v ^ (-l) = v ^ (4 * l) / v ^ p := by
            rw [← Real.rpow_sub hv0]; congr 1; simp only [l]; ring
          rw [he1, he2]
          have hw0 : 0 < v ^ p := Real.rpow_pos_of_pos hv0 _
          simp only [B1_deriv_fn, B_fn, C_deriv_fn, C_fn, p]
          have hwne : v ^ pVal n ≠ 0 := hw0.ne'
          field_simp [hu0.ne', hv0.ne', hwne, hl.ne']
          ring)
      (hT_symm := fun u v => by
        simp only [TQ, R1_ker]
        rcases lt_trichotomy u v with h | rfl | h
        · simp only [h.le, not_le.mpr h, ↓reduceIte]; ring
        · ring
        · simp only [h.le, not_le.mpr h, ↓reduceIte]; ring)
      (hT_cont := hTQ_cont)
      (hj_cont := by
        have hcont : ContinuousOn (fun s => s ^ (3 * l) * (A1_fn n s + 3 * l * A_fn n s / s +
            B1_deriv_fn n s - 5 * l * B_fn n s / s + s * C_deriv_fn n s - (5 * l + 1) * C_fn n s))
            (Icc 1 R) :=
          (hrpow_cont_1d _).mul ((((((continuousOn_ratSW _ _ _ _ R).add
            ((continuousOn_const.mul (continuousOn_ratSW _ _ _ _ R)).div continuousOn_id
              fun s hs => (lt_of_lt_of_le zero_lt_one hs.1).ne')).add
            (continuousOn_ratSW _ _ _ _ R)).sub
            ((continuousOn_const.mul (continuousOn_ratSW _ _ _ _ R)).div continuousOn_id
              fun s hs => (lt_of_lt_of_le zero_lt_one hs.1).ne')).add
            (continuousOn_id.mul (continuousOn_ratSW _ _ _ _ R))).sub
            (continuousOn_const.mul (continuousOn_ratSW _ _ _ _ R)))
        exact hcont.congr hjQ_eq)
      (hT_psd := hTQ_psd)
      (hj_nn := hjQ_nn)
  -- Step 5: Undo congruence `T_X(s, t) = N * (s^l / s) * (t^l / t) * Q_c(s, t)` and apply `X_ker_isPSDKernel_of_TX`!
  let TX : ℝ → ℝ → ℝ := fun s t => NVal n * ((s ^ l / s) * (t ^ l / t) * Q_ker s t)
  have hQ_cont : ContinuousOn (fun p : ℝ × ℝ => Q_ker p.1 p.2) (Icc 1 R ×ˢ Icc 1 R) := by
    have hrew : ∀ p ∈ Icc 1 R ×ˢ Icc 1 R, Q_ker p.1 p.2 = Q_up (min p.1 p.2) (max p.1 p.2) := by
      intro p _
      simp only [Q_ker]
      rcases le_total p.1 p.2 with h | h
      · simp [h]
      · by_cases heq : p.1 = p.2
        · simp [heq]
        · have hlt : p.2 < p.1 := lt_of_le_of_ne h (Ne.symm heq)
          simp [not_le.mpr hlt, min_eq_right h, max_eq_left h]
    have hmin_c : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := continuous_fst.min continuous_snd
    have hmax_c : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    have hmin_m : ∀ p ∈ Icc 1 R ×ˢ Icc 1 R, min p.1 p.2 ∈ Icc 1 R := fun p hp =>
      ⟨le_min hp.1.1 hp.2.1, min_le_of_left_le hp.1.2⟩
    have hmax_m : ∀ p ∈ Icc 1 R ×ˢ Icc 1 R, max p.1 p.2 ∈ Icc 1 R := fun p hp =>
      ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩
    refine (((hrpow_cont_1d _).comp hmin_c.continuousOn hmin_m).mul
        ((continuousOn_ratSW _ _ _ _ R).comp hmin_c.continuousOn hmin_m) |>.add
      ((((hrpow_cont_1d _).comp hmin_c.continuousOn hmin_m).mul
          ((hrpow_cont_1d _).comp hmax_c.continuousOn hmax_m)).mul
        (((continuousOn_ratSW _ _ _ _ R).comp hmin_c.continuousOn hmin_m).add
          (hmax_c.continuousOn.mul ((continuousOn_ratSW _ _ _ _ R).comp hmin_c.continuousOn hmin_m))))).congr hrew
  have hTX_cont : ContinuousOn (fun p : ℝ × ℝ => TX p.1 p.2) (Icc 1 R ×ˢ Icc 1 R) :=
    continuousOn_const.mul ((((hrpow_cont_fst _).div continuousOn_fst fun p hp =>
      (lt_of_lt_of_le zero_lt_one hp.1.1).ne').mul
      ((hrpow_cont_snd _).div continuousOn_snd fun p hp =>
        (lt_of_lt_of_le zero_lt_one hp.2.1).ne')).mul hQ_cont)
  refine X_ker_isPSDKernel_of_TX hn1 hR (TX := TX)
    (hTX_symm := fun s t => by
      simp only [TX, Q_ker]
      rcases lt_trichotomy s t with h | rfl | h
      · simp only [h.le, not_le.mpr h, ↓reduceIte]; ring
      · ring
      · simp only [h.le, not_le.mpr h, ↓reduceIte]; ring)
    (hTX_cont := hTX_cont)
    (hTX_psd := isPSDKernel_smul (NVal_pos n).le
      (isPSDKernel_congr (fun s => s ^ l / s) hQ_psd))
    (hTX_eq := fun s hs t ht => by
      have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hs.1.trans ht.1)
      simp only [TX, Q_ker, Q_up, ht.1, ↓reduceIte, hc]
      congr 1
      have hA : A_fn n s = (19 / 200) * (s * J1_fn n s + 4 * l * J_m3 n s) := by
        rw [J_m3_eq_ratSW n hs0]
        unfold A_fn J1_fn A_c_terms ratSW
        have hsc : ∀ c ts, polySW s (s ^ p) (scaleTerms c ts) = c * polySW s (s ^ p) ts := fun c ts => by
          unfold scaleTerms polySW
          induction ts with
          | nil => simp
          | cons t ts' ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
        rw [hsc, polySW_append, hsc]
        simp only [pow_zero, pow_one, one_mul, l]
        have hw0 : 0 < s ^ p := Real.rpow_pos_of_pos hs0 _
        field_simp [hs0.ne', hw0.ne']; ring
      have hB : B_fn n s = p * s * V1_fn n s - (19 / 200) * s * J1_fn n s := by
        unfold B_fn V1_fn J1_fn B_c_terms ratSW
        have hsc : ∀ c ts, polySW s (s ^ p) (scaleTerms c ts) = c * polySW s (s ^ p) ts := fun c ts => by
          unfold scaleTerms polySW
          induction ts with
          | nil => simp
          | cons t ts' ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
        have hsh : ∀ ts, polySW s (s ^ p) (shiftTerms 0 4 ts) = (s ^ p) ^ 4 * polySW s (s ^ p) ts := fun ts => by
          unfold shiftTerms polySW
          induction ts with
          | nil => simp
          | cons t ts' ih =>
            simp only [List.map_cons, List.sum_cons, add_zero, pow_add] at ih ⊢
            rw [ih]; ring
        rw [polySW_append, hsc, hsh, hsc]
        simp only [pow_zero, pow_one, one_mul, mul_one]
        have hw0 : 0 < s ^ p := Real.rpow_pos_of_pos hs0 _
        field_simp [hs0.ne', hw0.ne']; ring
      have hC : C_fn n s = (p + 1) * s * W1_fn n s := by
        unfold C_fn W1_fn C_c_terms ratSW
        have hsc : ∀ c ts, polySW s (s ^ p) (scaleTerms c ts) = c * polySW s (s ^ p) ts := fun c ts => by
          unfold scaleTerms polySW
          induction ts with
          | nil => simp
          | cons t ts' ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
        rw [hsc]
        simp only [pow_zero, pow_one, mul_one]
        field_simp [hs0.ne']; ring
      rw [hA, hB, hC]
      have hs1 : s ^ l * s ^ (3 * l) = s ^ (4 * p / 5) := by
        rw [← Real.rpow_add hs0]; congr 1; simp only [l]; ring
      have hs2 : s ^ l * s ^ (-l) = 1 := by
        rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
      have hs3 : s ^ (4 * p / 5 - 1) = s ^ (4 * p / 5) / s := by rw [Real.rpow_sub hs0, Real.rpow_one]
      have ht1 : t ^ l * t ^ (4 * l) = t ^ p := by
        rw [← Real.rpow_add ht0]; congr 1; simp only [l]; ring
      have ht2 : t ^ (p - 1) = t ^ p / t := by rw [Real.rpow_sub ht0, Real.rpow_one]
      have ht3 : t ^ (p / 5 - 1) = t ^ l / t := by rw [Real.rpow_sub ht0, Real.rpow_one]
      rw [hs3, ht2, ht3]
      calc
        s ^ l / s * (t ^ l / t) *
            (s ^ (3 * l) * (19 / 200 * (s * J1_fn n s + 4 * l * J_m3 n s)) +
              s ^ (-l) * t ^ (4 * l) *
                (p * s * V1_fn n s - 19 / 200 * s * J1_fn n s + t * ((p + 1) * s * W1_fn n s)))
          = (s ^ l * s ^ (3 * l)) / s * (t ^ l / t) * (19 / 200 * (s * J1_fn n s + 4 * l * J_m3 n s)) +
            (s ^ l * s ^ (-l)) / s * ((t ^ l * t ^ (4 * l)) / t) *
              (p * s * V1_fn n s - 19 / 200 * s * J1_fn n s + t * ((p + 1) * s * W1_fn n s)) := by ring
        _ = s ^ (4 * p / 5) / s * (t ^ l / t) * (19 / 200 * (s * J1_fn n s + 4 * l * J_m3 n s)) +
            1 / s * (t ^ p / t) *
              (p * s * V1_fn n s - 19 / 200 * s * J1_fn n s + t * ((p + 1) * s * W1_fn n s)) := by
              rw [hs1, hs2, ht1]
        _ = _ := by
              simp only [l]; field_simp [hs0.ne', ht0.ne', hp.ne']; ring)

/-! ### Proposition 7.1 and full `(n, 3)` trace inequality for all `n >= 4` -/

/-- **Proposition 7.1**: For every integer `n >= 4`, the symmetric kernel `X_ker n` is PSD on `[1, infty)`. -/
theorem X_ker_isPSDKernel {n : ℕ} (hn : 4 ≤ n) :
    IsPSDKernel (Ici 1) (X_ker n) := by
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun s _ t _ => X_ker_symm n s t, fun r x c hx => ?_⟩
  cases r with
  | zero => simp
  | succ r' =>
    obtain ⟨imax, _, hmax⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
    set R := x imax
    have hR : 1 ≤ R := hx imax
    have hIcc : IsPSDKernel (Icc 1 R) (X_ker n) := by
      by_cases hle : n ≤ 12
      · exact X_ker_isPSDKernel_le12 hn hle hR
      · exact X_ker_isPSDKernel_ge13 (by omega) hR
    exact (isPSDKernel_iff_quadratic.mp hIcc).2 (r' + 1) x c fun i =>
      ⟨hx i, hmax i (Finset.mem_univ i)⟩

/-- **Theorem 1(i) for all `(n, 3)` with `n >= 4`**:
For every `n >= 4`, every finite dimension, and all `A, B >= 0`,
`Tr((A^{n/3} B)^3) <= A_{n, 3}(A, B)`. -/
theorem bmv_n3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 4 ≤ n) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (altTrace n 3 A B).re ≤ (wordAvg n 3 A B).re := by
  refine three_letter_anchor_kernel_criterion (n := n) (by omega) (K := K_m3 n)
    (fun a ha => K_m3_isPSDKernel (by omega) ha (Z_ker_isPSDKernel hn) (X_ker_isPSDKernel hn))
    (fun x hx y hy z hz => K_m3_cyclic_split (by omega) hx hy hz)
    hA hB

end
end RefinedBMV
