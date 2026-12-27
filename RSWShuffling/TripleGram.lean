module

public import RSWShuffling.SharedPlacement

@[expose] public section

/-!
# Exact Projected Gram Matrices for the Triple Family (`eq:T4` and `G_0`)

This file proves the exact closed-form Gram matrices for the triple-family partition
`lambda = (3, 2^k, 1^m)` (`k >= 1`, `m >= 0`, `c = 3 + 2k`, `r = 2k + 1`, `n = 3 + 2k + m`)
on `AltVec n (2 * k + 1)` without interpolation grids:
1. The universal shifted-binomial gap inner product identity
   `C(g, a) * C(g, b) = sum_u C(a, u) * C(b, u) * C(g + u, a + b)`,
   giving exact closed forms for arbitrary degree-1, degree-2, and degree-3 gap vectors.
2. Exact raw inner products of `U_tr, V_tr` via 3 closed-form `k`-polynomial sums.
3. Exact contractions `iotaU H_tr`, `iotaU V_tr`, `iotaU U_tr` and the identity
   `(I - P) U_tr = ((2k - 1)/2) (I - P) H_tr + (3/2) (I - P) V_tr`.
4. The projected Gram matrix `G_triple_mat` (`eq:T4`, `triple_gram_mpos`) for all `k >= 1, m >= 0`,
   and the complementary `m = 0` Gram matrix `G0_triple_mat` (`triple_gram_m0`) for all `k >= 1`.
-/

namespace RSWShuffling

open scoped BigOperators

/-! ## Section 1: Universal Shifted-Binomial Gap Inner Product Identity -/

section UniversalGapDot

/-- Chu-Vandermonde shifted product identity:
`C(g, a) * C(g, b) = sum_{u=0}^{min(a,b)} C(a, u) * C(b, u) * C(g + u, a + b)`. -/
lemma choose_mul_choose_shift (g a b : ℕ) :
    g.choose a * g.choose b =
      ∑ u ∈ Finset.range (min a b + 1), a.choose u * b.choose u * (g + u).choose (a + b) := by
  rw [choose_mul_choose_eq_sum g a b]
  have hvand : ∀ u ∈ Finset.range (min a b + 1),
      (g + u).choose (a + b) =
        ∑ t ∈ Finset.range (min a b + 1), g.choose (a + b - t) * u.choose t := by
    intro u hu
    have humin : u ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [Nat.add_choose_eq]
    have hsub : (Finset.range (min a b + 1)).image (fun t => (a + b - t, t)) ⊆
        Finset.antidiagonal (a + b) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      have htmin : t ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      exact Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel (by omega))
    have hzero : ∀ p ∈ Finset.antidiagonal (a + b),
        p ∉ (Finset.range (min a b + 1)).image (fun t => (a + b - t, t)) →
        g.choose p.1 * u.choose p.2 = 0 := by
      intro ⟨x, y⟩ hxy hnot
      have hsum : x + y = a + b := Finset.mem_antidiagonal.mp hxy
      have hygt : min a b < y := by
        by_contra hle
        apply hnot
        refine Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext (by omega) rfl
      rw [Nat.choose_eq_zero_of_lt (by omega : u < y), mul_zero]
    rw [← Finset.sum_subset hsub hzero,
      Finset.sum_image (fun t₁ _ t₂ _ h => congrArg Prod.snd h)]
  conv_rhs =>
    rw [Finset.sum_congr rfl fun u hu => by rw [hvand u hu, Finset.mul_sum]]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htmin : t ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hta : t ≤ a := le_trans htmin (min_le_left a b)
  have htb : t ≤ b := le_trans htmin (min_le_right a b)
  have hpull : (∑ u ∈ Finset.range (min a b + 1), a.choose u * b.choose u * (g.choose (a + b - t) * u.choose t)) =
      (∑ u ∈ Finset.range (min a b + 1), a.choose u * (b.choose u * u.choose t)) * g.choose (a + b - t) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [hpull]
  congr 1
  have hshift : (∑ u ∈ Finset.range (min a b + 1), a.choose u * (b.choose u * u.choose t)) =
      b.choose t * ∑ v ∈ Finset.range (a - t + 1), a.choose (a - t - v) * (b - t).choose v := by
    have hsplit : (∑ u ∈ Finset.range (min a b + 1), a.choose u * (b.choose u * u.choose t)) =
        ∑ v ∈ Finset.range (min a b - t + 1), a.choose (t + v) * (b.choose (t + v) * (t + v).choose t) := by
      symm
      refine Finset.sum_bij_ne_zero (fun v _ _ => t + v) ?_ ?_ ?_ ?_
      · intro v hv _; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hv; omega)
      · intro v₁ _ _ v₂ _ _ h; omega
      · intro u hu hne
        have htu : t ≤ u := by
          by_contra hlt
          exact hne (by rw [Nat.choose_eq_zero_of_lt (by omega : u < t), mul_zero, mul_zero])
        refine ⟨u - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega), ?_, by omega⟩
        have hEq : t + (u - t) = u := by omega
        rw [hEq]; exact hne
      · intro _ _ _; rfl
    rw [hsplit]
    have hinner : ∀ v ∈ Finset.range (min a b - t + 1),
        a.choose (t + v) * (b.choose (t + v) * (t + v).choose t) =
        b.choose t * (a.choose (a - t - v) * (b - t).choose v) := by
      intro v hv
      have hvle : v ≤ min a b - t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      have htv_a : t + v ≤ a := by omega
      have hmul := Nat.choose_mul (n := b) (k := t + v) (s := t) (by omega)
      have hsub1 : t + v - t = v := by omega
      rw [hsub1] at hmul
      rw [hmul, ← Nat.choose_symm htv_a, show a - (t + v) = a - t - v by omega]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro v hv hnot
    simp only [Finset.mem_range] at hv hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : b - t < v), mul_zero]
  rw [hshift]
  have hvand2 : (∑ v ∈ Finset.range (a - t + 1), a.choose (a - t - v) * (b - t).choose v) =
      (a + (b - t)).choose (a - t) := by
    rw [Nat.add_choose_eq]
    refine Finset.sum_bij (fun v _ => (a - t - v, v)) ?_ ?_ ?_ ?_
    · intro v hv
      have hvle : v ≤ a - t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      exact Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hvle)
    · intro _ _ _ _ h; exact congrArg Prod.snd h
    · intro ⟨x, y⟩ hxy
      have hsum : x + y = a - t := Finset.mem_antidiagonal.mp hxy
      refine ⟨y, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
    · intro _ _; rfl
  rw [hvand2, show a + (b - t) = a + b - t by omega]
  have hsymm : (a + b - t).choose (a - t) = (a + b - t).choose b := by
    rw [← Nat.choose_symm (by omega : a - t ≤ a + b - t), show a + b - t - (a - t) = b by omega]
  rw [hsymm, mul_comm (b.choose t)]
  have h1 := Nat.choose_mul (n := a + b - t) (k := b) (s := t) htb
  have h2 := Nat.choose_mul (n := a + b - t) (k := a) (s := t) hta
  rw [h1, h2]
  congr 1
  rw [← Nat.choose_symm (by omega : b - t ≤ a + b - t - t), show a + b - t - t - (b - t) = a - t by omega]

/-- Shifted weak-composition binomial sum: for `u i <= a i` and `u i <= b i`, shifting each
coordinate by `u i` turns `sum_{g in WeakComp m M} prod_i C(g_i + u_i, a_i + b_i)` into
`C(M + sum u + m - 1, m - 1 + sum (a + b))`. -/
lemma sum_weakComp_prod_choose_shift {m : ℕ} (hm : 1 ≤ m) (M : ℕ) (a b u : Fin m → ℕ)
    (hu : ∀ i, u i ≤ a i ∧ u i ≤ b i) :
    (∑ g : WeakComp m M, ∏ i : Fin m, (g.1 i + u i).choose (a i + b i)) =
      (M + (∑ i : Fin m, u i) + m - 1).choose (m - 1 + ∑ i : Fin m, (a i + b i)) := by
  let U : ℕ := ∑ i : Fin m, u i
  let f : WeakComp m M → WeakComp m (M + U) := fun g =>
    ⟨fun i => g.1 i + u i, by rw [Finset.sum_add_distrib, g.2]⟩
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h
    apply Subtype.ext; funext i
    have hi := congrFun (congrArg Subtype.val h) i
    dsimp only [f] at hi; omega
  have hsum_img : (∑ g : WeakComp m M, ∏ i : Fin m, (g.1 i + u i).choose (a i + b i)) =
      ∑ h ∈ Finset.univ.image f, ∏ i : Fin m, (h.1 i).choose (a i + b i) := by
    rw [Finset.sum_image (fun g₁ _ g₂ _ h => hf_inj h)]
  rw [hsum_img]
  have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset (WeakComp m (M + U))) := Finset.subset_univ _
  have hzero : ∀ h ∈ (Finset.univ : Finset (WeakComp m (M + U))), h ∉ Finset.univ.image f →
      (∏ i : Fin m, (h.1 i).choose (a i + b i)) = 0 := by
    intro h _ hnot
    have hex : ∃ i : Fin m, h.1 i < u i := by
      by_contra hall
      push Not at hall
      apply hnot
      refine Finset.mem_image.mpr ⟨⟨fun i => h.1 i - u i, ?_⟩, Finset.mem_univ _, ?_⟩
      · have hadd : (∑ i : Fin m, (h.1 i - u i)) + U = ∑ i : Fin m, h.1 i := by
          dsimp only [U]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hall i)
        rw [h.2] at hadd; exact Nat.add_right_cancel hadd
      · apply Subtype.ext; funext i; exact Nat.sub_add_cancel (hall i)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hlt : h.1 i < a i + b i := by have := hu i; omega
    exact Nat.choose_eq_zero_of_lt hlt
  rw [Finset.sum_subset hsub hzero]
  exact sum_weakComp_prod_choose m hm (M + U) (fun i => a i + b i)

/-- Universal inner product formula for ANY two gap monomials `gapMonom a` and `gapMonom b`
on `AltIdx n d`:
`vecDot (gapMonom a) (gapMonom b) = sum_u (prod_i C(a_i, u_i) * C(b_i, u_i)) * C(n + sum u, d + sum a + sum b)`. -/
theorem vecDot_gapMonom_shift {n d : ℕ} (hd : d ≤ n) (a b : Fin (d + 1) → ℕ) :
    vecDot (gapMonom (n := n) (r := d) a) (gapMonom (n := n) (r := d) b) =
      ∑ u ∈ Fintype.piFinset (fun i : Fin (d + 1) => Finset.range (min (a i) (b i) + 1)),
        (∏ i : Fin (d + 1), (((a i).choose (u i) * (b i).choose (u i) : ℕ) : ℝ)) *
        (((n + ∑ i : Fin (d + 1), u i).choose (d + (∑ i : Fin (d + 1), a i) + ∑ i : Fin (d + 1), b i) : ℕ) : ℝ) := by
  have hnat : (∑ S : AltIdx n d,
      (∏ i : Fin (d + 1), (gapVec S i).choose (a i)) *
      (∏ i : Fin (d + 1), (gapVec S i).choose (b i))) =
      ∑ u ∈ Fintype.piFinset (fun i : Fin (d + 1) => Finset.range (min (a i) (b i) + 1)),
        (∏ i : Fin (d + 1), (a i).choose (u i) * (b i).choose (u i)) *
        (n + ∑ i : Fin (d + 1), u i).choose (d + (∑ i : Fin (d + 1), a i) + ∑ i : Fin (d + 1), b i) := by
    have hstep1 : ∀ S : AltIdx n d,
        (∏ i : Fin (d + 1), (gapVec S i).choose (a i)) *
        (∏ i : Fin (d + 1), (gapVec S i).choose (b i)) =
        ∑ u ∈ Fintype.piFinset (fun i : Fin (d + 1) => Finset.range (min (a i) (b i) + 1)),
          (∏ i : Fin (d + 1), (a i).choose (u i) * (b i).choose (u i)) *
          (∏ i : Fin (d + 1), (gapVec S i + u i).choose (a i + b i)) := by
      intro S
      rw [← Finset.prod_mul_distrib]
      have hprod : (∏ i : Fin (d + 1), (gapVec S i).choose (a i) * (gapVec S i).choose (b i)) =
          ∏ i : Fin (d + 1), ∑ u ∈ Finset.range (min (a i) (b i) + 1),
            (a i).choose u * (b i).choose u * (gapVec S i + u).choose (a i + b i) :=
        Finset.prod_congr rfl fun i _ => choose_mul_choose_shift (gapVec S i) (a i) (b i)
      rw [hprod, show (∏ i : Fin (d + 1), ∑ u ∈ Finset.range (min (a i) (b i) + 1),
          (a i).choose u * (b i).choose u * (gapVec S i + u).choose (a i + b i)) =
          ∑ u ∈ Fintype.piFinset (fun i : Fin (d + 1) => Finset.range (min (a i) (b i) + 1)),
            ∏ i : Fin (d + 1), (a i).choose (u i) * (b i).choose (u i) * (gapVec S i + u i).choose (a i + b i) by
        simp only [Finset.prod_attach_univ, Finset.prod_sum, Finset.sum_univ_pi]]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun S _ => hstep1 S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hu_le : ∀ i : Fin (d + 1), u i ≤ a i ∧ u i ≤ b i := by
      intro i
      have hi := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hu) i)
      omega
    rw [Fintype.sum_equiv (altIdxEquivWeakComp hd)
        (fun S => ∏ i : Fin (d + 1), (gapVec S i + u i).choose (a i + b i))
        (fun g : WeakComp (d + 1) (n - d) => ∏ i : Fin (d + 1), (g.1 i + u i).choose (a i + b i))
        (fun _ => rfl)]
    rw [sum_weakComp_prod_choose_shift (by omega) (n - d) a b u hu_le]
    have h1 : n - d + (∑ i : Fin (d + 1), u i) + (d + 1) - 1 = n + ∑ i : Fin (d + 1), u i := by omega
    have h2 : d + 1 - 1 + ∑ i : Fin (d + 1), (a i + b i) =
        d + (∑ i : Fin (d + 1), a i) + ∑ i : Fin (d + 1), b i := by
      rw [Finset.sum_add_distrib]; omega
    rw [h1, h2]
  have hR := congrArg (Nat.cast (R := ℝ)) hnat
  simpa only [vecDot, gapMonom, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod] using hR

/-- Basis unit exponent vector `e_p` on `Fin m`. -/
def unitExp {m : ℕ} (p : Fin m) : Fin m → ℕ :=
  fun i => if i = p then 1 else 0

/-- Sum of two unit exponent vectors `e_a + e_b` on `Fin m`. -/
def pairExp {m : ℕ} (a b : Fin m) : Fin m → ℕ :=
  fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0)

/-- Sum of three unit exponent vectors `e_a + e_b + e_c` on `Fin m`. -/
def tripleExp {m : ℕ} (a b c : Fin m) : Fin m → ℕ :=
  fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)

lemma sum_unitExp {m : ℕ} (p : Fin m) : ∑ i : Fin m, unitExp p i = 1 := by
  simp [unitExp]

lemma sum_pairExp {m : ℕ} (a b : Fin m) : ∑ i : Fin m, pairExp a b i = 2 := by
  simp [pairExp, Finset.sum_add_distrib]

lemma sum_tripleExp {m : ℕ} (a b c : Fin m) : ∑ i : Fin m, tripleExp a b c i = 3 := by
  simp [tripleExp, Finset.sum_add_distrib]

/-- Degree-2 gap monomial `M_{ab} = gapMonom (e_a + e_b)` on `AltVec n d`. -/
noncomputable def M2Vec (n d : ℕ) (a b : Fin (d + 1)) : AltVec n d :=
  gapMonom (n := n) (r := d) (pairExp a b)

/-- Ordered index pairs `a <= b` in `Fin m`. -/
def ordPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 ≤ p.2)

/-- Ordered index triples `i <= j <= l` in `Fin m`. -/
def ordTriples (m : ℕ) : Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.filter (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)

/-- Exact degree-`2 x 2` inner product for ANY coefficient tables `X, Y` supported on `ordPairs (d + 1)`:
`<sum X M, sum Y M> = S(X) S(Y) C(n, d+4) + (sum_p R_p(X) R_p(Y)) C(n+1, d+4) + (sum_{a<=b} X_{ab} Y_{ab}) C(n+2, d+4)`. -/
theorem vecDot_deg2_universal {n d : ℕ} (hd : d ≤ n) (X Y : Fin (d + 1) × Fin (d + 1) → ℝ) :
    let VX : AltVec n d := ∑ ab ∈ ordPairs (d + 1), X ab • M2Vec n d ab.1 ab.2
    let VY : AltVec n d := ∑ ab ∈ ordPairs (d + 1), Y ab • M2Vec n d ab.1 ab.2
    let SX : ℝ := ∑ ab ∈ ordPairs (d + 1), X ab
    let SY : ℝ := ∑ ab ∈ ordPairs (d + 1), Y ab
    let RX : Fin (d + 1) → ℝ := fun p => ∑ ab ∈ ordPairs (d + 1), (pairExp ab.1 ab.2 p : ℝ) * X ab
    let RY : Fin (d + 1) → ℝ := fun p => ∑ ab ∈ ordPairs (d + 1), (pairExp ab.1 ab.2 p : ℝ) * Y ab
    vecDot VX VY =
      SX * SY * ((n.choose (d + 4) : ℕ) : ℝ) +
      (∑ p : Fin (d + 1), RX p * RY p) * (((n + 1).choose (d + 4) : ℕ) : ℝ) +
      (∑ ab ∈ ordPairs (d + 1), X ab * Y ab) * (((n + 2).choose (d + 4) : ℕ) : ℝ) := by
  intro VX VY SX SY RX RY
  -- Helper: evaluate `vecDot (M2Vec n d a b) (M2Vec n d c e)` directly from `vecDot_gapMonom_shift`!
  have hMdot : ∀ ab ce : Fin (d + 1) × Fin (d + 1), ab ∈ ordPairs (d + 1) → ce ∈ ordPairs (d + 1) →
      vecDot (M2Vec n d ab.1 ab.2) (M2Vec n d ce.1 ce.2) =
        ((n.choose (d + 4) : ℕ) : ℝ) +
        (∑ p : Fin (d + 1), (pairExp ab.1 ab.2 p : ℝ) * (pairExp ce.1 ce.2 p : ℝ)) *
          (((n + 1).choose (d + 4) : ℕ) : ℝ) +
        (if ab = ce then (1 : ℝ) else 0) * (((n + 2).choose (d + 4) : ℕ) : ℝ) := by
    intro ⟨a, b⟩ ⟨c, e⟩ hab hce
    have hab_le : a ≤ b := (Finset.mem_filter.mp hab).2
    have hce_le : c ≤ e := (Finset.mem_filter.mp hce).2
    unfold M2Vec
    rw [vecDot_gapMonom_shift hd (pairExp a b) (pairExp c e)]
    rw [sum_pairExp a b, sum_pairExp c e, show d + 2 + 2 = d + 4 by omega]
    set U := Fintype.piFinset (fun i : Fin (d + 1) => Finset.range (min (pairExp a b i) (pairExp c e i) + 1))
    -- Every `u in U` has `sum_i u i <= 2` (since `u i <= pairExp a b i` and `sum pairExp a b = 2`)!
    have hsum_le2 : ∀ u ∈ U, ∑ i : Fin (d + 1), u i ≤ 2 := by
      intro u hu
      calc ∑ i, u i ≤ ∑ i, pairExp a b i := Finset.sum_le_sum fun i _ => by
              have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hu) i); omega
        _ = 2 := sum_pairExp a b
    -- Split `U` by `sum u in {0, 1, 2}`!
    let U0 := U.filter (fun u => ∑ i : Fin (d + 1), u i = 0)
    let U1 := U.filter (fun u => ∑ i : Fin (d + 1), u i = 1)
    let U2 := U.filter (fun u => ∑ i : Fin (d + 1), u i = 2)
    have hU_eq : U = U0 ∪ U1 ∪ U2 := by
      ext u; simp only [U0, U1, U2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        have hs := hsum_le2 u hu
        rcases (by omega : (∑ i : Fin (d + 1), u i) = 0 ∨ (∑ i : Fin (d + 1), u i) = 1 ∨ (∑ i : Fin (d + 1), u i) = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hu, h⟩)
        · exact Or.inl (Or.inr ⟨hu, h⟩)
        · exact Or.inr ⟨hu, h⟩
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
    have hd01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd012 : Disjoint (U0 ∪ U1) U2 := Finset.disjoint_left.mpr fun u h1 h2 => by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    rw [hU_eq, Finset.sum_union hd012, Finset.sum_union hd01]
    -- 1. U0 = {fun _ => 0}
    have hU0 : U0 = {fun _ => 0} := by
      ext u; simp only [U0, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h0⟩; funext i
        have hi : u i = 0 := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
        exact hi
      · rintro rfl; exact ⟨fun _ => Nat.zero_lt_succ _, by simp⟩
    have hsum0 : (∑ u ∈ U0, (∏ i : Fin (d + 1), (((pairExp a b i).choose (u i) * (pairExp c e i).choose (u i) : ℕ) : ℝ)) *
        (((n + ∑ i, u i).choose (d + 4) : ℕ) : ℝ)) = ((n.choose (d + 4) : ℕ) : ℝ) := by
      rw [hU0, Finset.sum_singleton]; simp
    -- 2. U1 bijects with `{p : Fin (d+1) | pairExp a b p >= 1 and pairExp c e p >= 1}` via `unitExp p`!
    have hsum1 : (∑ u ∈ U1, (∏ i : Fin (d + 1), (((pairExp a b i).choose (u i) * (pairExp c e i).choose (u i) : ℕ) : ℝ)) *
        (((n + ∑ i, u i).choose (d + 4) : ℕ) : ℝ)) =
        (∑ p : Fin (d + 1), (pairExp a b p : ℝ) * (pairExp c e p : ℝ)) * (((n + 1).choose (d + 4) : ℕ) : ℝ) := by
      have hU1_sub : U1 = (Finset.univ.filter (fun p : Fin (d + 1) => 1 ≤ min (pairExp a b p) (pairExp c e p))).image unitExp := by
        ext u; simp only [U1, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hu, h1⟩
          have hex : ∃ p : Fin (d + 1), u p = 1 := by
            by_contra hall; push Not at hall
            have hle : ∀ i, u i = 0 := by
              intro i
              have hi : u i ≤ 1 := by
                have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
              have hne := hall i; omega
            have h0 : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ => hle i
            omega
          rcases hex with ⟨p, hp⟩
          have hrest : ∀ i, i ≠ p → u i = 0 := by
            intro i hne
            have hsum_er : ∑ j ∈ Finset.univ.erase p, u j = 0 := by
              have hadd := Finset.add_sum_erase Finset.univ u (Finset.mem_univ p)
              omega
            exact (Finset.sum_eq_zero_iff.mp hsum_er) i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
          refine ⟨p, by have := hu p; omega, ?_⟩
          funext i; dsimp only [unitExp]; split_ifs with h
          · subst h; exact hp.symm
          · exact (hrest i h).symm
        · rintro ⟨p, hp, rfl⟩
          refine ⟨fun i => ?_, sum_unitExp p⟩
          dsimp only [unitExp]; split_ifs with h
          · subst h; omega
          · omega
      rw [hU1_sub, Finset.sum_image (fun p₁ _ p₂ _ h => by
        have := congrFun h p₁; simp [unitExp] at this; exact this)]
      rw [Finset.sum_mul]
      have hterm1 : ∀ p : Fin (d + 1),
          (∏ i : Fin (d + 1), (((pairExp a b i).choose (unitExp p i) * (pairExp c e i).choose (unitExp p i) : ℕ) : ℝ)) *
          (((n + ∑ i, unitExp p i).choose (d + 4) : ℕ) : ℝ) =
          (pairExp a b p : ℝ) * (pairExp c e p : ℝ) * (((n + 1).choose (d + 4) : ℕ) : ℝ) := by
        intro p
        rw [sum_unitExp p]
        congr 1
        rw [Finset.prod_eq_single p]
        · simp [unitExp]
        · intro i _ hne; simp [unitExp, hne]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [Finset.sum_congr rfl fun p _ => hterm1 p]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hzero : pairExp a b p = 0 ∨ pairExp c e p = 0 := by omega
      rcases hzero with h | h <;> simp [h]
    -- 3. U2 = {pairExp a b} if (a, b) = (c, e), else empty!
    have hsum2 : (∑ u ∈ U2, (∏ i : Fin (d + 1), (((pairExp a b i).choose (u i) * (pairExp c e i).choose (u i) : ℕ) : ℝ)) *
        (((n + ∑ i, u i).choose (d + 4) : ℕ) : ℝ)) =
        (if (a, b) = (c, e) then (1 : ℝ) else 0) * (((n + 2).choose (d + 4) : ℕ) : ℝ) := by
      have hpair_eq : pairExp a b = pairExp c e ↔ (a, b) = (c, e) := by
        constructor
        · intro h
          have ha_pos : 0 < pairExp c e a := by rw [← h]; simp [pairExp]
          have hb_pos : 0 < pairExp c e b := by rw [← h]; simp [pairExp]
          have hc_pos : 0 < pairExp a b c := by rw [h]; simp [pairExp]
          have he_pos : 0 < pairExp a b e := by rw [h]; simp [pairExp]
          have ha_in : a = c ∨ a = e := by dsimp [pairExp] at ha_pos; split_ifs at ha_pos <;> omega
          have hb_in : b = c ∨ b = e := by dsimp [pairExp] at hb_pos; split_ifs at hb_pos <;> omega
          have hc_in : c = a ∨ c = b := by dsimp [pairExp] at hc_pos; split_ifs at hc_pos <;> omega
          have he_in : e = a ∨ e = b := by dsimp [pairExp] at he_pos; split_ifs at he_pos <;> omega
          have hab' : a.val ≤ b.val := hab_le
          have hce' : c.val ≤ e.val := hce_le
          have h1 : a = c := by
            rcases ha_in with rfl | rfl
            · rfl
            · rcases hc_in with hca | hcb
              · exact hca.symm
              · exact le_antisymm (le_trans hab_le (hcb ▸ le_rfl)) hce_le
          subst h1
          have h2 : b = e := by
            have hbe := congrFun h b
            dsimp [pairExp] at hbe
            by_cases hba : b = a
            · subst hba
              by_cases hea : e = b
              · exact hea.symm
              · have hne : b ≠ e := Ne.symm hea
                simp [hne] at hbe
            · simp [hba] at hbe
              by_cases hbe' : b = e
              · exact hbe'
              · simp [hbe'] at hbe
          exact Prod.ext rfl h2
        · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      have hU2 : ∀ u, u ∈ U2 ↔ u = pairExp a b ∧ (a, b) = (c, e) := by
        intro u; simp only [U2, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        constructor
        · rintro ⟨hu, h2⟩
          have hle_ab : ∀ i, u i ≤ pairExp a b i := fun i => by have := hu i; omega
          have hle_ce : ∀ i, u i ≤ pairExp c e i := fun i => by have := hu i; omega
          have heq_ab : u = pairExp a b := by
            funext i
            by_contra hne
            have hlt : u i < pairExp a b i := lt_of_le_of_ne (hle_ab i) hne
            have hsum_lt : ∑ j, u j < ∑ j, pairExp a b j :=
              Finset.sum_lt_sum (fun j _ => hle_ab j) ⟨i, Finset.mem_univ i, hlt⟩
            rw [h2, sum_pairExp] at hsum_lt; omega
          have heq_ce : u = pairExp c e := by
            funext i
            by_contra hne
            have hlt : u i < pairExp c e i := lt_of_le_of_ne (hle_ce i) hne
            have hsum_lt : ∑ j, u j < ∑ j, pairExp c e j :=
              Finset.sum_lt_sum (fun j _ => hle_ce j) ⟨i, Finset.mem_univ i, hlt⟩
            rw [h2, sum_pairExp] at hsum_lt; omega
          exact ⟨heq_ab, hpair_eq.mp (heq_ab.symm.trans heq_ce)⟩
        · rintro ⟨rfl, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨fun i => by omega, sum_pairExp a b⟩
      by_cases hEq : (a, b) = (c, e)
      · rw [ite_eq_left hEq, one_mul]
        have hsing : U2 = {pairExp a b} := by ext u; rw [hU2, Finset.mem_singleton]; simp [hEq]
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        rw [hsing, Finset.sum_singleton, sum_pairExp]
        simp
      · rw [ite_eq_right hEq, zero_mul]
        have hemp : U2 = ∅ := by ext u; rw [hU2]; simp [hEq]
        rw [hemp, Finset.sum_empty]
    rw [hsum0, hsum1, hsum2]
  -- Now expand `vecDot VX VY` linearly using `hMdot`!
  dsimp only [VX, VY]
  rw [vecDot_sum_left]
  have h1 : (∑ ab ∈ ordPairs (d + 1), vecDot (X ab • M2Vec n d ab.1 ab.2)
      (∑ ce ∈ ordPairs (d + 1), Y ce • M2Vec n d ce.1 ce.2)) =
      ∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1),
        X ab * Y ce * vecDot (M2Vec n d ab.1 ab.2) (M2Vec n d ce.1 ce.2) := by
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [vecDot_smul_left, vecDot_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ce _ => by rw [vecDot_smul_right]; ring
  rw [h1]
  have h2 : (∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1),
      X ab * Y ce * vecDot (M2Vec n d ab.1 ab.2) (M2Vec n d ce.1 ce.2)) =
      (∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1), X ab * Y ce) * ((n.choose (d + 4) : ℕ) : ℝ) +
      (∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1),
        X ab * Y ce * ∑ p : Fin (d + 1), (pairExp ab.1 ab.2 p : ℝ) * (pairExp ce.1 ce.2 p : ℝ)) *
          (((n + 1).choose (d + 4) : ℕ) : ℝ) +
      (∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1),
        X ab * Y ce * (if ab = ce then (1 : ℝ) else 0)) * (((n + 2).choose (d + 4) : ℕ) : ℝ) := by
    simp only [Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ce hce => ?_
    rw [hMdot ab ce hab hce]; ring
  rw [h2]
  have hS_eq : (∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1), X ab * Y ce) = SX * SY := by
    dsimp only [SX, SY]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ab _ => by rw [Finset.mul_sum]
  have hR_eq : (∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1),
      X ab * Y ce * ∑ p : Fin (d + 1), (pairExp ab.1 ab.2 p : ℝ) * (pairExp ce.1 ce.2 p : ℝ)) =
      ∑ p : Fin (d + 1), RX p * RY p := by
    have hswap : ∀ ab : Fin (d + 1) × Fin (d + 1),
        (∑ ce ∈ ordPairs (d + 1), X ab * Y ce *
          ∑ p : Fin (d + 1), (pairExp ab.1 ab.2 p : ℝ) * (pairExp ce.1 ce.2 p : ℝ)) =
        ∑ p : Fin (d + 1), ((pairExp ab.1 ab.2 p : ℝ) * X ab) * RY p := by
      intro ab
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [RY]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ce _ => by ring
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [RX]; rw [Finset.sum_mul]
  have hD_eq : (∑ ab ∈ ordPairs (d + 1), ∑ ce ∈ ordPairs (d + 1),
      X ab * Y ce * (if ab = ce then (1 : ℝ) else 0)) = ∑ ab ∈ ordPairs (d + 1), X ab * Y ab := by
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.sum_eq_single ab]
    · simp
    · intro ce _ hne; simp [hne.symm]
    · intro h; exact absurd hab h
  rw [hS_eq, hR_eq, hD_eq]

end UniversalGapDot

/-! ## Section 2: Triple-Family Gap Vectors `H_tr, U_tr, V_tr` and Raw Inner Products -/

section TripleGapVectors

/-- Coefficient `U_{ab}` from `paper.tex` Section 5.1 (`r = 2k + 1`, `0 <= a <= b <= r`). -/
def U_tr_coeff (k a b : ℕ) : ℝ :=
  let r := 2 * k + 1
  let x := (a / 2 : ℕ)
  let y := ((b - a) / 2 : ℕ)
  let z := ((r - b) / 2 : ℕ)
  if a % 2 = 1 ∧ (b - a) % 2 = 0 ∧ (r - b) % 2 = 0 then (2 * x + y : ℕ)
  else if a % 2 = 0 ∧ (b - a) % 2 = 1 ∧ (r - b) % 2 = 0 then (x + z : ℕ)
  else if a % 2 = 0 ∧ (b - a) % 2 = 0 ∧ (r - b) % 2 = 1 then (y + 2 * z : ℕ)
  else (x + 2 * y + z : ℕ)

/-- Coefficient `V_{ab}` from `paper.tex` Section 5.1 (`r = 2k + 1`, `0 <= a <= b <= r`). -/
def V_tr_coeff (k a b : ℕ) : ℝ :=
  let r := 2 * k + 1
  if a % 2 = 0 ∧ (b - a) % 2 = 1 ∧ (r - b) % 2 = 0 then 1
  else if a % 2 = 1 ∧ (b - a) % 2 = 1 ∧ (r - b) % 2 = 1 then -1
  else 0

/-- Constant-value gap sum `H_tr = sum_{a<=b} M_{ab}` on `AltVec n (2k + 1)`. -/
noncomputable def H_tr (n k : ℕ) : AltVec n (2 * k + 1) :=
  ∑ ab ∈ ordPairs (2 * k + 2), M2Vec n (2 * k + 1) ab.1 ab.2

/-- First reversal-invariant basis vector `U_tr = sum_{a<=b} U_{ab} M_{ab}` on `AltVec n (2k + 1)`. -/
noncomputable def U_tr (n k : ℕ) : AltVec n (2 * k + 1) :=
  ∑ ab ∈ ordPairs (2 * k + 2), U_tr_coeff k ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2

/-- Second reversal-invariant basis vector `V_tr = sum_{a<=b} V_{ab} M_{ab}` on `AltVec n (2k + 1)`. -/
noncomputable def V_tr (n k : ℕ) : AltVec n (2 * k + 1) :=
  ∑ ab ∈ ordPairs (2 * k + 2), V_tr_coeff k ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2

/-- `H_tr n k` is the constant vector with value `C(n - (2k + 1), 2)`. -/
lemma H_tr_eq_const {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    H_tr n k = (((n - (2 * k + 1)).choose 2 : ℕ) : ℝ) • gapMonom (n := n) (r := 2 * k + 1) (fun _ => 0) := by
  funext S
  have hsum_g : ∑ i : Fin (2 * k + 2), gapVec S i = n - (2 * k + 1) := sum_gapVec hn S
  have hLHS : H_tr n k S =
      ∑ ab ∈ ordPairs (2 * k + 2),
        if ab.1 = ab.2 then ((gapVec S ab.1).choose 2 : ℝ)
        else (gapVec S ab.1 : ℝ) * (gapVec S ab.2 : ℝ) := by
    unfold H_tr M2Vec gapMonom
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Finset.prod_eq_single a]
      · simp [pairExp]
      · intro i _ hne; simp [pairExp, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [ite_eq_right hab]
      have hprod : (∏ i : Fin (2 * k + 2), ((gapVec S i).choose (pairExp a b i) : ℝ)) =
          ∏ i ∈ ({a, b} : Finset (Fin (2 * k + 2))), ((gapVec S i).choose (pairExp a b i) : ℝ) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [pairExp, hi.1, hi.2]
      rw [hprod, Finset.prod_pair hab]
      simp [pairExp, hab, Ne.symm hab]
  rw [hLHS]
  -- Algebraic identity: `sum_{a<=b} (if a=b then C(g_a,2) else g_a g_b) = C(sum g_i, 2)`!
  have hsq : ((∑ i : Fin (2 * k + 2), (gapVec S i : ℝ)) ^ 2 -
      ∑ i : Fin (2 * k + 2), (gapVec S i : ℝ)) / 2 =
      ∑ ab ∈ ordPairs (2 * k + 2),
        if ab.1 = ab.2 then ((gapVec S ab.1).choose 2 : ℝ)
        else (gapVec S ab.1 : ℝ) * (gapVec S ab.2 : ℝ) := by
    have hsq_expand : (∑ i : Fin (2 * k + 2), (gapVec S i : ℝ)) ^ 2 =
        (∑ i : Fin (2 * k + 2), (gapVec S i : ℝ) ^ 2) +
        2 * ∑ ab ∈ (ordPairs (2 * k + 2)).filter (fun p => p.1 ≠ p.2), (gapVec S ab.1 : ℝ) * (gapVec S ab.2 : ℝ) := by
      rw [sq, Finset.sum_mul]
      have hpair : (∑ i : Fin (2 * k + 2), (gapVec S i : ℝ) * ∑ j : Fin (2 * k + 2), (gapVec S j : ℝ)) =
          ∑ p : Fin (2 * k + 2) × Fin (2 * k + 2), (gapVec S p.1 : ℝ) * (gapVec S p.2 : ℝ) := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hpair]
      let P_eq := (Finset.univ : Finset (Fin (2 * k + 2) × Fin (2 * k + 2))).filter (fun p => p.1 = p.2)
      let P_lt := (Finset.univ : Finset (Fin (2 * k + 2) × Fin (2 * k + 2))).filter (fun p => p.1 < p.2)
      let P_gt := (Finset.univ : Finset (Fin (2 * k + 2) × Fin (2 * k + 2))).filter (fun p => p.2 < p.1)
      have hun : (Finset.univ : Finset (Fin (2 * k + 2) × Fin (2 * k + 2))) = P_eq ∪ P_lt ∪ P_gt := by
        ext ⟨a, b⟩; simp only [P_eq, P_lt, P_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy a b with h | h | h <;> tauto
      have hd1 : Disjoint P_eq P_lt := Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (P_eq ∪ P_lt) P_gt := Finset.disjoint_left.mpr fun p h1 h2 => by
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
      rw [hun, Finset.sum_union hd2, Finset.sum_union hd1]
      have hEq_sum : (∑ p ∈ P_eq, (gapVec S p.1 : ℝ) * (gapVec S p.2 : ℝ)) =
          ∑ i : Fin (2 * k + 2), (gapVec S i : ℝ) ^ 2 := by
        refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp => by rw [(Finset.mem_filter.mp hp).2, sq])
      have hGt_sum : (∑ p ∈ P_gt, (gapVec S p.1 : ℝ) * (gapVec S p.2 : ℝ)) =
          ∑ p ∈ P_lt, (gapVec S p.1 : ℝ) * (gapVec S p.2 : ℝ) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun p _ => mul_comm _ _)
      have hLt_eq : P_lt = (ordPairs (2 * k + 2)).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨a, b⟩; simp only [P_lt, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_iff_le_and_ne
      rw [hEq_sum, hGt_sum, hLt_eq]; ring
    rw [hsq_expand]
    have hord_split : ordPairs (2 * k + 2) =
        (ordPairs (2 * k + 2)).filter (fun p => p.1 = p.2) ∪
        (ordPairs (2 * k + 2)).filter (fun p => p.1 ≠ p.2) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hord_disj : Disjoint ((ordPairs (2 * k + 2)).filter (fun p => p.1 = p.2))
        ((ordPairs (2 * k + 2)).filter (fun p => p.1 ≠ p.2)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_rhs => rw [hord_split, Finset.sum_union hord_disj]
    have hdiag : (∑ ab ∈ (ordPairs (2 * k + 2)).filter (fun p => p.1 = p.2),
        if ab.1 = ab.2 then ((gapVec S ab.1).choose 2 : ℝ)
        else (gapVec S ab.1 : ℝ) * (gapVec S ab.2 : ℝ)) =
        ((∑ i : Fin (2 * k + 2), (gapVec S i : ℝ) ^ 2) - ∑ i : Fin (2 * k + 2), (gapVec S i : ℝ)) / 2 := by
      have hbij : (∑ ab ∈ (ordPairs (2 * k + 2)).filter (fun p => p.1 = p.2),
          if ab.1 = ab.2 then ((gapVec S ab.1).choose 2 : ℝ)
          else (gapVec S ab.1 : ℝ) * (gapVec S ab.2 : ℝ)) =
          ∑ i : Fin (2 * k + 2), ((gapVec S i).choose 2 : ℝ) := by
        refine Finset.sum_bij (fun ab _ => ab.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩, rfl⟩)
          (fun ab hab => by rw [ite_eq_left (Finset.mem_filter.mp hab).2])
      rw [hbij]
      simp_rw [nat_choose_two_real]
      rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hoff : (∑ ab ∈ (ordPairs (2 * k + 2)).filter (fun p => p.1 ≠ p.2),
        if ab.1 = ab.2 then ((gapVec S ab.1).choose 2 : ℝ)
        else (gapVec S ab.1 : ℝ) * (gapVec S ab.2 : ℝ)) =
        ∑ ab ∈ (ordPairs (2 * k + 2)).filter (fun p => p.1 ≠ p.2), (gapVec S ab.1 : ℝ) * (gapVec S ab.2 : ℝ) :=
      Finset.sum_congr rfl fun ab hab => ite_eq_right (Finset.mem_filter.mp hab).2
    rw [hdiag, hoff]; ring
  rw [← hsq]
  have hcast : (∑ i : Fin (2 * k + 2), (gapVec S i : ℝ)) = ((n - (2 * k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hsum_g
  rw [hcast, Pi.smul_apply, smul_eq_mul, nat_choose_two_real]
  simp only [gapMonom, Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, mul_one]
  ring

/-- Any constant vector on `AltVec n (2 * k + 1)` (odd exterior degree!) is killed by `projAlt n (2 * k)`. -/
lemma projAlt_const_odd {n k : ℕ} (hn : 2 * k + 1 ≤ n) (c : ℝ) :
    projAlt n (2 * k) (fun _ : AltIdx n (2 * k + 1) => c) = 0 := by
  have hconst : (fun _ : AltIdx n (2 * k + 1) => c) = wedgeU n (2 * k) (fun _ : AltIdx n (2 * k) => c) := by
    funext S
    rw [wedgeU]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsign_alt : ∀ j : Fin (2 * k + 1),
        insertSign (S.1.erase (S.1.orderEmbOfFin S.2 j)) (S.1.orderEmbOfFin S.2 j) = (-1 : ℝ) ^ j.val := by
      intro j
      unfold insertSign
      congr 1
      have hcard : ((S.1.erase (S.1.orderEmbOfFin S.2 j)).filter (fun y => y < S.1.orderEmbOfFin S.2 j)).card =
          (Finset.range j.val).card := by
        refine Finset.card_bij (fun y hy => (S.1.orderIsoOfFin S.2).symm ⟨y, Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1⟩ |>.val) ?_ ?_ ?_
        · intro y hy
          have hy_lt := (Finset.mem_filter.mp hy).2
          have hy_mem := Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
          rw [Finset.mem_range]
          have hlt := (S.1.orderIsoOfFin S.2).lt_iff_lt.mp (by
            show ((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm ⟨y, hy_mem⟩)).1 <
              ((S.1.orderIsoOfFin S.2) j).1
            simp [hy_lt])
          exact hlt
        · intro y₁ hy₁ y₂ hy₂ h
          have h1 := Fin.ext h
          have h2 := congrArg (fun idx => ((S.1.orderIsoOfFin S.2) idx).1) h1
          simpa using h2
        · intro t ht
          have htj : t < j.val := Finset.mem_range.mp ht
          let idx : Fin (2 * k + 1) := ⟨t, lt_trans htj j.isLt⟩
          refine ⟨S.1.orderEmbOfFin S.2 idx, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem S.1 S.2 idx⟩, ?_⟩
            · exact ne_of_lt ((S.1.orderEmbOfFin S.2).strictMono (by exact htj))
            · exact (S.1.orderEmbOfFin S.2).strictMono (by exact htj)
          · have : (S.1.orderIsoOfFin S.2).symm ⟨S.1.orderEmbOfFin S.2 idx, Finset.orderEmbOfFin_mem S.1 S.2 idx⟩ = idx :=
              (S.1.orderIsoOfFin S.2).symm_apply_apply idx
            rw [this]
      rw [hcard, Finset.card_range]
    have hbij : (∑ x ∈ S.1, insertSign (S.1.erase x) x * c) =
        ∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ j.val * c := by
      symm
      refine Finset.sum_bij (fun j _ => S.1.orderEmbOfFin S.2 j)
        (fun j _ => Finset.orderEmbOfFin_mem S.1 S.2 j)
        (fun _ _ _ _ h => (S.1.orderEmbOfFin S.2).injective h)
        (fun x hx => by
          have hxR : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hxR with ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, rfl⟩)
        (fun j _ => by rw [hsign_alt j])
    have hsum_dite : (∑ x : Fin n, if _h : x ∈ S.1 then insertSign (S.1.erase x) x * c else 0) =
        ∑ x ∈ S.1, insertSign (S.1.erase x) x * c := by
      rw [← Finset.sum_subset (Finset.subset_univ S.1) (fun x _ hx => dite_eq_right hx)]
      exact Finset.sum_congr rfl fun x hx => dite_eq_left hx
    rw [hsum_dite, hbij, ← Finset.sum_mul]
    have halt : (∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ j.val) = 1 := by
      clear hn hsign_alt hbij hsum_dite S
      induction k with
      | zero => simp
      | succ k ih =>
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
          have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
          rw [h1, h2]; ring
    rw [halt, one_mul]
  rw [hconst]
  -- `projAlt n r (wedgeU n r g) = 0` because `vecDot (projAlt (wedgeU g)) (projAlt (wedgeU g)) = 0`!
  rw [← vecDot_self_eq_zero_iff]
  have h1 : vecDot (projAlt n (2 * k) (wedgeU n (2 * k) (fun _ => c)))
      (projAlt n (2 * k) (wedgeU n (2 * k) (fun _ => c))) =
      vecDot (wedgeU n (2 * k) (fun _ => c)) (projAlt n (2 * k) (wedgeU n (2 * k) (fun _ => c))) := by
    rw [vecDot_projAlt_left, projAlt_idempotent (by omega)]
  rw [h1, vecDot_comm, ← vecDot_iotaU_eq_wedgeU, iotaU_projAlt (by omega)]
  simp [vecDot]

/-- `projAlt n (2 * k) (H_tr n k) = 0` for all `2 * k + 1 <= n`. -/
lemma projAlt_H_tr_zero {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    projAlt n (2 * k) (H_tr n k) = 0 := by
  rw [H_tr_eq_const hn]
  have hfn : (((n - (2 * k + 1)).choose 2 : ℕ) : ℝ) • gapMonom (n := n) (r := 2 * k + 1) (fun _ => 0) =
      fun _ : AltIdx n (2 * k + 1) => (((n - (2 * k + 1)).choose 2 : ℕ) : ℝ) := by
    funext S; simp [gapMonom]
  rw [hfn]
  exact projAlt_const_odd hn _

/-- Sign `(-1)^C(2k+1, 2) = (-1)^k` for reversal on `AltVec n (2k + 1)`. -/
lemma neg_one_pow_choose_odd (k : ℕ) : (-1 : ℝ) ^ ((2 * k + 1).choose 2) = (-1 : ℝ) ^ k := by
  have hc : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
    rw [h2, Nat.mul_div_right _ (by norm_num)]
  rw [hc, mul_comm, pow_mul]
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hodd]

/-- Reversal of `M2Vec n (2 * k + 1) a b`: `revAlt n (2k + 1) (M2Vec a b) = (-1)^k • M2Vec b.rev a.rev`. -/
lemma revAlt_M2Vec {n k : ℕ} (a b : Fin (2 * k + 2)) :
    revAlt n (2 * k + 1) (M2Vec n (2 * k + 1) a b) =
      (-1 : ℝ) ^ k • M2Vec n (2 * k + 1) b.rev a.rev := by
  funext S
  rw [revAlt_apply, neg_one_pow_choose_odd k, Pi.smul_apply, smul_eq_mul]
  congr 1
  unfold M2Vec gapMonom
  refine Fintype.prod_equiv (Function.Involutive.toPerm Fin.rev Fin.rev_rev) _ _ fun i => ?_
  rw [gapVec_mapAltIdx_revPerm S i]
  congr 2
  change pairExp a b i = pairExp b.rev a.rev i.rev
  unfold pairExp
  have h1 : (i = a) ↔ (i.rev = a.rev) := ⟨fun h => h ▸ rfl, fun h => Fin.rev_injective h⟩
  have h2 : (i = b) ↔ (i.rev = b.rev) := ⟨fun h => h ▸ rfl, fun h => Fin.rev_injective h⟩
  simp only [h1, h2]; omega

lemma U_tr_coeff_rev (k a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 * k + 1) :
    U_tr_coeff k (2 * k + 1 - b) (2 * k + 1 - a) = U_tr_coeff k a b := by
  unfold U_tr_coeff; dsimp only
  have h1 : 2 * k + 1 - a - (2 * k + 1 - b) = b - a := by omega
  have h2 : 2 * k + 1 - (2 * k + 1 - a) = a := by omega
  rw [h1, h2]
  have hpar : (a % 2 = 1 ∧ (b - a) % 2 = 0 ∧ (2 * k + 1 - b) % 2 = 0) ∨
      (a % 2 = 0 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 0) ∨
      (a % 2 = 0 ∧ (b - a) % 2 = 0 ∧ (2 * k + 1 - b) % 2 = 1) ∨
      (a % 2 = 1 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 1) := by omega
  rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · simp [h1, h2, h3]; ring
  · simp [h1, h2, h3]; ring
  · simp [h1, h2, h3]; ring
  · simp [h1, h2, h3]; ring

lemma V_tr_coeff_rev (k a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 * k + 1) :
    V_tr_coeff k (2 * k + 1 - b) (2 * k + 1 - a) = V_tr_coeff k a b := by
  unfold V_tr_coeff; dsimp only
  have h1 : 2 * k + 1 - a - (2 * k + 1 - b) = b - a := by omega
  have h2 : 2 * k + 1 - (2 * k + 1 - a) = a := by omega
  rw [h1, h2]
  have hpar : (a % 2 = 1 ∧ (b - a) % 2 = 0 ∧ (2 * k + 1 - b) % 2 = 0) ∨
      (a % 2 = 0 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 0) ∨
      (a % 2 = 0 ∧ (b - a) % 2 = 0 ∧ (2 * k + 1 - b) % 2 = 1) ∨
      (a % 2 = 1 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 1) := by omega
  rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

lemma revAlt_ordPairs_sum {n k : ℕ} (f : ℕ → ℕ → ℝ)
    (hf : ∀ a b, a ≤ b → b ≤ 2 * k + 1 → f (2 * k + 1 - b) (2 * k + 1 - a) = f a b) :
    revAlt n (2 * k + 1) (∑ ab ∈ ordPairs (2 * k + 2), f ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2) =
      (-1 : ℝ) ^ k • ∑ ab ∈ ordPairs (2 * k + 2), f ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2 := by
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_bij (fun ab _ => (ab.2.rev, ab.1.rev)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    have hle : a.val ≤ b.val := (Finset.mem_filter.mp hab).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (2 * k + 2 - (b.val + 1)) ≤ (2 * k + 2 - (a.val + 1)); omega
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    rcases Prod.mk.inj h with ⟨hb, ha⟩
    exact Prod.ext (Fin.rev_injective ha) (Fin.rev_injective hb)
  · intro ⟨c, d⟩ hcd
    have hle : c.val ≤ d.val := (Finset.mem_filter.mp hcd).2
    refine ⟨(d.rev, c.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    change (2 * k + 2 - (d.val + 1)) ≤ (2 * k + 2 - (c.val + 1)); omega
  · intro ⟨a, b⟩ hab
    have hle : a.val ≤ b.val := (Finset.mem_filter.mp hab).2
    have hb : b.val ≤ 2 * k + 1 := by omega
    rw [map_smul, revAlt_M2Vec, smul_comm]
    congr 2
    have ha' : a.rev.val = 2 * k + 1 - a.val := by rw [Fin.val_rev]; omega
    have hb' : b.rev.val = 2 * k + 1 - b.val := by rw [Fin.val_rev]; omega
    rw [ha', hb', hf a.val b.val hle hb]

lemma revAlt_H_tr (n k : ℕ) : revAlt n (2 * k + 1) (H_tr n k) = (-1 : ℝ) ^ k • H_tr n k := by
  have h := revAlt_ordPairs_sum (n := n) (k := k) (fun _ _ => (1 : ℝ)) (fun _ _ _ _ => rfl)
  simpa [H_tr] using h

lemma revAlt_U_tr (n k : ℕ) : revAlt n (2 * k + 1) (U_tr n k) = (-1 : ℝ) ^ k • U_tr n k :=
  revAlt_ordPairs_sum (U_tr_coeff k) (U_tr_coeff_rev k)

lemma revAlt_V_tr (n k : ℕ) : revAlt n (2 * k + 1) (V_tr n k) = (-1 : ℝ) ^ k • V_tr n k :=
  revAlt_ordPairs_sum (V_tr_coeff k) (V_tr_coeff_rev k)

lemma projRevAlt_of_revAlt_eq {n k : ℕ} (hn : 1 ≤ n) (X : AltVec n (2 * k + 1))
    (hX : revAlt n (2 * k + 1) X = (-1 : ℝ) ^ k • X) :
    projRevAlt n (2 * k) ((-1 : ℝ) ^ k) (projAlt n (2 * k) X) = projAlt n (2 * k) X := by
  have hsgn : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h1 : projRevAlt n (2 * k) ((-1 : ℝ) ^ k) X = projAlt n (2 * k) X := by
    change projAlt n (2 * k) ((1 / 2 : ℝ) • (X + (-1 : ℝ) ^ k • revAlt n (2 * k + 1) X)) = projAlt n (2 * k) X
    rw [hX, smul_smul, hsgn, one_smul]
    have h2 : (1 / 2 : ℝ) • (X + X) = X := by funext S; simp; ring
    rw [h2]
  rw [← h1, projRevAlt_idem hn hsgn]

/-! ### Exact `k`-Polynomials for Raw Inner Products of `U_tr` and `V_tr` -/

/-- Closed-form linear formulas for `U_tr_coeff k` and `V_tr_coeff k` on the 4 parity classes. -/
lemma U_tr_coeff_parity (k : ℕ) :
    (∀ i j, i ≤ j → j ≤ k → U_tr_coeff k (2 * i) (2 * j) = 2 * (k : ℝ) - (i : ℝ) - (j : ℝ)) ∧
    (∀ i j, i ≤ j → j ≤ k → U_tr_coeff k (2 * i) (2 * j + 1) = (k : ℝ) + (i : ℝ) - (j : ℝ)) ∧
    (∀ i j, i < j → j ≤ k → U_tr_coeff k (2 * i + 1) (2 * j) = (k : ℝ) + (j : ℝ) - (i : ℝ) - 2) ∧
    (∀ i j, i ≤ j → j ≤ k → U_tr_coeff k (2 * i + 1) (2 * j + 1) = (i : ℝ) + (j : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hj; unfold U_tr_coeff
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show (2 * j - 2 * i) / 2 = j - i by omega, show (2 * k + 1 - 2 * j) / 2 = k - j by omega]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hij, Nat.cast_sub hj]; ring
  · intro i j hij hj; unfold U_tr_coeff
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show (2 * i) / 2 = i by omega, show (2 * k + 1 - (2 * j + 1)) / 2 = k - j by omega]
    rw [Nat.cast_add, Nat.cast_sub hj]; ring
  · intro i j hij hj; unfold U_tr_coeff
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show (2 * i + 1) / 2 = i by omega, show (2 * j - (2 * i + 1)) / 2 = j - i - 1 by omega,
      show (2 * k + 1 - 2 * j) / 2 = k - j by omega]
    have h1 : ((j - i - 1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
      have : i + 1 ≤ j := by omega
      rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h1, Nat.cast_sub hj]; ring
  · intro i j hij hj; unfold U_tr_coeff
    rw [ite_eq_left (by omega)]
    rw [show (2 * i + 1) / 2 = i by omega, show (2 * j + 1 - (2 * i + 1)) / 2 = j - i by omega]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hij]; ring

lemma V_tr_coeff_parity (k : ℕ) :
    (∀ i j, i ≤ j → j ≤ k → V_tr_coeff k (2 * i) (2 * j) = 0) ∧
    (∀ i j, i ≤ j → j ≤ k → V_tr_coeff k (2 * i) (2 * j + 1) = 1) ∧
    (∀ i j, i < j → j ≤ k → V_tr_coeff k (2 * i + 1) (2 * j) = -1) ∧
    (∀ i j, i ≤ j → j ≤ k → V_tr_coeff k (2 * i + 1) (2 * j + 1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hj; unfold V_tr_coeff; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro i j hij hj; unfold V_tr_coeff; rw [ite_eq_left (by omega)]
  · intro i j hij hj; unfold V_tr_coeff; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro i j hij hj; unfold V_tr_coeff; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Elementary power sums over `Finset.range m` in `ℝ`. -/
lemma sum_range_pow1 (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow2 (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow3 (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ) ^ 3) = ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Split any sum over `ordPairs (2 * k + 2)` into the 4 parity blocks indexed by `(i, j) in range (k + 1)`. -/
lemma sum_ordPairs_parity (k : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ ab ∈ ordPairs (2 * k + 2), f ab.1.val ab.2.val) =
      (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), f (2 * i) (2 * j)) +
      (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), f (2 * i) (2 * j + 1)) +
      (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), f (2 * i + 1) (2 * j)) +
      (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), f (2 * i + 1) (2 * j + 1)) := by
  let P00 := (ordPairs (2 * k + 2)).filter (fun p => p.1.val % 2 = 0 ∧ p.2.val % 2 = 0)
  let P01 := (ordPairs (2 * k + 2)).filter (fun p => p.1.val % 2 = 0 ∧ p.2.val % 2 = 1)
  let P10 := (ordPairs (2 * k + 2)).filter (fun p => p.1.val % 2 = 1 ∧ p.2.val % 2 = 0)
  let P11 := (ordPairs (2 * k + 2)).filter (fun p => p.1.val % 2 = 1 ∧ p.2.val % 2 = 1)
  have hun : ordPairs (2 * k + 2) = P00 ∪ P01 ∪ P10 ∪ P11 := by
    ext p; simp only [P00, P01, P10, P11, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases (by omega : p.1.val % 2 = 0 ∨ p.1.val % 2 = 1) with h1 | h1 <;>
        rcases (by omega : p.2.val % 2 = 0 ∨ p.2.val % 2 = 1) with h2 | h2
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h1, h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h1, h2⟩))
      · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
      · exact Or.inr ⟨hp, h1, h2⟩
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint P00 P01 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [P00, P01, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (P00 ∪ P01) P10 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [P00, P01, P10, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hd3 : Disjoint (P00 ∪ P01 ∪ P10) P11 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [P00, P01, P10, P11, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [hun, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hbij : ∀ (pa pb : ℕ) (hpa : pa < 2) (hpb : pb < 2),
      (∑ p ∈ (ordPairs (2 * k + 2)).filter (fun p => p.1.val % 2 = pa ∧ p.2.val % 2 = pb), f p.1.val p.2.val) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (if pa > pb then i + 1 else i) (k + 1), f (2 * i + pa) (2 * j + pb) := by
    intro pa pb hpa hpb
    rw [← Finset.sum_sigma (Finset.range (k + 1)) (fun i => Finset.Ico (if pa > pb then i + 1 else i) (k + 1))
      (fun x => f (2 * x.1 + pa) (2 * x.2 + pb))]
    refine Finset.sum_bij (fun p _ => ⟨p.1.val / 2, p.2.val / 2⟩) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
      have hle : a.val ≤ b.val := hab.1
      split_ifs <;> omega
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      rcases h₁ with ⟨_, ha1, hb1⟩; rcases h₂ with ⟨_, ha2, hb2⟩
      change a₁.val % 2 = pa at ha1; change b₁.val % 2 = pb at hb1
      change a₂.val % 2 = pa at ha2; change b₂.val % 2 = pb at hb2
      have e1 : a₁.val / 2 = a₂.val / 2 := congrArg Sigma.fst heq
      have e2 : b₁.val / 2 = b₂.val / 2 := by
        have := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq; exact this
      exact Prod.ext (Fin.ext (show a₁.val = a₂.val by omega)) (Fin.ext (show b₁.val = b₂.val by omega))
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hij
      have hlt1 : 2 * i + pa < 2 * k + 2 := by omega
      have hlt2 : 2 * j + pb < 2 * k + 2 := by omega
      have hle : 2 * i + pa ≤ 2 * j + pb := by split_ifs at hij <;> omega
      refine ⟨(⟨2 * i + pa, hlt1⟩, ⟨2 * j + pb, hlt2⟩), ?_, ?_⟩
      · simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hle, by omega, by omega⟩
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    · intro ⟨a, b⟩ hab
      simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      rcases hab with ⟨_, ha, hb⟩
      congr 1 <;> dsimp <;> omega
  have h00 := hbij 0 0 (by omega) (by omega)
  have h01 := hbij 0 1 (by omega) (by omega)
  have h10 := hbij 1 0 (by omega) (by omega)
  have h11 := hbij 1 1 (by omega) (by omega)
  simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte, Nat.zero_lt_one, add_zero] at h00 h01 h10 h11
  simp only [show ¬ (1 : ℕ) < 0 by omega, ↓reduceIte] at h01
  dsimp only [P00, P01, P10, P11]
  rw [h00, h01, h10, h11]

/-- Helper: `sum_{j in Ico a m} g j = (sum_{j in range m} g j) - (sum_{j in range a} g j)` for `a <= m`. -/
lemma sum_Ico_eq_sub_range {a m : ℕ} (ham : a ≤ m) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico a m, g j) = (∑ j ∈ Finset.range m, g j) - ∑ j ∈ Finset.range a, g j := by
  have h := Finset.sum_range_add_sum_Ico g ham
  linarith

/-- Exact closed forms for `S(U), S(V), R_p(U), R_p(V), dotR, dotD` of `U_tr` and `V_tr`. -/
lemma triple_raw_sums (k : ℕ) :
    let X : Fin (2 * k + 2) × Fin (2 * k + 2) → ℝ := fun ab => U_tr_coeff k ab.1.val ab.2.val
    let Y : Fin (2 * k + 2) × Fin (2 * k + 2) → ℝ := fun ab => V_tr_coeff k ab.1.val ab.2.val
    let RU : Fin (2 * k + 2) → ℝ := fun p => ∑ ab ∈ ordPairs (2 * k + 2), (pairExp ab.1 ab.2 p : ℝ) * X ab
    let RV : Fin (2 * k + 2) → ℝ := fun p => ∑ ab ∈ ordPairs (2 * k + 2), (pairExp ab.1 ab.2 p : ℝ) * Y ab
    (∑ ab ∈ ordPairs (2 * k + 2), X ab) = 2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 ∧
    (∑ ab ∈ ordPairs (2 * k + 2), Y ab) = (k : ℝ) + 1 ∧
    (∑ p : Fin (2 * k + 2), RU p * RU p) =
      8 * (k : ℝ) ^ 5 + 24 * (k : ℝ) ^ 4 + 80 / 3 * (k : ℝ) ^ 3 + 16 * (k : ℝ) ^ 2 + 16 / 3 * (k : ℝ) ∧
    (∑ p : Fin (2 * k + 2), RU p * RV p) =
      16 / 3 * (k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 20 / 3 * (k : ℝ) ∧
    (∑ p : Fin (2 * k + 2), RV p * RV p) =
      2 / 3 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 10 / 3 * (k : ℝ) + 2 ∧
    (∑ ab ∈ ordPairs (2 * k + 2), X ab * X ab) =
      7 / 3 * (k : ℝ) ^ 4 + 4 * (k : ℝ) ^ 3 + 11 / 3 * (k : ℝ) ^ 2 + 2 * (k : ℝ) ∧
    (∑ ab ∈ ordPairs (2 * k + 2), X ab * Y ab) =
      -1 / 3 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 + 4 / 3 * (k : ℝ) ∧
    (∑ ab ∈ ordPairs (2 * k + 2), Y ab * Y ab) = ((k : ℝ) + 1) ^ 2 := by
  intro X Y RU RV
  rcases U_tr_coeff_parity k with ⟨hU00, hU01, hU10, hU11⟩
  rcases V_tr_coeff_parity k with ⟨hV00, hV01, hV10, hV11⟩
  -- Helper for evaluating inner Ico sums of polynomials of degree <= 2 in j
  have hIco0 : ∀ a : ℕ, a ≤ k + 1 → (∑ _j ∈ Finset.Ico a (k + 1), (1 : ℝ)) = (k : ℝ) + 1 - (a : ℝ) := by
    intro a ha; rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub ha]; push_cast; ring
  have hIco1 : ∀ a : ℕ, a ≤ k + 1 →
      (∑ j ∈ Finset.Ico a (k + 1), (j : ℝ)) = ((k : ℝ) + 1) * (k : ℝ) / 2 - (a : ℝ) * ((a : ℝ) - 1) / 2 := by
    intro a ha; rw [sum_Ico_eq_sub_range ha, sum_range_pow1, sum_range_pow1]; push_cast; ring
  have hIco2 : ∀ a : ℕ, a ≤ k + 1 →
      (∑ j ∈ Finset.Ico a (k + 1), (j : ℝ) ^ 2) =
        ((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (a : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / 6 := by
    intro a ha; rw [sum_Ico_eq_sub_range ha, sum_range_pow2, sum_range_pow2]; push_cast; ring
  -- 1. S(U)
  have hSU : (∑ ab ∈ ordPairs (2 * k + 2), X ab) = 2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 := by
    dsimp only [X]; rw [sum_ordPairs_parity k (U_tr_coeff k)]
    have s1 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i) (2 * j)) =
        ∑ i ∈ Finset.range (k + 1), ((2 * (k : ℝ) - (i : ℝ)) * ((k : ℝ) + 1 - (i : ℝ)) -
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.sum_congr rfl fun j hj => hU00 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : i ≤ k + 1)]
      rw [hIco1 i (by omega)]; push_cast; ring
    have s2 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i) (2 * j + 1)) =
        ∑ i ∈ Finset.range (k + 1), (((k : ℝ) + (i : ℝ)) * ((k : ℝ) + 1 - (i : ℝ)) -
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.sum_congr rfl fun j hj => hU01 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : i ≤ k + 1)]
      rw [hIco1 i (by omega)]; push_cast; ring
    have s3 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), U_tr_coeff k (2 * i + 1) (2 * j)) =
        ∑ i ∈ Finset.range (k + 1), ((((k : ℝ) + 1) * (k : ℝ) / 2 - ((i : ℝ) + 1) * (i : ℝ) / 2) +
          ((k : ℝ) - (i : ℝ) - 2) * ((k : ℝ) - (i : ℝ))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hinner : ∀ j ∈ Finset.Ico (i + 1) (k + 1),
          U_tr_coeff k (2 * i + 1) (2 * j) = (j : ℝ) + ((k : ℝ) - (i : ℝ) - 2) := fun j hj => by
        rw [hU10 i j (by have := (Finset.mem_Ico.mp hj).1; omega) (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]; ring
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_add_distrib, hIco1 (i + 1) (by omega), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by omega : i + 1 ≤ k + 1)]
      push_cast; ring
    have s4 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i + 1) (2 * j + 1)) =
        ∑ i ∈ Finset.range (k + 1), ((i : ℝ) * ((k : ℝ) + 1 - (i : ℝ)) +
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.sum_congr rfl fun j hj => hU11 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
      rw [Finset.sum_add_distrib, hIco1 i (by omega), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by omega : i ≤ k + 1)]
      push_cast; ring
    rw [s1, s2, s3, s4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsimp : ∀ i ∈ Finset.range (k + 1),
        ((2 * (k : ℝ) - (i : ℝ)) * ((k : ℝ) + 1 - (i : ℝ)) -
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) +
        (((k : ℝ) + (i : ℝ)) * ((k : ℝ) + 1 - (i : ℝ)) -
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) +
        ((((k : ℝ) + 1) * (k : ℝ) / 2 - ((i : ℝ) + 1) * (i : ℝ) / 2) +
          ((k : ℝ) - (i : ℝ) - 2) * ((k : ℝ) - (i : ℝ))) +
        ((i : ℝ) * ((k : ℝ) + 1 - (i : ℝ)) +
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) =
        (4 * (k : ℝ) ^ 2 + (k : ℝ)) + (-4 * (k : ℝ) + 2) * (i : ℝ) := fun i _ => by ring
    rw [Finset.sum_congr rfl hsimp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (k + 1)]; push_cast; ring
  -- 2. S(V)
  have hSV : (∑ ab ∈ ordPairs (2 * k + 2), Y ab) = (k : ℝ) + 1 := by
    dsimp only [Y]; rw [sum_ordPairs_parity k (V_tr_coeff k)]
    have s1 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), V_tr_coeff k (2 * i) (2 * j)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
        hV00 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)
    have s4 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), V_tr_coeff k (2 * i + 1) (2 * j + 1)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
        hV11 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)
    have s2 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), V_tr_coeff k (2 * i) (2 * j + 1)) =
        ∑ i ∈ Finset.range (k + 1), ((k : ℝ) + 1 - (i : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_congr rfl fun j hj => hV01 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
      exact hIco0 i (by have := Finset.mem_range.mp hi; omega)
    have s3 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), V_tr_coeff k (2 * i + 1) (2 * j)) =
        ∑ i ∈ Finset.range (k + 1), -((k : ℝ) - (i : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_congr rfl fun j hj => hV10 i j (by have := (Finset.mem_Ico.mp hj).1; omega)
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
      push_cast; ring
    rw [s1, s2, s3, s4, zero_add, add_zero, ← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ Finset.range (k + 1), ((k : ℝ) + 1 - (i : ℝ)) + -((k : ℝ) - (i : ℝ)) = 1 := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; ring
  -- 3. Closed forms of row sums `RU p` and `RV p`!
  -- For any symmetric function `g : Fin (2k+2) -> Fin (2k+2) -> ℝ`,
  -- `sum_{a<=b} pairExp a b p * g a b = (sum_{a<=p} g a p) + (sum_{p<=b} g p b)`!
  have hrow_split : ∀ (f : Fin (2 * k + 2) × Fin (2 * k + 2) → ℝ) (p : Fin (2 * k + 2)),
      (∑ ab ∈ ordPairs (2 * k + 2), (pairExp ab.1 ab.2 p : ℝ) * f ab) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * k + 2) => a ≤ p), f (a, p)) +
      (∑ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 2) => p ≤ b), f (p, b)) := by
    intro f p
    have hexp : ∀ ab : Fin (2 * k + 2) × Fin (2 * k + 2),
        (pairExp ab.1 ab.2 p : ℝ) * f ab =
        (if ab.2 = p then f ab else 0) + (if ab.1 = p then f ab else 0) := by
      intro ⟨a, b⟩; unfold pairExp; push_cast
      by_cases h1 : p = a <;> by_cases h2 : p = b
      · subst h1; subst h2; simp; ring
      · subst h1; simp [h2, Ne.symm h2]
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.sum_congr rfl fun ab _ => hexp ab, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ab _ => ab.1)
        (fun ab hab => by
          simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
          rw [← hab.2]; exact hab.1)
        (fun ab₁ h₁ ab₂ h₂ heq => Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
        (fun a ha => ⟨(a, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩, rfl⟩)
        (fun ⟨a, b⟩ hab => by
          have hb : b = p := (Finset.mem_filter.mp hab).2
          subst hb; rfl)
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ab _ => ab.2)
        (fun ab hab => by
          simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
          rw [← hab.2]; exact hab.1)
        (fun ab₁ h₁ ab₂ h₂ heq => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)
        (fun b hb => ⟨(p, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩, rfl⟩)
        (fun ⟨a, b⟩ hab => by
          have ha : a = p := (Finset.mem_filter.mp hab).2
          subst ha; rfl)
  -- Helper: split `sum_{a : Fin (2k+2), a <= p}` and `sum_{b : Fin (2k+2), p <= b}` into even & odd indices!
  have hsum_le_parity : ∀ (g : ℕ → ℝ) (p : Fin (2 * k + 2)),
      (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * k + 2) => a ≤ p), g a.val) =
      (∑ i ∈ Finset.range (p.val / 2 + 1), g (2 * i)) +
      (∑ i ∈ Finset.range ((p.val + 1) / 2), g (2 * i + 1)) := by
    intro g p
    let A0 := (Finset.univ.filter (fun a : Fin (2 * k + 2) => a ≤ p)).filter (fun a => a.val % 2 = 0)
    let A1 := (Finset.univ.filter (fun a : Fin (2 * k + 2) => a ≤ p)).filter (fun a => a.val % 2 = 1)
    have hun : Finset.univ.filter (fun a : Fin (2 * k + 2) => a ≤ p) = A0 ∪ A1 := by
      ext a; simp only [A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [A0, A1, Finset.mem_filter] at h1 h2; omega
    rw [hun, Finset.sum_union hdj]
    congr 1
    · refine Finset.sum_bij (fun a _ => a.val / 2)
        (fun a ha => by simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact Finset.mem_range.mpr (by have : a.val ≤ p.val := ha.1; omega))
        (fun a₁ h₁ a₂ h₂ h => by simp only [A0, Finset.mem_filter] at h₁ h₂; exact Fin.ext (by omega))
        (fun i hi => ⟨⟨2 * i, by have := Finset.mem_range.mp hi; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 2 * i ≤ p.val; have := Finset.mem_range.mp hi; omega⟩, by dsimp; omega⟩,
          by dsimp; omega⟩)
        (fun a ha => by simp only [A0, Finset.mem_filter] at ha; congr 1; omega)
    · refine Finset.sum_bij (fun a _ => a.val / 2)
        (fun a ha => by simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact Finset.mem_range.mpr (by have : a.val ≤ p.val := ha.1; omega))
        (fun a₁ h₁ a₂ h₂ h => by simp only [A1, Finset.mem_filter] at h₁ h₂; exact Fin.ext (by omega))
        (fun i hi => ⟨⟨2 * i + 1, by have := Finset.mem_range.mp hi; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 2 * i + 1 ≤ p.val; have := Finset.mem_range.mp hi; omega⟩, by dsimp; omega⟩,
          by dsimp; omega⟩)
        (fun a ha => by simp only [A1, Finset.mem_filter] at ha; congr 1; omega)
  have hsum_ge_parity : ∀ (g : ℕ → ℝ) (p : Fin (2 * k + 2)),
      (∑ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 2) => p ≤ b), g b.val) =
      (∑ j ∈ Finset.Ico ((p.val + 1) / 2) (k + 1), g (2 * j)) +
      (∑ j ∈ Finset.Ico (p.val / 2) (k + 1), g (2 * j + 1)) := by
    intro g p
    let B0 := (Finset.univ.filter (fun b : Fin (2 * k + 2) => p ≤ b)).filter (fun b => b.val % 2 = 0)
    let B1 := (Finset.univ.filter (fun b : Fin (2 * k + 2) => p ≤ b)).filter (fun b => b.val % 2 = 1)
    have hun : Finset.univ.filter (fun b : Fin (2 * k + 2) => p ≤ b) = B0 ∪ B1 := by
      ext b; simp only [B0, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdj : Disjoint B0 B1 := Finset.disjoint_left.mpr fun b h1 h2 => by
      simp only [B0, B1, Finset.mem_filter] at h1 h2; omega
    rw [hun, Finset.sum_union hdj]
    congr 1
    · refine Finset.sum_bij (fun b _ => b.val / 2)
        (fun b hb => by simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hb; exact Finset.mem_Ico.mpr (by have : p.val ≤ b.val := hb.1; omega))
        (fun b₁ h₁ b₂ h₂ h => by simp only [B0, Finset.mem_filter] at h₁ h₂; exact Fin.ext (by omega))
        (fun j hj => ⟨⟨2 * j, by have := Finset.mem_Ico.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change p.val ≤ 2 * j; have := Finset.mem_Ico.mp hj; omega⟩, by dsimp; omega⟩,
          by dsimp; omega⟩)
        (fun b hb => by simp only [B0, Finset.mem_filter] at hb; congr 1; omega)
    · refine Finset.sum_bij (fun b _ => b.val / 2)
        (fun b hb => by simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at hb; exact Finset.mem_Ico.mpr (by have : p.val ≤ b.val := hb.1; omega))
        (fun b₁ h₁ b₂ h₂ h => by simp only [B1, Finset.mem_filter] at h₁ h₂; exact Fin.ext (by omega))
        (fun j hj => ⟨⟨2 * j + 1, by have := Finset.mem_Ico.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change p.val ≤ 2 * j + 1; have := Finset.mem_Ico.mp hj; omega⟩, by dsimp; omega⟩,
          by dsimp; omega⟩)
        (fun b hb => by simp only [B1, Finset.mem_filter] at hb; congr 1; omega)
  -- Exact closed forms of `RU p` and `RV p`!
  have hRU_val : ∀ p : Fin (2 * k + 2),
      RU p = if p.val % 2 = 0 then 2 * (k : ℝ) * ((k : ℝ) + 2) - 4 * ((p.val / 2 : ℕ) : ℝ)
        else 2 * (k : ℝ) ^ 2 + 4 * ((p.val / 2 : ℕ) : ℝ) := by
    intro p
    dsimp only [RU, X]
    rw [hrow_split (fun ab => U_tr_coeff k ab.1.val ab.2.val) p,
      hsum_le_parity (fun a => U_tr_coeff k a p.val) p,
      hsum_ge_parity (fun b => U_tr_coeff k p.val b) p]
    set q := p.val / 2
    have hqk : q ≤ k := by omega
    by_cases hp : p.val % 2 = 0
    · rw [ite_eq_left hp]
      have hpv : p.val = 2 * q := by omega
      have hq1 : (p.val + 1) / 2 = q := by omega
      rw [hq1, hpv]
      have t1 : (∑ i ∈ Finset.range (q + 1), U_tr_coeff k (2 * i) (2 * q)) =
          ∑ i ∈ Finset.range (q + 1), (2 * (k : ℝ) - (q : ℝ) - (i : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [hU00 i q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hqk]; ring
      have t2 : (∑ i ∈ Finset.range q, U_tr_coeff k (2 * i + 1) (2 * q)) =
          ∑ i ∈ Finset.range q, ((k : ℝ) + (q : ℝ) - 2 - (i : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [hU10 i q (Finset.mem_range.mp hi) hqk]; ring
      have t3 : (∑ j ∈ Finset.Ico q (k + 1), U_tr_coeff k (2 * q) (2 * j)) =
          ∑ j ∈ Finset.Ico q (k + 1), (2 * (k : ℝ) - (q : ℝ) - (j : ℝ)) :=
        Finset.sum_congr rfl fun j hj =>
          hU00 q j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)
      have t4 : (∑ j ∈ Finset.Ico q (k + 1), U_tr_coeff k (2 * q) (2 * j + 1)) =
          ∑ j ∈ Finset.Ico q (k + 1), ((k : ℝ) + (q : ℝ) - (j : ℝ)) :=
        Finset.sum_congr rfl fun j hj =>
          hU01 q j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)
      rw [t1, t2, t3, t4]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by omega : q ≤ k + 1)]
      rw [sum_range_pow1 (q + 1), sum_range_pow1 q, hIco1 q (by omega)]; push_cast; ring
    · rw [ite_eq_right hp]
      have hpv : p.val = 2 * q + 1 := by omega
      have hq1 : (p.val + 1) / 2 = q + 1 := by omega
      rw [hq1, hpv]
      have t1 : (∑ i ∈ Finset.range (q + 1), U_tr_coeff k (2 * i) (2 * q + 1)) =
          ∑ i ∈ Finset.range (q + 1), ((k : ℝ) - (q : ℝ) + (i : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [hU01 i q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hqk]; ring
      have t2 : (∑ i ∈ Finset.range (q + 1), U_tr_coeff k (2 * i + 1) (2 * q + 1)) =
          ∑ i ∈ Finset.range (q + 1), ((q : ℝ) + (i : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [hU11 i q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hqk]; ring
      have t3 : (∑ j ∈ Finset.Ico (q + 1) (k + 1), U_tr_coeff k (2 * q + 1) (2 * j)) =
          ∑ j ∈ Finset.Ico (q + 1) (k + 1), ((k : ℝ) - (q : ℝ) - 2 + (j : ℝ)) :=
        Finset.sum_congr rfl fun j hj => by
          rw [hU10 q j (by have := (Finset.mem_Ico.mp hj).1; omega) (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]; ring
      have t4 : (∑ j ∈ Finset.Ico q (k + 1), U_tr_coeff k (2 * q + 1) (2 * j + 1)) =
          ∑ j ∈ Finset.Ico q (k + 1), ((q : ℝ) + (j : ℝ)) :=
        Finset.sum_congr rfl fun j hj => by
          rw [hU11 q j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
      rw [t1, t2, t3, t4]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by omega : q + 1 ≤ k + 1), Nat.cast_sub (by omega : q ≤ k + 1)]
      rw [sum_range_pow1 (q + 1), hIco1 (q + 1) (by omega), hIco1 q (by omega)]; push_cast; ring
  have hRV_val : ∀ p : Fin (2 * k + 2),
      RV p = if p.val % 2 = 0 then (k : ℝ) + 1 - 2 * ((p.val / 2 : ℕ) : ℝ)
        else 2 * ((p.val / 2 : ℕ) : ℝ) + 1 - (k : ℝ) := by
    intro p
    dsimp only [RV, Y]
    rw [hrow_split (fun ab => V_tr_coeff k ab.1.val ab.2.val) p,
      hsum_le_parity (fun a => V_tr_coeff k a p.val) p,
      hsum_ge_parity (fun b => V_tr_coeff k p.val b) p]
    set q := p.val / 2
    have hqk : q ≤ k := by omega
    by_cases hp : p.val % 2 = 0
    · rw [ite_eq_left hp]
      have hpv : p.val = 2 * q := by omega
      have hq1 : (p.val + 1) / 2 = q := by omega
      rw [hq1, hpv]
      have t1 : (∑ i ∈ Finset.range (q + 1), V_tr_coeff k (2 * i) (2 * q)) = 0 :=
        Finset.sum_eq_zero fun i hi => hV00 i q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hqk
      have t2 : (∑ i ∈ Finset.range q, V_tr_coeff k (2 * i + 1) (2 * q)) = -(q : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi => hV10 i q (Finset.mem_range.mp hi) hqk]
        simp
      have t3 : (∑ j ∈ Finset.Ico q (k + 1), V_tr_coeff k (2 * q) (2 * j)) = 0 :=
        Finset.sum_eq_zero fun j hj => hV00 q j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)
      have t4 : (∑ j ∈ Finset.Ico q (k + 1), V_tr_coeff k (2 * q) (2 * j + 1)) = (k : ℝ) + 1 - (q : ℝ) := by
        rw [Finset.sum_congr rfl fun j hj => hV01 q j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
        exact hIco0 q (by omega)
      rw [t1, t2, t3, t4]; ring
    · rw [ite_eq_right hp]
      have hpv : p.val = 2 * q + 1 := by omega
      have hq1 : (p.val + 1) / 2 = q + 1 := by omega
      rw [hq1, hpv]
      have t1 : (∑ i ∈ Finset.range (q + 1), V_tr_coeff k (2 * i) (2 * q + 1)) = (q : ℝ) + 1 := by
        rw [Finset.sum_congr rfl fun i hi => hV01 i q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hqk]
        simp
      have t2 : (∑ i ∈ Finset.range (q + 1), V_tr_coeff k (2 * i + 1) (2 * q + 1)) = 0 :=
        Finset.sum_eq_zero fun i hi => hV11 i q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hqk
      have t3 : (∑ j ∈ Finset.Ico (q + 1) (k + 1), V_tr_coeff k (2 * q + 1) (2 * j)) = -((k : ℝ) - (q : ℝ)) := by
        rw [Finset.sum_congr rfl fun j hj => hV10 q j (by have := (Finset.mem_Ico.mp hj).1; omega)
          (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : q + 1 ≤ k + 1)]
        push_cast; ring
      have t4 : (∑ j ∈ Finset.Ico q (k + 1), V_tr_coeff k (2 * q + 1) (2 * j + 1)) = 0 :=
        Finset.sum_eq_zero fun j hj => hV11 q j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)
      rw [t1, t2, t3, t4]; ring
  -- Helper: split `sum p : Fin (2k + 2)` into even `2q` and odd `2q + 1` (`q : Fin (k + 1)`)!
  have hsum_fin_parity : ∀ f : Fin (2 * k + 2) → ℝ,
      (∑ p : Fin (2 * k + 2), f p) =
      (∑ q : Fin (k + 1), f ⟨2 * q.val, by omega⟩) +
      (∑ q : Fin (k + 1), f ⟨2 * q.val + 1, by omega⟩) := by
    intro f
    have h0 := hsum_le_parity (fun v => if hv : v < 2 * k + 2 then f ⟨v, hv⟩ else 0) ⟨2 * k + 1, by omega⟩
    have huniv : Finset.univ.filter (fun a : Fin (2 * k + 2) => a ≤ ⟨2 * k + 1, by omega⟩) = Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Nat.le_of_lt_succ a.isLt
    rw [huniv] at h0
    have hL : (∑ a : Fin (2 * k + 2), if hv : a.val < 2 * k + 2 then f ⟨a.val, hv⟩ else 0) =
        ∑ a : Fin (2 * k + 2), f a := Finset.sum_congr rfl fun a _ => by rw [dite_eq_left a.isLt]
    rw [hL] at h0
    have hd1 : (2 * k + 1) / 2 + 1 = k + 1 := by omega
    have hd2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hd1, hd2] at h0
    rw [h0]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun q _ => by rw [dite_eq_left (by omega)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun q _ => by rw [dite_eq_left (by omega)]
  -- 4. dotR(U, U), dotR(U, V), dotR(V, V)
  have hRUU : (∑ p : Fin (2 * k + 2), RU p * RU p) =
      8 * (k : ℝ) ^ 5 + 24 * (k : ℝ) ^ 4 + 80 / 3 * (k : ℝ) ^ 3 + 16 * (k : ℝ) ^ 2 + 16 / 3 * (k : ℝ) := by
    rw [hsum_fin_parity]
    have h1 : ∀ q : Fin (k + 1),
        RU ⟨2 * q.val, by omega⟩ * RU ⟨2 * q.val, by omega⟩ =
        (2 * (k : ℝ) * ((k : ℝ) + 2) - 4 * (q.val : ℝ)) ^ 2 := fun q => by
      rw [hRU_val]; dsimp; rw [ite_eq_left (by omega), show 2 * q.val / 2 = q.val by omega]; ring
    have h2 : ∀ q : Fin (k + 1),
        RU ⟨2 * q.val + 1, by omega⟩ * RU ⟨2 * q.val + 1, by omega⟩ =
        (2 * (k : ℝ) ^ 2 + 4 * (q.val : ℝ)) ^ 2 := fun q => by
      rw [hRU_val]; dsimp; rw [ite_eq_right (by omega), show (2 * q.val + 1) / 2 = q.val by omega]; ring
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_congr rfl (fun q _ => h2 q), ← Finset.sum_add_distrib]
    have h3 : ∀ q : Fin (k + 1),
        (2 * (k : ℝ) * ((k : ℝ) + 2) - 4 * (q.val : ℝ)) ^ 2 + (2 * (k : ℝ) ^ 2 + 4 * (q.val : ℝ)) ^ 2 =
        (8 * (k : ℝ) ^ 4 + 16 * (k : ℝ) ^ 3 + 16 * (k : ℝ) ^ 2) + (-32 * (k : ℝ)) * (q.val : ℝ) + 32 * (q.val : ℝ) ^ 2 :=
      fun _ => by ring
    rw [Finset.sum_congr rfl (fun q _ => h3 q), Fin.sum_univ_eq_sum_range (fun q =>
      (8 * (k : ℝ) ^ 4 + 16 * (k : ℝ) ^ 3 + 16 * (k : ℝ) ^ 2) + (-32 * (k : ℝ)) * (q : ℝ) + 32 * (q : ℝ) ^ 2)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (k + 1), sum_range_pow2 (k + 1)]; push_cast; ring
  have hRUV : (∑ p : Fin (2 * k + 2), RU p * RV p) =
      16 / 3 * (k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 20 / 3 * (k : ℝ) := by
    rw [hsum_fin_parity]
    have h1 : ∀ q : Fin (k + 1),
        RU ⟨2 * q.val, by omega⟩ * RV ⟨2 * q.val, by omega⟩ =
        (2 * (k : ℝ) * ((k : ℝ) + 2) - 4 * (q.val : ℝ)) * ((k : ℝ) + 1 - 2 * (q.val : ℝ)) := fun q => by
      rw [hRU_val, hRV_val]; dsimp; rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * q.val / 2 = q.val by omega]
    have h2 : ∀ q : Fin (k + 1),
        RU ⟨2 * q.val + 1, by omega⟩ * RV ⟨2 * q.val + 1, by omega⟩ =
        (2 * (k : ℝ) ^ 2 + 4 * (q.val : ℝ)) * (2 * (q.val : ℝ) + 1 - (k : ℝ)) := fun q => by
      rw [hRU_val, hRV_val]; dsimp; rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 * q.val + 1) / 2 = q.val by omega]
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_congr rfl (fun q _ => h2 q), ← Finset.sum_add_distrib]
    have h3 : ∀ q : Fin (k + 1),
        (2 * (k : ℝ) * ((k : ℝ) + 2) - 4 * (q.val : ℝ)) * ((k : ℝ) + 1 - 2 * (q.val : ℝ)) +
        (2 * (k : ℝ) ^ 2 + 4 * (q.val : ℝ)) * (2 * (q.val : ℝ) + 1 - (k : ℝ)) =
        (8 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) + (-16 * (k : ℝ)) * (q.val : ℝ) + 16 * (q.val : ℝ) ^ 2 :=
      fun _ => by ring
    rw [Finset.sum_congr rfl (fun q _ => h3 q), Fin.sum_univ_eq_sum_range (fun q =>
      (8 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) + (-16 * (k : ℝ)) * (q : ℝ) + 16 * (q : ℝ) ^ 2)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (k + 1), sum_range_pow2 (k + 1)]; push_cast; ring
  have hRVV : (∑ p : Fin (2 * k + 2), RV p * RV p) =
      2 / 3 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 10 / 3 * (k : ℝ) + 2 := by
    rw [hsum_fin_parity]
    have h1 : ∀ q : Fin (k + 1),
        RV ⟨2 * q.val, by omega⟩ * RV ⟨2 * q.val, by omega⟩ = ((k : ℝ) + 1 - 2 * (q.val : ℝ)) ^ 2 := fun q => by
      rw [hRV_val]; dsimp; rw [ite_eq_left (by omega), show 2 * q.val / 2 = q.val by omega]; ring
    have h2 : ∀ q : Fin (k + 1),
        RV ⟨2 * q.val + 1, by omega⟩ * RV ⟨2 * q.val + 1, by omega⟩ = (2 * (q.val : ℝ) + 1 - (k : ℝ)) ^ 2 := fun q => by
      rw [hRV_val]; dsimp; rw [ite_eq_right (by omega), show (2 * q.val + 1) / 2 = q.val by omega]; ring
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_congr rfl (fun q _ => h2 q), ← Finset.sum_add_distrib]
    have h3 : ∀ q : Fin (k + 1),
        ((k : ℝ) + 1 - 2 * (q.val : ℝ)) ^ 2 + (2 * (q.val : ℝ) + 1 - (k : ℝ)) ^ 2 =
        (2 * (k : ℝ) ^ 2 + 2) + (-8 * (k : ℝ)) * (q.val : ℝ) + 8 * (q.val : ℝ) ^ 2 :=
      fun _ => by ring
    rw [Finset.sum_congr rfl (fun q _ => h3 q), Fin.sum_univ_eq_sum_range (fun q =>
      (2 * (k : ℝ) ^ 2 + 2) + (-8 * (k : ℝ)) * (q : ℝ) + 8 * (q : ℝ) ^ 2)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (k + 1), sum_range_pow2 (k + 1)]; push_cast; ring
  -- 5. dotD(U, U), dotD(U, V), dotD(V, V)
  have hDUU : (∑ ab ∈ ordPairs (2 * k + 2), X ab * X ab) =
      7 / 3 * (k : ℝ) ^ 4 + 4 * (k : ℝ) ^ 3 + 11 / 3 * (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
    dsimp only [X]
    rw [sum_ordPairs_parity k (fun a b => U_tr_coeff k a b * U_tr_coeff k a b)]
    have hpoly_Ico : ∀ (a : ℕ) (ha : a ≤ k + 1) (c0 c1 c2 : ℝ),
        (∑ j ∈ Finset.Ico a (k + 1), (c0 + c1 * (j : ℝ) + c2 * (j : ℝ) ^ 2)) =
        c0 * ((k : ℝ) + 1 - (a : ℝ)) +
        c1 * (((k : ℝ) + 1) * (k : ℝ) / 2 - (a : ℝ) * ((a : ℝ) - 1) / 2) +
        c2 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (a : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / 6) := by
      intro a ha c0 c1 c2
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub ha]
      rw [hIco1 a ha, hIco2 a ha]; push_cast; ring
    have s1 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i) (2 * j) * U_tr_coeff k (2 * i) (2 * j)) =
        ∑ i ∈ Finset.range (k + 1),
          ((2 * (k : ℝ) - (i : ℝ)) ^ 2 * ((k : ℝ) + 1 - (i : ℝ)) +
          (-2 * (2 * (k : ℝ) - (i : ℝ))) * (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (i : ℝ) * ((i : ℝ) - 1) * (2 * (i : ℝ) - 1) / 6)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : ∀ j ∈ Finset.Ico i (k + 1),
          U_tr_coeff k (2 * i) (2 * j) * U_tr_coeff k (2 * i) (2 * j) =
          (2 * (k : ℝ) - (i : ℝ)) ^ 2 + (-2 * (2 * (k : ℝ) - (i : ℝ))) * (j : ℝ) + 1 * (j : ℝ) ^ 2 := fun j hj => by
        rw [hU00 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]; ring
      rw [Finset.sum_congr rfl hin]
      exact hpoly_Ico i (by have := Finset.mem_range.mp hi; omega) _ _ _
    have s2 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i) (2 * j + 1) * U_tr_coeff k (2 * i) (2 * j + 1)) =
        ∑ i ∈ Finset.range (k + 1),
          (((k : ℝ) + (i : ℝ)) ^ 2 * ((k : ℝ) + 1 - (i : ℝ)) +
          (-2 * ((k : ℝ) + (i : ℝ))) * (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (i : ℝ) * ((i : ℝ) - 1) * (2 * (i : ℝ) - 1) / 6)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : ∀ j ∈ Finset.Ico i (k + 1),
          U_tr_coeff k (2 * i) (2 * j + 1) * U_tr_coeff k (2 * i) (2 * j + 1) =
          ((k : ℝ) + (i : ℝ)) ^ 2 + (-2 * ((k : ℝ) + (i : ℝ))) * (j : ℝ) + 1 * (j : ℝ) ^ 2 := fun j hj => by
        rw [hU01 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]; ring
      rw [Finset.sum_congr rfl hin]
      exact hpoly_Ico i (by have := Finset.mem_range.mp hi; omega) _ _ _
    have s3 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), U_tr_coeff k (2 * i + 1) (2 * j) * U_tr_coeff k (2 * i + 1) (2 * j)) =
        ∑ i ∈ Finset.range (k + 1),
          (((k : ℝ) - (i : ℝ) - 2) ^ 2 * ((k : ℝ) + 1 - ((i + 1 : ℕ) : ℝ)) +
          (2 * ((k : ℝ) - (i : ℝ) - 2)) * (((k : ℝ) + 1) * (k : ℝ) / 2 - ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (2 * ((i + 1 : ℕ) : ℝ) - 1) / 6)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : ∀ j ∈ Finset.Ico (i + 1) (k + 1),
          U_tr_coeff k (2 * i + 1) (2 * j) * U_tr_coeff k (2 * i + 1) (2 * j) =
          ((k : ℝ) - (i : ℝ) - 2) ^ 2 + (2 * ((k : ℝ) - (i : ℝ) - 2)) * (j : ℝ) + 1 * (j : ℝ) ^ 2 := fun j hj => by
        rw [hU10 i j (by have := (Finset.mem_Ico.mp hj).1; omega) (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]; ring
      rw [Finset.sum_congr rfl hin]
      exact hpoly_Ico (i + 1) (by have := Finset.mem_range.mp hi; omega) _ _ _
    have s4 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i + 1) (2 * j + 1) * U_tr_coeff k (2 * i + 1) (2 * j + 1)) =
        ∑ i ∈ Finset.range (k + 1),
          ((i : ℝ) ^ 2 * ((k : ℝ) + 1 - (i : ℝ)) +
          (2 * (i : ℝ)) * (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (i : ℝ) * ((i : ℝ) - 1) * (2 * (i : ℝ) - 1) / 6)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : ∀ j ∈ Finset.Ico i (k + 1),
          U_tr_coeff k (2 * i + 1) (2 * j + 1) * U_tr_coeff k (2 * i + 1) (2 * j + 1) =
          (i : ℝ) ^ 2 + (2 * (i : ℝ)) * (j : ℝ) + 1 * (j : ℝ) ^ 2 := fun j hj => by
        rw [hU11 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]; ring
      rw [Finset.sum_congr rfl hin]
      exact hpoly_Ico i (by have := Finset.mem_range.mp hi; omega) _ _ _
    rw [s1, s2, s3, s4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcomb : ∀ i ∈ Finset.range (k + 1),
        ((2 * (k : ℝ) - (i : ℝ)) ^ 2 * ((k : ℝ) + 1 - (i : ℝ)) +
          (-2 * (2 * (k : ℝ) - (i : ℝ))) * (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (i : ℝ) * ((i : ℝ) - 1) * (2 * (i : ℝ) - 1) / 6)) +
        (((k : ℝ) + (i : ℝ)) ^ 2 * ((k : ℝ) + 1 - (i : ℝ)) +
          (-2 * ((k : ℝ) + (i : ℝ))) * (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (i : ℝ) * ((i : ℝ) - 1) * (2 * (i : ℝ) - 1) / 6)) +
        (((k : ℝ) - (i : ℝ) - 2) ^ 2 * ((k : ℝ) + 1 - ((i + 1 : ℕ) : ℝ)) +
          (2 * ((k : ℝ) - (i : ℝ) - 2)) * (((k : ℝ) + 1) * (k : ℝ) / 2 - ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (2 * ((i + 1 : ℕ) : ℝ) - 1) / 6)) +
        ((i : ℝ) ^ 2 * ((k : ℝ) + 1 - (i : ℝ)) +
          (2 * (i : ℝ)) * (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2) +
          1 * (((k : ℝ) + 1) * (k : ℝ) * (2 * (k : ℝ) + 1) / 6 - (i : ℝ) * ((i : ℝ) - 1) * (2 * (i : ℝ) - 1) / 6)) =
        (16 / 3 * (k : ℝ) ^ 3 - (k : ℝ) ^ 2 + 8 / 3 * (k : ℝ)) +
        (-10 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 8 / 3) * (i : ℝ) +
        (10 * (k : ℝ) + 4) * (i : ℝ) ^ 2 +
        (-16 / 3) * (i : ℝ) ^ 3 := fun _ _ => by push_cast; ring
    rw [Finset.sum_congr rfl hcomb]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (k + 1), sum_range_pow2 (k + 1), sum_range_pow3 (k + 1)]; push_cast; ring
  have hDUV : (∑ ab ∈ ordPairs (2 * k + 2), X ab * Y ab) =
      -1 / 3 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 + 4 / 3 * (k : ℝ) := by
    dsimp only [X, Y]
    rw [sum_ordPairs_parity k (fun a b => U_tr_coeff k a b * V_tr_coeff k a b)]
    have s1 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i) (2 * j) * V_tr_coeff k (2 * i) (2 * j)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
        rw [hV00 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2), mul_zero]
    have s4 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i + 1) (2 * j + 1) * V_tr_coeff k (2 * i + 1) (2 * j + 1)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
        rw [hV11 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2), mul_zero]
    have s2 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), U_tr_coeff k (2 * i) (2 * j + 1) * V_tr_coeff k (2 * i) (2 * j + 1)) =
        ∑ i ∈ Finset.range (k + 1), (((k : ℝ) + (i : ℝ)) * ((k : ℝ) + 1 - (i : ℝ)) -
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_congr rfl fun j hj => by
        rw [hU01 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2),
          hV01 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2), mul_one]]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by have := Finset.mem_range.mp hi; omega : i ≤ k + 1)]
      rw [hIco1 i (by have := Finset.mem_range.mp hi; omega)]; push_cast; ring
    have s3 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), U_tr_coeff k (2 * i + 1) (2 * j) * V_tr_coeff k (2 * i + 1) (2 * j)) =
        ∑ i ∈ Finset.range (k + 1), -((((k : ℝ) + 1) * (k : ℝ) / 2 - ((i : ℝ) + 1) * (i : ℝ) / 2) +
          ((k : ℝ) - (i : ℝ) - 2) * ((k : ℝ) - (i : ℝ))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : ∀ j ∈ Finset.Ico (i + 1) (k + 1),
          U_tr_coeff k (2 * i + 1) (2 * j) * V_tr_coeff k (2 * i + 1) (2 * j) =
          -((j : ℝ) + ((k : ℝ) - (i : ℝ) - 2)) := fun j hj => by
        rw [hU10 i j (by have := (Finset.mem_Ico.mp hj).1; omega) (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2),
          hV10 i j (by have := (Finset.mem_Ico.mp hj).1; omega) (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]; ring
      rw [Finset.sum_congr rfl hin]
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hIco1 (i + 1) (by have := Finset.mem_range.mp hi; omega),
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by have := Finset.mem_range.mp hi; omega : i + 1 ≤ k + 1)]
      push_cast; ring
    rw [s1, s2, s3, s4, zero_add, add_zero, ← Finset.sum_add_distrib]
    have hcomb : ∀ i ∈ Finset.range (k + 1),
        (((k : ℝ) + (i : ℝ)) * ((k : ℝ) + 1 - (i : ℝ)) -
          (((k : ℝ) + 1) * (k : ℝ) / 2 - (i : ℝ) * ((i : ℝ) - 1) / 2)) +
        -((((k : ℝ) + 1) * (k : ℝ) / 2 - ((i : ℝ) + 1) * (i : ℝ) / 2) +
          ((k : ℝ) - (i : ℝ) - 2) * ((k : ℝ) - (i : ℝ))) =
        (2 * (k : ℝ) - (k : ℝ) ^ 2) + (2 * (k : ℝ) - 1) * (i : ℝ) + (-1) * (i : ℝ) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hcomb]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (k + 1), sum_range_pow2 (k + 1)]; push_cast; ring
  have hDVV : (∑ ab ∈ ordPairs (2 * k + 2), Y ab * Y ab) = ((k : ℝ) + 1) ^ 2 := by
    dsimp only [Y]
    rw [sum_ordPairs_parity k (fun a b => V_tr_coeff k a b * V_tr_coeff k a b)]
    have s1 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), V_tr_coeff k (2 * i) (2 * j) * V_tr_coeff k (2 * i) (2 * j)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
        rw [hV00 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2), mul_zero]
    have s4 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), V_tr_coeff k (2 * i + 1) (2 * j + 1) * V_tr_coeff k (2 * i + 1) (2 * j + 1)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
        rw [hV11 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2), mul_zero]
    have s2 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i (k + 1), V_tr_coeff k (2 * i) (2 * j + 1) * V_tr_coeff k (2 * i) (2 * j + 1)) =
        ∑ i ∈ Finset.range (k + 1), ((k : ℝ) + 1 - (i : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_congr rfl fun j hj => by
        rw [hV01 i j (Finset.mem_Ico.mp hj).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2), mul_one]]
      exact hIco0 i (by have := Finset.mem_range.mp hi; omega)
    have s3 : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), V_tr_coeff k (2 * i + 1) (2 * j) * V_tr_coeff k (2 * i + 1) (2 * j)) =
        ∑ i ∈ Finset.range (k + 1), ((k : ℝ) - (i : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : ∀ j ∈ Finset.Ico (i + 1) (k + 1),
          V_tr_coeff k (2 * i + 1) (2 * j) * V_tr_coeff k (2 * i + 1) (2 * j) = 1 := fun j hj => by
        rw [hV10 i j (by have := (Finset.mem_Ico.mp hj).1; omega) (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
        norm_num
      rw [Finset.sum_congr rfl hin]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by have := Finset.mem_range.mp hi; omega : i + 1 ≤ k + 1)]
      push_cast; ring
    rw [s1, s2, s3, s4, zero_add, add_zero, ← Finset.sum_add_distrib]
    have hcomb : ∀ i ∈ Finset.range (k + 1), ((k : ℝ) + 1 - (i : ℝ)) + ((k : ℝ) - (i : ℝ)) =
        (2 * (k : ℝ) + 1) + (-2) * (i : ℝ) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hcomb]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (k + 1)]; push_cast; ring
  exact ⟨hSU, hSV, hRUU, hRUV, hRVV, hDUU, hDUV, hDVV⟩

/-- Exact raw inner products of `U_tr` and `V_tr` on `AltVec n (2k + 1)`. -/
lemma triple_raw_dots {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    let c := 2 * k + 3
    vecDot (U_tr n k) (U_tr n k) =
      (2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2) ^ 2 * ((n.choose (c + 2) : ℕ) : ℝ) +
      (8 * (k : ℝ) ^ 5 + 24 * (k : ℝ) ^ 4 + 80 / 3 * (k : ℝ) ^ 3 + 16 * (k : ℝ) ^ 2 + 16 / 3 * (k : ℝ)) *
        (((n + 1).choose (c + 2) : ℕ) : ℝ) +
      (7 / 3 * (k : ℝ) ^ 4 + 4 * (k : ℝ) ^ 3 + 11 / 3 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) *
        (((n + 2).choose (c + 2) : ℕ) : ℝ) ∧
    vecDot (U_tr n k) (V_tr n k) =
      (2 * (k : ℝ) * ((k : ℝ) + 1) ^ 3) * ((n.choose (c + 2) : ℕ) : ℝ) +
      (16 / 3 * (k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 20 / 3 * (k : ℝ)) * (((n + 1).choose (c + 2) : ℕ) : ℝ) +
      (-1 / 3 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 + 4 / 3 * (k : ℝ)) * (((n + 2).choose (c + 2) : ℕ) : ℝ) ∧
    vecDot (V_tr n k) (V_tr n k) =
      ((k : ℝ) + 1) ^ 2 * ((n.choose (c + 2) : ℕ) : ℝ) +
      (2 / 3 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 10 / 3 * (k : ℝ) + 2) * (((n + 1).choose (c + 2) : ℕ) : ℝ) +
      ((k : ℝ) + 1) ^ 2 * (((n + 2).choose (c + 2) : ℕ) : ℝ) := by
  rcases triple_raw_sums k with ⟨hSU, hSV, hRUU, hRUV, hRVV, hDUU, hDUV, hDVV⟩
  have hc2 : 2 * k + 1 + 4 = (2 * k + 3) + 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h := vecDot_deg2_universal (n := n) (d := 2 * k + 1) hn
      (fun ab => U_tr_coeff k ab.1.val ab.2.val) (fun ab => U_tr_coeff k ab.1.val ab.2.val)
    dsimp only at h; rw [hc2] at h
    change vecDot (U_tr n k) (U_tr n k) = _
    unfold U_tr; rw [h, hSU, hRUU, hDUU]; ring
  · have h := vecDot_deg2_universal (n := n) (d := 2 * k + 1) hn
      (fun ab => U_tr_coeff k ab.1.val ab.2.val) (fun ab => V_tr_coeff k ab.1.val ab.2.val)
    dsimp only at h; rw [hc2] at h
    change vecDot (U_tr n k) (V_tr n k) = _
    unfold U_tr V_tr; rw [h, hSU, hSV, hRUV, hDUV]; ring
  · have h := vecDot_deg2_universal (n := n) (d := 2 * k + 1) hn
      (fun ab => V_tr_coeff k ab.1.val ab.2.val) (fun ab => V_tr_coeff k ab.1.val ab.2.val)
    dsimp only at h; rw [hc2] at h
    change vecDot (V_tr n k) (V_tr n k) = _
    unfold V_tr; rw [h, hSV, hRVV, hDVV]; ring

end TripleGapVectors

/-! ## Section 3: Exact Contractions `iotaU H_tr`, `iotaU V_tr`, `iotaU U_tr` -/

section TripleContraction

/-- Degree-1 alternating gap sum `A_tr n k = sum_{p : Fin (2k+1)} (-1)^p g_p` on `AltVec n (2k)`. -/
noncomputable def A_tr (n k : ℕ) : AltVec n (2 * k) :=
  ∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val • gapMonom (n := n) (r := 2 * k) (unitExp p)

/-- Degree-3 alternating triple gap sum `C_tr n k = sum_{i<=j<=l} (-1)^(i+l) M_{ijl}` on `AltVec n (2k)`. -/
noncomputable def C_tr (n k : ℕ) : AltVec n (2 * k) :=
  ∑ t ∈ ordTriples (2 * k + 1),
    (-1 : ℝ) ^ (t.1.val + t.2.2.val) • gapMonom (n := n) (r := 2 * k) (tripleExp t.1 t.2.1 t.2.2)

/-- Exact contraction of `H_tr n k`: `iotaU (H_tr n k) = C(n - (2k + 1), 2) • A_tr n k`. -/
lemma iotaU_H_tr {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    iotaU n (2 * k) (H_tr n k) = (((n - (2 * k + 1)).choose 2 : ℕ) : ℝ) • A_tr n k := by
  rw [H_tr_eq_const hn, map_smul]
  congr 1
  funext T
  rw [iotaU_gapMonom hn (fun _ => 0) T]
  unfold A_tr; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hmerge : mergeExp p (fun _ : Fin (2 * k + 2) => (0 : ℕ)) = unitExp p := by
    funext j; unfold mergeExp unitExp
    by_cases h1 : j.val < p.val
    · rw [ite_eq_left h1, ite_eq_right (by intro h; subst h; omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = p
      · simp [h2]
      · simp [h2]
  rw [hmerge]

/-- General contraction of ANY degree-2 vector `sum_{a<=b} f(a, b) M_{ab}` on `AltVec n (2k + 1)`
into a linear combination over `ordTriples (2k + 1)`.
For each ordered triple `(i <= j <= l)` in `Fin (2k + 1)`, the coefficient of `gapMonom (tripleExp i j l)` is
the sum over `q in {i, j, l}` of `(-1)^q` times the sum of `f(a, b)` over all `a <= b` with `mergeExp q (pairExp a b) = tripleExp i j l`. -/
lemma iotaU_ordPairs_eq_triples {n k : ℕ} (hn : 2 * k + 1 ≤ n) (f : ℕ → ℕ → ℝ) :
    iotaU n (2 * k) (∑ ab ∈ ordPairs (2 * k + 2), f ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2) =
    ∑ t ∈ ordTriples (2 * k + 1),
      (let i := t.1.val; let j := t.2.1.val; let l := t.2.2.val
       (if i < j ∧ j < l then
          (-1 : ℝ) ^ i * f (j + 1) (l + 1) + (-1 : ℝ) ^ j * f i (l + 1) + (-1 : ℝ) ^ l * f i j
        else if i = j ∧ j < l then
          (-1 : ℝ) ^ i * (f i (l + 1) + f (i + 1) (l + 1)) + (-1 : ℝ) ^ l * f i i
        else if i < j ∧ j = l then
          (-1 : ℝ) ^ i * f (j + 1) (j + 1) + (-1 : ℝ) ^ j * (f i j + f i (j + 1))
        else
          (-1 : ℝ) ^ i * (f i i + f i (i + 1) + f (i + 1) (i + 1)))) •
      gapMonom (n := n) (r := 2 * k) (tripleExp t.1 t.2.1 t.2.2) := by
  -- Define the exact fiber map sending `(ab, q)` to the unique sorted triple `(i <= j <= l)`
  -- whose `tripleExp` equals `mergeExp q (pairExp ab.1 ab.2)`!
  let liftIdx (q : Fin (2 * k + 1)) (x : Fin (2 * k + 2)) : Fin (2 * k + 1) :=
    if h : x.val ≤ q.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
  have hlift_mono : ∀ (q : Fin (2 * k + 1)) {x y : Fin (2 * k + 2)}, x ≤ y → liftIdx q x ≤ liftIdx q y := by
    intro q x y hxy; change (liftIdx q x).val ≤ (liftIdx q y).val
    unfold liftIdx; split_ifs <;> dsimp <;> omega
  -- Given `x <= y` in `Fin (2k+1)` and `q`, sort `{x, y, q}` into an ordered triple in `ordTriples (2k+1)`!
  let sort3Fin (x y q : Fin (2 * k + 1)) : Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1) :=
    if q ≤ x then (q, x, y)
    else if q ≤ y then (x, q, y)
    else (x, y, q)
  have hmerge_eq : ∀ (q : Fin (2 * k + 1)) (a b : Fin (2 * k + 2)), a ≤ b →
      mergeExp q (pairExp a b) =
        let t := sort3Fin (liftIdx q a) (liftIdx q b) q
        tripleExp t.1 t.2.1 t.2.2 := by
    intro q a b hab
    have hl : liftIdx q a ≤ liftIdx q b := hlift_mono q hab
    have hsort : tripleExp (sort3Fin (liftIdx q a) (liftIdx q b) q).1
        (sort3Fin (liftIdx q a) (liftIdx q b) q).2.1
        (sort3Fin (liftIdx q a) (liftIdx q b) q).2.2 =
        tripleExp (liftIdx q a) (liftIdx q b) q := by
      funext u; unfold sort3Fin tripleExp; split_ifs <;> omega
    rw [hsort]
    funext u; unfold mergeExp pairExp tripleExp liftIdx
    by_cases hu : u.val < q.val
    · rw [ite_eq_left hu]
      have huq : u ≠ q := fun h => by subst h; omega
      rw [ite_eq_right huq]
      have hL : (if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0) =
          (if u = (if h : a.val ≤ q.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩) then 1 else 0) := by
        split_ifs with h1 h2 h3 h4
        all_goals simp only [Fin.ext_iff] at *
        all_goals omega
      have hR : (if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0) =
          (if u = (if h : b.val ≤ q.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩) then 1 else 0) := by
        split_ifs with h1 h2 h3 h4
        all_goals simp only [Fin.ext_iff] at *
        all_goals omega
      rw [hL, hR]; omega
    · rw [ite_eq_right hu]
      by_cases huq : u = q
      · subst huq; rw [ite_eq_left rfl, ite_eq_left rfl]
        have hL : (if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0) +
            (if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0) =
            (if u = (if h : a.val ≤ u.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩) then 1 else 0) := by
          split_ifs with h1 h2 h3 h4
          all_goals simp only [Fin.ext_iff] at *
          all_goals omega
        have hR : (if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0) +
            (if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0) =
            (if u = (if h : b.val ≤ u.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩) then 1 else 0) := by
          split_ifs with h1 h2 h3 h4
          all_goals simp only [Fin.ext_iff] at *
          all_goals omega
        have hsum :
            ((if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0) +
              (if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0)) +
            ((if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0) +
              (if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0)) + 1 =
            ((if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0) +
              (if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0)) +
            ((if (⟨u.val, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0) +
              (if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0)) + 1 := by omega
        rw [hsum, hL, hR]
      · rw [ite_eq_right huq, ite_eq_right huq]
        have hgt : q.val < u.val := by have : u.val ≠ q.val := fun h => huq (Fin.ext h); omega
        have hL : (if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = a then 1 else 0) =
            (if u = (if h : a.val ≤ q.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩) then 1 else 0) := by
          split_ifs with h1 h2 h3 h4
          all_goals simp only [Fin.ext_iff] at *
          all_goals omega
        have hR : (if (⟨u.val + 1, by omega⟩ : Fin (2 * k + 2)) = b then 1 else 0) =
            (if u = (if h : b.val ≤ q.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩) then 1 else 0) := by
          split_ifs with h1 h2 h3 h4
          all_goals simp only [Fin.ext_iff] at *
          all_goals omega
        rw [hL, hR]; omega
  -- Expand LHS by `iotaU_gapMonom` and group pairs `(ab, q)` by their target triple `t in ordTriples (2k+1)`!
  funext T
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hstep1 : (∑ ab ∈ ordPairs (2 * k + 2), f ab.1.val ab.2.val * iotaU n (2 * k) (M2Vec n (2 * k + 1) ab.1 ab.2) T) =
      ∑ p ∈ (ordPairs (2 * k + 2)) ×ˢ (Finset.univ : Finset (Fin (2 * k + 1))),
        let t := sort3Fin (liftIdx p.2 p.1.1) (liftIdx p.2 p.1.2) p.2
        ((-1 : ℝ) ^ p.2.val * f p.1.1.val p.1.2.val) * gapMonom (tripleExp t.1 t.2.1 t.2.2) T := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ab hab => ?_
    unfold M2Vec
    rw [iotaU_gapMonom hn (pairExp ab.1 ab.2) T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hmerge_eq q ab.1 ab.2 (Finset.mem_filter.mp hab).2]; ring
  rw [hstep1]
  let tgt (p : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1)) :
      Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1) :=
    sort3Fin (liftIdx p.2 p.1.1) (liftIdx p.2 p.1.2) p.2
  have htgt_mem : ∀ p ∈ (ordPairs (2 * k + 2)) ×ˢ (Finset.univ : Finset (Fin (2 * k + 1))),
      tgt p ∈ ordTriples (2 * k + 1) := by
    intro ⟨⟨a, b⟩, q⟩ hp
    have hab : a ≤ b := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hl : liftIdx q a ≤ liftIdx q b := hlift_mono q hab
    simp only [ordTriples, Finset.mem_filter, Finset.mem_univ, true_and, tgt, sort3Fin]
    split_ifs with h1 h2
    · exact ⟨h1, hl⟩
    · exact ⟨le_of_not_ge h1, h2⟩
    · exact ⟨hl, le_of_not_ge h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to htgt_mem]
  refine Finset.sum_congr rfl fun ⟨i, j, l⟩ ht => ?_
  rcases (Finset.mem_filter.mp ht).2 with ⟨hij, hjl⟩
  have hpull : (∑ p ∈ ((ordPairs (2 * k + 2)) ×ˢ (Finset.univ : Finset (Fin (2 * k + 1)))).filter (fun p => tgt p = (i, j, l)),
      ((-1 : ℝ) ^ p.2.val * f p.1.1.val p.1.2.val) * gapMonom (tripleExp (tgt p).1 (tgt p).2.1 (tgt p).2.2) T) =
      (∑ p ∈ ((ordPairs (2 * k + 2)) ×ˢ (Finset.univ : Finset (Fin (2 * k + 1)))).filter (fun p => tgt p = (i, j, l)),
        (-1 : ℝ) ^ p.2.val * f p.1.1.val p.1.2.val) * gapMonom (tripleExp i j l) T := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hpull]
  congr 1
  -- Explicitly list the finite fiber of `tgt` over `(i, j, l)` in each of the 4 cases!
  let F := ((ordPairs (2 * k + 2)) ×ˢ (Finset.univ : Finset (Fin (2 * k + 1)))).filter (fun p => tgt p = (i, j, l))
  have hmemF : ∀ (a b : Fin (2 * k + 2)) (q : Fin (2 * k + 1)),
      ((a, b), q) ∈ F ↔ a ≤ b ∧ sort3Fin (liftIdx q a) (liftIdx q b) q = (i, j, l) := by
    intro a b q; simp [F, ordPairs, tgt]
  have hcase_eq : ∀ (a b : Fin (2 * k + 2)) (q : Fin (2 * k + 1)),
      a ≤ b → sort3Fin (liftIdx q a) (liftIdx q b) q = (i, j, l) →
      (q = i ∧ (liftIdx q a = j ∧ liftIdx q b = l)) ∨
      (q = j ∧ (liftIdx q a = i ∧ liftIdx q b = l)) ∨
      (q = l ∧ (liftIdx q a = i ∧ liftIdx q b = j)) := by
    intro a b q hab heq
    unfold sort3Fin at heq
    split_ifs at heq with h1 h2
    · rcases Prod.mk.inj heq with ⟨rfl, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    · rcases Prod.mk.inj heq with ⟨rfl, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · rcases Prod.mk.inj heq with ⟨rfl, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  -- Helper: `liftIdx q x = u` iff `(x = u and u <= q)` or `(x = u + 1 and q <= u)`!
  have hlift_iff : ∀ (q u : Fin (2 * k + 1)) (x : Fin (2 * k + 2)),
      liftIdx q x = u ↔ (x.val = u.val ∧ u.val ≤ q.val) ∨ (x.val = u.val + 1 ∧ q.val ≤ u.val) := by
    intro q u x; unfold liftIdx; split_ifs with h <;> simp only [Fin.ext_iff] <;> omega
  have hijv : i.val ≤ j.val := hij
  have hjlv : j.val ≤ l.val := hjl
  by_cases hc1 : i.val < j.val ∧ j.val < l.val
  · rw [ite_eq_left hc1]
    let p1 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨j.val + 1, by omega⟩, ⟨l.val + 1, by omega⟩), i)
    let p2 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨l.val + 1, by omega⟩), j)
    let p3 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨j.val, by omega⟩), l)
    have hF_eq : F = {p1, p2, p3} := by
      ext ⟨⟨a, b⟩, q⟩; rw [hmemF]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p1, p2, p3]
      constructor
      · rintro ⟨hab, heq⟩
        have habv : a.val ≤ b.val := hab
        rcases hcase_eq a b q hab heq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
        · rw [hlift_iff] at h1 h2; left; omega
        · rw [hlift_iff] at h1 h2; right; left; omega
        · rw [hlift_iff] at h1 h2; right; right; omega
      · rintro (⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩)
        · have hq' : q = i := Fin.ext hq; subst hq'
          refine ⟨by change a.val ≤ b.val; omega, ?_⟩
          have h1 : liftIdx q a = j := (hlift_iff q j a).mpr (Or.inr ⟨ha, by omega⟩)
          have h2 : liftIdx q b = l := (hlift_iff q l b).mpr (Or.inr ⟨hb, by omega⟩)
          rw [h1, h2]; unfold sort3Fin; rw [ite_eq_left hij]
        · have hq' : q = j := Fin.ext hq; rw [hq']
          refine ⟨by change a.val ≤ b.val; omega, ?_⟩
          have h1 : liftIdx j a = i := (hlift_iff j i a).mpr (Or.inl ⟨ha, by omega⟩)
          have h2 : liftIdx j b = l := (hlift_iff j l b).mpr (Or.inr ⟨hb, by omega⟩)
          rw [h1, h2]; unfold sort3Fin; rw [ite_eq_right (by change ¬ j.val ≤ i.val; omega), ite_eq_left hjl]
        · have hq' : q = l := Fin.ext hq; rw [hq']
          refine ⟨by change a.val ≤ b.val; omega, ?_⟩
          have h1 : liftIdx l a = i := (hlift_iff l i a).mpr (Or.inl ⟨ha, by omega⟩)
          have h2 : liftIdx l b = j := (hlift_iff l j b).mpr (Or.inl ⟨hb, by omega⟩)
          rw [h1, h2]; unfold sort3Fin; rw [ite_eq_right (by change ¬ l.val ≤ i.val; omega), ite_eq_right (by change ¬ l.val ≤ j.val; omega)]
    have hne12 : p1 ≠ p2 := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [p1, p2] at this; omega
    have hne13 : p1 ≠ p3 := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [p1, p3] at this; omega
    have hne23 : p2 ≠ p3 := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [p2, p3] at this; omega
    change (∑ p ∈ F, (-1 : ℝ) ^ p.2.val * f p.1.1.val p.1.2.val) = _
    rw [hF_eq, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    dsimp only [p1, p2, p3]; ring
  · rw [ite_eq_right hc1]
    by_cases hc2 : i.val = j.val ∧ j.val < l.val
    · rw [ite_eq_left hc2]
      have hij_eq : i = j := Fin.ext hc2.1
      subst hij_eq
      let p1 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨l.val + 1, by omega⟩), i)
      let p2 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val + 1, by omega⟩, ⟨l.val + 1, by omega⟩), i)
      let p3 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨i.val, by omega⟩), l)
      have hF_eq : F = {p1, p2, p3} := by
        ext ⟨⟨a, b⟩, q⟩; rw [hmemF]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p1, p2, p3]
        constructor
        · rintro ⟨hab, heq⟩
          have habv : a.val ≤ b.val := hab
          rcases hcase_eq a b q hab heq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
          · rw [hlift_iff] at h1 h2; rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; (right; left)] <;> omega
          · rw [hlift_iff] at h1 h2; rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; (right; left)] <;> omega
          · rw [hlift_iff] at h1 h2; right; right; omega
        · rintro (⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩)
          · have hq' : q = i := Fin.ext hq; subst hq'
            refine ⟨by change a.val ≤ b.val; omega, ?_⟩
            have h1 : liftIdx q a = q := (hlift_iff q q a).mpr (Or.inl ⟨ha, le_rfl⟩)
            have h2 : liftIdx q b = l := (hlift_iff q l b).mpr (Or.inr ⟨hb, by omega⟩)
            rw [h1, h2]; unfold sort3Fin; rw [ite_eq_left le_rfl]
          · have hq' : q = i := Fin.ext hq; subst hq'
            refine ⟨by change a.val ≤ b.val; omega, ?_⟩
            have h1 : liftIdx q a = q := (hlift_iff q q a).mpr (Or.inr ⟨ha, le_rfl⟩)
            have h2 : liftIdx q b = l := (hlift_iff q l b).mpr (Or.inr ⟨hb, by omega⟩)
            rw [h1, h2]; unfold sort3Fin; rw [ite_eq_left le_rfl]
          · have hq' : q = l := Fin.ext hq; rw [hq']
            refine ⟨by change a.val ≤ b.val; omega, ?_⟩
            have h1 : liftIdx l a = i := (hlift_iff l i a).mpr (Or.inl ⟨ha, by omega⟩)
            have h2 : liftIdx l b = i := (hlift_iff l i b).mpr (Or.inl ⟨hb, by omega⟩)
            rw [h1, h2]; unfold sort3Fin; rw [ite_eq_right (by change ¬ l.val ≤ i.val; omega), ite_eq_right (by change ¬ l.val ≤ i.val; omega)]
      have hne12 : p1 ≠ p2 := fun h => by have := congrArg (fun x => x.1.1.val) h; dsimp [p1, p2] at this; omega
      have hne13 : p1 ≠ p3 := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [p1, p3] at this; omega
      have hne23 : p2 ≠ p3 := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [p2, p3] at this; omega
      change (∑ p ∈ F, (-1 : ℝ) ^ p.2.val * f p.1.1.val p.1.2.val) = _
      rw [hF_eq, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
      dsimp only [p1, p2, p3]; ring
    · rw [ite_eq_right hc2]
      by_cases hc3 : i.val < j.val ∧ j.val = l.val
      · rw [ite_eq_left hc3]
        have hjl_eq : j = l := Fin.ext hc3.2
        subst hjl_eq
        let p1 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨j.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩), i)
        let p2 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨j.val, by omega⟩), j)
        let p3 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩), j)
        have hF_eq : F = {p1, p2, p3} := by
          ext ⟨⟨a, b⟩, q⟩; rw [hmemF]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p1, p2, p3]
          constructor
          · rintro ⟨hab, heq⟩
            have habv : a.val ≤ b.val := hab
            rcases hcase_eq a b q hab heq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
            · rw [hlift_iff] at h1 h2; left; omega
            · rw [hlift_iff] at h1 h2; rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> [right; (right; right)] <;> [left; skip] <;> omega
            · rw [hlift_iff] at h1 h2; rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> [right; (right; right)] <;> [left; skip] <;> omega
          · rintro (⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩)
            · have hq' : q = i := Fin.ext hq; subst hq'
              refine ⟨by change a.val ≤ b.val; omega, ?_⟩
              have h1 : liftIdx q a = j := (hlift_iff q j a).mpr (Or.inr ⟨ha, by omega⟩)
              have h2 : liftIdx q b = j := (hlift_iff q j b).mpr (Or.inr ⟨hb, by omega⟩)
              rw [h1, h2]; unfold sort3Fin; rw [ite_eq_left hij]
            · have hq' : q = j := Fin.ext hq; rw [hq']
              refine ⟨by change a.val ≤ b.val; omega, ?_⟩
              have h1 : liftIdx j a = i := (hlift_iff j i a).mpr (Or.inl ⟨ha, by omega⟩)
              have h2 : liftIdx j b = j := (hlift_iff j j b).mpr (Or.inl ⟨hb, le_rfl⟩)
              rw [h1, h2]; unfold sort3Fin; rw [ite_eq_right (by change ¬ j.val ≤ i.val; omega), ite_eq_left le_rfl]
            · have hq' : q = j := Fin.ext hq; rw [hq']
              refine ⟨by change a.val ≤ b.val; omega, ?_⟩
              have h1 : liftIdx j a = i := (hlift_iff j i a).mpr (Or.inl ⟨ha, by omega⟩)
              have h2 : liftIdx j b = j := (hlift_iff j j b).mpr (Or.inr ⟨hb, le_rfl⟩)
              rw [h1, h2]; unfold sort3Fin; rw [ite_eq_right (by change ¬ j.val ≤ i.val; omega), ite_eq_left le_rfl]
        have hne12 : p1 ≠ p2 := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [p1, p2] at this; omega
        have hne13 : p1 ≠ p3 := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [p1, p3] at this; omega
        have hne23 : p2 ≠ p3 := fun h => by have := congrArg (fun x => x.1.2.val) h; dsimp [p2, p3] at this; omega
        change (∑ p ∈ F, (-1 : ℝ) ^ p.2.val * f p.1.1.val p.1.2.val) = _
        rw [hF_eq, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
        dsimp only [p1, p2, p3]; ring
      · rw [ite_eq_right hc3]
        have hij_eq : i = j := Fin.ext (by omega)
        have hjl_eq : j = l := Fin.ext (by omega)
        subst hij_eq; subst hjl_eq
        let p1 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨i.val, by omega⟩), i)
        let p2 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), i)
        let p3 : (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin (2 * k + 1) := ((⟨i.val + 1, by omega⟩, ⟨i.val + 1, by omega⟩), i)
        have hF_eq : F = {p1, p2, p3} := by
          ext ⟨⟨a, b⟩, q⟩; rw [hmemF]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p1, p2, p3]
          constructor
          · rintro ⟨hab, heq⟩
            have habv : a.val ≤ b.val := hab
            rcases hcase_eq a b q hab heq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
              (rw [hlift_iff] at h1 h2; omega)
          · rintro (⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩ | ⟨⟨ha, hb⟩, hq⟩)
            · have hq' : q = i := Fin.ext hq; subst hq'
              refine ⟨by change a.val ≤ b.val; omega, ?_⟩
              have h1 : liftIdx q a = q := (hlift_iff q q a).mpr (Or.inl ⟨ha, le_rfl⟩)
              have h2 : liftIdx q b = q := (hlift_iff q q b).mpr (Or.inl ⟨hb, le_rfl⟩)
              rw [h1, h2]; unfold sort3Fin; rw [ite_eq_left le_rfl]
            · have hq' : q = i := Fin.ext hq; subst hq'
              refine ⟨by change a.val ≤ b.val; omega, ?_⟩
              have h1 : liftIdx q a = q := (hlift_iff q q a).mpr (Or.inl ⟨ha, le_rfl⟩)
              have h2 : liftIdx q b = q := (hlift_iff q q b).mpr (Or.inr ⟨hb, le_rfl⟩)
              rw [h1, h2]; unfold sort3Fin; rw [ite_eq_left le_rfl]
            · have hq' : q = i := Fin.ext hq; subst hq'
              refine ⟨by change a.val ≤ b.val; omega, ?_⟩
              have h1 : liftIdx q a = q := (hlift_iff q q a).mpr (Or.inr ⟨ha, le_rfl⟩)
              have h2 : liftIdx q b = q := (hlift_iff q q b).mpr (Or.inr ⟨hb, le_rfl⟩)
              rw [h1, h2]; unfold sort3Fin; rw [ite_eq_left le_rfl]
        have hne12 : p1 ≠ p2 := fun h => by have := congrArg (fun x => x.1.2.val) h; dsimp [p1, p2] at this; omega
        have hne13 : p1 ≠ p3 := fun h => by have := congrArg (fun x => x.1.1.val) h; dsimp [p1, p3] at this; omega
        have hne23 : p2 ≠ p3 := fun h => by have := congrArg (fun x => x.1.1.val) h; dsimp [p2, p3] at this; omega
        change (∑ p ∈ F, (-1 : ℝ) ^ p.2.val * f p.1.1.val p.1.2.val) = _
        rw [hF_eq, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
        dsimp only [p1, p2, p3]; ring

/-- Helper: `(-1 : ℝ) ^ m` from `m % 2`. -/
lemma neg_one_pow_of_mod_two (m : ℕ) :
    (-1 : ℝ) ^ m = if m % 2 = 0 then 1 else -1 := by
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h, show m = 2 * (m / 2) by omega, pow_mul]; norm_num
  · rw [ite_eq_right h, show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul]; norm_num

/-- Exact contraction of `V_tr n k`: `iotaU n (2 * k) (V_tr n k) = C_tr n k`! -/
lemma iotaU_V_tr {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    iotaU n (2 * k) (V_tr n k) = C_tr n k := by
  unfold V_tr C_tr
  rw [iotaU_ordPairs_eq_triples hn (V_tr_coeff k)]
  refine Finset.sum_congr rfl fun ⟨i, j, l⟩ ht => ?_
  rcases (Finset.mem_filter.mp ht).2 with ⟨hij, hjl⟩
  have hijv : i.val ≤ j.val := hij
  have hjlv : j.val ≤ l.val := hjl
  have hl_lt : l.val < 2 * k + 1 := l.isLt
  congr 1
  -- Pure parity check on `(i.val % 2, j.val % 2, l.val % 2)` in each of the 4 order cases!
  have hVval : ∀ a b, a ≤ b → b ≤ 2 * k + 1 →
      V_tr_coeff k a b = if a % 2 = 0 ∧ b % 2 = 1 then 1 else if a % 2 = 1 ∧ b % 2 = 0 then -1 else 0 := by
    intro a b hab hb; unfold V_tr_coeff; dsimp only
    have h1 : (a % 2 = 0 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 0) ↔ (a % 2 = 0 ∧ b % 2 = 1) := by omega
    have h2 : (a % 2 = 1 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 1) ↔ (a % 2 = 1 ∧ b % 2 = 0) := by omega
    simp only [h1, h2]
  have hpi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  have hpj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  have hpl : l.val % 2 = 0 ∨ l.val % 2 = 1 := by omega
  dsimp only
  split_ifs with c1 c2 c3
  · rw [hVval (j.val + 1) (l.val + 1) (by omega) (by omega), hVval i.val (l.val + 1) (by omega) (by omega),
      hVval i.val j.val (by omega) (by omega),
      neg_one_pow_of_mod_two i.val, neg_one_pow_of_mod_two j.val, neg_one_pow_of_mod_two l.val,
      neg_one_pow_of_mod_two (i.val + l.val)]
    rcases hpi with hi | hi <;> rcases hpj with hj | hj <;> rcases hpl with hl | hl <;>
      simp [hi, hj, hl, Nat.add_mod]
  · rw [hVval i.val (l.val + 1) (by omega) (by omega), hVval (i.val + 1) (l.val + 1) (by omega) (by omega),
      hVval i.val i.val le_rfl (by omega),
      neg_one_pow_of_mod_two i.val, neg_one_pow_of_mod_two l.val, neg_one_pow_of_mod_two (i.val + l.val)]
    rcases hpi with hi | hi <;> rcases hpl with hl | hl <;> simp [hi, hl, Nat.add_mod]
  · rw [hVval (j.val + 1) (j.val + 1) le_rfl (by omega), hVval i.val j.val (by omega) (by omega),
      hVval i.val (j.val + 1) (by omega) (by omega),
      neg_one_pow_of_mod_two i.val, neg_one_pow_of_mod_two j.val, neg_one_pow_of_mod_two (i.val + l.val)]
    have hjl_e : l.val = j.val := c3.2.symm
    rw [hjl_e]
    rcases hpi with hi | hi <;> rcases hpj with hj | hj <;> simp [hi, hj, Nat.add_mod]
  · rw [hVval i.val i.val le_rfl (by omega), hVval i.val (i.val + 1) (by omega) (by omega),
      hVval (i.val + 1) (i.val + 1) le_rfl (by omega),
      neg_one_pow_of_mod_two i.val, neg_one_pow_of_mod_two (i.val + l.val)]
    have hil_e : l.val = i.val := by omega
    rw [hil_e]
    rcases hpi with hi | hi <;> simp [hi, Nat.add_mod]

/-- Exact linear relation among contractions:
`iotaU (2 • U_tr - (2k - 1) • H_tr - 3 • V_tr) = 0` for all `2k + 1 <= n`! -/
lemma iotaU_U_tr_linrel {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    iotaU n (2 * k) ((2 : ℝ) • U_tr n k - (2 * (k : ℝ) - 1) • H_tr n k - (3 : ℝ) • V_tr n k) = 0 := by
  let f (a b : ℕ) : ℝ := 2 * U_tr_coeff k a b - (2 * (k : ℝ) - 1) - 3 * V_tr_coeff k a b
  have hvec : (2 : ℝ) • U_tr n k - (2 * (k : ℝ) - 1) • H_tr n k - (3 : ℝ) • V_tr n k =
      ∑ ab ∈ ordPairs (2 * k + 2), f ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2 := by
    unfold U_tr H_tr V_tr
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul]
    refine Finset.sum_congr rfl fun ab _ => ?_
    funext S; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f]; ring
  rw [hvec, iotaU_ordPairs_eq_triples hn f]
  -- Evaluate `f a b` cleanly from parity of `(a, b)`!
  have hf_val : ∀ a b, a ≤ b → b ≤ 2 * k + 1 →
      f a b =
        if a % 2 = 0 ∧ b % 2 = 0 then 2 * (k : ℝ) + 1 - (a : ℝ) - (b : ℝ)
        else if a % 2 = 0 ∧ b % 2 = 1 then (a : ℝ) - (b : ℝ) - 1
        else if a % 2 = 1 ∧ b % 2 = 0 then (b : ℝ) - (a : ℝ) + 1
        else (a : ℝ) + (b : ℝ) - 2 * (k : ℝ) - 1 := by
    intro a b hab hb
    rcases U_tr_coeff_parity k with ⟨hU00, hU01, hU10, hU11⟩
    rcases V_tr_coeff_parity k with ⟨hV00, hV01, hV10, hV11⟩
    dsimp only [f]
    by_cases ha : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0
    · rw [ite_eq_left ⟨ha, hb2⟩]
      have ea : a = 2 * (a / 2) := by omega
      have eb : b = 2 * (b / 2) := by omega
      rw [ea, eb, hU00 (a / 2) (b / 2) (by omega) (by omega), hV00 (a / 2) (b / 2) (by omega) (by omega)]
      push_cast; ring
    · have hb1 : b % 2 = 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_left ⟨ha, hb1⟩]
      have ea : a = 2 * (a / 2) := by omega
      have eb : b = 2 * (b / 2) + 1 := by omega
      rw [ea, eb, hU01 (a / 2) (b / 2) (by omega) (by omega), hV01 (a / 2) (b / 2) (by omega) (by omega)]
      push_cast; ring
    · have ha1 : a % 2 = 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨ha1, hb2⟩]
      have ea : a = 2 * (a / 2) + 1 := by omega
      have eb : b = 2 * (b / 2) := by omega
      rw [ea, eb, hU10 (a / 2) (b / 2) (by omega) (by omega), hV10 (a / 2) (b / 2) (by omega) (by omega)]
      push_cast; ring
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have ea : a = 2 * (a / 2) + 1 := by omega
      have eb : b = 2 * (b / 2) + 1 := by omega
      rw [ea, eb, hU11 (a / 2) (b / 2) (by omega) (by omega), hV11 (a / 2) (b / 2) (by omega) (by omega)]
      push_cast; ring
  refine Finset.sum_eq_zero fun ⟨i, j, l⟩ ht => ?_
  rcases (Finset.mem_filter.mp ht).2 with ⟨hij, hjl⟩
  have hijv : i.val ≤ j.val := hij
  have hjlv : j.val ≤ l.val := hjl
  have hl_lt : l.val < 2 * k + 1 := l.isLt
  have hcoeff0 :
      (if i.val < j.val ∧ j.val < l.val then
          (-1 : ℝ) ^ i.val * f (j.val + 1) (l.val + 1) + (-1 : ℝ) ^ j.val * f i.val (l.val + 1) + (-1 : ℝ) ^ l.val * f i.val j.val
        else if i.val = j.val ∧ j.val < l.val then
          (-1 : ℝ) ^ i.val * (f i.val (l.val + 1) + f (i.val + 1) (l.val + 1)) + (-1 : ℝ) ^ l.val * f i.val i.val
        else if i.val < j.val ∧ j.val = l.val then
          (-1 : ℝ) ^ i.val * f (j.val + 1) (j.val + 1) + (-1 : ℝ) ^ j.val * (f i.val j.val + f i.val (j.val + 1))
        else
          (-1 : ℝ) ^ i.val * (f i.val i.val + f i.val (i.val + 1) + f (i.val + 1) (i.val + 1))) = 0 := by
    have hpi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    have hpj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
    have hpl : l.val % 2 = 0 ∨ l.val % 2 = 1 := by omega
    split_ifs with c1 c2 c3
    · rw [hf_val (j.val + 1) (l.val + 1) (by omega) (by omega),
        hf_val i.val (l.val + 1) (by omega) (by omega),
        hf_val i.val j.val (by omega) (by omega),
        neg_one_pow_of_mod_two i.val, neg_one_pow_of_mod_two j.val, neg_one_pow_of_mod_two l.val]
      rcases hpi with hi | hi <;> rcases hpj with hj | hj <;> rcases hpl with hl | hl <;>
        (simp [hi, hj, hl, Nat.add_mod]; ring)
    · rw [hf_val i.val (l.val + 1) (by omega) (by omega),
        hf_val (i.val + 1) (l.val + 1) (by omega) (by omega),
        hf_val i.val i.val le_rfl (by omega),
        neg_one_pow_of_mod_two i.val, neg_one_pow_of_mod_two l.val]
      rcases hpi with hi | hi <;> rcases hpl with hl | hl <;>
        (simp [hi, hl, Nat.add_mod]; ring)
    · rw [hf_val (j.val + 1) (j.val + 1) le_rfl (by omega),
        hf_val i.val j.val (by omega) (by omega),
        hf_val i.val (j.val + 1) (by omega) (by omega),
        neg_one_pow_of_mod_two i.val, neg_one_pow_of_mod_two j.val]
      rcases hpi with hi | hi <;> rcases hpj with hj | hj <;>
        (simp [hi, hj, Nat.add_mod]; ring)
    · rw [hf_val i.val i.val le_rfl (by omega),
        hf_val i.val (i.val + 1) (by omega) (by omega),
        hf_val (i.val + 1) (i.val + 1) le_rfl (by omega),
        neg_one_pow_of_mod_two i.val]
      rcases hpi with hi | hi <;> (simp [hi, Nat.add_mod]; ring)
  rw [hcoeff0, zero_smul]

/-- Exact contraction of `U_tr n k`:
`iotaU n (2 * k) (U_tr n k) = (3 / 2) • C_tr n k + ((2 * k - 1) / 2) * C(n - (2k + 1), 2) • A_tr n k`. -/
lemma iotaU_U_tr {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    iotaU n (2 * k) (U_tr n k) =
      (3 / 2 : ℝ) • C_tr n k +
      (((2 * (k : ℝ) - 1) / 2) * (((n - (2 * k + 1)).choose 2 : ℕ) : ℝ)) • A_tr n k := by
  have hrel := iotaU_U_tr_linrel hn
  simp only [map_sub, map_smul, iotaU_H_tr hn, iotaU_V_tr hn] at hrel
  funext T
  have hT := congrFun hrel T
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hT
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Complementary projection identity for ALL `2 * k + 1 <= n`:
`(I - projAlt) U_tr = ((2k - 1) / 2) • (I - projAlt) H_tr + (3 / 2) • (I - projAlt) V_tr`. -/
lemma compl_projAlt_U_tr {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    (LinearMap.id (R := ℝ) (M := AltVec n (2 * k + 1)) - projAlt n (2 * k)) (U_tr n k) =
      ((2 * (k : ℝ) - 1) / 2) • (LinearMap.id (R := ℝ) (M := AltVec n (2 * k + 1)) - projAlt n (2 * k)) (H_tr n k) +
      (3 / 2 : ℝ) • (LinearMap.id (R := ℝ) (M := AltVec n (2 * k + 1)) - projAlt n (2 * k)) (V_tr n k) := by
  have hsub : ∀ X : AltVec n (2 * k + 1),
      (LinearMap.id (R := ℝ) (M := AltVec n (2 * k + 1)) - projAlt n (2 * k)) X =
      ((1 : ℝ) / (n : ℝ)) • wedgeU n (2 * k) (iotaU n (2 * k) X) := by
    intro X; unfold projAlt; funext S; simp
  rw [hsub (U_tr n k), hsub (H_tr n k), hsub (V_tr n k), iotaU_U_tr hn, iotaU_H_tr hn, iotaU_V_tr hn]
  simp only [map_add, map_smul, smul_add, smul_smul]
  funext S; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end TripleContraction

/-! ## Section 4: Exact Contracted Inner Products of `A_tr` and `C_tr` -/

section ContractedDots

lemma sum_neg_one_fin_odd (k : ℕ) :
    (∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ j.val) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
      rw [h1, h2]; ring

/-- Exact inner product `<A_tr n k, A_tr n k> = C(n, 2k+2) + (2k+1) * C(n+1, 2k+2)`. -/
lemma vecDot_A_tr_A_tr {n k : ℕ} (hn : 2 * k ≤ n) :
    vecDot (A_tr n k) (A_tr n k) =
      ((n.choose (2 * k + 2) : ℕ) : ℝ) +
      (2 * (k : ℝ) + 1) * (((n + 1).choose (2 * k + 2) : ℕ) : ℝ) := by
  unfold A_tr
  rw [vecDot_sum_left]
  have h1 : ∀ p : Fin (2 * k + 1),
      vecDot ((-1 : ℝ) ^ p.val • gapMonom (n := n) (r := 2 * k) (unitExp p))
        (∑ q : Fin (2 * k + 1), (-1 : ℝ) ^ q.val • gapMonom (n := n) (r := 2 * k) (unitExp q)) =
      ∑ q : Fin (2 * k + 1), (-1 : ℝ) ^ p.val * (-1 : ℝ) ^ q.val *
        (((n.choose (2 * k + 2) : ℕ) : ℝ) + (if p = q then (((n + 1).choose (2 * k + 2) : ℕ) : ℝ) else 0)) := by
    intro p
    rw [vecDot_smul_left, vecDot_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [vecDot_smul_right]
    have hdot : vecDot (gapMonom (n := n) (r := 2 * k) (unitExp p))
        (gapMonom (n := n) (r := 2 * k) (unitExp q)) =
        ((n.choose (2 * k + 2) : ℕ) : ℝ) + (if p = q then (((n + 1).choose (2 * k + 2) : ℕ) : ℝ) else 0) := by
      rw [vecDot_gapMonom_shift hn (unitExp p) (unitExp q), sum_unitExp p, sum_unitExp q]
      have h22 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [h22]
      by_cases hpq : p = q
      · subst hpq; rw [ite_eq_left rfl]
        have hpi : Fintype.piFinset (fun i : Fin (2 * k + 1) => Finset.range (min (unitExp p i) (unitExp p i) + 1)) =
            {fun _ => 0, unitExp p} := by
          ext u; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hu
            by_cases hup : u p = 0
            · left; funext i; by_cases hip : i = p
              · subst hip; exact hup
              · have := hu i; simp [unitExp, hip] at this; omega
            · right; funext i; dsimp only [unitExp]; by_cases hip : i = p
              · subst hip; rw [ite_eq_left rfl]; have := hu i; simp [unitExp] at this; omega
              · rw [ite_eq_right hip]; have := hu i; simp [unitExp, hip] at this; omega
          · rintro (rfl | rfl)
            · intro i; exact Nat.zero_lt_succ _
            · intro i; dsimp only [unitExp]; split_ifs <;> omega
        have hne : (fun _ : Fin (2 * k + 1) => (0 : ℕ)) ≠ unitExp p := fun h => by
          have := congrFun h p; simp [unitExp] at this
        rw [hpi, Finset.sum_pair hne]
        have hz : (∏ i : Fin (2 * k + 1), (((unitExp p i).choose 0 * (unitExp p i).choose 0 : ℕ) : ℝ)) *
            (((n + ∑ _ : Fin (2 * k + 1), 0).choose (2 * k + 2) : ℕ) : ℝ) = ((n.choose (2 * k + 2) : ℕ) : ℝ) := by
          simp
        have hu1 : (∏ i : Fin (2 * k + 1), (((unitExp p i).choose (unitExp p i) * (unitExp p i).choose (unitExp p i) : ℕ) : ℝ)) *
            (((n + ∑ i : Fin (2 * k + 1), unitExp p i).choose (2 * k + 2) : ℕ) : ℝ) =
            (((n + 1).choose (2 * k + 2) : ℕ) : ℝ) := by
          rw [sum_unitExp p]; simp
        rw [hz, hu1]
      · rw [ite_eq_right hpq, add_zero]
        have hpi : Fintype.piFinset (fun i : Fin (2 * k + 1) => Finset.range (min (unitExp p i) (unitExp q i) + 1)) =
            {fun _ => 0} := by
          ext u; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton, unitExp]
          constructor
          · intro hu; funext i; have := hu i
            by_cases hip : i = p
            · subst hip; simp [hpq] at this; omega
            · simp [hip] at this; omega
          · rintro rfl; intro i; exact Nat.zero_lt_succ _
        rw [hpi, Finset.sum_singleton]; simp
    rw [hdot]; ring
  rw [Finset.sum_congr rfl fun p _ => h1 p]
  have halt : (∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val) = 1 := sum_neg_one_fin_odd k
  have hexp : (∑ p : Fin (2 * k + 1), ∑ q : Fin (2 * k + 1), (-1 : ℝ) ^ p.val * (-1 : ℝ) ^ q.val *
      (((n.choose (2 * k + 2) : ℕ) : ℝ) + (if p = q then (((n + 1).choose (2 * k + 2) : ℕ) : ℝ) else 0))) =
      ((∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val) * (∑ q : Fin (2 * k + 1), (-1 : ℝ) ^ q.val)) *
        ((n.choose (2 * k + 2) : ℕ) : ℝ) +
      (∑ p : Fin (2 * k + 1), ((-1 : ℝ) ^ p.val) ^ 2) * (((n + 1).choose (2 * k + 2) : ℕ) : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · rw [ite_eq_left rfl]; ring
      · intro q _ hne; rw [ite_eq_right hne.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
  rw [hexp, halt, one_mul, one_mul]
  have hsq : (∑ p : Fin (2 * k + 1), ((-1 : ℝ) ^ p.val) ^ 2) = 2 * (k : ℝ) + 1 := by
    have : ∀ p : Fin (2 * k + 1), ((-1 : ℝ) ^ p.val) ^ 2 = 1 := fun p => by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [hsq]

/-- Closed forms of the triple-sum coefficients `F0`, `F1`, `F2` of `C_tr` on `Fin (2k + 1)`. -/
lemma C_tr_F_sums (k : ℕ) :
    let w (t : Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1)) : ℝ := (-1 : ℝ) ^ (t.1.val + t.2.2.val)
    let F0 : ℝ := ∑ t ∈ ordTriples (2 * k + 1), w t
    let F1 (p : Fin (2 * k + 1)) : ℝ :=
      ∑ t ∈ ordTriples (2 * k + 1), (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * w t
    let F2 (ab : Fin (2 * k + 1) × Fin (2 * k + 1)) : ℝ :=
      ∑ t ∈ ordTriples (2 * k + 1),
        (∏ q : Fin (2 * k + 1), ((tripleExp t.1 t.2.1 t.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t
    F0 = (k : ℝ) + 1 ∧
    (∀ p : Fin (2 * k + 1), F1 p = if p.val % 2 = 0 then (k : ℝ) + 3 else -((k : ℝ) + 1)) ∧
    (∑ p : Fin (2 * k + 1), F1 p * F1 p) = ((k : ℝ) + 1) * (2 * (k : ℝ) ^ 2 + 7 * (k : ℝ) + 9) ∧
    (∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val * F1 p) = ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) ∧
    (∑ ab ∈ ordPairs (2 * k + 1), F2 ab * F2 ab) =
      (4 * (k : ℝ) ^ 4 + 24 * (k : ℝ) ^ 3 + 62 * (k : ℝ) ^ 2 + 69 * (k : ℝ) + 27) / 3 ∧
    (∑ t ∈ ordTriples (2 * k + 1), w t * w t) =
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) / 3 := by
  intro w F0 F1 F2
  -- Helper: alternating sum on `Finset.range m` and `Finset.Ico a b`!
  have halt_range : ∀ m : ℕ, (∑ x ∈ Finset.range m, (-1 : ℝ) ^ x) = if m % 2 = 0 then 0 else 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, neg_one_pow_of_mod_two m]
        by_cases h : m % 2 = 0
        · simp [h, Nat.add_mod]
        · have h1 : m % 2 = 1 := by omega
          simp [h1, Nat.add_mod]
  have halt_Ico : ∀ a b : ℕ, a ≤ b →
      (∑ x ∈ Finset.Ico a b, (-1 : ℝ) ^ x) =
        (if b % 2 = 0 then (0 : ℝ) else 1) - (if a % 2 = 0 then 0 else 1) := by
    intro a b hab; rw [sum_Ico_eq_sub_range hab, halt_range b, halt_range a]
  -- Helper: reindex `ordTriples (2k + 1)` as nested sums `i in range (2k+1), j in Ico i (2k+1), l in Ico j (2k+1)`.
  have hordT_sum : ∀ g : ℕ → ℕ → ℕ → ℝ,
      (∑ t ∈ ordTriples (2 * k + 1), g t.1.val t.2.1.val t.2.2.val) =
      ∑ i ∈ Finset.range (2 * k + 1), ∑ j ∈ Finset.Ico i (2 * k + 1), ∑ l ∈ Finset.Ico j (2 * k + 1), g i j l := by
    intro g
    have h1 := (Finset.sum_sigma (Finset.range (2 * k + 1)) (fun i => Finset.Ico i (2 * k + 1))
      (fun ij => ∑ l ∈ Finset.Ico ij.2 (2 * k + 1), g ij.1 ij.2 l)).symm
    have h2 := (Finset.sum_sigma ((Finset.range (2 * k + 1)).sigma (fun i => Finset.Ico i (2 * k + 1)))
      (fun ij => Finset.Ico ij.2 (2 * k + 1)) (fun ijl => g ijl.1.1 ijl.1.2 ijl.2)).symm
    rw [h1, h2]
    refine Finset.sum_bij (fun t _ => ⟨⟨t.1.val, t.2.1.val⟩, t.2.2.val⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, j, l⟩ ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨hij, hjl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
      exact ⟨⟨i.isLt, hij, j.isLt⟩, hjl, l.isLt⟩
    · intro ⟨i₁, j₁, l₁⟩ _ ⟨i₂, j₂, l₂⟩ _ h
      have h12 := congrArg Sigma.fst h
      have hi : i₁.val = i₂.val := congrArg Sigma.fst h12
      have hj : j₁.val = j₂.val := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h12
      have hl : l₁.val = l₂.val := congrArg (fun x : Σ _ : (Σ _ : ℕ, ℕ), ℕ => x.2) h
      exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hl))
    · intro ⟨⟨i, j⟩, l⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h
      refine ⟨(⟨i, h.1.1⟩, ⟨j, h.1.2.2⟩, ⟨l, h.2.2⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.2.1, h.2.1⟩
    · intro _ _; rfl
  -- 1. F0 = k + 1
  have hF0 : F0 = (k : ℝ) + 1 := by
    dsimp only [F0, w]
    rw [hordT_sum (fun i _ l => (-1 : ℝ) ^ (i + l))]
    have hinner : ∀ i ∈ Finset.range (2 * k + 1),
        (∑ j ∈ Finset.Ico i (2 * k + 1), ∑ l ∈ Finset.Ico j (2 * k + 1), (-1 : ℝ) ^ (i + l)) =
        if i % 2 = 0 then (k : ℝ) + 1 - ((i / 2 : ℕ) : ℝ) else -((k : ℝ) - ((i / 2 : ℕ) : ℝ)) := by
      intro i hi
      have hilt : i < 2 * k + 1 := Finset.mem_range.mp hi
      have hj_eval : ∀ j ∈ Finset.Ico i (2 * k + 1),
          (∑ l ∈ Finset.Ico j (2 * k + 1), (-1 : ℝ) ^ (i + l)) =
          (-1 : ℝ) ^ i * (if j % 2 = 0 then 1 else 0) := by
        intro j hj
        have hjl : j ≤ 2 * k + 1 := le_of_lt (Finset.mem_Ico.mp hj).2
        simp_rw [pow_add, ← Finset.mul_sum]
        rw [halt_Ico j (2 * k + 1) hjl, ite_eq_right (by omega)]
        by_cases hje : j % 2 = 0 <;> simp [hje]
      rw [Finset.sum_congr rfl hj_eval, ← Finset.mul_sum]
      -- Count even `j in Ico i (2k+1)` = `k + 1 - (i + 1) / 2`!
      have hcnt : (∑ j ∈ Finset.Ico i (2 * k + 1), if j % 2 = 0 then (1 : ℝ) else 0) =
          (k : ℝ) + 1 - (((i + 1) / 2 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ((Finset.Ico i (2 * k + 1)).filter (fun j => j % 2 = 0)).card =
            (Finset.Ico ((i + 1) / 2) (k + 1)).card := by
          refine Finset.card_bij (fun j _ => j / 2)
            (fun j hj => by
              rcases Finset.mem_filter.mp hj with ⟨h1, h2⟩
              rcases Finset.mem_Ico.mp h1 with ⟨ha, hb⟩
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun j₁ h₁ j₂ h₂ h => by
              have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega)
            (fun q hq => by
              rcases Finset.mem_Ico.mp hq with ⟨ha, hb⟩
              exact ⟨2 * q, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩)
        rw [hcard, Nat.card_Ico, Nat.cast_sub (by omega : (i + 1) / 2 ≤ k + 1)]; push_cast; ring
      rw [hcnt, neg_one_pow_of_mod_two i]
      by_cases hie : i % 2 = 0
      · rw [ite_eq_left hie, ite_eq_left hie, show (i + 1) / 2 = i / 2 by omega]; ring
      · rw [ite_eq_right hie, ite_eq_right hie, show (i + 1) / 2 = i / 2 + 1 by omega]; push_cast; ring
    rw [Finset.sum_congr rfl hinner]
    -- Split `range (2k+1)` into `0..2k-1` pairs `(2q, 2q+1)` plus `2k`!
    have hsplit : ∀ (m : ℕ) (g : ℕ → ℝ),
        (∑ i ∈ Finset.range (2 * m + 1), g i) =
        (∑ q ∈ Finset.range m, (g (2 * q) + g (2 * q + 1))) + g (2 * m) := by
      intro m g; induction m with
      | zero => simp
      | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          simp only [show 2 * (m + 1) = 2 * m + 2 by omega]
          ring
    rw [hsplit k]
    have hpair : ∀ q ∈ Finset.range k,
        (if (2 * q) % 2 = 0 then (k : ℝ) + 1 - (((2 * q) / 2 : ℕ) : ℝ) else -((k : ℝ) - (((2 * q) / 2 : ℕ) : ℝ))) +
        (if (2 * q + 1) % 2 = 0 then (k : ℝ) + 1 - (((2 * q + 1) / 2 : ℕ) : ℝ) else -((k : ℝ) - (((2 * q + 1) / 2 : ℕ) : ℝ))) = 1 := by
      intro q _
      rw [ite_eq_left (by omega), ite_eq_right (by omega), show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]; ring
  -- 2. F1 p = if p % 2 = 0 then k + 3 else -(k + 1)
  have hF1 : ∀ p : Fin (2 * k + 1), F1 p = if p.val % 2 = 0 then (k : ℝ) + 3 else -((k : ℝ) + 1) := by
    intro p
    -- Split `tripleExp i j l p = (i = p) + (j = p) + (l = p)` into 3 sums!
    have hsplit3 : F1 p =
        (∑ t ∈ ordTriples (2 * k + 1), (if p = t.1 then (1 : ℝ) else 0) * w t) +
        (∑ t ∈ ordTriples (2 * k + 1), (if p = t.2.1 then (1 : ℝ) else 0) * w t) +
        (∑ t ∈ ordTriples (2 * k + 1), (if p = t.2.2 then (1 : ℝ) else 0) * w t) := by
      dsimp only [F1]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold tripleExp; push_cast
      split_ifs <;> ring
    rw [hsplit3]
    -- Part A: `i = p`, sum over `p <= j <= l < 2k+1` of `(-1)^(p + l)`!
    have hA : (∑ t ∈ ordTriples (2 * k + 1), (if p = t.1 then (1 : ℝ) else 0) * w t) =
        (-1 : ℝ) ^ p.val * ((k : ℝ) + 1 - (((p.val + 1) / 2 : ℕ) : ℝ)) := by
      have h1 := hordT_sum (fun i _ l => (if p.val = i then (1 : ℝ) else 0) * (-1 : ℝ) ^ (i + l))
      have hEq : (∑ t ∈ ordTriples (2 * k + 1), (if p = t.1 then (1 : ℝ) else 0) * w t) =
          ∑ t ∈ ordTriples (2 * k + 1), (if p.val = t.1.val then (1 : ℝ) else 0) * (-1 : ℝ) ^ (t.1.val + t.2.2.val) :=
        Finset.sum_congr rfl fun t _ => by simp [w, Fin.ext_iff]
      rw [hEq, h1, Finset.sum_eq_single p.val]
      · simp only [↓reduceIte, one_mul]
        have hj_eval : ∀ j ∈ Finset.Ico p.val (2 * k + 1),
            (∑ l ∈ Finset.Ico j (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) =
            (-1 : ℝ) ^ p.val * (if j % 2 = 0 then 1 else 0) := by
          intro j hj
          simp_rw [pow_add, ← Finset.mul_sum]
          rw [halt_Ico j (2 * k + 1) (le_of_lt (Finset.mem_Ico.mp hj).2), ite_eq_right (by omega)]
          by_cases hje : j % 2 = 0 <;> simp [hje]
        rw [Finset.sum_congr rfl hj_eval, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ((Finset.Ico p.val (2 * k + 1)).filter (fun j => j % 2 = 0)).card =
            (Finset.Ico ((p.val + 1) / 2) (k + 1)).card := by
          refine Finset.card_bij (fun j _ => j / 2)
            (fun j hj => by rcases Finset.mem_filter.mp hj with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp h1 with ⟨ha, hb⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun j₁ h₁ j₂ h₂ h => by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega)
            (fun q hq => by rcases Finset.mem_Ico.mp hq with ⟨ha, hb⟩; exact ⟨2 * q, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩)
        rw [hcard, Nat.card_Ico, Nat.cast_sub (by omega : (p.val + 1) / 2 ≤ k + 1)]; push_cast; ring
      · intro i _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hne.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr p.isLt) h
    -- Part B: `j = p`, sum over `i <= p <= l` of `(-1)^(i + l) = (sum_{i<=p} (-1)^i) * (sum_{p<=l} (-1)^l)`!
    have hB : (∑ t ∈ ordTriples (2 * k + 1), (if p = t.2.1 then (1 : ℝ) else 0) * w t) =
        if p.val % 2 = 0 then 1 else 0 := by
      have hEq : (∑ t ∈ ordTriples (2 * k + 1), (if p = t.2.1 then (1 : ℝ) else 0) * w t) =
          ∑ t ∈ ordTriples (2 * k + 1), (if p.val = t.2.1.val then (1 : ℝ) else 0) * (-1 : ℝ) ^ (t.1.val + t.2.2.val) :=
        Finset.sum_congr rfl fun t _ => by simp [w, Fin.ext_iff]
      rw [hEq, hordT_sum (fun i j l => (if p.val = j then (1 : ℝ) else 0) * (-1 : ℝ) ^ (i + l))]
      have h1 : ∀ i ∈ Finset.range (2 * k + 1),
          (∑ j ∈ Finset.Ico i (2 * k + 1), ∑ l ∈ Finset.Ico j (2 * k + 1), (if p.val = j then (1 : ℝ) else 0) * (-1 : ℝ) ^ (i + l)) =
          if i ≤ p.val then (-1 : ℝ) ^ i * (∑ l ∈ Finset.Ico p.val (2 * k + 1), (-1 : ℝ) ^ l) else 0 := by
        intro i hi
        by_cases hip : i ≤ p.val
        · rw [ite_eq_left hip, Finset.sum_eq_single p.val]
          · simp only [↓reduceIte, one_mul, pow_add, ← Finset.mul_sum]
          · intro j _ hne; exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hne.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_Ico.mpr ⟨hip, p.isLt⟩) h
        · rw [ite_eq_right hip]
          refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun _ _ => ?_
          have := (Finset.mem_Ico.mp hj).1; rw [ite_eq_right (by omega), zero_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hfilt : (Finset.range (2 * k + 1)).filter (fun i => i ≤ p.val) = Finset.range (p.val + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [hfilt, ← Finset.sum_mul, halt_range (p.val + 1), halt_Ico p.val (2 * k + 1) (le_of_lt p.isLt),
        ite_eq_right hodd]
      by_cases hp : p.val % 2 = 0
      · have hp1 : (p.val + 1) % 2 ≠ 0 := by omega
        simp only [hp, hp1, ↓reduceIte]; ring
      · have hp1 : (p.val + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]; ring
    -- Part C: `l = p`, sum over `0 <= i <= j <= p` of `(-1)^(i + p)`!
    have hC : (∑ t ∈ ordTriples (2 * k + 1), (if p = t.2.2 then (1 : ℝ) else 0) * w t) =
        (-1 : ℝ) ^ p.val * (((p.val / 2 : ℕ) : ℝ) + 1) := by
      have hEq : (∑ t ∈ ordTriples (2 * k + 1), (if p = t.2.2 then (1 : ℝ) else 0) * w t) =
          ∑ t ∈ ordTriples (2 * k + 1), (if p.val = t.2.2.val then (1 : ℝ) else 0) * (-1 : ℝ) ^ (t.1.val + t.2.2.val) :=
        Finset.sum_congr rfl fun t _ => by simp [w, Fin.ext_iff]
      rw [hEq, hordT_sum (fun i _ l => (if p.val = l then (1 : ℝ) else 0) * (-1 : ℝ) ^ (i + l))]
      have h1 : ∀ i ∈ Finset.range (2 * k + 1),
          (∑ j ∈ Finset.Ico i (2 * k + 1), ∑ l ∈ Finset.Ico j (2 * k + 1), (if p.val = l then (1 : ℝ) else 0) * (-1 : ℝ) ^ (i + l)) =
          if i ≤ p.val then (((p.val + 1 - i : ℕ) : ℝ) * (-1 : ℝ) ^ (i + p.val)) else 0 := by
        intro i hi
        by_cases hip : i ≤ p.val
        · rw [ite_eq_left hip]
          have hj : ∀ j ∈ Finset.Ico i (2 * k + 1),
              (∑ l ∈ Finset.Ico j (2 * k + 1), (if p.val = l then (1 : ℝ) else 0) * (-1 : ℝ) ^ (i + l)) =
              if j ≤ p.val then (-1 : ℝ) ^ (i + p.val) else 0 := by
            intro j hj
            by_cases hjp : j ≤ p.val
            · rw [ite_eq_left hjp, Finset.sum_eq_single p.val]
              · simp
              · intro l _ hne; rw [ite_eq_right hne.symm, zero_mul]
              · intro h; exact absurd (Finset.mem_Ico.mpr ⟨hjp, p.isLt⟩) h
            · rw [ite_eq_right hjp]; refine Finset.sum_eq_zero fun l hl => ?_
              have := (Finset.mem_Ico.mp hl).1; rw [ite_eq_right (by omega), zero_mul]
          rw [Finset.sum_congr rfl hj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          have hf : (Finset.Ico i (2 * k + 1)).filter (fun j => j ≤ p.val) = Finset.Ico i (p.val + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          rw [hf, Nat.card_Ico]
        · rw [ite_eq_right hip]
          refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
          have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hl).1
          rw [ite_eq_right (by omega), zero_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hf : (Finset.range (2 * k + 1)).filter (fun i => i ≤ p.val) = Finset.range (p.val + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
      have hfactor : (∑ i ∈ Finset.range (p.val + 1), ((p.val + 1 - i : ℕ) : ℝ) * (-1 : ℝ) ^ (i + p.val)) =
          (-1 : ℝ) ^ p.val * ∑ i ∈ Finset.range (p.val + 1), ((p.val + 1 - i : ℕ) : ℝ) * (-1 : ℝ) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      rw [hfactor]; congr 1
      -- Prove `sum_{i=0}^{m} (m + 1 - i) * (-1)^i = (m / 2) + 1` by induction on `m`!
      have halt_lin : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * (-1 : ℝ) ^ i) =
          ((m / 2 : ℕ) : ℝ) + 1 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            have hshift : (∑ i ∈ Finset.range (m + 2), ((m + 2 - i : ℕ) : ℝ) * (-1 : ℝ) ^ i) =
                ((m + 2 : ℕ) : ℝ) - ∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * (-1 : ℝ) ^ i := by
              rw [Finset.sum_range_succ']
              simp only [Nat.sub_zero, pow_zero, mul_one, show ∀ i, m + 2 - (i + 1) = m + 1 - i by intro i; omega,
                pow_succ]
              have hneg : (∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * ((-1 : ℝ) ^ i * -1)) =
                  -(∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * (-1 : ℝ) ^ i) := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [hneg]; ring
            rw [hshift, ih]
            have hdiv : (m + 1) / 2 + m / 2 = m := by omega
            have hdivR : (((m + 1) / 2 : ℕ) : ℝ) + ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdiv
            push_cast; linarith
      exact halt_lin p.val
    rw [hA, hB, hC, neg_one_pow_of_mod_two p.val]
    by_cases hp : p.val % 2 = 0
    · simp only [hp, ↓reduceIte, show (p.val + 1) / 2 = p.val / 2 by omega]; ring
    · simp only [hp, ↓reduceIte, show (p.val + 1) / 2 = p.val / 2 + 1 by omega]; push_cast; ring
  -- Helper: split `sum p : Fin (2k + 1)` into `k + 1` evens and `k` odds!
  have hsum_odd_parity : ∀ g : ℕ → ℝ,
      (∑ p : Fin (2 * k + 1), g p.val) =
      (∑ q ∈ Finset.range (k + 1), g (2 * q)) + (∑ q ∈ Finset.range k, g (2 * q + 1)) := by
    intro g
    rw [Fin.sum_univ_eq_sum_range]
    clear w F0 F1 F2 hordT_sum hF0 hF1
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (fun q => g (2 * q)) (k + 1),
          Finset.sum_range_succ (fun q => g (2 * q + 1)) k]
        simp only [show 2 * (k + 1) = 2 * k + 2 by omega]
        ring
  -- 3. ||F1||^2 and F1 . A
  have hn1 : (∑ p : Fin (2 * k + 1), F1 p * F1 p) = ((k : ℝ) + 1) * (2 * (k : ℝ) ^ 2 + 7 * (k : ℝ) + 9) := by
    have hEq : (∑ p : Fin (2 * k + 1), F1 p * F1 p) =
        ∑ p : Fin (2 * k + 1), (if p.val % 2 = 0 then ((k : ℝ) + 3) ^ 2 else ((k : ℝ) + 1) ^ 2) :=
      Finset.sum_congr rfl fun p _ => by rw [hF1 p]; split_ifs <;> ring
    rw [hEq, hsum_odd_parity (fun v => if v % 2 = 0 then ((k : ℝ) + 3) ^ 2 else ((k : ℝ) + 1) ^ 2)]
    simp only [Nat.mul_mod_right, ↓reduceIte, show ∀ q, (2 * q + 1) % 2 ≠ 0 by intro q; omega,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hF1A : (∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val * F1 p) = ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by
    have hEq : (∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val * F1 p) =
        ∑ p : Fin (2 * k + 1), (if p.val % 2 = 0 then (k : ℝ) + 3 else (k : ℝ) + 1) :=
      Finset.sum_congr rfl fun p _ => by rw [hF1 p, neg_one_pow_of_mod_two p.val]; split_ifs <;> ring
    rw [hEq, hsum_odd_parity (fun v => if v % 2 = 0 then (k : ℝ) + 3 else (k : ℝ) + 1)]
    simp only [Nat.mul_mod_right, ↓reduceIte, show ∀ q, (2 * q + 1) % 2 ≠ 0 by intro q; omega,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  -- 4. Closed form of `F2 (p, q)` for `p <= q` in `Fin (2k + 1)` and `||F2||^2`!
  have hF2_diag : ∀ p : Fin (2 * k + 1), F2 (p, p) = if p.val % 2 = 0 then 3 else 1 := by
    intro p
    dsimp only [F2]
    have hcoeff : ∀ t ∈ ordTriples (2 * k + 1),
        (∏ q : Fin (2 * k + 1), ((tripleExp t.1 t.2.1 t.2.2 q).choose (pairExp p p q) : ℝ)) =
        ((tripleExp t.1 t.2.1 t.2.2 p).choose 2 : ℝ) := by
      intro t _
      rw [Finset.prod_eq_single p]
      · simp [pairExp]
      · intro q _ hne; simp [pairExp, hne]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [Finset.sum_congr rfl fun t ht => by rw [hcoeff t ht]]
    -- A triple `(i <= j <= l)` has `C(mult(p), 2) != 0` iff either:
    -- (i < p, j = l = p) [mult 2, choose 2 = 1], (i = j = l = p) [mult 3, choose 2 = 3], or (i = j = p, p < l) [mult 2, choose 2 = 1]!
    have hsplit : (∑ t ∈ ordTriples (2 * k + 1), ((tripleExp t.1 t.2.1 t.2.2 p).choose 2 : ℝ) * w t) =
        (∑ i ∈ Finset.range p.val, (-1 : ℝ) ^ (i + p.val)) +
        3 * (-1 : ℝ) ^ (p.val + p.val) +
        (∑ l ∈ Finset.Ico (p.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) := by
      have hEq : (∑ t ∈ ordTriples (2 * k + 1), ((tripleExp t.1 t.2.1 t.2.2 p).choose 2 : ℝ) * w t) =
          ∑ t ∈ ordTriples (2 * k + 1),
            (((if p.val = t.1.val then 1 else 0) + (if p.val = t.2.1.val then 1 else 0) + (if p.val = t.2.2.val then 1 else 0)).choose 2 : ℝ) *
            (-1 : ℝ) ^ (t.1.val + t.2.2.val) :=
        Finset.sum_congr rfl fun t _ => by simp [tripleExp, w, Fin.ext_iff]
      have hstep := hordT_sum (fun i j l =>
        (Nat.choose ((if p.val = i then 1 else 0) + (if p.val = j then 1 else 0) + (if p.val = l then 1 else 0)) 2 : ℝ) *
        (-1 : ℝ) ^ (i + l))
      rw [hEq, hstep]
      -- Split `i in range (2k+1)` into `i < p`, `i = p`, `i > p`!
      have hlt_s : ∀ i ∈ Finset.range (2 * k + 1),
          (∑ j ∈ Finset.Ico i (2 * k + 1), ∑ l ∈ Finset.Ico j (2 * k + 1),
            (((if p.val = i then 1 else 0) + (if p.val = j then 1 else 0) + (if p.val = l then 1 else 0)).choose 2 : ℝ) * (-1 : ℝ) ^ (i + l)) =
          if i < p.val then (-1 : ℝ) ^ (i + p.val)
          else if i = p.val then 3 * (-1 : ℝ) ^ (p.val + p.val) + ∑ l ∈ Finset.Ico (p.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)
          else 0 := by
        intro i hi
        by_cases h1 : i < p.val
        · rw [ite_eq_left h1, Finset.sum_eq_single p.val]
          · rw [Finset.sum_eq_single p.val]
            · simp [ne_of_gt h1]
            · intro l _ hne; simp [ne_of_gt h1, hne.symm]
            · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, p.isLt⟩) h
          · intro j _ hne
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [ne_of_gt h1, hne.symm]; split_ifs <;> norm_num
          · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_of_lt h1, p.isLt⟩) h
        · rw [ite_eq_right h1]
          by_cases h2 : i = p.val
          · subst h2; rw [ite_eq_left rfl, Finset.sum_eq_single p.val]
            · rw [Finset.sum_eq_sum_Ico_succ_bot p.isLt]
              simp only [↓reduceIte]
              refine congrArg₂ ((· + ·) : ℝ → ℝ → ℝ) ?_ ?_
              · simp only [show (1 + 1 + 1 : ℕ).choose 2 = 3 by decide]
                norm_num
              · refine Finset.sum_congr rfl fun l hl => ?_
                have hne : p.val ≠ l := by have := (Finset.mem_Ico.mp hl).1; omega
                simp only [ite_eq_right hne, show (1 + 1 + 0 : ℕ).choose 2 = 1 by decide]
                norm_num
            · intro j hj hne
              have hgt : p.val < j := by have := (Finset.mem_Ico.mp hj).1; omega
              refine Finset.sum_eq_zero fun l hl => ?_
              have hgt2 : p.val < l := by have := (Finset.mem_Ico.mp hl).1; omega
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num [Nat.choose]
            · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, p.isLt⟩) h
          · rw [ite_eq_right h2]
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
            have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hl).1
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
      rw [Finset.sum_congr rfl hlt_s]
      have hr_split : Finset.range (2 * k + 1) =
          Finset.range p.val ∪ {p.val} ∪ Finset.Ico (p.val + 1) (2 * k + 1) := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range p.val) {p.val} := by simp
      have hd2 : Disjoint (Finset.range p.val ∪ {p.val}) (Finset.Ico (p.val + 1) (2 * k + 1)) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
      rw [hr_split, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have s1 : (∑ i ∈ Finset.range p.val,
          if i < p.val then (-1 : ℝ) ^ (i + p.val)
          else if i = p.val then 3 * (-1 : ℝ) ^ (p.val + p.val) +
            ∑ l ∈ Finset.Ico (p.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l) else 0) =
          ∑ i ∈ Finset.range p.val, (-1 : ℝ) ^ (i + p.val) :=
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      have s2 : (if p.val < p.val then (-1 : ℝ) ^ (p.val + p.val)
          else if p.val = p.val then 3 * (-1 : ℝ) ^ (p.val + p.val) +
            ∑ l ∈ Finset.Ico (p.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l) else 0) =
          3 * (-1 : ℝ) ^ (p.val + p.val) + ∑ l ∈ Finset.Ico (p.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l) := by
        rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      have s3 : (∑ i ∈ Finset.Ico (p.val + 1) (2 * k + 1),
          if i < p.val then (-1 : ℝ) ^ (i + p.val)
          else if i = p.val then 3 * (-1 : ℝ) ^ (p.val + p.val) +
            ∑ l ∈ Finset.Ico (p.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_Ico.mp hi).1; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [s1, s2, s3, add_zero]; ring
    rw [hsplit]
    have hL1 : (∑ i ∈ Finset.range p.val, (-1 : ℝ) ^ (i + p.val)) =
        (-1 : ℝ) ^ p.val * (if p.val % 2 = 0 then 0 else 1) := by
      simp_rw [pow_add, ← Finset.sum_mul, halt_range p.val]; ring
    have hL3 : (∑ l ∈ Finset.Ico (p.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) =
        (-1 : ℝ) ^ p.val * (if p.val % 2 = 0 then 0 else 1) := by
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      simp_rw [pow_add, ← Finset.mul_sum, halt_Ico (p.val + 1) (2 * k + 1) p.isLt, ite_eq_right hodd]
      by_cases hp : p.val % 2 = 0
      · have hp1 : (p.val + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hp, ite_eq_right hp1]; ring
      · have hp1 : (p.val + 1) % 2 = 0 := by omega
        rw [ite_eq_right hp, ite_eq_left hp1]; ring
    have hpp : (-1 : ℝ) ^ (p.val + p.val) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hL1, hL3, hpp, neg_one_pow_of_mod_two p.val]
    by_cases hp : p.val % 2 = 0
    · simp [hp]
    · simp [hp]; ring
  have hF2_off : ∀ p q : Fin (2 * k + 1), p < q →
      F2 (p, q) = (-1 : ℝ) ^ q.val * (if p.val % 2 = 0 then 0 else 1) +
        (-1 : ℝ) ^ p.val * (if q.val % 2 = 0 then 0 else 1) +
        (-1 : ℝ) ^ (p.val + q.val) * ((q.val : ℝ) - (p.val : ℝ) + 3) := by
    intro p q hpq
    have hne : p ≠ q := ne_of_lt hpq
    dsimp only [F2]
    have hcoeff : ∀ t ∈ ordTriples (2 * k + 1),
        (∏ u : Fin (2 * k + 1), ((tripleExp t.1 t.2.1 t.2.2 u).choose (pairExp p q u) : ℝ)) =
        (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * (tripleExp t.1 t.2.1 t.2.2 q : ℝ) := by
      intro t _
      have hsub : ({p, q} : Finset (Fin (2 * k + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub (fun u _ hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [pairExp, hu.1, hu.2])]
      rw [Finset.prod_pair hne]
      simp [pairExp, hne, hne.symm]
    rw [Finset.sum_congr rfl fun t ht => by rw [hcoeff t ht]]
    -- Any triple `(i <= j <= l)` containing BOTH `p` and `q` has a 3rd index `x` in 5 disjoint regions:
    -- `x < p`, `x = p` (mult 2*1), `p < x < q` (mult 1*1), `x = q` (mult 1*2), `q < x`!
    have hsplit : (∑ t ∈ ordTriples (2 * k + 1), (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * (tripleExp t.1 t.2.1 t.2.2 q : ℝ) * w t) =
        (∑ i ∈ Finset.range p.val, (-1 : ℝ) ^ (i + q.val)) +
        2 * (-1 : ℝ) ^ (p.val + q.val) +
        (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
        2 * (-1 : ℝ) ^ (p.val + q.val) +
        (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) := by
      have hEq : (∑ t ∈ ordTriples (2 * k + 1), (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * (tripleExp t.1 t.2.1 t.2.2 q : ℝ) * w t) =
          ∑ t ∈ ordTriples (2 * k + 1),
            ((((if p.val = t.1.val then 1 else 0) + (if p.val = t.2.1.val then 1 else 0) + (if p.val = t.2.2.val then 1 else 0) : ℕ) : ℝ) *
             (((if q.val = t.1.val then 1 else 0) + (if q.val = t.2.1.val then 1 else 0) + (if q.val = t.2.2.val then 1 else 0) : ℕ) : ℝ)) *
            (-1 : ℝ) ^ (t.1.val + t.2.2.val) :=
        Finset.sum_congr rfl fun t _ => by simp [tripleExp, w, Fin.ext_iff]
      rw [hEq, hordT_sum (fun i j l =>
        ((((if p.val = i then 1 else 0) + (if p.val = j then 1 else 0) + (if p.val = l then 1 else 0) : ℕ) : ℝ) *
         (((if q.val = i then 1 else 0) + (if q.val = j then 1 else 0) + (if q.val = l then 1 else 0) : ℕ) : ℝ)) *
        (-1 : ℝ) ^ (i + l))]
      have hinner : ∀ i ∈ Finset.range (2 * k + 1),
          (∑ j ∈ Finset.Ico i (2 * k + 1), ∑ l ∈ Finset.Ico j (2 * k + 1),
            ((((if p.val = i then 1 else 0) + (if p.val = j then 1 else 0) + (if p.val = l then 1 else 0) : ℕ) : ℝ) *
             (((if q.val = i then 1 else 0) + (if q.val = j then 1 else 0) + (if q.val = l then 1 else 0) : ℕ) : ℝ)) *
            (-1 : ℝ) ^ (i + l)) =
          if i < p.val then (-1 : ℝ) ^ (i + q.val)
          else if i = p.val then
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l))
          else 0 := by
        intro i hi
        have hpqv : p.val < q.val := hpq
        by_cases h1 : i < p.val
        · rw [ite_eq_left h1, Finset.sum_eq_single p.val]
          · rw [Finset.sum_eq_single q.val]
            · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; norm_num
            · intro l _ hne
              have hq0 : (if q.val = i then 1 else 0) + (if q.val = p.val then 1 else 0) + (if q.val = l then 1 else 0) = 0 := by
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne.symm]
              rw [hq0]; norm_num
            · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_of_lt hpqv, q.isLt⟩) h
          · intro j hj hne
            refine Finset.sum_eq_zero fun l hl => ?_
            have hjl : j ≤ l := (Finset.mem_Ico.mp hl).1
            by_cases hlp : l = p.val
            · have hq0 : (if q.val = i then 1 else 0) + (if q.val = j then 1 else 0) + (if q.val = l then 1 else 0) = 0 := by
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [hq0]; norm_num
            · have hp0 : (if p.val = i then 1 else 0) + (if p.val = j then 1 else 0) + (if p.val = l then 1 else 0) = 0 := by
                rw [ite_eq_right (by omega), ite_eq_right hne.symm, ite_eq_right (by omega)]
              rw [hp0]; norm_num
          · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_of_lt h1, p.isLt⟩) h
        · rw [ite_eq_right h1]
          by_cases h2 : i = p.val
          · subst h2
            rw [show (if p.val = p.val then
                2 * (-1 : ℝ) ^ (p.val + q.val) +
                (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
                2 * (-1 : ℝ) ^ (p.val + q.val) +
                (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) else 0) =
                2 * (-1 : ℝ) ^ (p.val + q.val) +
                (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
                2 * (-1 : ℝ) ^ (p.val + q.val) +
                (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) from ite_eq_left rfl]
            -- Split `j in Ico p (2k+1)` into `{p}`, `Ico (p+1) q`, `{q}`, `Ico (q+1) (2k+1)`!
            have hj_split : Finset.Ico p.val (2 * k + 1) =
                {p.val} ∪ Finset.Ico (p.val + 1) q.val ∪ {q.val} ∪ Finset.Ico (q.val + 1) (2 * k + 1) := by
              ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
            have hdj1 : Disjoint ({p.val} : Finset ℕ) (Finset.Ico (p.val + 1) q.val) := by simp
            have hdj2 : Disjoint ({p.val} ∪ Finset.Ico (p.val + 1) q.val) {q.val} :=
              Finset.disjoint_left.mpr fun j h1 h2 => by simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
            have hdj3 : Disjoint ({p.val} ∪ Finset.Ico (p.val + 1) q.val ∪ {q.val}) (Finset.Ico (q.val + 1) (2 * k + 1)) :=
              Finset.disjoint_left.mpr fun j h1 h2 => by simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
            rw [hj_split, Finset.sum_union hdj3, Finset.sum_union hdj2, Finset.sum_union hdj1,
              Finset.sum_singleton, Finset.sum_singleton]
            have hp_sum : (∑ l ∈ Finset.Ico p.val (2 * k + 1),
                ((((if p.val = p.val then 1 else 0) + (if p.val = p.val then 1 else 0) + (if p.val = l then 1 else 0) : ℕ) : ℝ) *
                 (((if q.val = p.val then 1 else 0) + (if q.val = p.val then 1 else 0) + (if q.val = l then 1 else 0) : ℕ) : ℝ)) *
                (-1 : ℝ) ^ (p.val + l)) = 2 * (-1 : ℝ) ^ (p.val + q.val) := by
              rw [Finset.sum_eq_single q.val]
              · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; norm_num
              · intro l _ hne
                have hq0 : (if q.val = p.val then 1 else 0) + (if q.val = p.val then 1 else 0) + (if q.val = l then 1 else 0) = 0 := by
                  rw [ite_eq_right (by omega), ite_eq_right hne.symm]
                rw [hq0]; norm_num
              · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_of_lt hpqv, q.isLt⟩) h
            have hmid_sum : (∑ j ∈ Finset.Ico (p.val + 1) q.val, ∑ l ∈ Finset.Ico j (2 * k + 1),
                ((((if p.val = p.val then 1 else 0) + (if p.val = j then 1 else 0) + (if p.val = l then 1 else 0) : ℕ) : ℝ) *
                 (((if q.val = p.val then 1 else 0) + (if q.val = j then 1 else 0) + (if q.val = l then 1 else 0) : ℕ) : ℝ)) *
                (-1 : ℝ) ^ (p.val + l)) = ∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rcases Finset.mem_Ico.mp hj with ⟨hjp, hjq⟩
              rw [Finset.sum_eq_single q.val]
              · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; norm_num
              · intro l _ hne
                have hq0 : (if q.val = p.val then 1 else 0) + (if q.val = j then 1 else 0) + (if q.val = l then 1 else 0) = 0 := by
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne.symm]
                rw [hq0]; norm_num
              · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_of_lt hjq, q.isLt⟩) h
            have hq_sum : (∑ l ∈ Finset.Ico q.val (2 * k + 1),
                ((((if p.val = p.val then 1 else 0) + (if p.val = q.val then 1 else 0) + (if p.val = l then 1 else 0) : ℕ) : ℝ) *
                 (((if q.val = p.val then 1 else 0) + (if q.val = q.val then 1 else 0) + (if q.val = l then 1 else 0) : ℕ) : ℝ)) *
                (-1 : ℝ) ^ (p.val + l)) =
                2 * (-1 : ℝ) ^ (p.val + q.val) + ∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l) := by
              rw [Finset.sum_eq_sum_Ico_succ_bot q.isLt]
              congr 1
              · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; norm_num
              · refine Finset.sum_congr rfl fun l hl => ?_
                have := (Finset.mem_Ico.mp hl).1
                rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; norm_num
            have hgt_sum : (∑ j ∈ Finset.Ico (q.val + 1) (2 * k + 1), ∑ l ∈ Finset.Ico j (2 * k + 1),
                ((((if p.val = p.val then 1 else 0) + (if p.val = j then 1 else 0) + (if p.val = l then 1 else 0) : ℕ) : ℝ) *
                 (((if q.val = p.val then 1 else 0) + (if q.val = j then 1 else 0) + (if q.val = l then 1 else 0) : ℕ) : ℝ)) *
                (-1 : ℝ) ^ (p.val + l)) = 0 := by
              refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
              have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hl).1
              have hq0 : (if q.val = p.val then 1 else 0) + (if q.val = j then 1 else 0) + (if q.val = l then 1 else 0) = 0 := by
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [hq0]; norm_num
            rw [hp_sum, hmid_sum, hq_sum, hgt_sum, add_zero]; ring
          · rw [ite_eq_right h2]
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
            have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hl).1
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
      rw [Finset.sum_congr rfl hinner]
      have hr_split : Finset.range (2 * k + 1) =
          Finset.range p.val ∪ {p.val} ∪ Finset.Ico (p.val + 1) (2 * k + 1) := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range p.val) {p.val} := by simp
      have hd2 : Disjoint (Finset.range p.val ∪ {p.val}) (Finset.Ico (p.val + 1) (2 * k + 1)) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
      rw [hr_split, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have s1 : (∑ i ∈ Finset.range p.val,
          if i < p.val then (-1 : ℝ) ^ (i + q.val)
          else if i = p.val then
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) else 0) =
          ∑ i ∈ Finset.range p.val, (-1 : ℝ) ^ (i + q.val) :=
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      have s2 : (if p.val < p.val then (-1 : ℝ) ^ (p.val + q.val)
          else if p.val = p.val then
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) else 0) =
          2 * (-1 : ℝ) ^ (p.val + q.val) +
          (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
          2 * (-1 : ℝ) ^ (p.val + q.val) +
          (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) := by
        rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      have s3 : (∑ i ∈ Finset.Ico (p.val + 1) (2 * k + 1),
          if i < p.val then (-1 : ℝ) ^ (i + q.val)
          else if i = p.val then
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) +
            2 * (-1 : ℝ) ^ (p.val + q.val) +
            (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_Ico.mp hi).1; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [s1, s2, s3, add_zero]; ring
    rw [hsplit]
    have hL1 : (∑ i ∈ Finset.range p.val, (-1 : ℝ) ^ (i + q.val)) =
        (-1 : ℝ) ^ q.val * (if p.val % 2 = 0 then 0 else 1) := by
      simp_rw [pow_add, ← Finset.sum_mul, halt_range p.val]; ring
    have hL3 : (∑ _j ∈ Finset.Ico (p.val + 1) q.val, (-1 : ℝ) ^ (p.val + q.val)) =
        ((q.val : ℝ) - (p.val : ℝ) - 1) * (-1 : ℝ) ^ (p.val + q.val) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by have : p.val < q.val := hpq; omega)]
      push_cast; ring
    have hL5 : (∑ l ∈ Finset.Ico (q.val + 1) (2 * k + 1), (-1 : ℝ) ^ (p.val + l)) =
        (-1 : ℝ) ^ p.val * (if q.val % 2 = 0 then 0 else 1) := by
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      simp_rw [pow_add, ← Finset.mul_sum, halt_Ico (q.val + 1) (2 * k + 1) q.isLt, ite_eq_right hodd]
      by_cases hq : q.val % 2 = 0
      · have hq1 : (q.val + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hq, ite_eq_right hq1]; ring
      · have hq1 : (q.val + 1) % 2 = 0 := by omega
        rw [ite_eq_right hq, ite_eq_left hq1]; ring
    rw [hL1, hL3, hL5]; ring
  -- Evaluate `||F2||^2` by splitting `ordPairs (2k + 1)` into `p = q` and `p < q`!
  have hn2 : (∑ ab ∈ ordPairs (2 * k + 1), F2 ab * F2 ab) =
      (4 * (k : ℝ) ^ 4 + 24 * (k : ℝ) ^ 3 + 62 * (k : ℝ) ^ 2 + 69 * (k : ℝ) + 27) / 3 := by
    let Peq := (ordPairs (2 * k + 1)).filter (fun ab => ab.1 = ab.2)
    let Plt := (ordPairs (2 * k + 1)).filter (fun ab => ab.1 < ab.2)
    have hun : ordPairs (2 * k + 1) = Peq ∪ Plt := by
      ext ab; simp only [Peq, Plt, ordPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rcases lt_or_eq_of_le h with hlt | heq <;> tauto
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdj : Disjoint Peq Plt := Finset.disjoint_left.mpr fun ab h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hun, Finset.sum_union hdj]
    have hdiag_sum : (∑ ab ∈ Peq, F2 ab * F2 ab) = 10 * (k : ℝ) + 9 := by
      have hbij : (∑ ab ∈ Peq, F2 ab * F2 ab) = ∑ p : Fin (2 * k + 1), F2 (p, p) * F2 (p, p) := by
        refine Finset.sum_bij (fun ab _ => ab.1) (fun _ _ => Finset.mem_univ _)
          (fun a₁ h₁ a₂ h₂ h => Prod.ext h (by rw [← (Finset.mem_filter.mp h₁).2, ← (Finset.mem_filter.mp h₂).2, h]))
          (fun p _ => ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩, rfl⟩)
          (fun ⟨a, b⟩ hab => by
            have h : a = b := (Finset.mem_filter.mp hab).2
            subst h; rfl)
      rw [hbij]
      have hEq : (∑ p : Fin (2 * k + 1), F2 (p, p) * F2 (p, p)) =
          ∑ p : Fin (2 * k + 1), (if p.val % 2 = 0 then (9 : ℝ) else 1) :=
        Finset.sum_congr rfl fun p _ => by rw [hF2_diag p]; split_ifs <;> norm_num
      rw [hEq, hsum_odd_parity (fun v => if v % 2 = 0 then (9 : ℝ) else 1)]
      simp only [Nat.mul_mod_right, ↓reduceIte, show ∀ q, (2 * q + 1) % 2 ≠ 0 by intro q; omega,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hoff_sum : (∑ ab ∈ Plt, F2 ab * F2 ab) =
        (4 * (k : ℝ) ^ 4 + 24 * (k : ℝ) ^ 3 + 62 * (k : ℝ) ^ 2 + 39 * (k : ℝ)) / 3 := by
      -- Notice: for `p < q`, `F2(p, q)^2` simplifies cleanly on each of the 4 parity classes!
      -- (0, 0): `(q - p + 3)^2`
      -- (0, 1): `((q - p + 3) - 1)^2 = (q - p + 2)^2`
      -- (1, 0): `((q - p + 3) - 1)^2 = (q - p + 2)^2`
      -- (1, 1): `((q - p + 3) - 2)^2 = (q - p + 1)^2`
      have hsq_off : ∀ p q : Fin (2 * k + 1), p < q →
          F2 (p, q) * F2 (p, q) =
          if p.val % 2 = 0 ∧ q.val % 2 = 0 then ((q.val : ℝ) - (p.val : ℝ) + 3) ^ 2
          else if p.val % 2 = 1 ∧ q.val % 2 = 1 then ((q.val : ℝ) - (p.val : ℝ) + 1) ^ 2
          else ((q.val : ℝ) - (p.val : ℝ) + 2) ^ 2 := by
        intro p q hpq
        rw [hF2_off p q hpq, neg_one_pow_of_mod_two p.val, neg_one_pow_of_mod_two q.val,
          neg_one_pow_of_mod_two (p.val + q.val)]
        have hp : p.val % 2 = 0 ∨ p.val % 2 = 1 := by omega
        have hq : q.val % 2 = 0 ∨ q.val % 2 = 1 := by omega
        rcases hp with hp | hp <;> rcases hq with hq | hq <;> (simp [hp, hq, Nat.add_mod]; ring)
      -- Reindex `Plt` over `(p, q)` with `0 <= p < q < 2k + 1` and split by parities of `p, q`!
      let gOff (a b : ℕ) : ℝ :=
        if a % 2 = 0 ∧ b % 2 = 0 then ((b : ℝ) - (a : ℝ) + 3) ^ 2
        else if a % 2 = 1 ∧ b % 2 = 1 then ((b : ℝ) - (a : ℝ) + 1) ^ 2
        else ((b : ℝ) - (a : ℝ) + 2) ^ 2
      have hPlt_eq : (∑ ab ∈ Plt, F2 ab * F2 ab) =
          (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), (2 * (j : ℝ) - 2 * (i : ℝ) + 3) ^ 2) +
          (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i k, (2 * (j : ℝ) - 2 * (i : ℝ) + 3) ^ 2) +
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico (i + 1) (k + 1), (2 * (j : ℝ) - 2 * (i : ℝ) + 1) ^ 2) +
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico (i + 1) k, (2 * (j : ℝ) - 2 * (i : ℝ) + 1) ^ 2) := by
        have h1 : (∑ ab ∈ Plt, F2 ab * F2 ab) = ∑ ab ∈ Plt, gOff ab.1.val ab.2.val :=
          Finset.sum_congr rfl fun ab hab => hsq_off ab.1 ab.2 (Finset.mem_filter.mp hab).2
        rw [h1]
        let Q00 := Plt.filter (fun p => p.1.val % 2 = 0 ∧ p.2.val % 2 = 0)
        let Q01 := Plt.filter (fun p => p.1.val % 2 = 0 ∧ p.2.val % 2 = 1)
        let Q10 := Plt.filter (fun p => p.1.val % 2 = 1 ∧ p.2.val % 2 = 0)
        let Q11 := Plt.filter (fun p => p.1.val % 2 = 1 ∧ p.2.val % 2 = 1)
        have hqun : Plt = Q00 ∪ Q01 ∪ Q10 ∪ Q11 := by
          ext p; simp only [Q00, Q01, Q10, Q11, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hp
            rcases (by omega : p.1.val % 2 = 0 ∨ p.1.val % 2 = 1) with h1 | h1 <;>
              rcases (by omega : p.2.val % 2 = 0 ∨ p.2.val % 2 = 1) with h2 | h2
            · exact Or.inl (Or.inl (Or.inl ⟨hp, h1, h2⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hp, h1, h2⟩))
            · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
            · exact Or.inr ⟨hp, h1, h2⟩
          · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
        have qd1 : Disjoint Q00 Q01 := Finset.disjoint_left.mpr fun p h1 h2 => by simp only [Q00, Q01, Finset.mem_filter] at h1 h2; omega
        have qd2 : Disjoint (Q00 ∪ Q01) Q10 := Finset.disjoint_left.mpr fun p h1 h2 => by simp only [Q00, Q01, Q10, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
        have qd3 : Disjoint (Q00 ∪ Q01 ∪ Q10) Q11 := Finset.disjoint_left.mpr fun p h1 h2 => by simp only [Q00, Q01, Q10, Q11, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
        rw [hqun, Finset.sum_union qd3, Finset.sum_union qd2, Finset.sum_union qd1]
        have hqbij : ∀ (pa pb mi mj : ℕ) (hpa : pa < 2) (hpb : pb < 2)
            (hmi : 2 * mi + pa = if pa = 0 then 2 * (k + 1) else 2 * k + 1)
            (hmj : 2 * mj + pb = if pb = 0 then 2 * (k + 1) else 2 * k + 1),
            (∑ p ∈ Plt.filter (fun p => p.1.val % 2 = pa ∧ p.2.val % 2 = pb), gOff p.1.val p.2.val) =
            ∑ i ∈ Finset.range mi, ∑ j ∈ Finset.Ico (if pa < pb then i else i + 1) mj, gOff (2 * i + pa) (2 * j + pb) := by
          intro pa pb mi mj hpa hpb hmi hmj
          rw [← Finset.sum_sigma (Finset.range mi) (fun i => Finset.Ico (if pa < pb then i else i + 1) mj)
            (fun x => gOff (2 * x.1 + pa) (2 * x.2 + pb))]
          refine Finset.sum_bij (fun p _ => ⟨p.1.val / 2, p.2.val / 2⟩) ?_ ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            simp only [Plt, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
            rcases hab with ⟨⟨_, hlt'⟩, ha, hb⟩
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
            have hlt : a.val < b.val := hlt'
            split_ifs at hmi hmj ⊢ <;> omega
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [Plt, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            rcases h₁ with ⟨_, ha1, hb1⟩; rcases h₂ with ⟨_, ha2, hb2⟩
            change a₁.val % 2 = pa at ha1; change b₁.val % 2 = pb at hb1
            change a₂.val % 2 = pa at ha2; change b₂.val % 2 = pb at hb2
            have e1 : a₁.val / 2 = a₂.val / 2 := congrArg Sigma.fst heq
            have e2 : b₁.val / 2 = b₂.val / 2 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
            exact Prod.ext (Fin.ext (show a₁.val = a₂.val by omega)) (Fin.ext (show b₁.val = b₂.val by omega))
          · intro ⟨i, j⟩ hij
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hij
            have h1 : 2 * i + pa < 2 * k + 1 := by split_ifs at hmi <;> omega
            have h2 : 2 * j + pb < 2 * k + 1 := by split_ifs at hmj <;> omega
            have hlt : 2 * i + pa < 2 * j + pb := by split_ifs at hij <;> omega
            refine ⟨(⟨2 * i + pa, h1⟩, ⟨2 * j + pb, h2⟩), ?_, ?_⟩
            · simp only [Plt, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨le_of_lt hlt, hlt⟩, by omega, by omega⟩
            · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
          · intro ⟨a, b⟩ hab
            simp only [Plt, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
            rcases hab with ⟨_, ha, hb⟩
            congr 1 <;> dsimp <;> omega
        dsimp only [Q00, Q01, Q10, Q11]
        rw [hqbij 0 0 (k + 1) (k + 1) (by omega) (by omega) (by simp) (by simp),
          hqbij 0 1 (k + 1) k (by omega) (by omega) (by simp) (by simp),
          hqbij 1 0 k (k + 1) (by omega) (by omega) (by simp) (by simp),
          hqbij 1 1 k k (by omega) (by omega) (by simp) (by simp)]
        simp only [lt_self_iff_false, Nat.zero_lt_one, show ¬ (1 : ℕ) < 0 by omega, ↓reduceIte]
        congr 1
        · congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [gOff]
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [gOff]; ring
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [gOff]; ring
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [gOff]
      rw [hPlt_eq]
      -- Evaluate each of the 4 double sums by elementary `k`-induction!
      have hS_ind : ∀ (m : ℕ) (c : ℝ),
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico (i + 1) m, (2 * (j : ℝ) - 2 * (i : ℝ) + c) ^ 2) =
          (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) ^ 2 + (4 * c + 2) * (m : ℝ) + (3 * c ^ 2 + 4 * c)) / 6 := by
        intro m c; induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
            have hstep : ∀ i ∈ Finset.range m,
                (∑ j ∈ Finset.Ico (i + 1) (m + 1), (2 * (j : ℝ) - 2 * (i : ℝ) + c) ^ 2) =
                (∑ j ∈ Finset.Ico (i + 1) m, (2 * (j : ℝ) - 2 * (i : ℝ) + c) ^ 2) +
                (2 * (m : ℝ) - 2 * (i : ℝ) + c) ^ 2 := fun i hi =>
              Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hi; omega) _
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih]
            have hexp : ∀ i ∈ Finset.range m,
                (2 * (m : ℝ) - 2 * (i : ℝ) + c) ^ 2 =
                (2 * (m : ℝ) + c) ^ 2 + (-4 * (2 * (m : ℝ) + c)) * (i : ℝ) + 4 * (i : ℝ) ^ 2 := fun _ _ => by ring
            rw [Finset.sum_congr rfl hexp]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [sum_range_pow1 m, sum_range_pow2 m]; push_cast; ring
      have h01_eq : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico i k, (2 * (j : ℝ) - 2 * (i : ℝ) + 3) ^ 2) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico (i + 1) k, (2 * (j : ℝ) - 2 * (i : ℝ) + 3) ^ 2) + 9 * (k : ℝ) := by
        rw [Finset.sum_range_succ, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
        have hstep : ∀ i ∈ Finset.range k,
            (∑ j ∈ Finset.Ico i k, (2 * (j : ℝ) - 2 * (i : ℝ) + 3) ^ 2) =
            (∑ j ∈ Finset.Ico (i + 1) k, (2 * (j : ℝ) - 2 * (i : ℝ) + 3) ^ 2) + 9 := fun i hi => by
          rw [Finset.sum_eq_sum_Ico_succ_bot (Finset.mem_range.mp hi)]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have h10_eq : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico (i + 1) (k + 1), (2 * (j : ℝ) - 2 * (i : ℝ) + 1) ^ 2) =
          (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Ico (i + 1) (k + 1), (2 * (j : ℝ) - 2 * (i : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_range_succ, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      rw [h01_eq, h10_eq, hS_ind (k + 1) 3, hS_ind k 3, hS_ind (k + 1) 1, hS_ind k 1]; push_cast; ring
    rw [hdiag_sum, hoff_sum]; ring
  -- 5. ||F3||^2 = |ordTriples (2k + 1)| = C(2k + 3, 3) = (k+1)(2k+1)(2k+3)/3!
  have hn3 : (∑ t ∈ ordTriples (2 * k + 1), w t * w t) =
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) / 3 := by
    have h1 : ∀ t ∈ ordTriples (2 * k + 1), w t * w t = 1 := fun t _ => by
      dsimp only [w]; rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Finset.sum_congr rfl h1, hordT_sum (fun _ _ _ => (1 : ℝ))]
    have hstep : ∀ i ∈ Finset.range (2 * k + 1),
        (∑ j ∈ Finset.Ico i (2 * k + 1), ∑ _l ∈ Finset.Ico j (2 * k + 1), (1 : ℝ)) =
        (((2 * k + 1 : ℕ) : ℝ) - (i : ℝ)) * (((2 * k + 1 : ℕ) : ℝ) - (i : ℝ) + 1) / 2 := by
      intro i hi
      have hilt : i ≤ 2 * k + 1 := le_of_lt (Finset.mem_range.mp hi)
      have hj : ∀ j ∈ Finset.Ico i (2 * k + 1), (∑ _l ∈ Finset.Ico j (2 * k + 1), (1 : ℝ)) =
          ((2 * k + 1 : ℕ) : ℝ) - (j : ℝ) := fun j hj => by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (le_of_lt (Finset.mem_Ico.mp hj).2)]
      rw [Finset.sum_congr rfl hj, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hilt, sum_Ico_eq_sub_range hilt, sum_range_pow1, sum_range_pow1]
      push_cast; ring
    rw [Finset.sum_congr rfl hstep]
    have hexp : ∀ i ∈ Finset.range (2 * k + 1),
        (((2 * k + 1 : ℕ) : ℝ) - (i : ℝ)) * (((2 * k + 1 : ℕ) : ℝ) - (i : ℝ) + 1) / 2 =
        (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / 2 + (-(4 * (k : ℝ) + 3) / 2) * (i : ℝ) + (1 / 2) * (i : ℝ) ^ 2 :=
      fun _ _ => by push_cast; ring
    rw [Finset.sum_congr rfl hexp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_range_pow1 (2 * k + 1), sum_range_pow2 (2 * k + 1)]; push_cast; ring
  exact ⟨hF0, hF1, hn1, hF1A, hn2, hn3⟩

/-- Exact inner product `<A_tr n k, C_tr n k>` on `AltVec n (2k)`. -/
lemma vecDot_A_tr_C_tr {n k : ℕ} (hn : 2 * k ≤ n) :
    let c := 2 * k + 3
    vecDot (A_tr n k) (C_tr n k) =
      ((k : ℝ) + 1) * ((n.choose (c + 1) : ℕ) : ℝ) +
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (((n + 1).choose (c + 1) : ℕ) : ℝ) := by
  intro c
  rcases C_tr_F_sums k with ⟨hF0, _, _, hF1A, _, _⟩
  have h13 : ∀ (p : Fin (2 * k + 1)) (t : Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1)),
      vecDot (gapMonom (n := n) (r := 2 * k) (unitExp p))
        (gapMonom (n := n) (r := 2 * k) (tripleExp t.1 t.2.1 t.2.2)) =
      ((n.choose (c + 1) : ℕ) : ℝ) +
      (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * (((n + 1).choose (c + 1) : ℕ) : ℝ) := by
    intro p t
    rw [vecDot_gapMonom_shift hn (unitExp p) (tripleExp t.1 t.2.1 t.2.2), sum_unitExp, sum_tripleExp]
    rw [show 2 * k + 1 + 3 = c + 1 by omega]
    by_cases hpos : 0 < tripleExp t.1 t.2.1 t.2.2 p
    · have hpi : Fintype.piFinset (fun i : Fin (2 * k + 1) =>
          Finset.range (min (unitExp p i) (tripleExp t.1 t.2.1 t.2.2 i) + 1)) = {fun _ => 0, unitExp p} := by
        ext u; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          by_cases hup : u p = 0
          · left; funext i; by_cases hip : i = p
            · subst hip; exact hup
            · have := hu i; simp [unitExp, hip] at this; omega
          · right; funext i; dsimp only [unitExp]; by_cases hip : i = p
            · subst hip; rw [ite_eq_left rfl]; have := hu i; simp [unitExp] at this; omega
            · rw [ite_eq_right hip]; have := hu i; simp [unitExp, hip] at this; omega
        · rintro (rfl | rfl)
          · intro i; exact Nat.zero_lt_succ _
          · intro i; dsimp only [unitExp]; split_ifs with h
            · subst h; omega
            · exact Nat.zero_lt_succ _
      have hne : (fun _ : Fin (2 * k + 1) => (0 : ℕ)) ≠ unitExp p := fun h => by
        have := congrFun h p; simp [unitExp] at this
      rw [hpi, Finset.sum_pair hne]
      have hz : (∏ i : Fin (2 * k + 1), (((unitExp p i).choose 0 * (tripleExp t.1 t.2.1 t.2.2 i).choose 0 : ℕ) : ℝ)) *
          (((n + ∑ _ : Fin (2 * k + 1), 0).choose (c + 1) : ℕ) : ℝ) = ((n.choose (c + 1) : ℕ) : ℝ) := by simp
      have hu1 : (∏ i : Fin (2 * k + 1), (((unitExp p i).choose (unitExp p i) * (tripleExp t.1 t.2.1 t.2.2 i).choose (unitExp p i) : ℕ) : ℝ)) *
          (((n + ∑ i : Fin (2 * k + 1), unitExp p i).choose (c + 1) : ℕ) : ℝ) =
          (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * (((n + 1).choose (c + 1) : ℕ) : ℝ) := by
        rw [sum_unitExp p]; congr 1
        rw [Finset.prod_eq_single p]
        · simp [unitExp]
        · intro i _ hne; simp [unitExp, hne]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hz, hu1]
    · have h0 : tripleExp t.1 t.2.1 t.2.2 p = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul, add_zero]
      have hpi : Fintype.piFinset (fun i : Fin (2 * k + 1) =>
          Finset.range (min (unitExp p i) (tripleExp t.1 t.2.1 t.2.2 i) + 1)) = {fun _ => 0} := by
        ext u; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton, unitExp]
        constructor
        · intro hu; funext i; have := hu i
          by_cases hip : i = p
          · subst hip; rw [h0] at this; simp at this; omega
          · simp [hip] at this; omega
        · rintro rfl; intro i; exact Nat.zero_lt_succ _
      rw [hpi, Finset.sum_singleton]; simp
  unfold A_tr C_tr
  rw [vecDot_sum_left]
  have hexp : (∑ p : Fin (2 * k + 1), vecDot ((-1 : ℝ) ^ p.val • gapMonom (n := n) (r := 2 * k) (unitExp p))
      (∑ t ∈ ordTriples (2 * k + 1), (-1 : ℝ) ^ (t.1.val + t.2.2.val) • gapMonom (n := n) (r := 2 * k) (tripleExp t.1 t.2.1 t.2.2))) =
      ((∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val) * (∑ t ∈ ordTriples (2 * k + 1), (-1 : ℝ) ^ (t.1.val + t.2.2.val))) *
        ((n.choose (c + 1) : ℕ) : ℝ) +
      (∑ p : Fin (2 * k + 1), (-1 : ℝ) ^ p.val *
        (∑ t ∈ ordTriples (2 * k + 1), (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * (-1 : ℝ) ^ (t.1.val + t.2.2.val))) *
        (((n + 1).choose (c + 1) : ℕ) : ℝ) := by
    have hstep : ∀ p : Fin (2 * k + 1),
        vecDot ((-1 : ℝ) ^ p.val • gapMonom (n := n) (r := 2 * k) (unitExp p))
          (∑ t ∈ ordTriples (2 * k + 1), (-1 : ℝ) ^ (t.1.val + t.2.2.val) • gapMonom (n := n) (r := 2 * k) (tripleExp t.1 t.2.1 t.2.2)) =
        ((-1 : ℝ) ^ p.val * ∑ t ∈ ordTriples (2 * k + 1), (-1 : ℝ) ^ (t.1.val + t.2.2.val)) *
          ((n.choose (c + 1) : ℕ) : ℝ) +
        ((-1 : ℝ) ^ p.val * ∑ t ∈ ordTriples (2 * k + 1),
          (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * (-1 : ℝ) ^ (t.1.val + t.2.2.val)) *
          (((n + 1).choose (c + 1) : ℕ) : ℝ) := by
      intro p
      rw [vecDot_smul_left, vecDot_sum_right, Finset.mul_sum]
      simp_rw [vecDot_smul_right, h13 p]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [Finset.sum_congr rfl fun p _ => hstep p, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [hexp, hF0, hF1A, sum_neg_one_fin_odd k, one_mul]

/-- Exact inner product `<C_tr n k, C_tr n k>` on `AltVec n (2k)`. -/
lemma vecDot_C_tr_C_tr {n k : ℕ} (hn : 2 * k ≤ n) :
    let c := 2 * k + 3
    vecDot (C_tr n k) (C_tr n k) =
      ((k : ℝ) + 1) ^ 2 * ((n.choose (c + 3) : ℕ) : ℝ) +
      ((k : ℝ) + 1) * (2 * (k : ℝ) ^ 2 + 7 * (k : ℝ) + 9) * (((n + 1).choose (c + 3) : ℕ) : ℝ) +
      (4 * (k : ℝ) ^ 4 + 24 * (k : ℝ) ^ 3 + 62 * (k : ℝ) ^ 2 + 69 * (k : ℝ) + 27) / 3 *
        (((n + 2).choose (c + 3) : ℕ) : ℝ) +
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) / 3 * (((n + 3).choose (c + 3) : ℕ) : ℝ) := by
  intro c
  rcases C_tr_F_sums k with ⟨hF0, _, hn1, _, hn2, hn3⟩
  -- For any two triples `t1, t2 in ordTriples (2k + 1)`, evaluate `vecDot (gapMonom (tripleExp t1)) (gapMonom (tripleExp t2))`!
  have h33 : ∀ t₁ ∈ ordTriples (2 * k + 1), ∀ t₂ ∈ ordTriples (2 * k + 1),
      vecDot (gapMonom (n := n) (r := 2 * k) (tripleExp t₁.1 t₁.2.1 t₁.2.2))
        (gapMonom (n := n) (r := 2 * k) (tripleExp t₂.1 t₂.2.1 t₂.2.2)) =
      ((n.choose (c + 3) : ℕ) : ℝ) +
      (∑ p : Fin (2 * k + 1), (tripleExp t₁.1 t₁.2.1 t₁.2.2 p : ℝ) * (tripleExp t₂.1 t₂.2.1 t₂.2.2 p : ℝ)) *
        (((n + 1).choose (c + 3) : ℕ) : ℝ) +
      (∑ ab ∈ ordPairs (2 * k + 1),
        (∏ q : Fin (2 * k + 1), ((tripleExp t₁.1 t₁.2.1 t₁.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) *
        (∏ q : Fin (2 * k + 1), ((tripleExp t₂.1 t₂.2.1 t₂.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ))) *
        (((n + 2).choose (c + 3) : ℕ) : ℝ) +
      (if t₁ = t₂ then (1 : ℝ) else 0) * (((n + 3).choose (c + 3) : ℕ) : ℝ) := by
    intro t₁ ht₁ t₂ ht₂
    set a := tripleExp t₁.1 t₁.2.1 t₁.2.2
    set b := tripleExp t₂.1 t₂.2.1 t₂.2.2
    rw [vecDot_gapMonom_shift hn a b, sum_tripleExp, sum_tripleExp, show 2 * k + 3 + 3 = c + 3 by omega]
    set U := Fintype.piFinset (fun i : Fin (2 * k + 1) => Finset.range (min (a i) (b i) + 1))
    have hle3 : ∀ u ∈ U, ∑ i : Fin (2 * k + 1), u i ≤ 3 := fun u hu => by
      calc ∑ i, u i ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => by have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hu) i); omega
        _ = 3 := sum_tripleExp _ _ _
    let U0 := U.filter (fun u => ∑ i, u i = 0)
    let U1 := U.filter (fun u => ∑ i, u i = 1)
    let U2 := U.filter (fun u => ∑ i, u i = 2)
    let U3 := U.filter (fun u => ∑ i, u i = 3)
    have hU : U = U0 ∪ U1 ∪ U2 ∪ U3 := by
      ext u; simp only [U0, U1, U2, U3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        have hs := hle3 u hu
        rcases (by omega : (∑ i : Fin (2 * k + 1), u i) = 0 ∨ (∑ i : Fin (2 * k + 1), u i) = 1 ∨
            (∑ i : Fin (2 * k + 1), u i) = 2 ∨ (∑ i : Fin (2 * k + 1), u i) = 3) with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hu, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hu, h⟩))
        · exact Or.inl (Or.inr ⟨hu, h⟩)
        · exact Or.inr ⟨hu, h⟩
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun u h1 h2 => by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (U0 ∪ U1) U2 := Finset.disjoint_left.mpr fun u h1 h2 => by
      have h2' := (Finset.mem_filter.mp h2).2; rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    have hd3 : Disjoint (U0 ∪ U1 ∪ U2) U3 := Finset.disjoint_left.mpr fun u h1 h2 => by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · rcases Finset.mem_union.mp h with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
      · have := (Finset.mem_filter.mp h).2; omega
    rw [hU, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    -- U0 = {0}
    have s0 : (∑ u ∈ U0, (∏ i, (((a i).choose (u i) * (b i).choose (u i) : ℕ) : ℝ)) * (((n + ∑ i, u i).choose (c + 3) : ℕ) : ℝ)) =
        ((n.choose (c + 3) : ℕ) : ℝ) := by
      have hU0 : U0 = {fun _ => 0} := by
        ext u; simp only [U0, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h0⟩; funext i; exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
        · rintro rfl; exact ⟨fun _ => Nat.zero_lt_succ _, by simp⟩
      rw [hU0, Finset.sum_singleton]; simp
    -- U1: biject with `p : Fin (2k+1)` where `min (a p) (b p) >= 1`
    have s1 : (∑ u ∈ U1, (∏ i, (((a i).choose (u i) * (b i).choose (u i) : ℕ) : ℝ)) * (((n + ∑ i, u i).choose (c + 3) : ℕ) : ℝ)) =
        (∑ p : Fin (2 * k + 1), (a p : ℝ) * (b p : ℝ)) * (((n + 1).choose (c + 3) : ℕ) : ℝ) := by
      have hU1 : U1 = (Finset.univ.filter (fun p : Fin (2 * k + 1) => 1 ≤ min (a p) (b p))).image unitExp := by
        ext u; simp only [U1, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hu, h1⟩
          have hex : ∃ p, u p = 1 := by
            by_contra hall; push Not at hall
            have h0 : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ => by
              have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have := hall i; omega
            omega
          rcases hex with ⟨p, hp⟩
          have hr : ∀ i, i ≠ p → u i = 0 := fun i hne => by
            have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ p)
            exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
          refine ⟨p, by have := hu p; omega, ?_⟩
          funext i; unfold unitExp; split_ifs with h
          · subst h; exact hp.symm
          · exact (hr i h).symm
        · rintro ⟨p, hp, rfl⟩; refine ⟨fun i => ?_, sum_unitExp p⟩
          unfold unitExp; split_ifs with h
          · subst h; omega
          · omega
      rw [hU1, Finset.sum_image (fun p₁ _ p₂ _ h => by have := congrFun h p₁; simp [unitExp] at this; exact this), Finset.sum_mul]
      have ht1 : ∀ p : Fin (2 * k + 1),
          (∏ i, (((a i).choose (unitExp p i) * (b i).choose (unitExp p i) : ℕ) : ℝ)) * (((n + ∑ i, unitExp p i).choose (c + 3) : ℕ) : ℝ) =
          (a p : ℝ) * (b p : ℝ) * (((n + 1).choose (c + 3) : ℕ) : ℝ) := fun p => by
        rw [sum_unitExp p]; congr 1; rw [Finset.prod_eq_single p]
        · simp [unitExp]
        · intro i _ hne; simp [unitExp, hne]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [Finset.sum_congr rfl fun p _ => ht1 p]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      rcases (show a p = 0 ∨ b p = 0 by omega) with h | h <;> simp [h]
    -- U2: biject with `ab in ordPairs (2k+1)` where `forall i, pairExp ab.1 ab.2 i <= min (a i) (b i)`!
    have s2 : (∑ u ∈ U2, (∏ i, (((a i).choose (u i) * (b i).choose (u i) : ℕ) : ℝ)) * (((n + ∑ i, u i).choose (c + 3) : ℕ) : ℝ)) =
        (∑ ab ∈ ordPairs (2 * k + 1),
          (∏ q : Fin (2 * k + 1), ((a q).choose (pairExp ab.1 ab.2 q) : ℝ)) *
          (∏ q : Fin (2 * k + 1), ((b q).choose (pairExp ab.1 ab.2 q) : ℝ))) * (((n + 2).choose (c + 3) : ℕ) : ℝ) := by
      have hpair_inj : ∀ p₁ ∈ ordPairs (2 * k + 1), ∀ p₂ ∈ ordPairs (2 * k + 1),
          pairExp p₁.1 p₁.2 = pairExp p₂.1 p₂.2 → p₁ = p₂ := by
        intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h
        have hxy1 : x₁ ≤ y₁ := (Finset.mem_filter.mp h₁).2
        have hxy2 : x₂ ≤ y₂ := (Finset.mem_filter.mp h₂).2
        have hx1 : x₁ = x₂ ∨ x₁ = y₂ := by have := congrFun h x₁; simp [pairExp] at this; split_ifs at this <;> omega
        have hx2 : x₂ = x₁ ∨ x₂ = y₁ := by have := congrFun h x₂; simp [pairExp] at this; split_ifs at this <;> omega
        have hx : x₁ = x₂ := by
          rcases hx1 with rfl | rfl
          · rfl
          · rcases hx2 with h1 | h2
            · exact h1.symm
            · exact le_antisymm (le_trans hxy1 (h2 ▸ le_rfl)) hxy2
        subst hx
        have hy : y₁ = y₂ := by
          have hyh := congrFun h y₁
          dsimp only [pairExp] at hyh
          split_ifs at hyh with h1 h2 h3
          all_goals try exact h3
          all_goals omega
        exact Prod.ext rfl hy
      have hU2 : U2 = ((ordPairs (2 * k + 1)).filter (fun ab => ∀ i, pairExp ab.1 ab.2 i ≤ min (a i) (b i))).image
          (fun ab => pairExp ab.1 ab.2) := by
        ext u; simp only [U2, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hu, h2⟩
          -- Any `u` with `sum u = 2` is `pairExp p q` for some `p <= q`!
          have hex1 : ∃ p, 0 < u p := by
            by_contra hall; push Not at hall
            have h0 : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ => by have := hall i; omega
            omega
          rcases hex1 with ⟨p, hp⟩
          by_cases hp2 : u p = 2
          · have hrest : ∀ i, i ≠ p → u i = 0 := fun i hne => by
              have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ p)
              exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
            have heq : pairExp p p = u := by
              funext i; unfold pairExp; split_ifs with h
              · subst h; omega
              · exact (hrest i h).symm
            refine ⟨(p, p), ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, fun i => ?_⟩, heq⟩
            rw [heq]; have := hu i; omega
          · have hp1 : u p = 1 := by
              have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p); omega
            have her : ∑ j ∈ Finset.univ.erase p, u j = 1 := by
              have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ p); omega
            have hex2 : ∃ q ∈ Finset.univ.erase p, u q = 1 := by
              by_contra hall; push Not at hall
              have h0 : ∑ j ∈ Finset.univ.erase p, u j = 0 := Finset.sum_eq_zero fun j hj => by
                have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hj
                have := hall j hj; omega
              omega
            rcases hex2 with ⟨q, hq_mem, hq1⟩
            have hqp : q ≠ p := (Finset.mem_erase.mp hq_mem).1
            have hrest : ∀ i, i ≠ p → i ≠ q → u i = 0 := fun i h1 h2 => by
              have hadd := Finset.add_sum_erase (Finset.univ.erase p) u hq_mem
              exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩⟩)
            have heq_pq : pairExp (min p q) (max p q) = u := by
              funext i; unfold pairExp
              rcases le_total p q with hle | hle
              · rw [min_eq_left hle, max_eq_right hle]
                by_cases h1 : i = p
                · subst h1; simp [hqp.symm, hp1]
                · by_cases h2 : i = q
                  · subst h2; simp [hqp, hq1]
                  · simp [h1, h2, hrest i h1 h2]
              · rw [min_eq_right hle, max_eq_left hle]
                by_cases h1 : i = p
                · subst h1; simp [hqp.symm, hp1]
                · by_cases h2 : i = q
                  · subst h2; simp [hqp, hq1]
                  · simp [h1, h2, hrest i h1 h2]
            refine ⟨(min p q, max p q), ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_le_max⟩, fun i => ?_⟩, heq_pq⟩
            rw [heq_pq]; have := hu i; omega
        · rintro ⟨ab, ⟨_, hle⟩, rfl⟩
          exact ⟨fun i => by have := hle i; omega, sum_pairExp ab.1 ab.2⟩
      rw [hU2, Finset.sum_image (fun p₁ h₁ p₂ h₂ h => hpair_inj p₁ (Finset.mem_filter.mp h₁).1 p₂ (Finset.mem_filter.mp h₂).1 h),
        Finset.sum_mul]
      have hterm2 : ∀ ab ∈ ordPairs (2 * k + 1),
          (∏ i : Fin (2 * k + 1), (((a i).choose (pairExp ab.1 ab.2 i) * (b i).choose (pairExp ab.1 ab.2 i) : ℕ) : ℝ)) *
          (((n + ∑ i, pairExp ab.1 ab.2 i).choose (c + 3) : ℕ) : ℝ) =
          (∏ q : Fin (2 * k + 1), ((a q).choose (pairExp ab.1 ab.2 q) : ℝ)) *
          (∏ q : Fin (2 * k + 1), ((b q).choose (pairExp ab.1 ab.2 q) : ℝ)) *
          (((n + 2).choose (c + 3) : ℕ) : ℝ) := fun ab _ => by
        rw [sum_pairExp ab.1 ab.2]; congr 1
        simp only [Nat.cast_mul, Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun ab hab => hterm2 ab (Finset.mem_filter.mp hab).1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
      simp only [Finset.mem_filter, hab, true_and, not_forall, not_le] at hnot
      rcases hnot with ⟨i, hi⟩
      rcases (show a i < pairExp ab.1 ab.2 i ∨ b i < pairExp ab.1 ab.2 i by omega) with h | h
      · have hp0 : (∏ q : Fin (2 * k + 1), ((a q).choose (pairExp ab.1 ab.2 q) : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero])
        rw [hp0, zero_mul, zero_mul]
      · have hp0 : (∏ q : Fin (2 * k + 1), ((b q).choose (pairExp ab.1 ab.2 q) : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero])
        rw [hp0, mul_zero, zero_mul]
    -- U3 = {a} if t1 = t2, else empty!
    have s3 : (∑ u ∈ U3, (∏ i, (((a i).choose (u i) * (b i).choose (u i) : ℕ) : ℝ)) * (((n + ∑ i, u i).choose (c + 3) : ℕ) : ℝ)) =
        (if t₁ = t₂ then (1 : ℝ) else 0) * (((n + 3).choose (c + 3) : ℕ) : ℝ) := by
      have htrip_eq : a = b ↔ t₁ = t₂ := by
        constructor
        · intro h
          rcases t₁ with ⟨i₁, j₁, l₁⟩; rcases t₂ with ⟨i₂, j₂, l₂⟩
          rcases (Finset.mem_filter.mp ht₁).2 with ⟨hij1, hjl1⟩
          rcases (Finset.mem_filter.mp ht₂).2 with ⟨hij2, hjl2⟩
          -- For any `x`, count elements `<= x` via `sum_{u<=x} tripleExp u`!
          have hcum : ∀ x : Fin (2 * k + 1),
              (∑ u ∈ Finset.univ.filter (fun u => u ≤ x), a u) =
              (∑ u ∈ Finset.univ.filter (fun u => u ≤ x), b u) := fun x =>
            Finset.sum_congr rfl fun u _ => congrFun h u
          have hcnt : ∀ (i j l x : Fin (2 * k + 1)),
              (∑ u ∈ Finset.univ.filter (fun u => u ≤ x), tripleExp i j l u) =
              (if i ≤ x then 1 else 0) + (if j ≤ x then 1 else 0) + (if l ≤ x then 1 else 0) := by
            intro i j l x
            simp only [tripleExp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
          have hi : i₁ = i₂ := by
            apply le_antisymm
            · by_contra hlt; push Not at hlt
              have hc := hcum i₂; dsimp only [a, b] at hc; rw [hcnt, hcnt] at hc
              have h1 : ¬ i₁ ≤ i₂ := not_le.mpr hlt
              have h2 : ¬ j₁ ≤ i₂ := not_le.mpr (lt_of_lt_of_le hlt hij1)
              have h3 : ¬ l₁ ≤ i₂ := not_le.mpr (lt_of_lt_of_le hlt (le_trans hij1 hjl1))
              simp [h1, h2, h3] at hc; omega
            · by_contra hlt; push Not at hlt
              have hc := hcum i₁; dsimp only [a, b] at hc; rw [hcnt, hcnt] at hc
              have h1 : ¬ i₂ ≤ i₁ := not_le.mpr hlt
              have h2 : ¬ j₂ ≤ i₁ := not_le.mpr (lt_of_lt_of_le hlt hij2)
              have h3 : ¬ l₂ ≤ i₁ := not_le.mpr (lt_of_lt_of_le hlt (le_trans hij2 hjl2))
              simp [h1, h2, h3] at hc
          subst hi
          have hj : j₁ = j₂ := by
            apply le_antisymm
            · by_contra hlt; push Not at hlt
              have hc := hcum j₂; dsimp only [a, b] at hc; rw [hcnt, hcnt] at hc
              have h1 : ¬ j₁ ≤ j₂ := not_le.mpr hlt
              have h2 : ¬ l₁ ≤ j₂ := not_le.mpr (lt_of_lt_of_le hlt hjl1)
              simp [hij2, h1, h2] at hc; split_ifs at hc <;> omega
            · by_contra hlt; push Not at hlt
              have hc := hcum j₁; dsimp only [a, b] at hc; rw [hcnt, hcnt] at hc
              have h1 : ¬ j₂ ≤ j₁ := not_le.mpr hlt
              have h2 : ¬ l₂ ≤ j₁ := not_le.mpr (lt_of_lt_of_le hlt hjl2)
              simp [hij1, h1, h2] at hc; split_ifs at hc <;> omega
          subst hj
          have hl : l₁ = l₂ := by
            apply le_antisymm
            · by_contra hlt; push Not at hlt
              have hc := hcum l₂; dsimp only [a, b] at hc; rw [hcnt, hcnt] at hc
              have h1 : ¬ l₁ ≤ l₂ := not_le.mpr hlt
              simp [le_trans hij2 hjl2, hjl2, h1] at hc
            · by_contra hlt; push Not at hlt
              have hc := hcum l₁; dsimp only [a, b] at hc; rw [hcnt, hcnt] at hc
              have h1 : ¬ l₂ ≤ l₁ := not_le.mpr hlt
              simp [le_trans hij1 hjl1, hjl1, h1] at hc
          subst hl; rfl
        · rintro rfl; rfl
      have hU3 : ∀ u, u ∈ U3 ↔ u = a ∧ t₁ = t₂ := by
        intro u; simp only [U3, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        constructor
        · rintro ⟨hu, h3⟩
          have hle_a : ∀ i, u i ≤ a i := fun i => by have := hu i; omega
          have hle_b : ∀ i, u i ≤ b i := fun i => by have := hu i; omega
          have ha_eq : u = a := by
            funext i; by_contra hne
            have hlt : u i < a i := lt_of_le_of_ne (hle_a i) hne
            have hs := Finset.sum_lt_sum (fun j _ => hle_a j) ⟨i, Finset.mem_univ i, hlt⟩
            rw [h3, sum_tripleExp] at hs; omega
          have hb_eq : u = b := by
            funext i; by_contra hne
            have hlt : u i < b i := lt_of_le_of_ne (hle_b i) hne
            have hs := Finset.sum_lt_sum (fun j _ => hle_b j) ⟨i, Finset.mem_univ i, hlt⟩
            rw [h3, sum_tripleExp] at hs; omega
          exact ⟨ha_eq, htrip_eq.mp (ha_eq.symm.trans hb_eq)⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨fun i => by dsimp only [a, b]; omega, sum_tripleExp _ _ _⟩
      by_cases hEq : t₁ = t₂
      · rw [ite_eq_left hEq, one_mul]
        have hsing : U3 = {a} := by ext u; rw [hU3, Finset.mem_singleton]; simp [hEq]
        subst hEq; rw [hsing, Finset.sum_singleton, sum_tripleExp]; dsimp only [a, b]; simp
      · rw [ite_eq_right hEq, zero_mul]
        have hemp : U3 = ∅ := by ext u; rw [hU3]; simp [hEq]
        rw [hemp, Finset.sum_empty]
    rw [s0, s1, s2, s3]
  -- Expand `vecDot (C_tr n k) (C_tr n k)` linearly via `h33` and plug in `hF0, hn1, hn2, hn3`!
  let w (t : Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1)) : ℝ := (-1 : ℝ) ^ (t.1.val + t.2.2.val)
  unfold C_tr
  rw [vecDot_sum_left]
  have h1 : (∑ t₁ ∈ ordTriples (2 * k + 1), vecDot (w t₁ • gapMonom (n := n) (r := 2 * k) (tripleExp t₁.1 t₁.2.1 t₁.2.2))
      (∑ t₂ ∈ ordTriples (2 * k + 1), w t₂ • gapMonom (n := n) (r := 2 * k) (tripleExp t₂.1 t₂.2.1 t₂.2.2))) =
      ∑ t₁ ∈ ordTriples (2 * k + 1), ∑ t₂ ∈ ordTriples (2 * k + 1),
        w t₁ * w t₂ * vecDot (gapMonom (n := n) (r := 2 * k) (tripleExp t₁.1 t₁.2.1 t₁.2.2))
          (gapMonom (n := n) (r := 2 * k) (tripleExp t₂.1 t₂.2.1 t₂.2.2)) := by
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [vecDot_smul_left, vecDot_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => by rw [vecDot_smul_right]; ring
  change (∑ t₁ ∈ ordTriples (2 * k + 1), vecDot (w t₁ • gapMonom (n := n) (r := 2 * k) (tripleExp t₁.1 t₁.2.1 t₁.2.2))
      (∑ t₂ ∈ ordTriples (2 * k + 1), w t₂ • gapMonom (n := n) (r := 2 * k) (tripleExp t₂.1 t₂.2.1 t₂.2.2))) = _
  rw [h1]
  have h2 : (∑ t₁ ∈ ordTriples (2 * k + 1), ∑ t₂ ∈ ordTriples (2 * k + 1),
      w t₁ * w t₂ * vecDot (gapMonom (n := n) (r := 2 * k) (tripleExp t₁.1 t₁.2.1 t₁.2.2))
        (gapMonom (n := n) (r := 2 * k) (tripleExp t₂.1 t₂.2.1 t₂.2.2))) =
      ((∑ t ∈ ordTriples (2 * k + 1), w t) ^ 2) * ((n.choose (c + 3) : ℕ) : ℝ) +
      (∑ p : Fin (2 * k + 1), (∑ t ∈ ordTriples (2 * k + 1), (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * w t) *
        (∑ t ∈ ordTriples (2 * k + 1), (tripleExp t.1 t.2.1 t.2.2 p : ℝ) * w t)) * (((n + 1).choose (c + 3) : ℕ) : ℝ) +
      (∑ ab ∈ ordPairs (2 * k + 1),
        (∑ t ∈ ordTriples (2 * k + 1), (∏ q, ((tripleExp t.1 t.2.1 t.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t) *
        (∑ t ∈ ordTriples (2 * k + 1), (∏ q, ((tripleExp t.1 t.2.1 t.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t)) *
        (((n + 2).choose (c + 3) : ℕ) : ℝ) +
      (∑ t ∈ ordTriples (2 * k + 1), w t * w t) * (((n + 3).choose (c + 3) : ℕ) : ℝ) := by
    have hsplit : ∀ t₁ ∈ ordTriples (2 * k + 1),
        (∑ t₂ ∈ ordTriples (2 * k + 1), w t₁ * w t₂ *
          vecDot (gapMonom (n := n) (r := 2 * k) (tripleExp t₁.1 t₁.2.1 t₁.2.2))
            (gapMonom (n := n) (r := 2 * k) (tripleExp t₂.1 t₂.2.1 t₂.2.2))) =
        (∑ t₂ ∈ ordTriples (2 * k + 1), w t₁ * w t₂) * ((n.choose (c + 3) : ℕ) : ℝ) +
        (∑ p : Fin (2 * k + 1), ((tripleExp t₁.1 t₁.2.1 t₁.2.2 p : ℝ) * w t₁) *
          (∑ t₂ ∈ ordTriples (2 * k + 1), (tripleExp t₂.1 t₂.2.1 t₂.2.2 p : ℝ) * w t₂)) * (((n + 1).choose (c + 3) : ℕ) : ℝ) +
        (∑ ab ∈ ordPairs (2 * k + 1),
          ((∏ q, ((tripleExp t₁.1 t₁.2.1 t₁.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t₁) *
          (∑ t₂ ∈ ordTriples (2 * k + 1), (∏ q, ((tripleExp t₂.1 t₂.2.1 t₂.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t₂)) *
          (((n + 2).choose (c + 3) : ℕ) : ℝ) +
        (w t₁ * w t₁) * (((n + 3).choose (c + 3) : ℕ) : ℝ) := by
      intro t₁ ht₁
      rw [Finset.sum_congr rfl fun t₂ ht₂ => by rw [h33 t₁ ht₁ t₂ ht₂]]
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · congr 1
          · rw [Finset.sum_mul]
          · rw [Finset.sum_mul]
            have hsw : (∑ t₂ ∈ ordTriples (2 * k + 1), w t₁ * w t₂ *
                ((∑ p : Fin (2 * k + 1), (tripleExp t₁.1 t₁.2.1 t₁.2.2 p : ℝ) * (tripleExp t₂.1 t₂.2.1 t₂.2.2 p : ℝ)) *
                  (((n + 1).choose (c + 3) : ℕ) : ℝ))) =
                ∑ p : Fin (2 * k + 1), ((tripleExp t₁.1 t₁.2.1 t₁.2.2 p : ℝ) * w t₁) *
                  (∑ t₂ ∈ ordTriples (2 * k + 1), (tripleExp t₂.1 t₂.2.1 t₂.2.2 p : ℝ) * w t₂) *
                  (((n + 1).choose (c + 3) : ℕ) : ℝ) := by
              have hstep : ∀ t₂ : Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1),
                  w t₁ * w t₂ * ((∑ p, (tripleExp t₁.1 t₁.2.1 t₁.2.2 p : ℝ) * (tripleExp t₂.1 t₂.2.1 t₂.2.2 p : ℝ)) *
                    (((n + 1).choose (c + 3) : ℕ) : ℝ)) =
                  ∑ p : Fin (2 * k + 1), ((tripleExp t₁.1 t₁.2.1 t₁.2.2 p : ℝ) * w t₁) *
                    ((tripleExp t₂.1 t₂.2.1 t₂.2.2 p : ℝ) * w t₂) * (((n + 1).choose (c + 3) : ℕ) : ℝ) := fun t₂ => by
                rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
              simp_rw [hstep]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum, Finset.sum_mul]
            exact hsw
        · rw [Finset.sum_mul]
          have hsw : (∑ t₂ ∈ ordTriples (2 * k + 1), w t₁ * w t₂ *
              ((∑ ab ∈ ordPairs (2 * k + 1),
                (∏ q, ((tripleExp t₁.1 t₁.2.1 t₁.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) *
                (∏ q, ((tripleExp t₂.1 t₂.2.1 t₂.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ))) *
                (((n + 2).choose (c + 3) : ℕ) : ℝ))) =
              ∑ ab ∈ ordPairs (2 * k + 1),
                ((∏ q, ((tripleExp t₁.1 t₁.2.1 t₁.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t₁) *
                (∑ t₂ ∈ ordTriples (2 * k + 1), (∏ q, ((tripleExp t₂.1 t₂.2.1 t₂.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t₂) *
                (((n + 2).choose (c + 3) : ℕ) : ℝ) := by
            have hstep : ∀ t₂ : Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1),
                w t₁ * w t₂ * ((∑ ab ∈ ordPairs (2 * k + 1),
                  (∏ q, ((tripleExp t₁.1 t₁.2.1 t₁.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) *
                  (∏ q, ((tripleExp t₂.1 t₂.2.1 t₂.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ))) *
                  (((n + 2).choose (c + 3) : ℕ) : ℝ)) =
                ∑ ab ∈ ordPairs (2 * k + 1),
                  ((∏ q, ((tripleExp t₁.1 t₁.2.1 t₁.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t₁) *
                  ((∏ q, ((tripleExp t₂.1 t₂.2.1 t₂.2.2 q).choose (pairExp ab.1 ab.2 q) : ℝ)) * w t₂) *
                  (((n + 2).choose (c + 3) : ℕ) : ℝ) := fun t₂ => by
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun ab _ => by ring
            simp_rw [hstep]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab _ => by rw [Finset.mul_sum, Finset.sum_mul]
          exact hsw
      · rw [Finset.sum_eq_single t₁]
        · simp
        · intro t₂ _ hne; simp [hne.symm]
        · intro h; exact absurd ht₁ h
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    · congr 1
      · congr 1
        · congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun t₁ _ => by rw [Finset.mul_sum]
        · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul]
      · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ab _ => by rw [← Finset.sum_mul]
  rw [h2, hF0, hn1, hn2, hn3]

end ContractedDots

/-! ## Section 5: Master Projected Gram Matrices `G_triple_mat` (`eq:T4`) and `G0_triple_mat` (`m = 0`) -/

section MasterTripleGram

/-- Exact `2 x 2` Gram matrix `G` from `paper.tex` (`eq:T4`) for `tripleFamilyPartition k m`
(`k >= 1`, `m >= 0`, `n = 3 + 2k + m`, `c = 2k + 3`). -/
def G_triple_mat (k m : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let n : ℚ := 3 + 2 * k + m
  let c : ℕ := 2 * k + 3
  let pref : ℚ := (((3 + 2 * k + m).choose c : ℕ) : ℚ) * (n + 1) * (k + 1) / (12 * n * (2 * k + 5))
  let Z : ℚ := 8 * k ^ 2 + 32 * k + 30
  !![pref * (k ^ 2 * Z + m * k * (8 * k ^ 2 + 30 * k + 3) + m ^ 2 * k * (2 * k + 7)),
     pref * (-k * Z - m * k * (4 * k + 22));
     pref * (-k * Z - m * k * (4 * k + 22)),
     pref * (Z + 16 * m + 2 * m ^ 2)]

/-- `det (G_triple_mat k m) > 0` for all `k >= 1, m >= 1`. -/
lemma G_triple_mat_det_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (0 : ℚ) < G_triple_mat k m 0 0 * G_triple_mat k m 1 1 -
      G_triple_mat k m 0 1 * G_triple_mat k m 1 0 := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hch : (0 : ℚ) < (((3 + 2 * k + m).choose (2 * k + 3) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * k + 3 ≤ 3 + 2 * k + m)
  dsimp only [G_triple_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  set pref : ℚ := (((3 + 2 * k + m).choose (2 * k + 3) : ℕ) : ℚ) * (3 + 2 * (k : ℚ) + m + 1) * (k + 1) /
    (12 * (3 + 2 * (k : ℚ) + m) * (2 * k + 5))
  have hpref_pos : (0 : ℚ) < pref := by positivity
  have hfac :
      (pref * ((k : ℚ) ^ 2 * (8 * k ^ 2 + 32 * k + 30) + m * k * (8 * k ^ 2 + 30 * k + 3) + m ^ 2 * k * (2 * k + 7))) *
      (pref * (8 * k ^ 2 + 32 * k + 30 + 16 * m + 2 * m ^ 2)) -
      (pref * (-(k : ℚ) * (8 * k ^ 2 + 32 * k + 30) - m * k * (4 * k + 22))) *
      (pref * (-(k : ℚ) * (8 * k ^ 2 + 32 * k + 30) - m * k * (4 * k + 22))) =
      pref ^ 2 * (90 * (k : ℚ) * m + 258 * k * m ^ 2 + 118 * k * m ^ 3 + 14 * k * m ^ 4 +
        156 * k ^ 2 * m + 340 * k ^ 2 * m ^ 2 + 92 * k ^ 2 * m ^ 3 + 4 * k ^ 2 * m ^ 4 +
        88 * k ^ 3 * m + 136 * k ^ 3 * m ^ 2 + 16 * k ^ 3 * m ^ 3 +
        16 * k ^ 4 * m + 16 * k ^ 4 * m ^ 2) := by ring
  rw [hfac]
  positivity

/-- Exact ratio identities expressing `C(n + s, c + t)` as rational multiples of `C(n, c)` for `n = 3 + 2k + m`. -/
lemma choose_ratio_shift (k m : ℕ) :
    let c := 2 * k + 3
    let n := 3 + 2 * k + m
    let B : ℝ := ((n.choose c : ℕ) : ℝ)
    (((n.choose (c - 1) : ℕ) : ℝ) = B * (c : ℝ) / ((m : ℝ) + 1)) ∧
    ((((n + 1).choose (c - 1) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * (c : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) ∧
    (((n.choose (c + 1) : ℕ) : ℝ) = B * (m : ℝ) / ((c : ℝ) + 1)) ∧
    ((((n + 1).choose (c + 1) : ℕ) : ℝ) = B * ((n : ℝ) + 1) / ((c : ℝ) + 1)) ∧
    (((n.choose (c + 2) : ℕ) : ℝ) = B * (m : ℝ) * ((m : ℝ) - 1) / (((c : ℝ) + 1) * ((c : ℝ) + 2))) ∧
    ((((n + 1).choose (c + 2) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * (m : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) + 2))) ∧
    ((((n + 2).choose (c + 2) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (((c : ℝ) + 1) * ((c : ℝ) + 2))) ∧
    (((n.choose (c + 3) : ℕ) : ℝ) = B * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3))) ∧
    ((((n + 1).choose (c + 3) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3))) ∧
    ((((n + 2).choose (c + 3) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * ((n : ℝ) + 2) * (m : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3))) ∧
    ((((n + 3).choose (c + 3) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3))) := by
  intro c n B
  -- Fundamental step identities in `ℕ` (cast to `ℝ`):
  -- `(a + 1) * C(N, a + 1) = (N - a) * C(N, a)` (`Nat.choose_succ_right_eq`) and
  -- `(a + 1) * C(N + 1, a + 1) = (N + 1) * C(N, a)` (`Nat.succ_mul_choose_eq`)!
  have hstepR : ∀ N a : ℕ, ((a + 1 : ℕ) : ℝ) * ((N.choose (a + 1) : ℕ) : ℝ) =
      ((N : ℝ) - (a : ℝ)) * ((N.choose a : ℕ) : ℝ) := by
    intro N a
    by_cases ha : a ≤ N
    · have h := Nat.choose_succ_right_eq N a
      have hR := congrArg (Nat.cast (R := ℝ)) h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha] at hR; linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < a + 1), Nat.choose_eq_zero_of_lt (by omega : N < a)]
      simp
  have hstepU : ∀ N a : ℕ, ((a + 1 : ℕ) : ℝ) * (((N + 1).choose (a + 1) : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) * ((N.choose a : ℕ) : ℝ) := by
    intro N a
    have h := Nat.add_one_mul_choose_eq N a
    have hR := congrArg (Nat.cast (R := ℝ)) h
    push_cast at hR ⊢; linarith
  have hn_eq : (n : ℝ) = (c : ℝ) + (m : ℝ) := by dsimp only [n, c]; push_cast; ring
  have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
  have hc2 : (c : ℝ) + 2 ≠ 0 := by positivity
  have hc3 : (c : ℝ) + 3 ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have r1 : ((n.choose (c - 1) : ℕ) : ℝ) = B * (c : ℝ) / ((m : ℝ) + 1) := by
    have h := hstepR n (c - 1)
    rw [show c - 1 + 1 = c by omega, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one] at h
    have : (n : ℝ) - ((c : ℝ) - 1) = (m : ℝ) + 1 := by linarith
    rw [this] at h; field_simp [hm1]; linarith
  have r2 : (((n + 1).choose (c - 1) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * (c : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    have h1 := hstepU n (c - 1)
    rw [show c - 1 + 1 = c by omega] at h1
    have h2 := hstepR (n + 1) (c - 1)
    rw [show c - 1 + 1 = c by omega, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one] at h2
    have hsub : ((n + 1 : ℕ) : ℝ) - ((c : ℝ) - 1) = (m : ℝ) + 2 := by push_cast; linarith
    rw [hsub] at h2
    have h1' : (c : ℝ) * (((n + 1).choose c : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n.choose (c - 1) : ℕ) : ℝ) := by
      push_cast at h1; exact h1
    rw [r1] at h1'
    have hc0 : (c : ℝ) ≠ 0 := by dsimp only [c]; positivity
    field_simp [hm1, hm2, hc0] at h1' h2 ⊢; nlinarith
  have r3 : ((n.choose (c + 1) : ℕ) : ℝ) = B * (m : ℝ) / ((c : ℝ) + 1) := by
    have h := hstepR n c; push_cast at h; rw [hn_eq] at h; field_simp [hc1]; linarith
  have r4 : (((n + 1).choose (c + 1) : ℕ) : ℝ) = B * ((n : ℝ) + 1) / ((c : ℝ) + 1) := by
    have h := hstepU n c; push_cast at h; field_simp [hc1]; linarith
  have r5 : ((n.choose (c + 2) : ℕ) : ℝ) = B * (m : ℝ) * ((m : ℝ) - 1) / (((c : ℝ) + 1) * ((c : ℝ) + 2)) := by
    have h := hstepR n (c + 1); push_cast at h; rw [r3, hn_eq] at h; field_simp [hc1, hc2] at h ⊢; linarith
  have r6 : (((n + 1).choose (c + 2) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * (m : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) + 2)) := by
    have h := hstepU n (c + 1); push_cast at h; rw [r3] at h; field_simp [hc1, hc2] at h ⊢; linarith
  have r7 : (((n + 2).choose (c + 2) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (((c : ℝ) + 1) * ((c : ℝ) + 2)) := by
    have h := hstepU (n + 1) (c + 1); push_cast at h; rw [r4] at h; field_simp [hc1, hc2] at h ⊢; linarith
  have r8 : ((n.choose (c + 3) : ℕ) : ℝ) = B * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3)) := by
    have h := hstepR n (c + 2); push_cast at h; rw [r5, hn_eq] at h; field_simp [hc1, hc2, hc3] at h ⊢; linarith
  have r9 : (((n + 1).choose (c + 3) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3)) := by
    have h := hstepU n (c + 2); push_cast at h; rw [r5] at h; field_simp [hc1, hc2, hc3] at h ⊢; linarith
  have r10 : (((n + 2).choose (c + 3) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * ((n : ℝ) + 2) * (m : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3)) := by
    have h := hstepU (n + 1) (c + 2); push_cast at h; rw [r6] at h; field_simp [hc1, hc2, hc3] at h ⊢; linarith
  have r11 : (((n + 3).choose (c + 3) : ℕ) : ℝ) = B * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) / (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3)) := by
    have h := hstepU (n + 2) (c + 2); push_cast at h; rw [r7] at h; field_simp [hc1, hc2, hc3] at h ⊢; linarith
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩

/-- Master `eq:T4` exact projected Gram matrix for ALL `k >= 1, m >= 0` (`n = 3 + 2k + m`)! -/
theorem triple_gram_mpos (k m : ℕ) (a b : Fin 2) :
    let n := 3 + 2 * k + m
    let v : Fin 2 → AltVec n (2 * k + 1) := ![projAlt n (2 * k) (U_tr n k), projAlt n (2 * k) (V_tr n k)]
    vecDot (v a) (v b) = (G_triple_mat k m a b : ℝ) := by
  intro n v
  have hn1 : 1 ≤ n := by omega
  have hn_r : 2 * k + 1 ≤ n := by omega
  have hraw := triple_raw_dots (n := n) (k := k) hn_r
  have hAA := vecDot_A_tr_A_tr (n := n) (k := k) (by omega)
  have hAC := vecDot_A_tr_C_tr (n := n) (k := k) (by omega)
  have hCC := vecDot_C_tr_C_tr (n := n) (k := k) (by omega)
  rcases choose_ratio_shift k m with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
  have hcm2 : (((n - (2 * k + 1)).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
    rw [show n - (2 * k + 1) = m + 2 by omega, nat_choose_two_real]; push_cast; ring
  have hc_sub1 : 2 * k + 2 = (2 * k + 3) - 1 := by omega
  rw [hc_sub1] at hAA
  have hne_n : (n : ℝ) ≠ 0 := by positivity
  have hne_c1 : (2 * (k : ℝ) + 3 + 1) ≠ 0 := by positivity
  have hne_c2 : (2 * (k : ℝ) + 3 + 2) ≠ 0 := by positivity
  have hne_c3 : (2 * (k : ℝ) + 3 + 3) ≠ 0 := by positivity
  have hne_m1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hne_m2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hn_cast : (n : ℝ) = 3 + 2 * (k : ℝ) + (m : ℝ) := by dsimp only [n]; push_cast; ring
  have h12 : (12 * (3 + 2 * (k : ℝ) + (m : ℝ)) * (2 * (k : ℝ) + 5)) ≠ 0 := by positivity
  fin_cases a <;> fin_cases b
  · -- (0, 0)
    change vecDot (projAlt n (2 * k) (U_tr n k)) (projAlt n (2 * k) (U_tr n k)) = _
    rw [vecDot_projAlt_projAlt hn1, iotaU_U_tr hn_r, hcm2]
    rw [vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_comm (C_tr n k) (A_tr n k)]
    rw [hraw.1, hCC, hAC, hAA, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
    simp only [G_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; rw [hn_cast]
    field_simp [hne_n, hne_c1, hne_c2, hne_c3, hne_m1, hne_m2, h12]; ring
  · -- (0, 1)
    change vecDot (projAlt n (2 * k) (U_tr n k)) (projAlt n (2 * k) (V_tr n k)) = _
    rw [vecDot_projAlt_projAlt hn1, iotaU_U_tr hn_r, iotaU_V_tr hn_r, hcm2]
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left]
    rw [hraw.2.1, hCC, hAC, r3, r4, r5, r6, r7, r8, r9, r10, r11]
    simp only [G_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; rw [hn_cast]
    field_simp [hne_n, hne_c1, hne_c2, hne_c3, h12]; ring
  · -- (1, 0)
    change vecDot (projAlt n (2 * k) (V_tr n k)) (projAlt n (2 * k) (U_tr n k)) = _
    rw [vecDot_comm, vecDot_projAlt_projAlt hn1, iotaU_U_tr hn_r, iotaU_V_tr hn_r, hcm2]
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left]
    rw [hraw.2.1, hCC, hAC, r3, r4, r5, r6, r7, r8, r9, r10, r11]
    simp only [G_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; rw [hn_cast]
    field_simp [hne_n, hne_c1, hne_c2, hne_c3, h12]; ring
  · -- (1, 1)
    change vecDot (projAlt n (2 * k) (V_tr n k)) (projAlt n (2 * k) (V_tr n k)) = _
    rw [vecDot_projAlt_projAlt hn1, iotaU_V_tr hn_r]
    rw [hraw.2.2, hCC, r5, r6, r7, r8, r9, r10, r11]
    simp only [G_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; rw [hn_cast]
    field_simp [hne_n, hne_c1, hne_c2, hne_c3, h12]; ring

/-- Exact `2 x 2` Gram matrix `G_0` from `paper.tex` Section 5.3 for `m = 0` (`n = 3 + 2k`). -/
def G0_triple_mat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(k + 1 : ℚ) * (2 * k + 3), (k + 1 : ℚ);
     (k + 1 : ℚ), (k + 1 : ℚ) * (2 * k + 1) / 3]

lemma G0_triple_mat_det_pos {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℚ) < G0_triple_mat k 0 0 * G0_triple_mat k 1 1 -
      G0_triple_mat k 0 1 * G0_triple_mat k 1 0 := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  simp only [G0_triple_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : ((k : ℚ) + 1) * (2 * k + 3) * (((k : ℚ) + 1) * (2 * k + 1) / 3) - ((k : ℚ) + 1) * ((k : ℚ) + 1) =
      ((k : ℚ) + 1) ^ 2 * (4 * k ^ 2 + 8 * k) / 3 := by ring
  rw [h]; positivity

/-- Master `m = 0` complementary Gram matrix on `(I - projAlt) H_tr, (I - projAlt) V_tr` for ALL `k >= 1`! -/
theorem triple_gram_m0 (k : ℕ) (a b : Fin 2) :
    let n := 3 + 2 * k + 0
    let P0 := LinearMap.id (R := ℝ) (M := AltVec n (2 * k + 1)) - projAlt n (2 * k)
    let v : Fin 2 → AltVec n (2 * k + 1) := ![P0 (H_tr n k), P0 (V_tr n k)]
    vecDot (v a) (v b) = (G0_triple_mat k a b : ℝ) := by
  intro n P0 v
  have hn1 : 1 ≤ n := by omega
  have hP0_dot : ∀ X Y : AltVec n (2 * k + 1),
      vecDot (P0 X) (P0 Y) = (1 / (n : ℝ)) * vecDot (iotaU n (2 * k) X) (iotaU n (2 * k) Y) := by
    intro X Y
    have hsub : ∀ Z, P0 Z = Z - projAlt n (2 * k) Z := fun _ => rfl
    have h1 : vecDot (projAlt n (2 * k) X) Y = vecDot (projAlt n (2 * k) X) (projAlt n (2 * k) Y) := by
      rw [vecDot_projAlt_left, vecDot_projAlt_left, projAlt_idempotent hn1]
    have h2 : vecDot X (projAlt n (2 * k) Y) = vecDot (projAlt n (2 * k) X) (projAlt n (2 * k) Y) := by
      rw [← vecDot_projAlt_left, h1]
    rw [hsub X, hsub Y, vecDot_sub_left, vecDot_sub_right, vecDot_sub_right, h1, h2,
      vecDot_projAlt_projAlt hn1]; ring
  have hAA := vecDot_A_tr_A_tr (n := n) (k := k) (by omega)
  have hAC := vecDot_A_tr_C_tr (n := n) (k := k) (by omega)
  have hCC := vecDot_C_tr_C_tr (n := n) (k := k) (by omega)
  rcases choose_ratio_shift k 0 with ⟨r1, r2, r3, r4, _, _, _, r8, r9, r10, r11⟩
  have hB1 : (((3 + 2 * k + 0).choose (2 * k + 3) : ℕ) : ℝ) = 1 := by
    have : 3 + 2 * k + 0 = 2 * k + 3 := by omega
    rw [this, Nat.choose_self, Nat.cast_one]
  have hcm0 : (((n - (2 * k + 1)).choose 2 : ℕ) : ℝ) = 1 := by
    rw [show n - (2 * k + 1) = 2 by omega]; norm_num
  have hc_sub1 : 2 * k + 2 = (2 * k + 3) - 1 := by omega
  rw [hc_sub1] at hAA
  have hne_c1 : (2 * (k : ℝ) + 3 + 1) ≠ 0 := by positivity
  have hne_c2 : (2 * (k : ℝ) + 3 + 2) ≠ 0 := by positivity
  have hne_c3 : (2 * (k : ℝ) + 3 + 3) ≠ 0 := by positivity
  have hne_n : (3 + 2 * (k : ℝ) + 0) ≠ 0 := by positivity
  fin_cases a <;> fin_cases b
  · change vecDot (P0 (H_tr n k)) (P0 (H_tr n k)) = _
    rw [hP0_dot, iotaU_H_tr (by omega), hcm0, one_smul, hAA]
    dsimp only [n]
    rw [r1, r2, hB1]
    simp only [G0_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n]; ring
  · change vecDot (P0 (H_tr n k)) (P0 (V_tr n k)) = _
    rw [hP0_dot, iotaU_H_tr (by omega), iotaU_V_tr (by omega), hcm0, one_smul, hAC]
    dsimp only [n]
    rw [r3, r4, hB1]
    simp only [G0_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n, hne_c1]; ring
  · change vecDot (P0 (V_tr n k)) (P0 (H_tr n k)) = _
    rw [vecDot_comm, hP0_dot, iotaU_H_tr (by omega), iotaU_V_tr (by omega), hcm0, one_smul, hAC]
    dsimp only [n]
    rw [r3, r4, hB1]
    simp only [G0_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n, hne_c1]; ring
  · change vecDot (P0 (V_tr n k)) (P0 (V_tr n k)) = _
    rw [hP0_dot, iotaU_V_tr (by omega), hCC]
    dsimp only [n]
    rw [r8, r9, r10, r11, hB1]
    simp only [G0_triple_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n, hne_c1, hne_c2, hne_c3]; ring

end MasterTripleGram

end RSWShuffling

