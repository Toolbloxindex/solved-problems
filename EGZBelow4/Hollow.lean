module

public import EGZBelow4.Defs
public import EGZBelow4.CodeKneser
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 3 (`thm:hollow`): Product-Code Bound for `p`-Hollow Sets

This file proves Theorem 3 (`thm:hollow`) of the manuscript:

For every prime `p >= 2`, every integer `n >= 1`, and every `p`-hollow subset `A ⊆ F_p^n`,
letting `D = D_p(n) = floor(n(p - 1)/p)`, `theta = p - 1 - (n(p - 1) mod p)`,
`R_0 = D - theta = n(p - 1) - (p - 1)(D + 1)`, `b = M_p(n, D)`, `c = M_p(n, R_0)`, and
`H = min(c, floor(M_p(n, R_0 + 1) / (theta + 2)))`, we have:

1. **Product-code hollow bound (`hollow_card_le`, `wConst_fin_zmod_prime_le_product_code`)**:
   `|A| <= b + floor((c + (p - 2) * H) / (p - 1)) <= b + c <= 2 * b`.
2. **Strict bound below `2b` (`hollow_card_le_two_mul_bp_sub_one`, `wConst_fin_zmod_odd_prime_le`)**:
   For every odd prime `p >= 3` and `n >= 2`, `|A| <= 2 * b - 1`.
3. **Concrete ternary improvements (`witness_hollow_F3_4`, `witness_hollow_F3_5`, `witness_hollow_F3_6`)**:
   `w(F_3^4) <= 29 < 30`, `w(F_3^5) <= 70 < 72`, `w(F_3^6) <= 191 < 196`.
-/

@[expose] public section

namespace EGZBelow4

section HollowParams

/-- Remainder parameter `theta = p - 1 - ((n * (p - 1)) % p)`. -/
def hollowTheta (p n : ℕ) : ℕ :=
  p - 1 - (n * (p - 1)) % p

/-- Residual degree `R_0 = D_p(n) - theta`. -/
def hollowR0 (p n : ℕ) : ℕ :=
  Dp p n - hollowTheta p n

/-- Splitting-number cap `H = min(M_p(n, R_0), floor(M_p(n, R_0 + 1) / (theta + 2)))`. -/
def hollowH (p n : ℕ) : ℕ :=
  min (MCount p n (hollowR0 p n)) (MCount p n (hollowR0 p n + 1) / (hollowTheta p n + 2))

lemma hollowTheta_le_Dp {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    hollowTheta p n ≤ Dp p n := by
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : n * (p - 1) < n * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hDlt : Dp p n < n := by
    unfold Dp
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    simpa [Nat.mul_comm] using hlt
  have hdiv : p * Dp p n + (n * (p - 1)) % p = n * (p - 1) := by
    unfold Dp
    exact Nat.div_add_mod (n * (p - 1)) p
  have hmod : (n * (p - 1)) % p < p := Nat.mod_lt _ hp.pos
  have hle : (p - 1) * (Dp p n + 1) ≤ n * (p - 1) := by
    calc
      (p - 1) * (Dp p n + 1) ≤ (p - 1) * n := Nat.mul_le_mul_left (p - 1) hDlt
      _ = n * (p - 1) := Nat.mul_comm _ _
  have hmul : p * Dp p n = (p - 1) * Dp p n + Dp p n := by
    cases p with
    | zero => omega
    | succ p' => simp [Nat.succ_mul]
  have hmul2 : (p - 1) * (Dp p n + 1) = (p - 1) * Dp p n + (p - 1) := by ring
  unfold hollowTheta
  omega

lemma hollowR0_add_hollowTheta {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    hollowR0 p n + hollowTheta p n = Dp p n := by
  have hle := hollowTheta_le_Dp hp hn
  unfold hollowR0
  omega

lemma hollowR0_eq_sub {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (p - 1) * (Dp p n + 1) + hollowR0 p n = n * (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hdiv : p * Dp p n + (n * (p - 1)) % p = n * (p - 1) := by
    unfold Dp
    exact Nat.div_add_mod (n * (p - 1)) p
  have hmod : (n * (p - 1)) % p < p := Nat.mod_lt _ hp.pos
  have hle := hollowTheta_le_Dp hp hn
  have hmul : p * Dp p n = (p - 1) * Dp p n + Dp p n := by
    cases p with
    | zero => omega
    | succ p' => simp [Nat.succ_mul]
  have hmul2 : (p - 1) * (Dp p n + 1) = (p - 1) * Dp p n + (p - 1) := by ring
  unfold hollowR0 hollowTheta at *
  omega

lemma hollowR0_le_Dp (p n : ℕ) : hollowR0 p n ≤ Dp p n :=
  Nat.sub_le _ _

end HollowParams

section EvalCodes

/-- Reduction of a natural exponent `e` modulo `p - 1` into `{0, ..., p - 1}` preserving
`z ^ e` for all `z : ZMod p`. -/
def redExp (p e : ℕ) : ℕ :=
  if e = 0 then 0 else (e - 1) % (p - 1) + 1

lemma redExp_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : redExp p e < p := by
  unfold redExp
  split_ifs with h0
  · omega
  · have hmod : (e - 1) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    omega

lemma redExp_le (p e : ℕ) : redExp p e ≤ e := by
  unfold redExp
  split_ifs with h0
  · omega
  · have hmod : (e - 1) % (p - 1) ≤ e - 1 := Nat.mod_le _ _
    omega

lemma zmod_pow_redExp {p : ℕ} [Fact p.Prime] (z : ZMod p) (e : ℕ) :
    z ^ redExp p e = z ^ e := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  unfold redExp
  split_ifs with h0
  · subst h0; rfl
  · by_cases hz : z = 0
    · subst hz
      rw [zero_pow (Nat.succ_ne_zero _), zero_pow h0]
    · have hdecomp : e = (p - 1) * ((e - 1) / (p - 1)) + ((e - 1) % (p - 1) + 1) := by
        have hdm := Nat.div_add_mod (e - 1) (p - 1)
        omega
      conv_rhs =>
        rw [hdecomp, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]

/-- Evaluation of the monomial `x^alpha` on a finite subset `A ⊆ F_p^n`. -/
def evalRedMonom (p n : ℕ) (A : Finset (Fin n → ZMod p)) (α : Fin n → ℕ) : A → ZMod p :=
  fun x => ∏ i : Fin n, (x.1 i) ^ (α i)

/-- The evaluation code `C_d ⊆ F_p^A` of reduced polynomials of total degree at most `d`. -/
def evalCode (p n : ℕ) [Fact p.Prime] (A : Finset (Fin n → ZMod p)) (d : ℕ) :
    Submodule (ZMod p) (A → ZMod p) :=
  Submodule.span (ZMod p)
    (evalRedMonom p n A '' (((redExpBox (fun _ : Fin n => p)).filter (fun α => expDeg α ≤ d) :
      Finset (Fin n → ℕ)) : Set (Fin n → ℕ)))

lemma evalRedMonom_mem_evalCode_of_le {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) {d : ℕ} (α : Fin n → ℕ) (hdeg : expDeg α ≤ d) :
    evalRedMonom p n A α ∈ evalCode p n A d := by
  have hp : p.Prime := Fact.out
  let β : Fin n → ℕ := fun i => redExp p (α i)
  have hEq : evalRedMonom p n A α = evalRedMonom p n A β := by
    ext x
    simp only [evalRedMonom, β]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (zmod_pow_redExp (x.1 i) (α i)).symm
  rw [hEq]
  refine Submodule.subset_span ⟨β, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_filter, mem_redExpBox]
  refine ⟨fun i => redExp_lt hp.two_le (α i), ?_⟩
  calc
    expDeg β = ∑ i : Fin n, redExp p (α i) := rfl
    _ ≤ ∑ i : Fin n, α i := Finset.sum_le_sum fun i _ => redExp_le p (α i)
    _ ≤ d := hdeg

lemma evalCode_mono {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    evalCode p n A d₁ ≤ evalCode p n A d₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨α, hα, rfl⟩
  rw [Finset.mem_coe, Finset.mem_filter] at hα
  exact ⟨α, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hα.1, hα.2.trans hd⟩), rfl⟩

lemma finrank_evalCode_le {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p)) (d : ℕ) :
    Module.finrank (ZMod p) (evalCode p n A d) ≤ MCount p n d := by
  classical
  let S : Finset (Fin n → ℕ) := (redExpBox (fun _ : Fin n => p)).filter (fun α => expDeg α ≤ d)
  let ev : (S → ZMod p) →ₗ[ZMod p] (A → ZMod p) :=
    { toFun := fun c => ∑ α : S, c α • evalRedMonom p n A α.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hle : evalCode p n A d ≤ LinearMap.range ev := by
    unfold evalCode
    rw [Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hαS : α ∈ S := Finset.mem_coe.mp hα
    refine ⟨(Pi.single ⟨α, hαS⟩ (1 : ZMod p) : S → ZMod p), ?_⟩
    change ∑ β : S, (Pi.single ⟨α, hαS⟩ (1 : ZMod p) : S → ZMod p) β • evalRedMonom p n A β.1 =
      evalRedMonom p n A α
    rw [Finset.sum_eq_single ⟨α, hαS⟩]
    · simp
    · intro β _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  calc
    Module.finrank (ZMod p) (evalCode p n A d)
        ≤ Module.finrank (ZMod p) (LinearMap.range ev) := Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod p) (S → ZMod p) := LinearMap.finrank_range_le ev
    _ = S.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    _ = MCount p n d := rfl

lemma one_mem_evalCode {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p)) (d : ℕ) :
    (1 : A → ZMod p) ∈ evalCode p n A d := by
  have hEq : (1 : A → ZMod p) = evalRedMonom p n A (fun _ => 0) := by
    ext x; simp [evalRedMonom]
  rw [hEq]
  exact evalRedMonom_mem_evalCode_of_le A (fun _ => 0) (by simp [expDeg])

lemma coord_mem_evalCode {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    (fun x : A => x.1 i) ∈ evalCode p n A d := by
  classical
  let α : Fin n → ℕ := Pi.single i 1
  have hEq : (fun x : A => x.1 i) = evalRedMonom p n A α := by
    ext x
    simp only [evalRedMonom, α]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hdeg : expDeg α = 1 := by
    unfold expDeg
    simp [α]
  rw [hEq]
  exact evalRedMonom_mem_evalCode_of_le A α (by omega)

lemma affine_mem_evalCode {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {d : ℕ} (hd : 1 ≤ d) (c₀ : ZMod p) (c : Fin n → ZMod p) :
    (fun x : A => c₀ + ∑ i : Fin n, c i * x.1 i) ∈ evalCode p n A d := by
  have hEq : (fun x : A => c₀ + ∑ i : Fin n, c i * x.1 i) =
      c₀ • (1 : A → ZMod p) + ∑ i : Fin n, c i • (fun x : A => x.1 i) := by
    ext x
    simp [Finset.sum_apply]
  rw [hEq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ c₀ (one_mem_evalCode A d)) ?_
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (coord_mem_evalCode A hd i)

lemma mul_mem_evalCode {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {d₁ d₂ : ℕ} {f g : A → ZMod p}
    (hf : f ∈ evalCode p n A d₁) (hg : g ∈ evalCode p n A d₂) :
    f * g ∈ evalCode p n A (d₁ + d₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α₁, hα₁, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hα₁
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨α₂, hα₂, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hα₂
      have hprod : evalRedMonom p n A α₁ * evalRedMonom p n A α₂ =
          evalRedMonom p n A (fun i => α₁ i + α₂ i) := by
        ext x
        simp only [Pi.mul_apply, evalRedMonom, ← Finset.prod_mul_distrib, pow_add]
      rw [hprod]
      refine evalRedMonom_mem_evalCode_of_le A (fun i => α₁ i + α₂ i) ?_
      change ∑ i : Fin n, (α₁ i + α₂ i) ≤ d₁ + d₂
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add hα₁.2 hα₂.2
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro g₁ g₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro c g' _ hg'; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hg'
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro c f' _ hf'; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hf'

lemma codeProd_evalCode_le {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p)) (d₁ d₂ : ℕ) :
    codeProd (evalCode p n A d₁) (evalCode p n A d₂) ≤ evalCode p n A (d₁ + d₂) := by
  unfold codeProd
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact mul_mem_evalCode A hf hg

lemma pow_mem_evalCode_of_one {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {f : A → ZMod p} (hf : f ∈ evalCode p n A 1) (k : ℕ) :
    f ^ k ∈ evalCode p n A k := by
  induction k with
  | zero => simpa using one_mem_evalCode A 0
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_evalCode A ih hf

/-- Composing a degree-`<= d` evaluation polynomial on `B' ⊆ F_p^j` with an affine map
`x |-> y_0 + L x` from `B ⊆ F_p^n` into `B'` stays inside `evalCode p n B d`. -/
lemma comp_affine_mem_evalCode {p n j : ℕ} [Fact p.Prime]
    (B : Finset (Fin n → ZMod p)) (B' : Finset (Fin j → ZMod p))
    (y₀ : Fin j → ZMod p) (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin j → ZMod p))
    (hmap : ∀ x ∈ B, y₀ + L x ∈ B') {d : ℕ} {q : B' → ZMod p}
    (hq : q ∈ evalCode p j B' d) :
    (fun x : B => q ⟨y₀ + L x.1, hmap x.1 x.2⟩) ∈ evalCode p n B d := by
  classical
  have hlin_coord : ∀ l : Fin j, (fun x : B => y₀ l + L x.1 l) ∈ evalCode p n B 1 := by
    intro l
    have hEq : (fun x : B => y₀ l + L x.1 l) =
        fun x : B => y₀ l + ∑ i : Fin n, (L (Pi.single i 1) l) * x.1 i := by
      ext x
      congr 1
      have hx : x.1 = ∑ i : Fin n, x.1 i • Pi.single i (1 : ZMod p) := by
        ext i₀
        rw [Finset.sum_apply, Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      conv_lhs => rw [hx]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hEq]
    exact affine_mem_evalCode B le_rfl (y₀ l) (fun i => L (Pi.single i 1) l)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨α, hα, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hα
    have hprod_mem : ∀ s : Finset (Fin j),
        (fun x : B => ∏ l ∈ s, (y₀ l + L x.1 l) ^ (α l)) ∈
          evalCode p n B (∑ l ∈ s, α l) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        change (1 : B → ZMod p) ∈ evalCode p n B 0
        exact one_mem_evalCode B 0
      | insert l s hl ih =>
        have hEq : (fun x : B => ∏ r ∈ insert l s, (y₀ r + L x.1 r) ^ (α r)) =
            (fun x : B => (y₀ l + L x.1 l)) ^ (α l) *
              (fun x : B => ∏ r ∈ s, (y₀ r + L x.1 r) ^ (α r)) := by
          ext x
          simp [Finset.prod_insert hl]
        rw [hEq, Finset.sum_insert hl]
        exact mul_mem_evalCode B (pow_mem_evalCode_of_one B (hlin_coord l) (α l)) ih
    have hfull := hprod_mem Finset.univ
    exact evalCode_mono B hα.2 hfull
  · exact Submodule.zero_mem _
  · intro q₁ q₂ _ _ h1 h2
    exact Submodule.add_mem _ h1 h2
  · intro c q' _ hq'
    exact Submodule.smul_mem _ c hq'

/-- Restriction of `evalCode p n A d` to a subset `B ⊆ A` is surjective onto `evalCode p n B d`. -/
lemma exists_ext_evalCode_of_subset {p n : ℕ} [Fact p.Prime]
    {B A : Finset (Fin n → ZMod p)} (hBA : B ⊆ A) {d : ℕ}
    {q : B → ZMod p} (hq : q ∈ evalCode p n B d) :
    ∃ qA ∈ evalCode p n A d, ∀ x : B, qA ⟨x.1, hBA x.2⟩ = q x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨α, hα, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hα
    exact ⟨evalRedMonom p n A α, evalRedMonom_mem_evalCode_of_le A α hα.2, fun _ => rfl⟩
  · exact ⟨0, Submodule.zero_mem _, fun _ => rfl⟩
  · intro q₁ q₂ _ _ h1 h2
    rcases h1 with ⟨qA₁, hqA₁, heq₁⟩
    rcases h2 with ⟨qA₂, hqA₂, heq₂⟩
    exact ⟨qA₁ + qA₂, Submodule.add_mem _ hqA₁ hqA₂, fun x => by
      simp [heq₁ x, heq₂ x]⟩
  · intro c q' _ hq'
    rcases hq' with ⟨qA, hqA, heq⟩
    exact ⟨c • qA, Submodule.smul_mem _ c hqA, fun x => by
      simp [heq x]⟩

/-- Orthogonal complement `V^perp <= (T -> F)` with respect to the standard dot product. -/
def codeOrth {F T : Type*} [Field F] [Fintype T] (V : Submodule F (T → F)) :
    Submodule F (T → F) where
  carrier := {f : T → F | ∀ g ∈ V, ∑ x : T, f x * g x = 0}
  add_mem' {f₁ f₂} h1 h2 g hg := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1 g hg, h2 g hg, add_zero]
  zero_mem' g _ := by simp
  smul_mem' c {f} hf g hg := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hf g hg, mul_zero]

lemma mem_codeOrth {F T : Type*} [Field F] [Fintype T] {V : Submodule F (T → F)} {f : T → F} :
    f ∈ codeOrth V ↔ ∀ g ∈ V, ∑ x : T, f x * g x = 0 := Iff.rfl

lemma codeOrth_anti {F T : Type*} [Field F] [Fintype T] {V W : Submodule F (T → F)} (h : V ≤ W) :
    codeOrth W ≤ codeOrth V := fun _ hf g hg => hf g (h hg)

/-- Exact dimension formula `finrank (codeOrth V) + finrank V = |T|`. -/
lemma finrank_codeOrth_add_finrank {F T : Type*} [Field F] [Fintype T]
    (V : Submodule F (T → F)) :
    Module.finrank F (codeOrth V) + Module.finrank F V = Fintype.card T := by
  classical
  let orthMap : (T → F) →ₗ[F] Module.Dual F V :=
    { toFun := fun f =>
        { toFun := fun g => ∑ x : T, f x * g.1 x
          map_add' := fun g₁ g₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c g => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_left_comm, ← Finset.mul_sum] }
      map_add' := fun f₁ f₂ => by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker orthMap = codeOrth V := by
    ext f
    rw [LinearMap.mem_ker, mem_codeOrth]
    constructor
    · intro h0 g hg
      have h1 := LinearMap.congr_fun h0 ⟨g, hg⟩
      exact h1
    · intro h0
      ext g
      exact h0 g.1 g.2
  have hsurj : Function.Surjective orthMap := by
    intro φ
    rcases Submodule.exists_isCompl V with ⟨V', hV'⟩
    let r : (T → F) →ₗ[F] V := V.projectionOnto V' hV'
    let ψ : Module.Dual F (T → F) := φ.comp r
    refine ⟨fun x => ψ (Pi.single x 1), ?_⟩
    ext g
    have hg : g.1 = ∑ x : T, g.1 x • (Pi.single x (1 : F) : T → F) := by
      ext y
      rw [Finset.sum_apply, Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [Pi.single_eq_of_ne (Ne.symm hxy)]
      · intro h; exact (h (Finset.mem_univ y)).elim
    have h1 : φ g = ψ g.1 := by
      change φ g = φ (r g.1)
      rw [Submodule.projectionOnto_apply_left hV' g]
    change ∑ x : T, ψ (Pi.single x 1) * g.1 x = φ g
    conv_rhs => rw [h1, hg, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hdim := LinearMap.finrank_range_add_finrank_ker orthMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fintype_fun_eq_card] at hdim
  omega

end EvalCodes

section ZeroSumContraction

/-- Split zero-sum indicator `prod_{l=1}^n (1 - (y_l + sum_{r=1}^{p-1} x_{r,l})^{p-1})`. -/
def zeroSumIndSplit (p n : ℕ) (x : Fin (p - 1) → (Fin n → ZMod p)) (y : Fin n → ZMod p) : ZMod p :=
  ∏ l : Fin n, (1 - (y l + ∑ r : Fin (p - 1), x r l) ^ (p - 1))

lemma zeroSumIndSplit_eq_ite {p n : ℕ} [Fact p.Prime]
    (x : Fin (p - 1) → (Fin n → ZMod p)) (y : Fin n → ZMod p) :
    zeroSumIndSplit p n x y = if (y + ∑ r : Fin (p - 1), x r = 0) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  unfold zeroSumIndSplit
  split_ifs with h0
  · refine Finset.prod_eq_one fun l _ => ?_
    have hl : y l + ∑ r : Fin (p - 1), x r l = 0 := by
      have h := congrFun h0 l
      simpa [Finset.sum_apply] using h
    rw [hl, zero_pow hp1, sub_zero]
  · have hex : ∃ l : Fin n, y l + ∑ r : Fin (p - 1), x r l ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h0
      ext l
      simpa [Finset.sum_apply] using hall l
    rcases hex with ⟨l, hl⟩
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [ZMod.pow_card_sub_one_eq_one hl, sub_self]

lemma zeroSumIndSplit_on_hollow {p n : ℕ} [Fact p.Prime]
    {A : Finset (Fin n → ZMod p)} (hA : IsHollowSet (Fin n → ZMod p) p A)
    (x : Fin (p - 1) → A) (y : A) :
    zeroSumIndSplit p n (fun r => (x r).1) y.1 =
      if (∀ r : Fin (p - 1), x r = y) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp_eq : p - 1 + 1 = p := by have := hp.two_le; omega
  rw [zeroSumIndSplit_eq_ite]
  have hiff : (y.1 + ∑ r : Fin (p - 1), (x r).1 = 0) ↔ ∀ r : Fin (p - 1), x r = y := by
    constructor
    · intro hsum r
      let f : Fin p → (Fin n → ZMod p) :=
        fun i => Fin.cons (α := fun _ => Fin n → ZMod p) y.1 (fun s => (x s).1) (i.cast hp_eq.symm)
      have hfA : ∀ i : Fin p, f i ∈ A := by
        intro i
        dsimp only [f]
        generalize i.cast hp_eq.symm = j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro s; simp
      have hfsum : ∑ i : Fin p, f i = 0 := by
        have h1 : ∑ i : Fin p, f i =
            ∑ i : Fin (p - 1 + 1),
              Fin.cons (α := fun _ => Fin n → ZMod p) y.1 (fun s => (x s).1) i := by
          exact Fintype.sum_equiv (finCongr hp_eq.symm) _ _ (fun _ => rfl)
        rw [h1, Fin.sum_univ_succ]
        simpa using hsum
      have hconst := hA f hfA hfsum
      have heq := hconst (r.succ.cast hp_eq) ((0 : Fin (p - 1 + 1)).cast hp_eq)
      apply Subtype.ext
      simpa [f] using heq
    · intro hall
      have hconst : ∑ r : Fin (p - 1), (x r).1 = (p - 1) • y.1 := by
        calc
          ∑ r : Fin (p - 1), (x r).1 = ∑ _r : Fin (p - 1), y.1 :=
            Finset.sum_congr rfl fun r _ => congrArg Subtype.val (hall r)
          _ = (p - 1) • y.1 := by simp
      rw [hconst]
      ext l
      simp only [Pi.add_apply, Pi.zero_apply, nsmul_eq_mul]
      calc
        y.1 l + ↑(p - 1) * y.1 l = (1 + ↑(p - 1)) * y.1 l := by ring
        _ = (↑(p - 1 + 1) : ZMod p) * y.1 l := by push_cast; ring
        _ = (↑p : ZMod p) * y.1 l := by rw [hp_eq]
        _ = 0 := by simp
  by_cases h : ∀ r : Fin (p - 1), x r = y
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hsum => h (hiff.mp hsum))]

/-- Product of monomials across `p - 1` input slots and `1` output slot. -/
def tensorMonom (p n : ℕ) (A : Finset (Fin n → ZMod p))
    (α : Fin (p - 1) → (Fin n → ℕ)) (β : Fin n → ℕ) :
    (Fin (p - 1) → A) → A → ZMod p :=
  fun x y => (∏ r : Fin (p - 1), evalRedMonom p n A (α r) (x r)) * evalRedMonom p n A β y

/-- Span of tensor monomials of total degree at most `D`. -/
def tensorEvalSpace (p n : ℕ) [Fact p.Prime] (A : Finset (Fin n → ZMod p)) (D : ℕ) :
    Submodule (ZMod p) ((Fin (p - 1) → A) → A → ZMod p) :=
  Submodule.span (ZMod p)
    { F | ∃ (α : Fin (p - 1) → (Fin n → ℕ)) (β : Fin n → ℕ),
        (∑ r : Fin (p - 1), expDeg (α r)) + expDeg β ≤ D ∧ F = tensorMonom p n A α β }

lemma tensorEvalSpace_mono {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    tensorEvalSpace p n A D₁ ≤ tensorEvalSpace p n A D₂ := by
  refine Submodule.span_mono ?_
  rintro F ⟨α, β, hdeg, rfl⟩
  exact ⟨α, β, hdeg.trans hD, rfl⟩

lemma one_mem_tensorEvalSpace {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p)) (D : ℕ) :
    (1 : (Fin (p - 1) → A) → A → ZMod p) ∈ tensorEvalSpace p n A D := by
  refine Submodule.subset_span ⟨fun _ _ => 0, fun _ => 0, by simp [expDeg], ?_⟩
  ext x y
  simp [tensorMonom, evalRedMonom]

lemma mul_mem_tensorEvalSpace {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {D₁ D₂ : ℕ} {F₁ F₂ : (Fin (p - 1) → A) → A → ZMod p}
    (h1 : F₁ ∈ tensorEvalSpace p n A D₁) (h2 : F₂ ∈ tensorEvalSpace p n A D₂) :
    F₁ * F₂ ∈ tensorEvalSpace p n A (D₁ + D₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h1
  · rintro _ ⟨α₁, β₁, hdeg₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h2
    · rintro _ ⟨α₂, β₂, hdeg₂, rfl⟩
      refine Submodule.subset_span
        ⟨fun r i => α₁ r i + α₂ r i, fun i => β₁ i + β₂ i, ?_, ?_⟩
      · have hsumα : ∑ r : Fin (p - 1), expDeg (fun i => α₁ r i + α₂ r i) =
            (∑ r : Fin (p - 1), expDeg (α₁ r)) + ∑ r : Fin (p - 1), expDeg (α₂ r) := by
          simp only [expDeg, Finset.sum_add_distrib]
        have hsumβ : expDeg (fun i => β₁ i + β₂ i) = expDeg β₁ + expDeg β₂ := by
          simp only [expDeg, Finset.sum_add_distrib]
        rw [hsumα, hsumβ]
        omega
      · ext x y
        simp only [Pi.mul_apply, tensorMonom, evalRedMonom, pow_add, Finset.prod_mul_distrib]
        ring
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

lemma pow_mem_tensorEvalSpace_of_one {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p))
    {F : (Fin (p - 1) → A) → A → ZMod p} (hF : F ∈ tensorEvalSpace p n A 1) (k : ℕ) :
    F ^ k ∈ tensorEvalSpace p n A k := by
  induction k with
  | zero => simpa using one_mem_tensorEvalSpace A 0
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_tensorEvalSpace A ih hF

lemma zeroSumIndSplit_mem_tensorEvalSpace {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) :
    (fun (x : Fin (p - 1) → A) (y : A) => zeroSumIndSplit p n (fun r => (x r).1) y.1) ∈
      tensorEvalSpace p n A (n * (p - 1)) := by
  classical
  have hfactor : ∀ l : Fin n,
      (fun (x : Fin (p - 1) → A) (y : A) =>
        1 - (y.1 l + ∑ r : Fin (p - 1), (x r).1 l) ^ (p - 1)) ∈
        tensorEvalSpace p n A (p - 1) := by
    intro l
    have hy_mem : (fun (_x : Fin (p - 1) → A) (y : A) => y.1 l) ∈ tensorEvalSpace p n A 1 := by
      refine Submodule.subset_span ⟨fun _ _ => 0, Pi.single l 1, ?_, ?_⟩
      · simp [expDeg]
      · ext x y
        simp only [tensorMonom, evalRedMonom, pow_zero, Finset.prod_const_one, one_mul]
        rw [Finset.prod_eq_single l]
        · simp
        · intro i _ hil; simp [Pi.single_eq_of_ne hil]
        · intro h; exact (h (Finset.mem_univ l)).elim
    have hx_mem : ∀ r : Fin (p - 1),
        (fun (x : Fin (p - 1) → A) (_y : A) => (x r).1 l) ∈ tensorEvalSpace p n A 1 := by
      intro r
      let α : Fin (p - 1) → (Fin n → ℕ) := fun s => if s = r then Pi.single l 1 else 0
      refine Submodule.subset_span ⟨α, fun _ => 0, ?_, ?_⟩
      · have hsum : ∑ s : Fin (p - 1), expDeg (α s) = 1 := by
          rw [Finset.sum_eq_single r]
          · simp [α, expDeg]
          · intro s _ hsr; simp [α, hsr, expDeg]
          · intro h; exact (h (Finset.mem_univ r)).elim
        rw [hsum]
        simp [expDeg]
      · ext x y
        simp only [tensorMonom, evalRedMonom, pow_zero, Finset.prod_const_one, mul_one]
        rw [Finset.prod_eq_single r]
        · simp only [α, ↓reduceIte]
          rw [Finset.prod_eq_single l]
          · simp
          · intro i _ hil; simp [Pi.single_eq_of_ne hil]
          · intro h; exact (h (Finset.mem_univ l)).elim
        · intro s _ hsr
          simp [α, hsr]
        · intro h; exact (h (Finset.mem_univ r)).elim
    have hlin : (fun (x : Fin (p - 1) → A) (y : A) =>
        y.1 l + ∑ r : Fin (p - 1), (x r).1 l) ∈ tensorEvalSpace p n A 1 := by
      have hEq : (fun (x : Fin (p - 1) → A) (y : A) => y.1 l + ∑ r : Fin (p - 1), (x r).1 l) =
          (fun _x y => y.1 l) + ∑ r : Fin (p - 1), (fun x _y => (x r).1 l) := by
        ext x y
        simp [Finset.sum_apply]
      rw [hEq]
      exact Submodule.add_mem _ hy_mem (Submodule.sum_mem _ fun r _ => hx_mem r)
    have hpow := pow_mem_tensorEvalSpace_of_one A hlin (p - 1)
    exact Submodule.sub_mem _ (one_mem_tensorEvalSpace A (p - 1)) hpow
  have hprod : ∀ s : Finset (Fin n),
      (fun (x : Fin (p - 1) → A) (y : A) =>
        ∏ l ∈ s, (1 - (y.1 l + ∑ r : Fin (p - 1), (x r).1 l) ^ (p - 1))) ∈
        tensorEvalSpace p n A (s.card * (p - 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
      exact one_mem_tensorEvalSpace A 0
    | insert l s hl ih =>
      have hEq : (fun (x : Fin (p - 1) → A) (y : A) =>
          ∏ r ∈ insert l s, (1 - (y.1 r + ∑ t : Fin (p - 1), (x t).1 r) ^ (p - 1))) =
          (fun x y => 1 - (y.1 l + ∑ t : Fin (p - 1), (x t).1 l) ^ (p - 1)) *
          (fun x y => ∏ r ∈ s, (1 - (y.1 r + ∑ t : Fin (p - 1), (x t).1 r) ^ (p - 1))) := by
        ext x y
        simp [Finset.prod_insert hl]
      rw [hEq, Finset.card_insert_of_notMem hl, Nat.succ_mul, Nat.add_comm]
      exact mul_mem_tensorEvalSpace A (hfactor l) ih
  simpa [zeroSumIndSplit] using hprod Finset.univ

/-- Contraction of a `(p - 1)`-input kernel `F` against `f : Fin (p - 1) -> (A -> ZMod p)`. -/
def contractKernel (p n : ℕ) (A : Finset (Fin n → ZMod p))
    (f : Fin (p - 1) → (A → ZMod p)) :
    ((Fin (p - 1) → A) → A → ZMod p) →ₗ[ZMod p] (A → ZMod p) where
  toFun F y := ∑ x : Fin (p - 1) → A, (∏ r : Fin (p - 1), f r (x r)) * F x y
  map_add' F₁ F₂ := by
    ext y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, ← Finset.mul_sum]

lemma contractKernel_zeroSumIndSplit {p n : ℕ} [Fact p.Prime]
    {A : Finset (Fin n → ZMod p)} (hA : IsHollowSet (Fin n → ZMod p) p A)
    (f : Fin (p - 1) → (A → ZMod p)) :
    contractKernel p n A f (fun x y => zeroSumIndSplit p n (fun r => (x r).1) y.1) =
      fun y => ∏ r : Fin (p - 1), f r y := by
  ext y
  change ∑ x : Fin (p - 1) → A,
    (∏ r : Fin (p - 1), f r (x r)) * zeroSumIndSplit p n (fun r => (x r).1) y.1 = _
  rw [Finset.sum_eq_single (fun _ : Fin (p - 1) => y)]
  · rw [zeroSumIndSplit_on_hollow hA]
    simp
  · intro x _ hne
    rw [zeroSumIndSplit_on_hollow hA]
    have hnot : ¬ ∀ r : Fin (p - 1), x r = y := fun h => hne (funext h)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma contractKernel_tensorMonom {p n : ℕ} (A : Finset (Fin n → ZMod p))
    (f : Fin (p - 1) → (A → ZMod p))
    (α : Fin (p - 1) → (Fin n → ℕ)) (β : Fin n → ℕ) :
    contractKernel p n A f (tensorMonom p n A α β) =
      (∏ r : Fin (p - 1), ∑ a : A, f r a * evalRedMonom p n A (α r) a) •
        evalRedMonom p n A β := by
  ext y
  change ∑ x : Fin (p - 1) → A,
    (∏ r : Fin (p - 1), f r (x r)) *
      ((∏ r : Fin (p - 1), evalRedMonom p n A (α r) (x r)) * evalRedMonom p n A β y) =
    (∏ r : Fin (p - 1), ∑ a : A, f r a * evalRedMonom p n A (α r) a) * evalRedMonom p n A β y
  have h1 : ∑ x : Fin (p - 1) → A,
      (∏ r : Fin (p - 1), f r (x r)) *
        ((∏ r : Fin (p - 1), evalRedMonom p n A (α r) (x r)) * evalRedMonom p n A β y) =
      (∑ x : Fin (p - 1) → A, ∏ r : Fin (p - 1), (f r (x r) * evalRedMonom p n A (α r) (x r))) *
        evalRedMonom p n A β y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  rw [h1]
  congr 1
  exact (Fintype.prod_sum (fun r a => f r a * evalRedMonom p n A (α r) a)).symm

/-- Case A of zero-sum contraction: if `D < (p - 1) * (d + 1)`, contracting against
`f_1, ..., f_{p-1} ∈ codeOrth (evalCode d)` annihilates all of `tensorEvalSpace D`. -/
lemma contractKernel_eq_zero_of_lt {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) {d D : ℕ} (hD : D < (p - 1) * (d + 1))
    {f : Fin (p - 1) → (A → ZMod p)}
    (hf : ∀ r, f r ∈ codeOrth (evalCode p n A d))
    {F : (Fin (p - 1) → A) → A → ZMod p} (hF : F ∈ tensorEvalSpace p n A D) :
    contractKernel p n A f F = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨α, β, hdeg, rfl⟩
    rw [contractKernel_tensorMonom]
    have hex : ∃ r : Fin (p - 1), expDeg (α r) ≤ d := by
      by_contra hall
      push Not at hall
      have hge : (p - 1) * (d + 1) ≤ ∑ r : Fin (p - 1), expDeg (α r) := by
        calc
          (p - 1) * (d + 1) = ∑ _r : Fin (p - 1), (d + 1) := by simp
          _ ≤ ∑ r : Fin (p - 1), expDeg (α r) := Finset.sum_le_sum fun r _ => hall r
      omega
    rcases hex with ⟨r₀, hr₀⟩
    have hzero : ∑ a : A, f r₀ a * evalRedMonom p n A (α r₀) a = 0 :=
      hf r₀ _ (evalRedMonom_mem_evalCode_of_le A (α r₀) hr₀)
    have hprod0 : ∏ r : Fin (p - 1), ∑ a : A, f r a * evalRedMonom p n A (α r) a = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) hzero
    rw [hprod0, zero_smul]
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro c a _ ha; rw [map_smul, ha, smul_zero]

/-- Case B of zero-sum contraction: if `(p - 1) * (d + 1) <= D`, contracting against
`f_1, ..., f_{p-1} ∈ codeOrth (evalCode d)` lands in `evalCode (D - (p - 1) * (d + 1))`. -/
lemma contractKernel_mem_evalCode_of_le {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) {d D : ℕ}
    {f : Fin (p - 1) → (A → ZMod p)}
    (hf : ∀ r, f r ∈ codeOrth (evalCode p n A d))
    {F : (Fin (p - 1) → A) → A → ZMod p} (hF : F ∈ tensorEvalSpace p n A D) :
    contractKernel p n A f F ∈ evalCode p n A (D - (p - 1) * (d + 1)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨α, β, hdeg, rfl⟩
    rw [contractKernel_tensorMonom]
    by_cases hex : ∃ r : Fin (p - 1), expDeg (α r) ≤ d
    · rcases hex with ⟨r₀, hr₀⟩
      have hzero : ∑ a : A, f r₀ a * evalRedMonom p n A (α r₀) a = 0 :=
        hf r₀ _ (evalRedMonom_mem_evalCode_of_le A (α r₀) hr₀)
      have hprod0 : ∏ r : Fin (p - 1), ∑ a : A, f r a * evalRedMonom p n A (α r) a = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) hzero
      rw [hprod0, zero_smul]
      exact Submodule.zero_mem _
    · push Not at hex
      have hge : (p - 1) * (d + 1) ≤ ∑ r : Fin (p - 1), expDeg (α r) := by
        calc
          (p - 1) * (d + 1) = ∑ _r : Fin (p - 1), (d + 1) := by simp
          _ ≤ ∑ r : Fin (p - 1), expDeg (α r) := Finset.sum_le_sum fun r _ => hex r
      refine Submodule.smul_mem _ _ (evalRedMonom_mem_evalCode_of_le A β ?_)
      omega
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Every element of `codePowPos V m` lies in the span of `(m + 1)`-fold coordinatewise
products of elements of `V`. -/
lemma codePowPos_le_span_prod {F T : Type*} [Field F] (V : Submodule F (T → F)) (m : ℕ) :
    codePowPos V m ≤
      Submodule.span F {g : T → F | ∃ f : Fin (m + 1) → (T → F),
        (∀ r, f r ∈ V) ∧ g = fun y => ∏ r : Fin (m + 1), f r y} := by
  induction m with
  | zero =>
    intro v hv
    refine Submodule.subset_span ⟨fun _ => v, fun _ => hv, ?_⟩
    ext y; simp
  | succ m ih =>
    change codeProd (codePowPos V m) V ≤ _
    unfold codeProd
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hu' := ih hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu'
    · rintro _ ⟨f, hf, rfl⟩
      refine Submodule.subset_span ⟨Fin.snoc f v, ?_, ?_⟩
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa using hv
        · intro i; simpa using hf i
      · ext y
        simp only [Pi.mul_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- **Polynomial orthogonality interpolation**: on any `p`-hollow subset `A ⊆ F_p^n`,
if `n <= d` then `C_d^perp = 0`. -/
lemma codeOrth_evalCode_eq_bot_of_ge {p n : ℕ} [Fact p.Prime]
    {A : Finset (Fin n → ZMod p)} (hA : IsHollowSet (Fin n → ZMod p) p A)
    {d : ℕ} (hd : n ≤ d) :
    codeOrth (evalCode p n A d) = ⊥ := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hlt : n * (p - 1) < (p - 1) * (d + 1) := by
    rw [Nat.mul_comm n (p - 1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp1
  have hzero := contractKernel_eq_zero_of_lt A hlt (f := fun _ => g) (fun _ => hg)
    (zeroSumIndSplit_mem_tensorEvalSpace A)
  rw [contractKernel_zeroSumIndSplit hA] at hzero
  ext y
  have hy : g y ^ (p - 1) = 0 := by
    have h1 := congrFun hzero y
    simpa using h1
  exact eq_zero_of_pow_eq_zero hy

/-- **Star-power inclusion `U = K^{*(p - 1)} <= C_{R_0}`**: for any `p`-hollow `A ⊆ F_p^n`
(`n >= 1`), the `(p - 1)`-st star power of `C_{D_p}^perp` lies in `C_{R_0}`. -/
lemma codePowPos_codeOrth_le_evalCode {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod p)} (hA : IsHollowSet (Fin n → ZMod p) p A) :
    codePowPos (codeOrth (evalCode p n A (Dp p n))) (p - 2) ≤
      evalCode p n A (hollowR0 p n) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hsub : n * (p - 1) - (p - 1) * (Dp p n + 1) = hollowR0 p n := by
    have heq := hollowR0_eq_sub hp hn
    omega
  refine (codePowPos_le_span_prod _ (p - 2)).trans ?_
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have hpeq : p - 2 + 1 = p - 1 := by omega
  let f' : Fin (p - 1) → (A → ZMod p) := fun r => f (r.cast hpeq.symm)
  have hf' : ∀ r, f' r ∈ codeOrth (evalCode p n A (Dp p n)) := fun r => hf _
  have hmem := contractKernel_mem_evalCode_of_le A hf' (zeroSumIndSplit_mem_tensorEvalSpace A)
  rw [contractKernel_zeroSumIndSplit hA, hsub] at hmem
  have hEq : (fun y => ∏ r : Fin (p - 2 + 1), f r y) = fun y => ∏ r : Fin (p - 1), f' r y := by
    ext y
    exact Fintype.prod_equiv (finCongr hpeq) _ _ (fun _ => rfl)
  rwa [hEq]

end ZeroSumContraction

section AffineInterpolation

/-- Pulling back a `p`-hollow set `B ⊆ F_p^n` along an injective affine map `u |-> x_0 + M u`
preserves `p`-hollowness. -/
lemma isHollowSet_affine_pullback {p n j : ℕ} [Fact p.Prime]
    {B : Finset (Fin n → ZMod p)} (hB : IsHollowSet (Fin n → ZMod p) p B)
    (x₀ : Fin n → ZMod p) (M : (Fin j → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (hM_inj : Function.Injective M) :
    IsHollowSet (Fin j → ZMod p) p
      (Finset.univ.filter (fun u : Fin j → ZMod p => x₀ + M u ∈ B)) := by
  intro f hf hsum r s
  have hgB : ∀ t : Fin p, x₀ + M (f t) ∈ B := fun t => (Finset.mem_filter.mp (hf t)).2
  have hgsum : ∑ t : Fin p, (x₀ + M (f t)) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← map_sum, hsum, map_zero, add_zero]
    ext l
    simp [nsmul_eq_mul]
  have hconst := hB (fun t => x₀ + M (f t)) hgB hgsum r s
  exact hM_inj (add_left_cancel hconst)

/-- **Affine-dimension interpolation**: if a `p`-hollow set `B ⊆ F_p^n` lies in a `j`-dimensional
affine subspace `x_0 + range(M)`, then `codeOrth (evalCode p n B j) = ⊥`. -/
lemma codeOrth_eq_bot_of_affine_subspace {p n j : ℕ} [Fact p.Prime]
    {B : Finset (Fin n → ZMod p)} (hB : IsHollowSet (Fin n → ZMod p) p B)
    (x₀ : Fin n → ZMod p) (M : (Fin j → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (hM_inj : Function.Injective M)
    (hsub : ∀ x ∈ B, ∃ u : Fin j → ZMod p, x = x₀ + M u) :
    codeOrth (evalCode p n B j) = ⊥ := by
  classical
  let B' : Finset (Fin j → ZMod p) := Finset.univ.filter (fun u => x₀ + M u ∈ B)
  have hB'_hollow : IsHollowSet (Fin j → ZMod p) p B' :=
    isHollowSet_affine_pullback hB x₀ M hM_inj
  -- Construct a linear left inverse `L` of `M` via projection onto `range M`.
  rcases Submodule.exists_isCompl (LinearMap.range M) with ⟨W, hW⟩
  let proj : (Fin n → ZMod p) →ₗ[ZMod p] LinearMap.range M :=
    (LinearMap.range M).projectionOnto W hW
  let eM : (Fin j → ZMod p) ≃ₗ[ZMod p] LinearMap.range M := LinearEquiv.ofInjective M hM_inj
  let L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin j → ZMod p) := eM.symm.toLinearMap.comp proj
  have hLM : ∀ u : Fin j → ZMod p, L (M u) = u := by
    intro u
    change eM.symm (proj (M u)) = u
    have hproj : proj (M u) = ⟨M u, ⟨u, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨M u, ⟨u, rfl⟩⟩
    rw [hproj]
    exact eM.symm_apply_apply u
  have hmap : ∀ x ∈ B, (-L x₀) + L x ∈ B' := by
    intro x hx
    rcases hsub x hx with ⟨u, rfl⟩
    have hEq : (-L x₀) + L (x₀ + M u) = u := by
      rw [map_add, hLM u]
      abel
    rw [hEq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩
  let eB : B' ≃ B :=
    { toFun := fun u => ⟨x₀ + M u.1, (Finset.mem_filter.mp u.2).2⟩
      invFun := fun x => ⟨(-L x₀) + L x.1, hmap x.1 x.2⟩
      left_inv := fun u => by
        apply Subtype.ext
        change (-L x₀) + L (x₀ + M u.1) = u.1
        rw [map_add, hLM u.1]
        abel
      right_inv := fun x => by
        apply Subtype.ext
        rcases hsub x.1 x.2 with ⟨u, hu⟩
        change x₀ + M ((-L x₀) + L x.1) = x.1
        rw [hu, map_add L, hLM u]
        have : (-L x₀) + (L x₀ + u) = u := by abel
        rw [this] }
  rw [Submodule.eq_bot_iff]
  intro f hf
  let f' : B' → ZMod p := fun u => f (eB u)
  have hf'_orth : f' ∈ codeOrth (evalCode p j B' j) := by
    intro q hq
    let qB : B → ZMod p := fun x => q (eB.symm x)
    have hqB : qB ∈ evalCode p n B j :=
      comp_affine_mem_evalCode B B' (-L x₀) L hmap hq
    have hsum : ∑ u : B', f' u * q u = ∑ x : B, f x * qB x := by
      refine Fintype.sum_equiv eB _ _ fun u => ?_
      simp [f', qB]
    rw [hsum]
    exact hf qB hqB
  rw [codeOrth_evalCode_eq_bot_of_ge hB'_hollow le_rfl, Submodule.mem_bot] at hf'_orth
  ext x
  have hx := congrFun hf'_orth (eB.symm x)
  simpa [f'] using hx

/-- If `B ⊆ F_p^n` is `p`-hollow and `codeOrth (evalCode p n B θ) ≠ ⊥`, then `B` contains
`θ + 2` affinely independent points `y : Fin (θ + 2) → B`. -/
lemma exists_affIndep_of_codeOrth_ne_bot {p n θ : ℕ} [Fact p.Prime]
    {B : Finset (Fin n → ZMod p)} (hB : IsHollowSet (Fin n → ZMod p) p B)
    (hne : codeOrth (evalCode p n B θ) ≠ ⊥) :
    ∃ y : Fin (θ + 2) → B,
      LinearIndependent (ZMod p) (fun s : Fin (θ + 1) => (y s.succ).1 - (y 0).1) := by
  classical
  have hBne : B.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    rw [Submodule.eq_bot_iff]
    intro f _
    ext x
    subst hempty
    exact (Finset.notMem_empty _ x.2).elim
  rcases hBne with ⟨y₀, hy₀⟩
  suffices h : ∀ m ≤ θ + 1, ∃ y : Fin (m + 1) → B,
      LinearIndependent (ZMod p) (fun s : Fin m => (y s.succ).1 - (y 0).1) by
    exact h (θ + 1) le_rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun _ => ⟨y₀, hy₀⟩, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g _ s
    exact Fin.elim0 s
  | succ m ih =>
    rcases ih (by omega) with ⟨y, hli⟩
    let v : Fin m → (Fin n → ZMod p) := fun s => (y s.succ).1 - (y 0).1
    let M : (Fin m → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
      { toFun := fun c => ∑ s : Fin m, c s • v s
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
    have hM_inj : Function.Injective M := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      ext s
      exact Fintype.linearIndependent_iff.mp hli c (LinearMap.mem_ker.mp hc) s
    have hnot_sub : ¬ ∀ x ∈ B, ∃ u : Fin m → ZMod p, x = (y 0).1 + M u := by
      intro hsub
      have hbot := codeOrth_eq_bot_of_affine_subspace hB (y 0).1 M hM_inj hsub
      have hle : codeOrth (evalCode p n B θ) ≤ codeOrth (evalCode p n B m) :=
        codeOrth_anti (evalCode_mono B (by omega))
      rw [hbot, le_bot_iff] at hle
      exact hne hle
    push Not at hnot_sub
    rcases hnot_sub with ⟨x_new, hx_new, hnot_mem⟩
    let xNew : B := ⟨x_new, hx_new⟩
    let y' : Fin (m + 2) → B := Fin.snoc (α := fun _ => B) y xNew
    have hy'0 : y' 0 = y 0 := by
      change Fin.snoc (α := fun _ => B) y xNew (0 : Fin (m + 1)).castSucc = y 0
      simp
    refine ⟨y', ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ s : Fin (m + 1), c s • ((y' s.succ).1 - (y' 0).1) =
        (∑ s : Fin m, c s.castSucc • v s) + c (Fin.last m) • (x_new - (y 0).1) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        have hs : y' s.castSucc.succ = y s.succ := by
          have h1 : s.castSucc.succ = s.succ.castSucc := rfl
          rw [h1]
          simp only [y', Fin.snoc_castSucc]
        rw [hs, hy'0]
      · have hl : y' (Fin.last m).succ = xNew := by
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [h1]
          simp [y']
        rw [hl, hy'0]
    rw [hsplit] at hc
    have hclast : c (Fin.last m) = 0 := by
      by_contra hne_last
      let u : Fin m → ZMod p := fun s => -(c (Fin.last m))⁻¹ * c s.castSucc
      apply hnot_mem u
      have h1 : c (Fin.last m) • (x_new - (y 0).1) = -(∑ s : Fin m, c s.castSucc • v s) :=
        eq_neg_of_add_eq_zero_right hc
      have h2 : x_new - (y 0).1 = M u := by
        calc
          x_new - (y 0).1 = (c (Fin.last m))⁻¹ • (c (Fin.last m) • (x_new - (y 0).1)) := by
            rw [inv_smul_smul₀ hne_last]
          _ = (c (Fin.last m))⁻¹ • (-(∑ s : Fin m, c s.castSucc • v s)) := by rw [h1]
          _ = ∑ s : Fin m, (-(c (Fin.last m))⁻¹ * c s.castSucc) • v s := by
            rw [smul_neg, ← neg_smul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
          _ = M u := rfl
      rw [← h2]
      abel
    rw [hclast, zero_smul, add_zero] at hc
    have hrest := Fintype.linearIndependent_iff.mp hli (fun s : Fin m => c s.castSucc) hc
    intro s
    refine Fin.lastCases ?_ ?_ s
    · exact hclast
    · intro i; exact hrest i

/-- Given `k + 1` affinely independent points `y : Fin (k + 1) -> A`, there exist degree-1
affine separating functions `L : Fin (k + 1) -> (A -> ZMod p)` in `evalCode p n A 1` with
`L t (y s) = delta_{s, t}`. -/
lemma exists_affine_separators {p n k : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (y : Fin (k + 1) → A)
    (hli : LinearIndependent (ZMod p) (fun s : Fin k => (y s.succ).1 - (y 0).1)) :
    ∃ L : Fin (k + 1) → (A → ZMod p),
      (∀ t, L t ∈ evalCode p n A 1) ∧
      (∀ t s : Fin (k + 1), L t (y s) = if s = t then 1 else 0) := by
  classical
  let v : Fin k → (Fin n → ZMod p) := fun s => (y s.succ).1 - (y 0).1
  let S : Submodule (ZMod p) (Fin n → ZMod p) := Submodule.span (ZMod p) (Set.range v)
  let b : Module.Basis (Fin k) (ZMod p) S := Module.Basis.span hli
  rcases Submodule.exists_isCompl S with ⟨S', hS'⟩
  let proj : (Fin n → ZMod p) →ₗ[ZMod p] S := S.projectionOnto S' hS'
  let α : Fin k → Module.Dual (ZMod p) (Fin n → ZMod p) := fun s => (b.coord s).comp proj
  have hα_v : ∀ s r : Fin k, α s (v r) = if r = s then 1 else 0 := by
    intro s r
    have hvr_mem : v r ∈ S := Submodule.subset_span ⟨r, rfl⟩
    change (b.coord s) (proj (v r)) = _
    have hproj : proj (v r) = ⟨v r, hvr_mem⟩ :=
      Submodule.projectionOnto_apply_left hS' ⟨v r, hvr_mem⟩
    rw [hproj]
    have hbr : (⟨v r, hvr_mem⟩ : S) = b r := (Module.Basis.span_apply hli r).symm
    rw [hbr, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let Lsucc : Fin k → (A → ZMod p) := fun s x => α s (x.1 - (y 0).1)
  have hLsucc_mem : ∀ s : Fin k, Lsucc s ∈ evalCode p n A 1 := by
    intro s
    have hEq : Lsucc s =
        fun x : A => (-α s (y 0).1) + ∑ i : Fin n, α s (Pi.single i 1) * x.1 i := by
      ext x
      have hx : x.1 = ∑ i : Fin n, x.1 i • Pi.single i (1 : ZMod p) := by
        ext i₀
        rw [Finset.sum_apply, Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      change α s (x.1 - (y 0).1) = _
      rw [map_sub, sub_eq_neg_add]
      congr 1
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hEq]
    exact affine_mem_evalCode A le_rfl (-α s (y 0).1) (fun i => α s (Pi.single i 1))
  let Lzero : A → ZMod p := 1 - ∑ s : Fin k, Lsucc s
  have hLzero_mem : Lzero ∈ evalCode p n A 1 :=
    Submodule.sub_mem _ (one_mem_evalCode A 1) (Submodule.sum_mem _ fun s _ => hLsucc_mem s)
  let L : Fin (k + 1) → (A → ZMod p) := Fin.cases Lzero Lsucc
  refine ⟨L, ?_, ?_⟩
  · intro t
    refine Fin.cases hLzero_mem hLsucc_mem t
  · intro t s
    refine Fin.cases ?_ ?_ t
    · refine Fin.cases ?_ ?_ s
      · simp only [L, Fin.cases_zero, ↓reduceIte, Lzero, Pi.sub_apply, Pi.one_apply,
          Finset.sum_apply, Lsucc, sub_self, map_zero, Finset.sum_const_zero, sub_zero]
      · intro r
        have hne : r.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero r
        simp only [L, Fin.cases_zero, ite_eq_right hne, Lzero, Pi.sub_apply, Pi.one_apply,
          Finset.sum_apply]
        have hsum : ∑ i : Fin k, Lsucc i (y r.succ) = 1 := by
          rw [Finset.sum_eq_single r]
          · change α r (v r) = 1
            rw [hα_v r r]; simp
          · intro i _ hir
            change α i (v r) = 0
            rw [hα_v i r, ite_eq_right (Ne.symm hir)]
          · intro h; exact (h (Finset.mem_univ r)).elim
        rw [hsum, sub_self]
    · intro t'
      refine Fin.cases ?_ ?_ s
      · have hne : (0 : Fin (k + 1)) ≠ t'.succ := (Fin.succ_ne_zero t').symm
        simp only [L, Fin.cases_succ, ite_eq_right hne, Lsucc, sub_self, map_zero]
      · intro r
        simp only [L, Fin.cases_succ, Fin.succ_inj]
        exact hα_v t' r

end AffineInterpolation

section HollowMain

/-- Helper: if every vector of `V <= (A -> F)` vanishes outside `T : Finset A`, then every
vector of `codePowPos V m` also vanishes outside `T`. -/
lemma codePowPos_vanish_outside {F A : Type*} [Field F]
    {V : Submodule F (A → F)} {T : Finset A}
    (hV : ∀ f ∈ V, ∀ x ∉ T, f x = 0) (m : ℕ) :
    ∀ g ∈ codePowPos V m, ∀ x ∉ T, g x = 0 := by
  induction m with
  | zero => exact hV
  | succ m ih =>
    intro g hg x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      simp [ih u hu x hx]
    · rfl
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha]

/-- Helper: coordinatewise restriction `res : (A -> F) -> (T -> F)` commutes with `codePowPos`. -/
lemma map_res_codePowPos {F A : Type*} [Field F] (T : Finset A) (V : Submodule F (A → F)) (m : ℕ) :
    let res : (A → F) →ₗ[F] (T → F) :=
      { toFun := fun f x => f x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    (codePowPos V m).map res = codePowPos (V.map res) m := by
  intro res
  induction m with
  | zero => rfl
  | succ m ih =>
    change (codeProd (codePowPos V m) V).map res = codeProd (codePowPos (V.map res) m) (V.map res)
    rw [← ih]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      unfold codeProd
      rw [Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change res (u * v) ∈ codeProd ((codePowPos V m).map res) (V.map res)
      have hmul : res (u * v) = res u * res v := rfl
      rw [hmul]
      exact mul_mem_codeProd ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    · unfold codeProd
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u * v, mul_mem_codeProd hu hv, rfl⟩

/-- Every nonzero vector orthogonal to degree-1 evaluation functions `evalCode p n A 1` has
support of cardinality at least `3`. -/
lemma card_ge_three_of_nonzero_mem_codeOrth_one {p n : ℕ} [Fact p.Prime]
    {A : Finset (Fin n → ZMod p)} {f : A → ZMod p}
    (hf : f ∈ codeOrth (evalCode p n A 1)) (hf_ne : f ≠ 0)
    {S : Finset A} (hsupp : ∀ x ∉ S, f x = 0) :
    3 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ 2 := by omega
  have hsum_eq : ∀ g : A → ZMod p, ∑ x : A, f x * g x = ∑ x ∈ S, f x * g x := fun g => by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro x _ hxnot
    rw [hsupp x hxnot, zero_mul]
  have hsum1 : ∑ x ∈ S, f x = 0 := by
    have h0 := hf 1 (one_mem_evalCode A 1)
    rw [hsum_eq] at h0
    simpa using h0
  rcases Nat.le_succ_iff.mp hle with hle1 | hcard2
  · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
    · have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      apply hf_ne
      ext x
      exact hsupp x (by simp [hempty])
    · rcases Finset.card_eq_one.mp hcard1 with ⟨x₀, rfl⟩
      rw [Finset.sum_singleton] at hsum1
      apply hf_ne
      ext x
      by_cases hx : x = x₀
      · subst hx; exact hsum1
      · exact hsupp x (by simp [hx])
  · rcases Finset.card_eq_two.mp hcard2 with ⟨x₀, x₁, hne, rfl⟩
    rw [Finset.sum_pair hne] at hsum1
    have hfx₀_ne : f x₀ ≠ 0 := by
      intro h0
      have hfx₁ : f x₁ = 0 := by simpa [h0] using hsum1
      apply hf_ne
      ext x
      by_cases hx0 : x = x₀
      · subst hx0; exact h0
      · by_cases hx1 : x = x₁
        · subst hx1; exact hfx₁
        · exact hsupp x (by simp [hx0, hx1])
    have hex_coord : ∃ l : Fin n, x₀.1 l ≠ x₁.1 l := by
      by_contra hall
      push Not at hall
      exact hne (Subtype.ext (funext hall))
    rcases hex_coord with ⟨l, hl⟩
    have hcoord := hf (fun x : A => x.1 l) (coord_mem_evalCode A le_rfl l)
    rw [hsum_eq, Finset.sum_pair hne] at hcoord
    have hfx₁ : f x₁ = -f x₀ := eq_neg_of_add_eq_zero_right hsum1
    rw [hfx₁] at hcoord
    have hfac : f x₀ * (x₀.1 l - x₁.1 l) = 0 := by
      calc
        f x₀ * (x₀.1 l - x₁.1 l) = f x₀ * x₀.1 l + -f x₀ * x₁.1 l := by ring
        _ = 0 := hcoord
    exact (mul_eq_zero.mp hfac).elim hfx₀_ne (sub_ne_zero.mpr hl)

/-- **Theorem 3 (`thm:hollow`), main product-code inequality (`eq:hollow`)**:
For every prime `p >= 2`, `n >= 1`, and `p`-hollow subset `A ⊆ F_p^n`,
`|A| <= b + floor((c + (p - 2) * H) / (p - 1))`, where `b = b_p(n)`, `c = M_p(n, R_0)`,
and `H = min(c, floor(M_p(n, R_0 + 1) / (theta + 2)))`. -/
theorem hollow_card_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod p)} (hA : IsHollowSet (Fin n → ZMod p) p A) :
    A.card ≤ bp p n + (MCount p n (hollowR0 p n) + (p - 2) * hollowH p n) / (p - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  set K : Submodule (ZMod p) (A → ZMod p) := codeOrth (evalCode p n A (Dp p n))
  set k : ℕ := Module.finrank (ZMod p) K
  set U : Submodule (ZMod p) (A → ZMod p) := codePowPos K (p - 2)
  set c : ℕ := MCount p n (hollowR0 p n)
  have hdim_K : k + Module.finrank (ZMod p) (evalCode p n A (Dp p n)) = A.card := by
    simpa [K, k] using finrank_codeOrth_add_finrank (evalCode p n A (Dp p n))
  have hle_b : Module.finrank (ZMod p) (evalCode p n A (Dp p n)) ≤ bp p n :=
    finrank_evalCode_le A (Dp p n)
  have hA_le_bk : A.card ≤ bp p n + k := by omega
  by_cases hk0 : k = 0
  · exact hA_le_bk.trans (by rw [hk0, add_zero]; exact Nat.le_add_right _ _)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  -- Restrict `K` and `U` to the support `T` of `K`.
  let T : Finset A := Finset.univ.filter (fun x : A => ∃ f ∈ K, f x ≠ 0)
  have hT_ne : T.Nonempty := by
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have : k = 0 := by simp [k, hbot]
      omega
    rw [Submodule.ne_bot_iff] at hK_ne
    rcases hK_ne with ⟨f, hfK, hf_ne⟩
    have hex : ∃ x : A, f x ≠ 0 := by
      by_contra hall; push Not at hall; exact hf_ne (funext hall)
    rcases hex with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hfK, hx⟩⟩
  have : Nonempty T := hT_ne.coe_sort
  have hK_vanish : ∀ f ∈ K, ∀ x ∉ T, f x = 0 := fun f hf x hx => by
    by_contra hne
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hne⟩)
  have hU_vanish : ∀ g ∈ U, ∀ x ∉ T, g x = 0 := codePowPos_vanish_outside hK_vanish (p - 2)
  let res : (A → ZMod p) →ₗ[ZMod p] (T → ZMod p) :=
    { toFun := fun f x => f x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ext0 : (T → ZMod p) →ₗ[ZMod p] (A → ZMod p) :=
    { toFun := fun g x => if hx : x ∈ T then g ⟨x, hx⟩ else 0
      map_add' := fun g₁ g₂ => by ext x; dsimp; split_ifs <;> simp
      map_smul' := fun r g => by ext x; dsimp; split_ifs <;> simp }
  have hext0_res : ∀ f : A → ZMod p, (∀ x ∉ T, f x = 0) → ext0 (res f) = f := by
    intro f hf
    ext x
    dsimp [ext0, res]
    split_ifs with hx
    · rfl
    · exact (hf x hx).symm
  let KT : Submodule (ZMod p) (T → ZMod p) := K.map res
  let UT : Submodule (ZMod p) (T → ZMod p) := U.map res
  have hUT_eq : UT = codePowPos KT (p - 2) := map_res_codePowPos T K (p - 2)
  have hKT_full : HasFullSupport KT := by
    intro x
    rcases (Finset.mem_filter.mp x.2).2 with ⟨f, hfK, hfx⟩
    exact ⟨res f, ⟨f, hfK, rfl⟩, hfx⟩
  have hUT_full : HasFullSupport UT := by
    rw [hUT_eq]
    exact hasFullSupport_codePowPos hKT_full (p - 2)
  have hKT_dim : Module.finrank (ZMod p) KT = k := by
    have hinj : Set.InjOn res (K : Set (A → ZMod p)) := fun f₁ h1 f₂ h2 hEq => by
      rw [← hext0_res f₁ (hK_vanish f₁ h1), ← hext0_res f₂ (hK_vanish f₂ h2), hEq]
    have hrg : LinearMap.range (res.domRestrict K) = KT := by ext v; simp [KT]
    have heq := (LinearEquiv.ofInjective (res.domRestrict K) (fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 hxy))).finrank_eq
    rw [hrg] at heq
    exact heq.symm
  have hUT_dim : Module.finrank (ZMod p) UT = Module.finrank (ZMod p) U := by
    have hinj : Set.InjOn res (U : Set (A → ZMod p)) := fun g₁ h1 g₂ h2 hEq => by
      rw [← hext0_res g₁ (hU_vanish g₁ h1), ← hext0_res g₂ (hU_vanish g₂ h2), hEq]
    have hrg : LinearMap.range (res.domRestrict U) = UT := by ext v; simp [UT]
    have heq := (LinearEquiv.ofInjective (res.domRestrict U) (fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 hxy))).finrank_eq
    rw [hrg] at heq
    exact heq.symm
  have hU_le_C : U ≤ evalCode p n A (hollowR0 p n) := codePowPos_codeOrth_le_evalCode hn hA
  have hUT_le_c : Module.finrank (ZMod p) UT ≤ c := by
    rw [hUT_dim]
    exact (Submodule.finrank_mono hU_le_C).trans (finrank_evalCode_le A (hollowR0 p n))
  -- Apply iterated Mirandola-Zemor Code Kneser inequality to `KT` at `m = p - 2`.
  have hkneser := iterated_code_kneser KT hKT_full (p - 2)
  rw [← hUT_eq, hKT_dim, show p - 2 + 1 = p - 1 by omega] at hkneser
  rcases exists_splitting_eq_splitNum UT with ⟨P, hPsplit, hPcard⟩
  have hP_le_c : P.card ≤ c := by
    rw [hPcard]
    exact (splitNum_le_finrank hUT_full).trans hUT_le_c
  -- Bound `(theta + 2) * P.card <= MCount p n (hollowR0 p n + 1)` via affine interpolation on each part.
  have hpart_aff : ∀ B ∈ P, ∃ y : Fin (hollowTheta p n + 2) → T,
      (∀ t, y t ∈ B) ∧
      LinearIndependent (ZMod p) (fun s : Fin (hollowTheta p n + 1) => (y s.succ).1.1 - (y 0).1.1) := by
    intro B hBP
    let BA : Finset (Fin n → ZMod p) := B.image (fun x : T => x.1.1)
    have hBA_sub : BA ⊆ A := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      exact x.1.2
    have hBA_hollow : IsHollowSet (Fin n → ZMod p) p BA := fun f hf hsum =>
      hA f (fun r => hBA_sub (hf r)) hsum
    -- Build a nonzero vector in `codeOrth (evalCode p n BA (hollowTheta p n))`.
    rcases hPsplit.1 B hBP with ⟨x₀, hx₀B⟩
    rcases (Finset.mem_filter.mp x₀.2).2 with ⟨f₀, hf₀K, hf₀x₀⟩
    rcases hUT_full x₀ with ⟨g₀, hg₀UT, hg₀x₀⟩
    have hmg_UT : maskVec B g₀ ∈ UT := hPsplit.2.2.2 B hBP g₀ hg₀UT
    rcases hmg_UT with ⟨gU, hgU, hres_gU⟩
    have hfg_supp : ∀ x : A, (∀ y ∈ B, y.1 ≠ x) → (f₀ * gU) x = 0 := by
      intro x hnot
      by_cases hxT : x ∈ T
      · have hxnotB : (⟨x, hxT⟩ : T) ∉ B := fun hxB => hnot ⟨x, hxT⟩ hxB rfl
        have hg0 : gU x = 0 := by
          have h1 := congrFun hres_gU ⟨x, hxT⟩
          simpa [res, maskVec, hxnotB] using h1
        simp [hg0]
      · simp [hK_vanish f₀ hf₀K x hxT]
    have hBA_orth_ne : codeOrth (evalCode p n BA (hollowTheta p n)) ≠ ⊥ := by
      let fgB : BA → ZMod p := fun a => (f₀ * gU) ⟨a.1, hBA_sub a.2⟩
      have hfgB_orth : fgB ∈ codeOrth (evalCode p n BA (hollowTheta p n)) := by
        intro q hq
        rcases exists_ext_evalCode_of_subset hBA_sub hq with ⟨qA, hqA, hqA_eq⟩
        have hgq_mem : gU * qA ∈ evalCode p n A (Dp p n) := by
          rw [← hollowR0_add_hollowTheta hp hn]
          exact mul_mem_evalCode A (hU_le_C hgU) hqA
        have hsum0 : ∑ x : A, f₀ x * (gU * qA) x = 0 := hf₀K _ hgq_mem
        have hsum_eq : ∑ a : BA, fgB a * q a = ∑ x : A, f₀ x * (gU * qA) x := by
          let emb : BA ↪ A := ⟨fun a => ⟨a.1, hBA_sub a.2⟩, fun a₁ a₂ h => Subtype.ext (Subtype.mk.inj h)⟩
          have h1 : ∑ a : BA, fgB a * q a =
              ∑ x ∈ Finset.univ.map emb, (f₀ * gU) x * qA x := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun a _ => ?_
            change (f₀ * gU) ⟨a.1, hBA_sub a.2⟩ * q a = (f₀ * gU) ⟨a.1, hBA_sub a.2⟩ * qA ⟨a.1, hBA_sub a.2⟩
            rw [hqA_eq a]
          have h2 : ∑ x : A, f₀ x * (gU * qA) x = ∑ x : A, (f₀ * gU) x * qA x :=
            Finset.sum_congr rfl fun x _ => by simp [Pi.mul_apply, mul_assoc]
          rw [h1, h2]
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot => ?_
          have hnotB : ∀ y ∈ B, y.1 ≠ x := by
            intro y hyB hyx
            apply hxnot
            rw [Finset.mem_map]
            have hxBA : x.1 ∈ BA := Finset.mem_image.mpr ⟨y, hyB, congrArg Subtype.val hyx⟩
            exact ⟨⟨x.1, hxBA⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          rw [hfg_supp x hnotB, zero_mul]
        rw [hsum_eq, hsum0]
      have hfgB_ne : fgB ≠ 0 := by
        intro h0
        have hx₀BA : x₀.1.1 ∈ BA := Finset.mem_image.mpr ⟨x₀, hx₀B, rfl⟩
        have h1 := congrFun h0 ⟨x₀.1.1, hx₀BA⟩
        have hgU_x₀ : gU x₀.1 = g₀ x₀ := by
          have h2 := congrFun hres_gU x₀
          simpa [res, maskVec, hx₀B] using h2
        have hval : fgB ⟨x₀.1.1, hx₀BA⟩ = f₀ x₀.1 * g₀ x₀ := by
          change f₀ x₀.1 * gU x₀.1 = _
          rw [hgU_x₀]
        rw [hval] at h1
        exact mul_ne_zero hf₀x₀ hg₀x₀ h1
      rw [Submodule.ne_bot_iff]
      exact ⟨fgB, hfgB_orth, hfgB_ne⟩
    rcases exists_affIndep_of_codeOrth_ne_bot hBA_hollow hBA_orth_ne with ⟨yBA, hliBA⟩
    have hexT : ∀ t : Fin (hollowTheta p n + 2), ∃ x : T, x ∈ B ∧ x.1.1 = (yBA t).1 := by
      intro t
      rcases Finset.mem_image.mp (yBA t).2 with ⟨x, hxB, hxEq⟩
      exact ⟨x, hxB, hxEq⟩
    let yT : Fin (hollowTheta p n + 2) → T := fun t => Classical.choose (hexT t)
    refine ⟨yT, fun t => (Classical.choose_spec (hexT t)).1, ?_⟩
    have hEq_diff : (fun s : Fin (hollowTheta p n + 1) => (yT s.succ).1.1 - (yT 0).1.1) =
        (fun s : Fin (hollowTheta p n + 1) => (yBA s.succ).1 - (yBA 0).1) := by
      funext s
      rw [(Classical.choose_spec (hexT s.succ)).2, (Classical.choose_spec (hexT 0)).2]
    rwa [hEq_diff]
  -- Assemble `(theta + 2) * P.card` linearly independent vectors in `evalCode p n A (R_0 + 1)`.
  have hmul_le : P.card * (hollowTheta p n + 2) ≤ MCount p n (hollowR0 p n + 1) := by
    let yPart : P → Fin (hollowTheta p n + 2) → T := fun B => Classical.choose (hpart_aff B.1 B.2)
    have hyPart_mem : ∀ (B : P) (t : Fin (hollowTheta p n + 2)), yPart B t ∈ B.1 :=
      fun B => (Classical.choose_spec (hpart_aff B.1 B.2)).1
    have hyPart_li : ∀ B : P, LinearIndependent (ZMod p)
        (fun s : Fin (hollowTheta p n + 1) => (yPart B s.succ).1.1 - (yPart B 0).1.1) :=
      fun B => (Classical.choose_spec (hpart_aff B.1 B.2)).2
    have hsep : ∀ B : P, ∃ L : Fin (hollowTheta p n + 2) → (A → ZMod p),
        (∀ t, L t ∈ evalCode p n A 1) ∧
        (∀ t s, L t (yPart B s).1 = if s = t then 1 else 0) :=
      fun B => exists_affine_separators A (fun t => (yPart B t).1) (hyPart_li B)
    let LPart : P → Fin (hollowTheta p n + 2) → (A → ZMod p) := fun B => Classical.choose (hsep B)
    have hLPart_mem : ∀ B t, LPart B t ∈ evalCode p n A 1 :=
      fun B => (Classical.choose_spec (hsep B)).1
    have hLPart_eval : ∀ B t s, LPart B t (yPart B s).1 = if s = t then 1 else 0 :=
      fun B => (Classical.choose_spec (hsep B)).2
    have hex_u : ∀ (B : P) (t : Fin (hollowTheta p n + 2)),
        ∃ u ∈ U, u (yPart B t).1 ≠ 0 ∧ ∀ x : T, x ∉ B.1 → u x.1 = 0 := by
      intro B t
      rcases hUT_full (yPart B t) with ⟨g, hgUT, hgy⟩
      have hmg : maskVec B.1 g ∈ UT := hPsplit.2.2.2 B.1 B.2 g hgUT
      rcases hmg with ⟨u, huU, hresu⟩
      refine ⟨u, huU, ?_, fun x hxnot => ?_⟩
      · have h1 := congrFun hresu (yPart B t)
        have h2 : u (yPart B t).1 = g (yPart B t) := by
          simpa [res, maskVec, hyPart_mem B t] using h1
        rw [h2]
        exact hgy
      · have h1 := congrFun hresu x
        simpa [res, maskVec, hxnot] using h1
    let uPart : P → Fin (hollowTheta p n + 2) → (A → ZMod p) :=
      fun B t => Classical.choose (hex_u B t)
    have huPart_mem : ∀ B t, uPart B t ∈ U := fun B t => (Classical.choose_spec (hex_u B t)).1
    have huPart_ne : ∀ B t, uPart B t (yPart B t).1 ≠ 0 :=
      fun B t => (Classical.choose_spec (hex_u B t)).2.1
    have huPart_zero : ∀ B t (x : T), x ∉ B.1 → uPart B t x.1 = 0 :=
      fun B t => (Classical.choose_spec (hex_u B t)).2.2
    let vec : P × Fin (hollowTheta p n + 2) → evalCode p n A (hollowR0 p n + 1) :=
      fun p => ⟨uPart p.1 p.2 * LPart p.1 p.2,
        mul_mem_evalCode A (hU_le_C (huPart_mem p.1 p.2)) (hLPart_mem p.1 p.2)⟩
    have hli_vec : LinearIndependent (ZMod p) vec := by
      rw [Fintype.linearIndependent_iff]
      intro a ha ⟨B₀, t₀⟩
      have heval : (∑ p : P × Fin (hollowTheta p n + 2), a p • (vec p).1) (yPart B₀ t₀).1 = 0 := by
        have h0 : (∑ p : P × Fin (hollowTheta p n + 2), a p • vec p).1 = 0 := congrArg Subtype.val ha
        have hsum : (∑ p : P × Fin (hollowTheta p n + 2), a p • vec p).1 =
            ∑ p : P × Fin (hollowTheta p n + 2), a p • (vec p).1 := by simp
        rw [hsum] at h0
        exact congrFun h0 (yPart B₀ t₀).1
      rw [Finset.sum_apply, Finset.sum_eq_single (B₀, t₀)] at heval
      · simp only [Pi.smul_apply, smul_eq_mul, vec, Pi.mul_apply, hLPart_eval B₀ t₀ t₀,
          ↓reduceIte, mul_one] at heval
        exact (mul_eq_zero.mp heval).resolve_right (huPart_ne B₀ t₀)
      · rintro ⟨B, t⟩ _ hne
        simp only [Pi.smul_apply, smul_eq_mul, vec, Pi.mul_apply]
        by_cases hB : B = B₀
        · subst hB
          have ht : t₀ ≠ t := fun h => hne (by rw [h])
          rw [hLPart_eval B t t₀, ite_eq_right ht, mul_zero, mul_zero]
        · have hdisj : Disjoint B.1 B₀.1 :=
            hPsplit.2.1 B.2 B₀.2 (fun h => hB (Subtype.ext h))
          have hnot : yPart B₀ t₀ ∉ B.1 :=
            Finset.disjoint_right.mp hdisj (hyPart_mem B₀ t₀)
          rw [huPart_zero B t (yPart B₀ t₀) hnot, zero_mul, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcard_le := LinearIndependent.fintype_card_le_finrank hli_vec
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard_le
    exact hcard_le.trans (finrank_evalCode_le A (hollowR0 p n + 1))
  have hP_le_H : P.card ≤ hollowH p n := by
    unfold hollowH
    refine le_min hP_le_c ?_
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr hmul_le
  have hmul_k : (p - 1) * k ≤ c + (p - 2) * hollowH p n := by
    calc
      (p - 1) * k ≤ Module.finrank (ZMod p) UT + (p - 2) * splitNum UT := hkneser
      _ = Module.finrank (ZMod p) UT + (p - 2) * P.card := by rw [hPcard]
      _ ≤ c + (p - 2) * hollowH p n := Nat.add_le_add hUT_le_c (Nat.mul_le_mul_left (p - 2) hP_le_H)
  have hk_le : k ≤ (c + (p - 2) * hollowH p n) / (p - 1) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hmul_k
  omega

/-- Chain of inequalities in `eq:hollow`:
`b + floor((c + (p - 2) * H) / (p - 1)) <= b + c <= 2 * b`. -/
lemma hollow_bound_le_petrov_le_two_bp {p n : ℕ} (hp : p.Prime) :
    bp p n + (MCount p n (hollowR0 p n) + (p - 2) * hollowH p n) / (p - 1) ≤
      bp p n + MCount p n (hollowR0 p n) ∧
    bp p n + MCount p n (hollowR0 p n) ≤ 2 * bp p n := by
  have hp2 : 2 ≤ p := hp.two_le
  set c := MCount p n (hollowR0 p n)
  have hH_le_c : hollowH p n ≤ c := min_le_left _ _
  have h1 : (c + (p - 2) * hollowH p n) / (p - 1) ≤ c := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hmul : (p - 1) * c = c + (p - 2) * c := by
      have : p - 1 = 1 + (p - 2) := by omega
      conv_lhs => rw [this]
      ring
    have hle : (p - 2) * hollowH p n ≤ (p - 2) * c := Nat.mul_le_mul_left (p - 2) hH_le_c
    rw [hmul]
    omega
  have hc_le_b : c ≤ bp p n := boxCount_mono _ (hollowR0_le_Dp p n)
  omega

/-- **Theorem 3 (`thm:hollow`), strict bound below `2b`**:
For every odd prime `p >= 3`, every `n >= 2`, and every `p`-hollow subset `A ⊆ F_p^n`,
`|A| <= 2 * b_p(n) - 1`. -/
theorem hollow_card_le_two_mul_bp_sub_one {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    {A : Finset (Fin n → ZMod p)} (hA : IsHollowSet (Fin n → ZMod p) p A) :
    A.card ≤ 2 * bp p n - 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hle_2b : A.card ≤ 2 * bp p n := by
    have h1 := hollow_card_le hp (by omega) hA
    have ⟨h2, h3⟩ := hollow_bound_le_petrov_le_two_bp (n := n) hp
    omega
  have hb_pos : 1 ≤ bp p n := by
    have h0 : 1 = boxCount (fun _ : Fin n => p) 0 := (boxCount_zero (fun _ => hp.pos)).symm
    have hle : boxCount (fun _ : Fin n => p) 0 ≤ bp p n := boxCount_mono _ (Nat.zero_le _)
    omega
  by_contra hgt
  have hcard_eq : A.card = 2 * bp p n := by omega
  set b : ℕ := bp p n
  set K : Submodule (ZMod p) (A → ZMod p) := codeOrth (evalCode p n A (Dp p n))
  set k : ℕ := Module.finrank (ZMod p) K
  set U : Submodule (ZMod p) (A → ZMod p) := codePowPos K (p - 2)
  have hdim_K : k + Module.finrank (ZMod p) (evalCode p n A (Dp p n)) = 2 * b := by
    have h := finrank_codeOrth_add_finrank (evalCode p n A (Dp p n))
    rw [Fintype.card_coe, hcard_eq] at h
    exact h
  have hle_b : Module.finrank (ZMod p) (evalCode p n A (Dp p n)) ≤ b :=
    finrank_evalCode_le A (Dp p n)
  have hk_ge_b : b ≤ k := by omega
  have hU_le_C : U ≤ evalCode p n A (hollowR0 p n) := codePowPos_codeOrth_le_evalCode (by omega) hA
  have hU_le_b : Module.finrank (ZMod p) U ≤ b :=
    (Submodule.finrank_mono hU_le_C).trans
      ((finrank_evalCode_le A (hollowR0 p n)).trans (boxCount_mono _ (hollowR0_le_Dp p n)))
  have hk_le_U : k ≤ Module.finrank (ZMod p) U := finrank_le_finrank_codePowPos K (p - 2)
  have hk_eq : k = b := by omega
  have hU_eq : Module.finrank (ZMod p) U = b := by omega
  -- Restrict to support `T` of `K`.
  let T : Finset A := Finset.univ.filter (fun x : A => ∃ f ∈ K, f x ≠ 0)
  have hT_ne : T.Nonempty := by
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have : k = 0 := by simp [k, hbot]
      omega
    rw [Submodule.ne_bot_iff] at hK_ne
    rcases hK_ne with ⟨f, hfK, hf_ne⟩
    have hex : ∃ x : A, f x ≠ 0 := by
      by_contra hall; push Not at hall; exact hf_ne (funext hall)
    rcases hex with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hfK, hx⟩⟩
  have : Nonempty T := hT_ne.coe_sort
  have hK_vanish : ∀ f ∈ K, ∀ x ∉ T, f x = 0 := fun f hf x hx => by
    by_contra hne
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hne⟩)
  have hU_vanish : ∀ g ∈ U, ∀ x ∉ T, g x = 0 := codePowPos_vanish_outside hK_vanish (p - 2)
  let res : (A → ZMod p) →ₗ[ZMod p] (T → ZMod p) :=
    { toFun := fun f x => f x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ext0 : (T → ZMod p) →ₗ[ZMod p] (A → ZMod p) :=
    { toFun := fun g x => if hx : x ∈ T then g ⟨x, hx⟩ else 0
      map_add' := fun g₁ g₂ => by ext x; dsimp; split_ifs <;> simp
      map_smul' := fun r g => by ext x; dsimp; split_ifs <;> simp }
  have hext0_res : ∀ f : A → ZMod p, (∀ x ∉ T, f x = 0) → ext0 (res f) = f := by
    intro f hf; ext x; dsimp [ext0, res]; split_ifs with hx
    · rfl
    · exact (hf x hx).symm
  let KT : Submodule (ZMod p) (T → ZMod p) := K.map res
  let UT : Submodule (ZMod p) (T → ZMod p) := U.map res
  have hUT_eq : UT = codePowPos KT (p - 2) := map_res_codePowPos T K (p - 2)
  have hKT_full : HasFullSupport KT := by
    intro x
    rcases (Finset.mem_filter.mp x.2).2 with ⟨f, hfK, hfx⟩
    exact ⟨res f, ⟨f, hfK, rfl⟩, hfx⟩
  have hUT_full : HasFullSupport UT := by
    rw [hUT_eq]; exact hasFullSupport_codePowPos hKT_full (p - 2)
  have hKT_dim : Module.finrank (ZMod p) KT = b := by
    have hinj : Set.InjOn res (K : Set (A → ZMod p)) := fun f₁ h1 f₂ h2 hEq => by
      rw [← hext0_res f₁ (hK_vanish f₁ h1), ← hext0_res f₂ (hK_vanish f₂ h2), hEq]
    have hrg : LinearMap.range (res.domRestrict K) = KT := by ext v; simp [KT]
    have heq := (LinearEquiv.ofInjective (res.domRestrict K) (fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 hxy))).finrank_eq
    rw [hrg] at heq
    exact heq.symm.trans hk_eq
  have hUT_dim : Module.finrank (ZMod p) UT = b := by
    have hinj : Set.InjOn res (U : Set (A → ZMod p)) := fun g₁ h1 g₂ h2 hEq => by
      rw [← hext0_res g₁ (hU_vanish g₁ h1), ← hext0_res g₂ (hU_vanish g₂ h2), hEq]
    have hrg : LinearMap.range (res.domRestrict U) = UT := by ext v; simp [UT]
    have heq := (LinearEquiv.ofInjective (res.domRestrict U) (fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 hxy))).finrank_eq
    rw [hrg] at heq
    exact heq.symm.trans hU_eq
  -- By iterated Code Kneser, `splitNum UT = b`.
  have hkneser := iterated_code_kneser KT hKT_full (p - 2)
  rw [← hUT_eq, hKT_dim, hUT_dim, show p - 2 + 1 = p - 1 by omega] at hkneser
  rcases exists_splitting_eq_splitNum UT with ⟨P, hPsplit, hPcard⟩
  have hP_le : P.card ≤ b := by
    rw [hPcard, ← hUT_dim]
    exact splitNum_le_finrank hUT_full
  have hP_ge : b ≤ P.card := by
    rw [hPcard]
    have hmul : (p - 1) * b = b + (p - 2) * b := by
      have : p - 1 = 1 + (p - 2) := by omega
      conv_lhs => rw [this]
      ring
    rw [hmul] at hkneser
    have h1 : (p - 2) * b ≤ (p - 2) * splitNum UT := by omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hP_eq : P.card = b := le_antisymm hP_le hP_ge
  -- Restriction to each part `B ∈ P`.
  let resB : ∀ B : Finset T, (T → ZMod p) →ₗ[ZMod p] (B → ZMod p) := fun B =>
    { toFun := fun f x => f x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let UB (B : P) : Submodule (ZMod p) (B.1 → ZMod p) := UT.map (resB B.1)
  let KB (B : P) : Submodule (ZMod p) (B.1 → ZMod p) := KT.map (resB B.1)
  have hsplit_iso : Module.finrank (ZMod p) UT = ∑ B : P, Module.finrank (ZMod p) (UB B) := by
    let φ : UT →ₗ[ZMod p] (∀ B : P, UB B) :=
      { toFun := fun u B => ⟨resB B.1 u.1, ⟨u.1, u.2, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      apply Subtype.ext
      ext x
      have hx : x ∈ P.biUnion id := by rw [hPsplit.2.2.1]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨B, hBP, hxB⟩
      have h0 := congrFun (LinearMap.mem_ker.mp hu) ⟨B, hBP⟩
      exact congrFun (congrArg Subtype.val h0) ⟨x, hxB⟩
    have hφ_surj : Function.Surjective φ := by
      intro w
      have hex : ∀ B : P, ∃ u ∈ UT, resB B.1 u = (w B).1 := fun B => (w B).2
      let uSum : T → ZMod p := ∑ B : P, maskVec B.1 (Classical.choose (hex B))
      have huSum_mem : uSum ∈ UT := Submodule.sum_mem _ fun B _ =>
        hPsplit.2.2.2 B.1 B.2 _ (Classical.choose_spec (hex B)).1
      refine ⟨⟨uSum, huSum_mem⟩, ?_⟩
      funext B₀
      apply Subtype.ext
      ext x
      change (∑ B : P, maskVec B.1 (Classical.choose (hex B))) x.1 = (w B₀).1 x
      rw [Finset.sum_apply, Finset.sum_eq_single B₀]
      · simp only [maskVec, ite_eq_left x.2]
        exact congrFun (Classical.choose_spec (hex B₀)).2 x
      · intro B _ hBne
        have hdisj : Disjoint B.1 B₀.1 := hPsplit.2.1 B.2 B₀.2 (fun h => hBne (Subtype.ext h))
        have hnot : x.1 ∉ B.1 := Finset.disjoint_right.mp hdisj x.2
        simp [maskVec, hnot]
      · intro h; exact (h (Finset.mem_univ B₀)).elim
    have hEq := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).finrank_eq
    rw [hEq, Module.finrank_pi_fintype]
  have hUB_pos : ∀ B : P, 1 ≤ Module.finrank (ZMod p) (UB B) := by
    intro B
    rcases hPsplit.1 B.1 B.2 with ⟨x, hxB⟩
    rcases hUT_full x with ⟨u, hu, hux⟩
    have hne : UB B ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨resB B.1 u, ⟨u, hu, rfl⟩, fun h0 => hux (congrFun h0 ⟨x, hxB⟩)⟩
    exact Nat.pos_of_ne_zero (fun h0 => hne ((Submodule.finrank_eq_zero).mp h0))
  have hUB_eq_one : ∀ B : P, Module.finrank (ZMod p) (UB B) = 1 := by
    intro B₀
    have hsum_eq : ∑ B : P, Module.finrank (ZMod p) (UB B) = P.card := by
      rw [← hsplit_iso, hUT_dim, hP_eq]
    have hge_rest : P.card - 1 ≤ ∑ B ∈ Finset.univ.erase B₀, Module.finrank (ZMod p) (UB B) := by
      calc
        P.card - 1 = (Finset.univ.erase B₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ B₀), Finset.card_univ, Fintype.card_coe]
        _ = ∑ _B ∈ Finset.univ.erase B₀, 1 := by simp
        _ ≤ ∑ B ∈ Finset.univ.erase B₀, Module.finrank (ZMod p) (UB B) :=
          Finset.sum_le_sum fun B _ => hUB_pos B
    have hadd := Finset.add_sum_erase Finset.univ (fun B : P => Module.finrank (ZMod p) (UB B))
      (Finset.mem_univ B₀)
    have hpos := hUB_pos B₀
    omega
  have hKB_le_one : ∀ B : P, Module.finrank (ZMod p) (KB B) ≤ 1 := by
    intro B
    have heq : codePowPos (KB B) (p - 2) = UB B := by
      dsimp [KB, UB]
      rw [hUT_eq]
      exact (map_res_codePowPos B.1 KT (p - 2)).symm
    calc
      Module.finrank (ZMod p) (KB B)
          ≤ Module.finrank (ZMod p) (codePowPos (KB B) (p - 2)) :=
        finrank_le_finrank_codePowPos (KB B) (p - 2)
      _ = Module.finrank (ZMod p) (UB B) := by rw [heq]
      _ = 1 := hUB_eq_one B
  -- The restriction map `kMap : KT -> ∀ B : P, KB B` is injective, hence an isomorphism!
  let kMap : KT →ₗ[ZMod p] (∀ B : P, KB B) :=
    { toFun := fun f B => ⟨resB B.1 f.1, ⟨f.1, f.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hkMap_inj : Function.Injective kMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    apply Subtype.ext
    ext x
    have hx : x ∈ P.biUnion id := by rw [hPsplit.2.2.1]; exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx with ⟨B, hBP, hxB⟩
    have h0 := congrFun (LinearMap.mem_ker.mp hf) ⟨B, hBP⟩
    exact congrFun (congrArg Subtype.val h0) ⟨x, hxB⟩
  have hkMap_dim : Module.finrank (ZMod p) (∀ B : P, KB B) = b := by
    have hle : Module.finrank (ZMod p) (∀ B : P, KB B) ≤ b := by
      rw [Module.finrank_pi_fintype, ← hP_eq]
      calc
        ∑ B : P, Module.finrank (ZMod p) (KB B) ≤ ∑ _B : P, 1 :=
          Finset.sum_le_sum fun B _ => hKB_le_one B
        _ = P.card := by simp
    have hge : b ≤ Module.finrank (ZMod p) (∀ B : P, KB B) := by
      rw [← hKT_dim, ← LinearMap.finrank_range_of_inj hkMap_inj]
      exact Submodule.finrank_le _
    exact le_antisymm hle hge
  have hkMap_surj : Function.Surjective kMap := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hkMap_inj, hKT_dim, hkMap_dim]
  -- Since `n >= 2` and `p >= 3`, `1 <= Dp p n`, so every nonzero vector in `K` has support >= 3.
  have hD_ge_one : 1 ≤ Dp p n := by
    unfold Dp
    rw [Nat.le_div_iff_mul_le hp.pos]
    have h1 : 2 * (p - 1) ≤ n * (p - 1) := Nat.mul_le_mul_right (p - 1) hn
    omega
  have hB_ge_three : ∀ B : P, 3 ≤ B.1.card := by
    intro B
    rcases hPsplit.1 B.1 B.2 with ⟨x₀, hx₀B⟩
    rcases hKT_full x₀ with ⟨f₀, hf₀KT, hf₀x₀⟩
    let vB : KB B := ⟨resB B.1 f₀, ⟨f₀, hf₀KT, rfl⟩⟩
    have hvB_ne : vB ≠ 0 := fun h0 => hf₀x₀ (congrFun (congrArg Subtype.val h0) ⟨x₀, hx₀B⟩)
    rcases hkMap_surj (fun B' => if h : B' = B then h ▸ vB else 0) with ⟨fT, hfT⟩
    rcases fT.2 with ⟨fA, hfAK, hres_fA⟩
    have hfA_orth1 : fA ∈ codeOrth (evalCode p n A 1) :=
      codeOrth_anti (evalCode_mono A hD_ge_one) hfAK
    have hfA_ne : fA ≠ 0 := by
      intro h0
      apply hvB_ne
      have h1 := congrFun hfT B
      simp only [↓reduceDIte] at h1
      rw [← h1]
      apply Subtype.ext
      ext x
      have h2 := congrFun hres_fA x.1
      change fT.1 x.1 = 0
      rw [← h2]
      simp [res, h0]
    let BA : Finset A := B.1.image Subtype.val
    have hBA_card : BA.card = B.1.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hfA_supp : ∀ x ∉ BA, fA x = 0 := by
      intro x hxnot
      by_cases hxT : x ∈ T
      · have hxnotB : (⟨x, hxT⟩ : T) ∉ B.1 := fun hmem =>
          hxnot (Finset.mem_image.mpr ⟨⟨x, hxT⟩, hmem, rfl⟩)
        have hxU : (⟨x, hxT⟩ : T) ∈ P.biUnion id := by
          rw [hPsplit.2.2.1]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hxU with ⟨B', hB'P, hxB'⟩
        have hB'ne : (⟨B', hB'P⟩ : P) ≠ B := fun h => hxnotB (by rw [← h]; exact hxB')
        have h1 := congrFun hfT ⟨B', hB'P⟩
        simp only [dite_eq_right hB'ne] at h1
        have h2 := congrFun (congrArg Subtype.val h1) ⟨⟨x, hxT⟩, hxB'⟩
        have h3 := congrFun hres_fA ⟨x, hxT⟩
        change fA x = 0
        rw [show fA x = res fA ⟨x, hxT⟩ from rfl, h3]
        exact h2
      · exact hK_vanish fA hfAK x hxT
    have hge3 := card_ge_three_of_nonzero_mem_codeOrth_one hfA_orth1 hfA_ne hfA_supp
    omega
  -- Summing `3 <= B.card` over the `b` disjoint parts of `T` yields `3 * b <= |A| = 2 * b`!
  have hT_card : T.card = ∑ B ∈ P, B.card := by
    have h1 := Finset.card_biUnion (s := P) (t := id) (fun B₁ h1 B₂ h2 hne => hPsplit.2.1 h1 h2 hne)
    rw [hPsplit.2.2.1, Finset.card_univ, Fintype.card_coe] at h1
    exact h1
  have h3b_le : 3 * b ≤ T.card := by
    rw [hT_card, ← hP_eq, ← Finset.sum_coe_sort P (fun B => B.card)]
    calc
      3 * P.card = ∑ _B : P, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ B : P, B.1.card := Finset.sum_le_sum fun B _ => hB_ge_three B
  have hT_le_A : T.card ≤ A.card := by
    simpa using Finset.card_le_univ T
  omega

/-- Corollary for `wConst (Fin n -> ZMod p)`: product-code upper bound eq. (3.1). -/
theorem wConst_fin_zmod_prime_le_product_code {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    wConst (Fin n → ZMod p) ≤
      bp p n + (MCount p n (hollowR0 p n) + (p - 2) * hollowH p n) / (p - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hexp : AddMonoid.exponent (Fin n → ZMod p) = p :=
    addMonoidExponent_fin_zmod (by omega) hp.pos
  unfold wConst
  rw [hexp]
  refine Finset.sup_le fun A hA => ?_
  exact hollow_card_le hp hn (Finset.mem_filter.mp hA).2

/-- Corollary for `wConst (Fin n -> ZMod p)` (`p >= 3`, `n >= 2`): strict bound `w(F_p^n) <= 2b - 1`. -/
theorem wConst_fin_zmod_odd_prime_le {p n : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hn : 2 ≤ n) :
    wConst (Fin n → ZMod p) ≤ 2 * bp p n - 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hexp : AddMonoid.exponent (Fin n → ZMod p) = p :=
    addMonoidExponent_fin_zmod (by omega) hp.pos
  unfold wConst
  rw [hexp]
  refine Finset.sup_le fun A hA => ?_
  exact hollow_card_le_two_mul_bp_sub_one hp hp3 hn (Finset.mem_filter.mp hA).2

end HollowMain

section TernaryWitnesses

/-- Base case `M_3(0, D) = 1`. -/
lemma MCount_three_zero (D : ℕ) : MCount 3 0 D = 1 := by
  unfold MCount boxCount
  have heq : (redExpBox (fun _ : Fin 0 => 3)).filter (fun α => expDeg α ≤ D) = {Fin.elim0} := by
    ext α
    rw [Finset.mem_filter, mem_redExpBox, Finset.mem_singleton]
    constructor
    · intro _; ext i; exact Fin.elim0 i
    · rintro rfl; exact ⟨fun i => Fin.elim0 i, by simp [expDeg]⟩
  rw [heq, Finset.card_singleton]

/-- Three-term Pascal recurrence for ternary reduced monomial counts `M_3(n + 1, D)`. -/
lemma MCount_three_succ (n D : ℕ) :
    MCount 3 (n + 1) D =
      MCount 3 n D +
      (if 1 ≤ D then MCount 3 n (D - 1) else 0) +
      (if 2 ≤ D then MCount 3 n (D - 2) else 0) := by
  classical
  let S : Finset (Fin (n + 1) → ℕ) :=
    (redExpBox (fun _ : Fin (n + 1) => 3)).filter (fun α => expDeg α ≤ D)
  have hfiber : ∀ r : ℕ, r < 3 →
      (S.filter (fun α => α (Fin.last n) = r)).card =
        if r ≤ D then MCount 3 n (D - r) else 0 := by
    intro r hr
    split_ifs with hrD
    · let e : (Fin n → ℕ) → (Fin (n + 1) → ℕ) := fun β => Fin.snoc β r
      have heq : S.filter (fun α => α (Fin.last n) = r) =
          ((redExpBox (fun _ : Fin n => 3)).filter (fun β => expDeg β ≤ D - r)).image e := by
        ext α
        simp only [S, Finset.mem_filter, mem_redExpBox, Finset.mem_image]
        constructor
        · rintro ⟨⟨hαbox, hαdeg⟩, hlast⟩
          refine ⟨fun i : Fin n => α i.castSucc, ⟨fun i => hαbox i.castSucc, ?_⟩, ?_⟩
          · have hsplit : expDeg α = expDeg (fun i : Fin n => α i.castSucc) + α (Fin.last n) :=
              Fin.sum_univ_castSucc α
            omega
          · ext j
            refine Fin.lastCases ?_ ?_ j
            · simp [e, hlast]
            · intro i; simp [e]
        · rintro ⟨β, ⟨hβbox, hβdeg⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, by simp [e]⟩
          · intro j
            refine Fin.lastCases ?_ ?_ j
            · simpa [e] using hr
            · intro i; simpa [e] using hβbox i
          · change ∑ j : Fin (n + 1), Fin.snoc β r j ≤ D
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            change expDeg β + r ≤ D
            omega
      have hinj : Function.Injective e := fun β₁ β₂ hEq => by
        ext i
        have h1 := congrFun hEq i.castSucc
        simpa [e] using h1
      rw [heq, Finset.card_image_of_injective _ hinj]
      rfl
    · have hempty : S.filter (fun α => α (Fin.last n) = r) = ∅ := by
        ext α
        simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hα hlast
        have hle : α (Fin.last n) ≤ expDeg α :=
          Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last n))
        omega
      rw [hempty, Finset.card_empty]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range 3)
    (f := fun α => α (Fin.last n)) (fun α hα => by
      have hbox := (Finset.mem_filter.mp hα).1
      exact Finset.mem_range.mpr ((mem_redExpBox.mp hbox) (Fin.last n)))
  change S.card = _
  rw [hsum]
  have hrange : Finset.range 3 = {0, 1, 2} := by decide
  rw [hrange, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hfiber 0 (by omega), hfiber 1 (by omega), hfiber 2 (by omega)]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  omega

/-- Exact ternary reduced-monomial counts used in Table 1 (`n = 4, 5, 6`). -/
lemma MCount_three_table :
    MCount 3 4 2 = 15 ∧
    MCount 3 5 2 = 21 ∧ MCount 3 5 3 = 51 ∧
    MCount 3 6 2 = 28 ∧ MCount 3 6 3 = 78 ∧ MCount 3 6 4 = 168 := by
  simp only [MCount_three_succ, MCount_three_zero]
  norm_num

/-- **Concrete ternary cap-set witness (`n = 4`, Table 1)**: `w(F_3^4) <= 29 < 30` (Petrov: `30`). -/
theorem witness_hollow_F3_4 : wConst (Fin 4 → ZMod 3) ≤ 29 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbound := wConst_fin_zmod_odd_prime_le (p := 3) (n := 4) (by omega) (by omega)
  have hD : Dp 3 4 = 2 := by unfold Dp; norm_num
  have hb : bp 3 4 = 15 := by unfold bp; rw [hD]; exact MCount_three_table.1
  omega

/-- **Concrete ternary cap-set witness (`n = 5`, Table 1)**: `w(F_3^5) <= 70 < 72` (Petrov: `72`). -/
theorem witness_hollow_F3_5 : wConst (Fin 5 → ZMod 3) ≤ 70 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbound := wConst_fin_zmod_prime_le_product_code (p := 3) (n := 5) (by omega)
  have hD : Dp 3 5 = 3 := by unfold Dp; norm_num
  have hth : hollowTheta 3 5 = 1 := by unfold hollowTheta; norm_num
  have hR0 : hollowR0 3 5 = 2 := by unfold hollowR0; rw [hD, hth]
  have ⟨_, h52, h53, _, _, _⟩ := MCount_three_table
  have hb : bp 3 5 = 51 := by unfold bp; rw [hD]; exact h53
  have hH : hollowH 3 5 = 17 := by
    unfold hollowH; rw [hR0, hth, h52, h53]; norm_num
  rw [hb, hR0, h52, hH] at hbound
  omega

/-- **Concrete ternary cap-set witness (`n = 6`, Table 1)**: `w(F_3^6) <= 191 < 196` (Petrov: `196`). -/
theorem witness_hollow_F3_6 : wConst (Fin 6 → ZMod 3) ≤ 191 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbound := wConst_fin_zmod_prime_le_product_code (p := 3) (n := 6) (by omega)
  have hD : Dp 3 6 = 4 := by unfold Dp; norm_num
  have hth : hollowTheta 3 6 = 2 := by unfold hollowTheta; norm_num
  have hR0 : hollowR0 3 6 = 2 := by unfold hollowR0; rw [hD, hth]
  have ⟨_, _, _, h62, h63, h64⟩ := MCount_three_table
  have hb : bp 3 6 = 168 := by unfold bp; rw [hD]; exact h64
  have hH : hollowH 3 6 = 19 := by
    unfold hollowH; rw [hR0, hth, h62, h63]; norm_num
  rw [hb, hR0, h62, hH] at hbound
  omega

end TernaryWitnesses

end EGZBelow4
