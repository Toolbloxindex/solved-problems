module

public import EGZBelow4.Defs
public import EGZBelow4.GroupRing
public import EGZBelow4.Peeling
public import EGZBelow4.Submult
public import EGZBelow4.Asymptotics
public import EGZBelow4.Flexible
public import Mathlib.Data.Nat.Choose.Lucas

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 4 (`thm:lucas`): Prescribed Zero-Sum Lengths and the Exact Lucas Obstruction

This file proves:
1. Base-`p` no-carry characterization of binomial coefficients modulo `p` (`choose_add_ne_zero_mod_p_iff`)
   and the `p^a`-power Lucas split (`choose_mod_pow_mul_div_pow`).
2. **Theorem 4(a)**: Exact Lucas cancellation iff criterion (`lucas_cancellation_iff`), survival of
   the `j = Q_0` term whenever `Q_0 < L` (`lucas_survival_at_pPart`), minimality of `M = 2L - 1`,
   and the universal weighted squarefree sum obstruction (`weighted_squarefree_obstruction`).
3. **Theorem 4(b)**: Unconditional `p`-group prescribed-length bound `s_L(G) <= s_{Q_0}(G) + L - Q_0
   <= 1 + L - Q_0 + 2(Q_0 - 1) B(floor(S / Q_0))` (`sLenConst_pgroup_prescribed_le`), exact
   `s_L(G) = L + S` whenever `S < Q_0` (`sLenConst_pgroup_eq_add_olsonCap`), and the prime-field
   exponential base `Gamma_{p, Q_0}` at `L = k p` (`sLenConst_fin_zmod_mul_le_Gamma`).
4. **Theorem 4(c)**: Composite length allocations eq. (4.2) (`sLenConst_compAlloc_le`, together with
   the explicit indexed-sum expansion `compAllocCost_eq_sum`).
-/

@[expose] public section

namespace EGZBelow4

section LucasCriterion

/-- The `p`-part `Q_0 = p^{v_p(L)}` of a natural number `L`. -/
def pPart (p L : ℕ) : ℕ :=
  p ^ (L.factorization p)

lemma pPart_pos {p : ℕ} (hp : p.Prime) (L : ℕ) : 0 < pPart p L :=
  pow_pos hp.pos _

lemma pPart_dvd (p L : ℕ) : pPart p L ∣ L :=
  Nat.ordProj_dvd L p

lemma pPart_le {p L : ℕ} (hL : 0 < L) : pPart p L ≤ L :=
  Nat.le_of_dvd hL (pPart_dvd p L)

lemma not_dvd_div_pPart {p L : ℕ} (hp : p.Prime) (hL : 0 < L) :
    ¬ p ∣ L / pPart p L := by
  intro hdvd
  have hmul : pPart p L * p ∣ L := by
    have h1 := Nat.mul_dvd_mul_left (pPart p L) hdvd
    rwa [Nat.mul_div_cancel' (pPart_dvd p L)] at h1
  unfold pPart at hmul
  rw [← pow_succ] at hmul
  have hle := (hp.pow_dvd_iff_le_factorization hL.ne').mp hmul
  omega

/-- Arithmetic identity: `(n % (p * m)) / p = (n / p) % m`. -/
lemma nat_mod_mul_div (n p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    (n % (p * m)) / p = (n / p) % m := by
  have h1 : n = p * m * (n / (p * m)) + n % (p * m) := (Nat.div_add_mod n (p * m)).symm
  have h2 : n / p = m * (n / (p * m)) + (n % (p * m)) / p := by
    have hmul : p * m * (n / (p * m)) = p * (m * (n / (p * m))) := by ring
    conv_lhs => rw [h1, hmul]
    rw [Nat.mul_add_div hp]
  have hlt : (n % (p * m)) / p < m := by
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm]
    exact Nat.mod_lt n (Nat.mul_pos hm hp)
  conv_rhs => rw [h2]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- One-step Lucas congruence in `ZMod p`. -/
lemma choose_zmod_eq_mod_mul_div (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) =
      (((n % p).choose (k % p) : ℕ) : ZMod p) * (((n / p).choose (k / p) : ℕ) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h

/-- Iterated `p^a`-power Lucas congruence in `ZMod p`. -/
lemma choose_zmod_eq_mod_pow_mul_div_pow (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ∀ n k : ℕ, ((n.choose k : ℕ) : ZMod p) =
      (((n % p ^ a).choose (k % p ^ a) : ℕ) : ZMod p) *
        (((n / p ^ a).choose (k / p ^ a) : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  induction a with
  | zero =>
    intro n k
    simp [Nat.mod_one]
  | succ a ih =>
    intro n k
    have hstep := choose_zmod_eq_mod_mul_div p n k
    have hih := ih (n / p) (k / p)
    have hmod_step := choose_zmod_eq_mod_mul_div p (n % p ^ (a + 1)) (k % p ^ (a + 1))
    have hmod_n : (n % p ^ (a + 1)) % p = n % p := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hmod_k : (k % p ^ (a + 1)) % p = k % p := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hdiv_n : (n % p ^ (a + 1)) / p = (n / p) % p ^ a := by
      rw [pow_succ']
      exact nat_mod_mul_div n p (p ^ a) hp.pos (pow_pos hp.pos a)
    have hdiv_k : (k % p ^ (a + 1)) / p = (k / p) % p ^ a := by
      rw [pow_succ']
      exact nat_mod_mul_div k p (p ^ a) hp.pos (pow_pos hp.pos a)
    have hdiv2_n : (n / p) / p ^ a = n / p ^ (a + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hdiv2_k : (k / p) / p ^ a = k / p ^ (a + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [hmod_n, hmod_k, hdiv_n, hdiv_k] at hmod_step
    rw [hstep, hih, hdiv2_n, hdiv2_k, ← mul_assoc, ← hmod_step]

/-- Small binomial coefficients `choose m r` with `r ≤ m < p` are nonzero in `ZMod p`. -/
lemma choose_ne_zero_zmod_of_lt {p m r : ℕ} [Fact p.Prime] (hrm : r ≤ m) (hmp : m < p) :
    ((m.choose r : ℕ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have hdvd : p ∣ m.choose r := (ZMod.natCast_eq_zero_iff (m.choose r) p).mp h0
  have hfac : m.choose r ∣ m.factorial := by
    refine ⟨r.factorial * (m - r).factorial, ?_⟩
    rw [← mul_assoc]
    exact (Nat.choose_mul_factorial_mul_factorial hrm).symm
  have hp_fac : p ∣ m.factorial := hdvd.trans hfac
  have hnot_fac : ∀ k : ℕ, k < p → ¬ p ∣ k.factorial := by
    intro k
    induction k with
    | zero =>
      intro _ h1
      have := Nat.le_of_dvd zero_lt_one h1
      have := hp.two_le
      omega
    | succ k ih =>
      intro hk hdiv
      rw [Nat.factorial_succ] at hdiv
      rcases hp.dvd_mul.mp hdiv with h1 | h2
      · have := Nat.le_of_dvd (Nat.succ_pos k) h1
        omega
      · exact ih (by omega) h2
  exact hnot_fac m hmp hp_fac

/-- **Base-`p` no-carry characterization**: `((a + b).choose b : ZMod p) ≠ 0` if and only if
adding `a` and `b` in base `p` produces no carries at any digit position `k`. -/
theorem choose_add_ne_zero_mod_p_iff (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (((a + b).choose b : ℕ) : ZMod p) ≠ 0 ↔
      ∀ k : ℕ, (a / p ^ k) % p + (b / p ^ k) % p < p := by
  have hp : p.Prime := Fact.out
  suffices h : ∀ s a b : ℕ, a + b ≤ s →
      ((((a + b).choose b : ℕ) : ZMod p) ≠ 0 ↔
        ∀ k : ℕ, (a / p ^ k) % p + (b / p ^ k) % p < p) by
    exact h (a + b) a b le_rfl
  intro s
  induction s with
  | zero =>
    intro a b hs
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [hp.pos]
  | succ s ih =>
    intro a b hs
    rw [choose_zmod_eq_mod_mul_div p (a + b) b]
    by_cases h0 : a % p + b % p < p
    · have hmod_ab : (a + b) % p = a % p + b % p := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
      have hdiv_ab : (a + b) / p = a / p + b / p := by
        have ha : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
        have hb : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
        have hsum : a + b = p * (a / p + b / p) + (a % p + b % p) := by linarith
        conv_lhs => rw [hsum]
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h0, add_zero]
      have hfirst_ne : ((((a + b) % p).choose (b % p) : ℕ) : ZMod p) ≠ 0 := by
        rw [hmod_ab]
        exact choose_ne_zero_zmod_of_lt (by omega) h0
      rw [mul_ne_zero_iff]
      have hsub_le : a / p + b / p ≤ s := by
        by_cases hab0 : a + b = 0
        · have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          subst ha0; subst hb0; simp
        · have hdiv_lt : (a + b) / p < a + b := Nat.div_lt_self (by omega) hp.one_lt
          omega
      have hih := ih (a / p) (b / p) hsub_le
      rw [hdiv_ab]
      constructor
      · rintro ⟨_, h2⟩ k
        cases k with
        | zero => simpa using h0
        | succ k =>
          have hk := (hih.mp h2) k
          simpa only [pow_succ', Nat.div_div_eq_div_mul] using hk
      · intro hall
        refine ⟨hfirst_ne, hih.mpr fun k => ?_⟩
        have hk := hall (k + 1)
        simpa only [pow_succ', Nat.div_div_eq_div_mul] using hk
    · have hge : p ≤ a % p + b % p := by omega
      have ha_lt : a % p < p := Nat.mod_lt a hp.pos
      have hb_lt : b % p < p := Nat.mod_lt b hp.pos
      have hmod_ab : (a + b) % p = a % p + b % p - p := by
        have h1 : a % p + b % p = p + (a % p + b % p - p) := by omega
        conv_lhs => rw [Nat.add_mod, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hchoose0 : ((a + b) % p).choose (b % p) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hchoose0]
      simp only [Nat.cast_zero, zero_mul, ne_eq, not_true_eq_false, false_iff, not_forall]
      exact ⟨0, by simpa using h0⟩

/-- **Survival of the `j = Q_0` term whenever `Q_0 < L`**:
If `Q_0 = p^{v_p(L)} < L` and `choose (L + g) L != 0 (mod p)`, then
`choose (L + g - Q_0) (L - Q_0) != 0 (mod p)`. -/
theorem lucas_survival_at_pPart (p : ℕ) [Fact p.Prime] {L g : ℕ}
    (hQlt : pPart p L < L)
    (hconst : (((L + g).choose L : ℕ) : ZMod p) ≠ 0) :
    (((L + g - pPart p L).choose (L - pPart p L) : ℕ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hQpos : 0 < pPart p L := pPart_pos hp L
  have hLpos : 0 < L := by omega
  have hsym1 : (L + g).choose L = (L + g).choose g := Nat.choose_symm_add
  rw [hsym1] at hconst
  have hnc := (choose_add_ne_zero_mod_p_iff p L g).mp hconst
  have heq_sub : L + g - pPart p L = (L - pPart p L) + g := by omega
  have hsym2 : ((L - pPart p L) + g).choose (L - pPart p L) = ((L - pPart p L) + g).choose g :=
    Nat.choose_symm_add
  rw [heq_sub, hsym2]
  apply (choose_add_ne_zero_mod_p_iff p (L - pPart p L) g).mpr
  intro k
  set v := L.factorization p
  set Q₀ := pPart p L
  set u := L / Q₀
  have hL_eq : L = Q₀ * u := (Nat.mul_div_cancel' (pPart_dvd p L)).symm
  have hu_ge2 : 2 ≤ u := by
    match hu : u with
    | 0 => simp at hL_eq; omega
    | 1 => simp at hL_eq; omega
    | _ + 2 => omega
  have hndvd : ¬ p ∣ u := not_dvd_div_pPart hp hLpos
  have hu_mod_pos : 0 < u % p := by
    by_contra h0
    exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
  have hsub_eq : L - Q₀ = Q₀ * (u - 1) := by
    rw [hL_eq, Nat.mul_sub_left_distrib, mul_one]
  have hdigit_le : ((L - Q₀) / p ^ k) % p ≤ (L / p ^ k) % p := by
    by_cases hkv : k < v
    · have hpow_split : Q₀ = p ^ k * p ^ (v - k) := by
        change p ^ v = p ^ k * p ^ (v - k)
        rw [← pow_add, Nat.add_sub_of_le hkv.le]
      have hp_dvd : p ∣ p ^ (v - k) := dvd_pow_self p (by omega)
      have hdvd1 : p ∣ (L - Q₀) / p ^ k := by
        rw [hsub_eq, hpow_split, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]
        exact dvd_mul_of_dvd_left hp_dvd _
      rw [Nat.mod_eq_zero_of_dvd hdvd1]
      exact Nat.zero_le _
    · have hpow_split : p ^ k = Q₀ * p ^ (k - v) := by
        change p ^ k = p ^ v * p ^ (k - v)
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hdivL : L / p ^ k = u / p ^ (k - v) := by
        rw [hL_eq, hpow_split, Nat.mul_div_mul_left _ _ hQpos]
      have hdivSub : (L - Q₀) / p ^ k = (u - 1) / p ^ (k - v) := by
        rw [hsub_eq, hpow_split, Nat.mul_div_mul_left _ _ hQpos]
      rw [hdivL, hdivSub]
      by_cases heq : k = v
      · subst heq
        simp only [Nat.sub_self, pow_zero, Nat.div_one]
        have hu_eq : u = p * (u / p) + u % p := (Nat.div_add_mod u p).symm
        have hu1_eq : u - 1 = p * (u / p) + (u % p - 1) := by omega
        have hlt : u % p - 1 < p := by
          have := Nat.mod_lt u hp.pos
          omega
        conv_lhs => rw [hu1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        omega
      · have hgt : 1 ≤ k - v := by omega
        have hu_div_eq : (u - 1) / p = u / p := by
          have hu_eq : u = p * (u / p) + u % p := (Nat.div_add_mod u p).symm
          have hu1_eq : u - 1 = p * (u / p) + (u % p - 1) := by omega
          have hlt : u % p - 1 < p := by
            have := Nat.mod_lt u hp.pos
            omega
          conv_lhs => rw [hu1_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
        have hpow2 : p ^ (k - v) = p * p ^ (k - v - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hgt]
        rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hu_div_eq]
  have hk := hnc k
  omega

/-- Helper: all lowest `a` base-`p` digits of `g` equal `p - 1` iff `g % p ^ a = p ^ a - 1`. -/
lemma mod_pow_eq_sub_one_iff (p a g : ℕ) (hp : 2 ≤ p) :
    g % p ^ a = p ^ a - 1 ↔ ∀ k < a, (g / p ^ k) % p = p - 1 := by
  have hp_pos : 0 < p := by omega
  induction a generalizing g with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    have hpow_pos : 0 < p ^ a := pow_pos hp_pos a
    have hmod_div : (g % p ^ (a + 1)) / p = (g / p) % p ^ a := by
      rw [pow_succ']
      exact nat_mod_mul_div g p (p ^ a) hp_pos hpow_pos
    have hmod_mod : (g % p ^ (a + 1)) % p = g % p := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hdecomp : g % p ^ (a + 1) = p * ((g / p) % p ^ a) + g % p := by
      rw [← hmod_div, ← hmod_mod]
      exact (Nat.div_add_mod (g % p ^ (a + 1)) p).symm
    have htarget : p ^ (a + 1) - 1 = p * (p ^ a - 1) + (p - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have : p ≤ p * p ^ a := Nat.le_mul_of_pos_right p hpow_pos
      omega
    have hmod_lt : g % p < p := Nat.mod_lt g hp_pos
    have hq_lt : (g / p) % p ^ a < p ^ a := Nat.mod_lt (g / p) hpow_pos
    constructor
    · intro h k hk
      have hdiv_eq : (g % p ^ (a + 1)) / p = p ^ a - 1 := by
        rw [h, htarget, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
      have hmod_eq : (g % p ^ (a + 1)) % p = p - 1 := by
        rw [h, htarget, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      rw [hmod_div] at hdiv_eq
      rw [hmod_mod] at hmod_eq
      cases k with
      | zero => simpa using hmod_eq
      | succ k =>
        have hrec := (ih (g / p)).mp hdiv_eq k (by omega)
        simpa only [pow_succ', Nat.div_div_eq_div_mul] using hrec
    · intro hall
      have h0 : g % p = p - 1 := by simpa using hall 0 (by omega)
      have hhi : (g / p) % p ^ a = p ^ a - 1 := by
        apply (ih (g / p)).mpr
        intro k hk
        have hstep := hall (k + 1) (by omega)
        simpa only [pow_succ', Nat.div_div_eq_div_mul] using hstep
      rw [hdecomp, htarget, h0, hhi]

/-- **Theorem 4(a) (`thm:lucas`(a))**: Exact Lucas cancellation iff criterion.
For prime `p`, `1 ≤ L`, and `M = L + g`:
`choose M L != 0 (mod p)` AND `forall 1 <= j < L, choose (M - j) (L - j) = 0 (mod p)`
if and only if
`L = p^{v_p(L)}` (i.e. `L` is a power of `p`), `g % L = L - 1`, and `(g / L + 1 : ZMod p) != 0`. -/
theorem lucas_cancellation_iff (p : ℕ) [Fact p.Prime] {L : ℕ} (hL : 1 ≤ L) (g : ℕ) :
    let M := L + g
    ((((M.choose L : ℕ) : ZMod p) ≠ 0) ∧
      ∀ j : ℕ, 1 ≤ j → j < L → (((M - j).choose (L - j) : ℕ) : ZMod p) = 0) ↔
    (L = pPart p L ∧ g % L = L - 1 ∧ (((g / L + 1 : ℕ) : ZMod p) ≠ 0)) := by
  have hp : p.Prime := Fact.out
  dsimp only
  constructor
  · rintro ⟨hconst, hmid⟩
    have hL_eq : L = pPart p L := by
      have hle : pPart p L ≤ L := pPart_le (by omega)
      by_contra hne
      have hlt : pPart p L < L := lt_of_le_of_ne hle (Ne.symm hne)
      have hsurv := lucas_survival_at_pPart p hlt hconst
      have hpos : 1 ≤ pPart p L := pPart_pos hp L
      exact hsurv (hmid (pPart p L) hpos hlt)
    set a := L.factorization p
    have hLa : L = p ^ a := hL_eq
    have hconst_eval : (((L + g).choose L : ℕ) : ZMod p) = ((g / L + 1 : ℕ) : ZMod p) := by
      rw [hLa, choose_zmod_eq_mod_pow_mul_div_pow p a]
      have hpow_pos : 0 < p ^ a := pow_pos hp.pos a
      have hm1 : (p ^ a + g) % p ^ a = g % p ^ a := Nat.add_mod_left _ _
      have hm2 : p ^ a % p ^ a = 0 := Nat.mod_self _
      have hd1 : (p ^ a + g) / p ^ a = g / p ^ a + 1 := by
        rw [add_comm, Nat.add_div_right g hpow_pos]
      have hd2 : p ^ a / p ^ a = 1 := Nat.div_self hpow_pos
      rw [hm1, hm2, hd1, hd2, Nat.choose_zero_right, Nat.choose_one_right]
      simp
    refine ⟨hL_eq, ?_, by rwa [← hconst_eval]⟩
    rw [hLa]
    apply (mod_pow_eq_sub_one_iff p a g hp.two_le).mpr
    intro k hk
    by_contra hne
    have hlt_p : (g / p ^ k) % p < p - 1 := by
      have := Nat.mod_lt (g / p ^ k) hp.pos
      omega
    have hpk_lt : p ^ k < L := by
      rw [hLa]
      exact Nat.pow_lt_pow_right hp.one_lt hk
    have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    set j := L - p ^ k
    have hj1 : 1 ≤ j := by omega
    have hj2 : j < L := by omega
    have hLj : L - j = p ^ k := by omega
    have hMj : L + g - j = p ^ k + g := by omega
    have hzero := hmid j hj1 hj2
    rw [hMj, hLj, Nat.choose_symm_add] at hzero
    have hne0 : (((p ^ k + g).choose g : ℕ) : ZMod p) ≠ 0 := by
      apply (choose_add_ne_zero_mod_p_iff p (p ^ k) g).mpr
      intro m
      by_cases hmk : m = k
      · subst hmk
        rw [Nat.div_self (pow_pos hp.pos m), Nat.mod_eq_of_lt hp.one_lt]
        omega
      · by_cases hlt : m < k
        · have hdiv : p ^ k / p ^ m = p ^ (k - m) := by
            have hsplit : p ^ k = p ^ m * p ^ (k - m) := by
              rw [← pow_add, Nat.add_sub_of_le hlt.le]
            rw [hsplit, Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]
          have hmod0 : (p ^ k / p ^ m) % p = 0 := by
            rw [hdiv]
            exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
          rw [hmod0, zero_add]
          exact Nat.mod_lt _ hp.pos
        · have hlt2 : p ^ k < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
          rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod, zero_add]
          exact Nat.mod_lt _ hp.pos
    exact hne0 hzero
  · rintro ⟨hL_eq, hg_mod, hdiv_ne⟩
    set a := L.factorization p
    have hLa : L = p ^ a := hL_eq
    have hpow_pos : 0 < p ^ a := pow_pos hp.pos a
    have hconst_eval : (((L + g).choose L : ℕ) : ZMod p) = ((g / L + 1 : ℕ) : ZMod p) := by
      rw [hLa, choose_zmod_eq_mod_pow_mul_div_pow p a]
      have hm1 : (p ^ a + g) % p ^ a = g % p ^ a := Nat.add_mod_left _ _
      have hm2 : p ^ a % p ^ a = 0 := Nat.mod_self _
      have hd1 : (p ^ a + g) / p ^ a = g / p ^ a + 1 := by
        rw [add_comm, Nat.add_div_right g hpow_pos]
      have hd2 : p ^ a / p ^ a = 1 := Nat.div_self hpow_pos
      rw [hm1, hm2, hd1, hd2, Nat.choose_zero_right, Nat.choose_one_right]
      simp
    refine ⟨by rwa [hconst_eval], ?_⟩
    intro j hj1 hj2
    set r := L - j
    have hr1 : 1 ≤ r := by omega
    have hr_lt : r < p ^ a := by omega
    have hMj : L + g - j = r + g := by omega
    rw [hMj, Nat.choose_symm_add]
    by_contra hne0
    have hnc := (choose_add_ne_zero_mod_p_iff p r g).mp hne0
    have hdigits_g : ∀ k < a, (g / p ^ k) % p = p - 1 :=
      (mod_pow_eq_sub_one_iff p a g hp.two_le).mp (by rwa [← hLa])
    have hdigits_r0 : ∀ k < a, (r / p ^ k) % p = 0 := by
      intro k hk
      have h1 := hnc k
      have h2 := hdigits_g k hk
      omega
    -- All lowest `a` base-`p` digits of `r` are `0`, so `p ^ a ∣ r`, contradicting `1 ≤ r < p ^ a`.
    have hdvd_r : ∀ b ≤ a, p ^ b ∣ r := by
      intro b
      induction b with
      | zero => intro _; simp
      | succ b ih =>
        intro hb
        have hprev : p ^ b ∣ r := ih (by omega)
        rcases hprev with ⟨q, hq⟩
        have hq0 : q % p = 0 := by
          have := hdigits_r0 b (by omega)
          rwa [hq, Nat.mul_div_cancel_left _ (pow_pos hp.pos b)] at this
        rcases Nat.dvd_of_mod_eq_zero hq0 with ⟨q', rfl⟩
        refine ⟨q', ?_⟩
        rw [hq, pow_succ]
        ring
    have hpa_dvd : p ^ a ∣ r := hdvd_r a le_rfl
    have hle := Nat.le_of_dvd (by omega : 0 < r) hpa_dvd
    omega

/-- Minimality of `M = 2L - 1` in Theorem 4(a): any cancelling `M = L + g` satisfies `2 * L - 1 ≤ M`,
and `g = L - 1` (i.e. `M = 2 * L - 1`) achieves cancellation whenever `L = p^a`. -/
theorem lucas_minimal_M (p : ℕ) [Fact p.Prime] {L : ℕ} (hL : 1 ≤ L) :
    (∀ g : ℕ,
      (((L + g).choose L : ℕ) : ZMod p) ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → j < L → (((L + g - j).choose (L - j) : ℕ) : ZMod p) = 0) →
      2 * L - 1 ≤ L + g) ∧
    (L = pPart p L →
      ((((L + (L - 1)).choose L : ℕ) : ZMod p) ≠ 0) ∧
      ∀ j : ℕ, 1 ≤ j → j < L → (((L + (L - 1) - j).choose (L - j) : ℕ) : ZMod p) = 0) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_⟩
  · intro g hconst hmid
    rcases (lucas_cancellation_iff p hL g).mp ⟨hconst, hmid⟩ with ⟨_, hg_mod, _⟩
    have hge : L - 1 ≤ g := by
      have := Nat.mod_le g L
      omega
    omega
  · intro hLp
    apply (lucas_cancellation_iff p hL (L - 1)).mpr
    refine ⟨hLp, Nat.mod_eq_of_lt (by omega), ?_⟩
    rw [Nat.div_eq_of_lt (by omega : L - 1 < L)]
    simp

/-- `choose L (pPart p L)` is ALWAYS nonzero modulo `p` for every `L >= 1`. -/
lemma choose_pPart_ne_zero_zmod (p : ℕ) [Fact p.Prime] {L : ℕ} (hL : 1 ≤ L) :
    ((L.choose (pPart p L) : ℕ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  set Q₀ := pPart p L
  have hQle : Q₀ ≤ L := pPart_le hL
  have hQpos : 0 < Q₀ := pPart_pos hp L
  have hL_split : L = (L - Q₀) + Q₀ := (Nat.sub_add_cancel hQle).symm
  rw [hL_split]
  apply (choose_add_ne_zero_mod_p_iff p (L - Q₀) Q₀).mpr
  intro k
  set v := L.factorization p
  set u := L / Q₀
  have hL_eq : L = Q₀ * u := (Nat.mul_div_cancel' (pPart_dvd p L)).symm
  have hsub_eq : L - Q₀ = Q₀ * (u - 1) := by
    rw [hL_eq, Nat.mul_sub_left_distrib, mul_one]
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hupos
    · rw [hu0, mul_zero] at hL_eq; omega
    · exact hupos
  have hndvd : ¬ p ∣ u := not_dvd_div_pPart hp hL
  have hu_mod_pos : 0 < u % p := by
    by_contra h0
    exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
  by_cases hkv : k = v
  · subst hkv
    have hQdiv : (Q₀ / p ^ v) % p = 1 := by
      change (p ^ v / p ^ v) % p = 1
      rw [Nat.div_self (pow_pos hp.pos v), Nat.mod_eq_of_lt hp.one_lt]
    have hSdiv : ((L - Q₀) / p ^ v) % p = u % p - 1 := by
      rw [hsub_eq]
      change (p ^ v * (u - 1) / p ^ v) % p = u % p - 1
      rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos v)]
      have hu_eq : u = p * (u / p) + u % p := (Nat.div_add_mod u p).symm
      have hu1_eq : u - 1 = p * (u / p) + (u % p - 1) := by omega
      have hlt : u % p - 1 < p := by
        have := Nat.mod_lt u hp.pos
        omega
      conv_lhs => rw [hu1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hQdiv, hSdiv]
    have := Nat.mod_lt u hp.pos
    omega
  · have hQdiv : (Q₀ / p ^ k) % p = 0 := by
      by_cases hlt : k < v
      · have hsplit : Q₀ = p ^ k * p ^ (v - k) := by
          change p ^ v = p ^ k * p ^ (v - k)
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hsplit, Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]
        exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
      · have hlt2 : Q₀ < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
        rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]
    rw [hQdiv, add_zero]
    exact Nat.mod_lt _ hp.pos

/-- **Theorem 4(a) universal weighted squarefree sum obstruction**:
For ANY finite index set `ι`, ANY family `S_L` of `L`-subsets of `ι`, and ANY weights
`c : Finset ι → ZMod p` with `∑ I ∈ S_L, c I = 1`:
1. The sum over all `Q_0`-subsets `J` of the total weight of `I ∈ S_L` containing `J`
   equals `(L.choose Q_0 : ZMod p) ≠ 0`.
2. In particular, there ALWAYS exists a `Q_0`-subset `J` whose coefficient
   `∑ I ∈ S_L.filter (fun I => J ⊆ I), c I` in `∑ I ∈ S_L, c I • ∏ i ∈ I, (1 + y_i)` is nonzero! -/
theorem weighted_squarefree_obstruction (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (hL : 1 ≤ L) (S_L : Finset (Finset ι)) (hcard : ∀ I ∈ S_L, I.card = L)
    (c : Finset ι → ZMod p) (hc : ∑ I ∈ S_L, c I = 1) :
    (∑ J ∈ (Finset.univ : Finset ι).powersetCard (pPart p L),
        ∑ I ∈ S_L.filter (fun I => J ⊆ I), c I) = ((L.choose (pPart p L) : ℕ) : ZMod p) ∧
    ∃ J ∈ (Finset.univ : Finset ι).powersetCard (pPart p L),
      (∑ I ∈ S_L.filter (fun I => J ⊆ I), c I) ≠ 0 := by
  set Q₀ := pPart p L
  have hsum :
      (∑ J ∈ (Finset.univ : Finset ι).powersetCard Q₀,
          ∑ I ∈ S_L.filter (fun I => J ⊆ I), c I) = ((L.choose Q₀ : ℕ) : ZMod p) := by
    calc
      (∑ J ∈ (Finset.univ : Finset ι).powersetCard Q₀,
          ∑ I ∈ S_L.filter (fun I => J ⊆ I), c I)
          = ∑ J ∈ (Finset.univ : Finset ι).powersetCard Q₀,
              ∑ I ∈ S_L, if J ⊆ I then c I else 0 := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ I ∈ S_L, ∑ J ∈ (Finset.univ : Finset ι).powersetCard Q₀,
              if J ⊆ I then c I else 0 := Finset.sum_comm
      _ = ∑ I ∈ S_L, ∑ _J ∈ I.powersetCard Q₀, c I := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext J
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
      _ = ∑ I ∈ S_L, ((L.choose Q₀ : ℕ) : ZMod p) * c I := by
            refine Finset.sum_congr rfl fun I hI => ?_
            rw [Finset.sum_const, Finset.card_powersetCard, hcard I hI, nsmul_eq_mul]
      _ = ((L.choose Q₀ : ℕ) : ZMod p) * ∑ I ∈ S_L, c I := (Finset.mul_sum _ _ _).symm
      _ = ((L.choose Q₀ : ℕ) : ZMod p) := by rw [hc, mul_one]
  refine ⟨hsum, ?_⟩
  have hne : ((L.choose Q₀ : ℕ) : ZMod p) ≠ 0 := choose_pPart_ne_zero_zmod p hL
  by_contra hall
  push Not at hall
  have h0 : (∑ J ∈ (Finset.univ : Finset ι).powersetCard Q₀,
      ∑ I ∈ S_L.filter (fun I => J ⊆ I), c I) = 0 := Finset.sum_eq_zero hall
  exact hne (hsum.symm.trans h0)

end LucasCriterion

section PrescribedLengthPGroup

/-- **Theorem 4(b) (`thm:lucas`(b)), eq. (4.1)**:
Unconditional prescribed-length EGZ bound for mixed `p`-groups `G = PGroup p e`:
for `Q = p^k` with `∀ i, e i ≤ k`, `Q ∣ L`, and `Q_0 = pPart p L`,
`s_L(G) <= s_{Q_0}(G) + L - Q_0 <= 1 + L - Q_0 + 2(Q_0 - 1) B(floor(S / Q_0))`. -/
theorem sLenConst_pgroup_prescribed_le {p n k L : ℕ} [Fact p.Prime] (e : Fin n → ℕ)
    (hek : ∀ i, e i ≤ k) (hL : 0 < L) (hQL : p ^ k ∣ L) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
    let Q₀ := pPart p L
    sLenConst (PGroup p e) L ≤ sLenConst (PGroup p e) Q₀ + L - Q₀ ∧
    sLenConst (PGroup p e) Q₀ + L - Q₀ ≤
      1 + L - Q₀ + 2 * (Q₀ - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / Q₀) := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  set v := L.factorization p
  set Q₀ := pPart p L
  have hk_le_v : k ≤ v := (hp.pow_dvd_iff_le_factorization hL.ne').mp hQL
  have hev : ∀ i, e i ≤ v := fun i => (hek i).trans hk_le_v
  have hQ₀_pos : 0 < Q₀ := pPart_pos hp L
  have hQ₀_le : Q₀ ≤ L := pPart_le hL
  rcases pPart_dvd p L with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht; omega
  have hexp_dvd : AddMonoid.exponent (PGroup p e) ∣ Q₀ := by
    change AddMonoid.exponent (∀ i : Fin n, ZMod (p ^ e i)) ∣ p ^ v
    rw [addMonoidExponent_pi_zmod (fun i => p ^ e i) (fun i => pow_pos hp.pos (e i))]
    exact Finset.lcm_dvd fun i _ => Nat.pow_dvd_pow p (hev i)
  have hmul_step := sLenConst_mul_le (G := PGroup p e) hQ₀_pos ht_pos hexp_dvd
  have hLt : t * Q₀ = L := by rw [mul_comm, ← ht]
  rw [hLt] at hmul_step
  have hQ₀_bound := sLenConst_mixed_pgroup_primePow_le (p := p) (k := v) e hev
  have htQ_sub : (t - 1) * Q₀ = L - Q₀ := by
    rw [Nat.sub_mul, one_mul, hLt]
  rw [htQ_sub] at hmul_step
  have h1 : sLenConst (PGroup p e) L ≤ sLenConst (PGroup p e) Q₀ + L - Q₀ := by omega
  have h2 : sLenConst (PGroup p e) Q₀ + L - Q₀ ≤
      1 + L - Q₀ + 2 * (Q₀ - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / Q₀) := by
    change sLenConst (PGroup p e) (p ^ v) + L - p ^ v ≤
      1 + L - p ^ v + 2 * (p ^ v - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / p ^ v)
    omega
  exact ⟨h1, h2⟩

/-- **Theorem 4(b) exact small-capacity regime**:
Whenever `S = olsonCap (qOf p e) < Q_0 = pPart p L` and `p^k ∣ L` (`∀ i, e i ≤ k`),
we have the EXACT equality `s_L(G) = L + S`! -/
theorem sLenConst_pgroup_eq_add_olsonCap {p n k L : ℕ} [Fact p.Prime] (e : Fin n → ℕ)
    (hek : ∀ i, e i ≤ k) (hL : 0 < L) (hQL : p ^ k ∣ L)
    (hSlt : olsonCap (qOf p e) < pPart p L) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
    sLenConst (PGroup p e) L = L + olsonCap (qOf p e) := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  set v := L.factorization p
  set Q₀ := pPart p L
  set S := olsonCap (qOf p e)
  have hQ₀_pos : 0 < Q₀ := pPart_pos hp L
  have hQ₀_le : Q₀ ≤ L := pPart_le hL
  have hk_le_v : k ≤ v := (hp.pow_dvd_iff_le_factorization hL.ne').mp hQL
  have hev : ∀ i, e i ≤ v := fun i => (hek i).trans hk_le_v
  apply le_antisymm
  · -- Upper bound `s_L(G) <= L + S` via `s_{Q_0}(G) <= Q_0 + S` and `s_L <= s_{Q_0} + L - Q_0`.
    have hQ₀_le_add : sLenConst (PGroup p e) Q₀ ≤ Q₀ + S := by
      apply sLenConst_le
      intro a
      let y : Fin (Q₀ + S) → GroupRing p (PGroup p e) := fun i => Xbasis (a i) - 1
      have hXeq : (fun i => Xbasis (a i)) = (fun i => (1 : GroupRing p (PGroup p e)) + y i) := by
        ext i; simp [y]
      have hsym := elemSymm_add_const (M := Q₀ + S) (L := Q₀) (Nat.le_add_right Q₀ S)
        (1 : GroupRing p (PGroup p e)) y
      rw [← hXeq] at hsym
      simp only [one_pow, mul_one] at hsym
      have hcast_eq : ∀ c : ℕ, ((c : ℕ) : GroupRing p (PGroup p e)) =
          ((c : ZMod p) • (1 : GroupRing p (PGroup p e))) := fun c => by
        rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
      have hSlt' : S < p ^ v := hSlt
      have hQpos' : 0 < p ^ v := hQ₀_pos
      have hterm0 : (((Q₀ + S - 0).choose (Q₀ - 0) : ℕ) : ZMod p) = 1 := by
        simp only [Nat.sub_zero]
        change (((p ^ v + S).choose (p ^ v) : ℕ) : ZMod p) = 1
        rw [choose_zmod_eq_mod_pow_mul_div_pow p v]
        have hm1 : (p ^ v + S) % p ^ v = S := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hSlt']
        have hm2 : p ^ v % p ^ v = 0 := Nat.mod_self _
        have hd1 : (p ^ v + S) / p ^ v = 1 := by
          rw [Nat.add_div_left S hQpos', Nat.div_eq_of_lt hSlt', zero_add]
        have hd2 : p ^ v / p ^ v = 1 := Nat.div_self hQpos'
        rw [hm1, hm2, hd1, hd2]
        simp
      have hmid_zero : ∀ j ∈ Finset.range (Q₀ + 1), j ≠ 0 →
          (((Q₀ + S - j).choose (Q₀ - j) : ℕ) : GroupRing p (PGroup p e)) * elemSymm j y = 0 := by
        intro j hj hj0
        have hjle : j ≤ p ^ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjS : j ≤ S
        · have hcoeff0 : (((Q₀ + S - j).choose (Q₀ - j) : ℕ) : ZMod p) = 0 := by
            change (((p ^ v + S - j).choose (p ^ v - j) : ℕ) : ZMod p) = 0
            rw [choose_zmod_eq_mod_pow_mul_div_pow p v]
            have hm1 : (p ^ v + S - j) % p ^ v = S - j := by
              have hrewrite : p ^ v + S - j = p ^ v + (S - j) := by omega
              rw [hrewrite, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hm2 : (p ^ v - j) % p ^ v = p ^ v - j := Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2, Nat.choose_eq_zero_of_lt (by omega)]
            simp
          rw [hcast_eq, hcoeff0, zero_smul, zero_mul]
        · have hy_mem : ∀ i, y i ∈ augIdeal p e := fun i => by
            rw [augIdeal_eq_ker_augHom]
            simp [y, augHom_Xbasis]
          have helem_zero : elemSymm j y = 0 := by
            unfold elemSymm
            refine Finset.sum_eq_zero fun I hI => ?_
            have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
            have hprod_mem : ∏ i ∈ I, y i ∈ augIdeal p e ^ j := by
              rw [← hIcard]
              clear hIcard hI
              induction I using Finset.induction_on with
              | empty => simp
              | insert a s ha ihs =>
                rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
                exact Ideal.mul_mem_mul (hy_mem a) ihs
            have hpow_le : augIdeal p e ^ j ≤ augIdeal p e ^ (S + 1) :=
              Ideal.pow_le_pow_right (by omega)
            have hbot := augIdeal_pow_olsonCap_succ_eq_bot (p := p) e
            have hmem_bot : ∏ i ∈ I, y i ∈ (⊥ : Ideal (GroupRing p (PGroup p e))) :=
              hbot ▸ hpow_le hprod_mem
            exact Ideal.mem_bot.mp hmem_bot
          rw [helem_zero, mul_zero]
      have hsym_eq : elemSymm Q₀ (fun i => (Xbasis (p := p) (a i) : GroupRing p (PGroup p e))) = 1 := by
        rw [hsym, Finset.sum_eq_single 0]
        · rw [hcast_eq, hterm0, one_smul, one_mul, elemSymm_zero]
        · intro j hj hj0; exact hmid_zero j hj hj0
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      have hcoeff : (elemSymm Q₀ (fun i => (Xbasis (p := p) (a i) : GroupRing p (PGroup p e)))).coeff 0 = (1 : ZMod p) := by
        rw [hsym_eq]
        change (AddMonoidAlgebra.single (0 : PGroup p e) (1 : ZMod p)).coeff 0 = 1
        simp
      unfold elemSymm at hcoeff
      have hprod_X : ∀ I : Finset (Fin (Q₀ + S)),
          ∏ i ∈ I, (Xbasis (p := p) (a i) : GroupRing p (PGroup p e)) =
            Xbasis (p := p) (∑ i ∈ I, a i) := fun I => (Xbasis_sum I a).symm
      simp_rw [hprod_X] at hcoeff
      have hex : ∃ I ∈ (Finset.univ : Finset (Fin (Q₀ + S))).powersetCard Q₀,
          (Xbasis (p := p) (∑ i ∈ I, a i)).coeff 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : (∑ I ∈ (Finset.univ : Finset (Fin (Q₀ + S))).powersetCard Q₀,
            Xbasis (p := p) (∑ i ∈ I, a i)).coeff 0 = 0 := by
          have hlin : ∀ s : Finset (Finset (Fin (Q₀ + S))),
              (∑ I ∈ s, (Xbasis (p := p) (∑ i ∈ I, a i))).coeff 0 =
                ∑ I ∈ s, (Xbasis (p := p) (∑ i ∈ I, a i)).coeff 0 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert I s hI ihs =>
              rw [Finset.sum_insert hI, Finset.sum_insert hI, AddMonoidAlgebra.coeff_add,
                Finsupp.add_apply, ihs]
          rw [hlin]
          exact Finset.sum_eq_zero hall
        rw [h0] at hcoeff
        exact zero_ne_one hcoeff
      rcases hex with ⟨I, hI, hInz⟩
      refine ⟨I, (Finset.mem_powersetCard.mp hI).2, ?_⟩
      simp only [Xbasis, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hInz
      by_contra hne
      exact hInz (ite_eq_right hne)
    have hstep := (sLenConst_pgroup_prescribed_le e hek hL hQL).1
    change sLenConst (PGroup p e) L ≤ sLenConst (PGroup p e) Q₀ + L - Q₀ at hstep
    omega
  · -- Lower bound `L + S <= s_L(G)`: `L - 1` zeros plus `q_i - 1` copies of standard basis `e_i`.
    have hnot : ¬ HasZeroSumLen (PGroup p e) L (L + S - 1) := by
      intro hhas
      let idxType := Fin (L - 1) ⊕ Σ i : Fin n, Fin (p ^ e i - 1)
      have hcard : Fintype.card idxType = L + S - 1 := by
        simp only [idxType, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
        unfold S olsonCap qOf
        omega
      let eqv : Fin (L + S - 1) ≃ idxType := (Fintype.equivFinOfCardEq hcard).symm
      let seq : Fin (L + S - 1) → PGroup p e := fun r =>
        match eqv r with
        | Sum.inl _ => 0
        | Sum.inr ⟨i, _⟩ => Pi.single i (1 : ZMod (p ^ e i))
      rcases hhas seq with ⟨I, hIcard, hIsum⟩
      -- If every element of `I` mapped to `Sum.inl _`, then `I.card <= L - 1 < L`, contradiction.
      have hex_inr : ∃ r ∈ I, ∃ (i : Fin n) (t : Fin (p ^ e i - 1)), eqv r = Sum.inr ⟨i, t⟩ := by
        by_contra hall
        push Not at hall
        have hinl : ∀ r ∈ I, ∃ u : Fin (L - 1), eqv r = Sum.inl u := by
          intro r hr
          cases h : eqv r with
          | inl u => exact ⟨u, rfl⟩
          | inr v => exact (hall r hr v.1 v.2 h).elim
        let f : I → Fin (L - 1) := fun r => Classical.choose (hinl r.1 r.2)
        have hfinj : Function.Injective f := by
          intro r₁ r₂ hEq
          dsimp only [f] at hEq
          apply Subtype.ext
          apply eqv.injective
          rw [Classical.choose_spec (hinl r₁.1 r₁.2), Classical.choose_spec (hinl r₂.1 r₂.2), hEq]
        have hle := Fintype.card_le_of_injective f hfinj
        simp only [Fintype.card_coe, hIcard, Fintype.card_fin] at hle
        omega
      rcases hex_inr with ⟨r₀, hr₀I, i₀, t₀, hr₀_eq⟩
      -- Count elements of `I` whose image is `Sum.inr ⟨i₀, _⟩`.
      let J := I.filter (fun r => ∃ t : Fin (p ^ e i₀ - 1), eqv r = Sum.inr ⟨i₀, t⟩)
      have hJpos : 0 < J.card :=
        Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr₀I, ⟨t₀, hr₀_eq⟩⟩⟩
      have hJle : J.card ≤ p ^ e i₀ - 1 := by
        let g : J → Fin (p ^ e i₀ - 1) := fun r =>
          Classical.choose (Finset.mem_filter.mp r.2).2
        have hginj : Function.Injective g := by
          intro r₁ r₂ hEq
          dsimp only [g] at hEq
          apply Subtype.ext
          apply eqv.injective
          have h1 := Classical.choose_spec (Finset.mem_filter.mp r₁.2).2
          have h2 := Classical.choose_spec (Finset.mem_filter.mp r₂.2).2
          rw [h1, h2, hEq]
        have hle := Fintype.card_le_of_injective g hginj
        simpa using hle
      have hcoord : (∑ r ∈ I, seq r) i₀ = (J.card : ZMod (p ^ e i₀)) := by
        rw [Finset.sum_apply]
        have hterm : ∀ r ∈ I, seq r i₀ =
            if (∃ t : Fin (p ^ e i₀ - 1), eqv r = Sum.inr ⟨i₀, t⟩) then (1 : ZMod (p ^ e i₀)) else 0 := by
          intro r _
          cases h : eqv r with
          | inl u =>
            simp only [seq, h, Pi.zero_apply]
            have hnot : ¬ ∃ t : Fin (p ^ e i₀ - 1), Sum.inl u = (Sum.inr ⟨i₀, t⟩ : idxType) := by
              rintro ⟨_, hc⟩; exact Sum.inl_ne_inr hc
            exact (ite_eq_right hnot).symm
          | inr v =>
            rcases v with ⟨i, t⟩
            simp only [seq, h]
            by_cases hii₀ : i = i₀
            · subst hii₀
              have hex' : ∃ t' : Fin (p ^ e i - 1),
                  (Sum.inr ⟨i, t⟩ : idxType) = Sum.inr ⟨i, t'⟩ := ⟨t, rfl⟩
              rw [Pi.single_eq_same, ite_eq_left hex']
            · have hnot : ¬ ∃ t' : Fin (p ^ e i₀ - 1),
                  (Sum.inr ⟨i, t⟩ : idxType) = Sum.inr ⟨i₀, t'⟩ := by
                rintro ⟨t', hc⟩
                have := Sum.inr.inj hc
                exact hii₀ (congrArg Sigma.fst this)
              rw [Pi.single_eq_of_ne (Ne.symm hii₀), ite_eq_right hnot]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        simp [J]
      have h0 : (J.card : ZMod (p ^ e i₀)) = 0 := by
        rw [← hcoord, hIsum]; rfl
      have hdvd : p ^ e i₀ ∣ J.card := (ZMod.natCast_eq_zero_iff J.card (p ^ e i₀)).mp h0
      have hge := Nat.le_of_dvd hJpos hdvd
      omega
    have hexp_dvd : AddMonoid.exponent (PGroup p e) ∣ L := by
      change AddMonoid.exponent (∀ i : Fin n, ZMod (p ^ e i)) ∣ L
      rw [addMonoidExponent_pi_zmod (fun i => p ^ e i) (fun i => pow_pos hp.pos (e i))]
      exact (Finset.lcm_dvd fun i _ => Nat.pow_dvd_pow p (hek i)).trans hQL
    have hlt := lt_sLenConst_of_not_hasZeroSumLen hL hexp_dvd hnot
    omega

/-- **Theorem 4(b) for `F_p^n` at `L = k * p`**:
Achieves the exponential base `Gamma_{p, p^{1 + v_p(k)}} = Gamma_{p, pPart p (k * p)}`. -/
theorem sLenConst_fin_zmod_mul_le_Gamma {p n k : ℕ} [Fact p.Prime] (hn : 0 < n) (hk : 0 < k) :
    let L := k * p
    let Q₀ := pPart p L
    sLenConst (Fin n → ZMod p) L ≤
      1 + L - Q₀ + 2 * (Q₀ - 1) * MCount p n (n * (p - 1) / Q₀) ∧
    (sLenConst (Fin n → ZMod p) L : ℝ) ≤
      1 + (L - Q₀ : ℕ) + 2 * (Q₀ - 1 : ℕ) * (Gamma p Q₀) ^ n := by
  have hp : p.Prime := Fact.out
  set L := k * p
  set Q₀ := pPart p L
  have hL : 0 < L := Nat.mul_pos hk hp.pos
  have hpL : p ^ 1 ∣ L := by rw [pow_one]; exact dvd_mul_left p k
  let e : Fin n → ℕ := fun _ => 1
  have he1 : ∀ i, e i ≤ 1 := fun _ => le_rfl
  have hpg := sLenConst_pgroup_prescribed_le (p := p) (k := 1) (L := L) e he1 hL hpL
  have hpg_le : sLenConst (PGroup p e) L ≤
      1 + L - Q₀ + 2 * (Q₀ - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / Q₀) :=
    hpg.1.trans hpg.2
  have eqv : PGroup p e ≃+ (Fin n → ZMod p) :=
    AddEquiv.piCongrRight fun _ => (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
  have hq : qOf p e = fun _ => p := by ext i; simp [qOf, e]
  have hS : olsonCap (qOf p e) = n * (p - 1) := by
    rw [hq]; unfold olsonCap; simp
  have hbox : boxCount (qOf p e) (olsonCap (qOf p e) / Q₀) = MCount p n (n * (p - 1) / Q₀) := by
    rw [hS, hq]; rfl
  rw [sLenConst_eq_of_addEquiv eqv, hbox] at hpg_le
  refine ⟨hpg_le, ?_⟩
  have hQ₀_pos : 0 < Q₀ := pPart_pos hp L
  have hQ₀_ge2 : 2 ≤ Q₀ := by
    have hv1 : 1 ≤ L.factorization p := (hp.pow_dvd_iff_le_factorization hL.ne').mp hpL
    have hp_dvd : p ∣ Q₀ := by
      change p ∣ p ^ (L.factorization p)
      exact dvd_pow_self p (by omega)
    exact hp.two_le.trans (Nat.le_of_dvd hQ₀_pos hp_dvd)
  have hM_real : (MCount p n (n * (p - 1) / Q₀) : ℝ) ≤ (Gamma p Q₀) ^ n :=
    MCount_le_Gamma_pow hp.two_le hQ₀_ge2 hn
  have hnat_cast : (sLenConst (Fin n → ZMod p) L : ℝ) ≤
      (1 + L - Q₀ + 2 * (Q₀ - 1) * MCount p n (n * (p - 1) / Q₀) : ℕ) := by
    exact_mod_cast hpg_le
  have hQ₀_le_L : Q₀ ≤ L := pPart_le hL
  have hQ₀_ge1 : 1 ≤ Q₀ := hQ₀_pos
  have hsplit_nat : 1 + L - Q₀ = 1 + (L - Q₀) := by omega
  rw [hsplit_nat] at hnat_cast
  push_cast at hnat_cast
  have hmul_nonneg : (0 : ℝ) ≤ 2 * ((Q₀ - 1 : ℕ) : ℝ) := by positivity
  have hstep : 2 * ((Q₀ - 1 : ℕ) : ℝ) * (MCount p n (n * (p - 1) / Q₀) : ℝ) ≤
      2 * ((Q₀ - 1 : ℕ) : ℝ) * (Gamma p Q₀) ^ n :=
    mul_le_mul_of_nonneg_left hM_real hmul_nonneg
  have hcast_Q : ((Q₀ - 1 : ℕ) : ℝ) = (Q₀ : ℝ) - 1 := by
    rw [Nat.cast_sub hQ₀_ge1, Nat.cast_one]
  have hcast_LQ : ((L - Q₀ : ℕ) : ℝ) = (L : ℝ) - (Q₀ : ℝ) := by
    rw [Nat.cast_sub hQ₀_le_L]
  have hgoal_eq : (1 : ℝ) + ((L - Q₀ : ℕ) : ℝ) + 2 * ((Q₀ - 1 : ℕ) : ℝ) * (MCount p n (n * (p - 1) / Q₀) : ℝ) =
      1 + ((L : ℝ) - (Q₀ : ℝ)) + 2 * ((Q₀ : ℝ) - 1) * (MCount p n (n * (p - 1) / Q₀) : ℝ) := by
    rw [hcast_Q, hcast_LQ]
  linarith

end PrescribedLengthPGroup

section CompositeLengthAllocations

/-- Recursive cost for Theorem 4(c), eq. (4.2): given `m : Fin n → ℕ`, prime-layer allocation
list `spec : List (ℕ × ℕ)` of pairs `(q_t, a_t)` (meaning layer length `L_t = q_t ^ (1 + a_t)`),
and leftover multiplier `k' >= 1`. -/
def compAllocCost {n : ℕ} : (Fin n → ℕ) → List (ℕ × ℕ) → ℕ → ℕ
  | _, [], k' => k' - 1
  | m, (q, a) :: rest, k' =>
    let L₀ := q ^ (1 + a)
    let r₀ := (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card
    2 * (L₀ - 1) * MCount q r₀ (r₀ * (q - 1) / L₀) +
      L₀ * compAllocCost (fun i => m i / Nat.gcd (m i) q) rest k'

/-- Product of allocated layer lengths `∏_t q_t ^ (1 + a_t)`. -/
def compAllocLen : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, a) :: rest => q ^ (1 + a) * compAllocLen rest

/-- Single layer summand for `compAllocCost_eq_sum`. -/
def compAllocLayerTerm {n : ℕ} (m : Fin n → ℕ) (spec : List (ℕ × ℕ)) (t : Fin spec.length) : ℕ :=
  let q := (spec.get t).1
  let a := (spec.get t).2
  let L := q ^ (1 + a)
  let m_cur := ((spec.take t.1).map Prod.fst).foldl
    (fun cur r => fun j => cur j / Nat.gcd (cur j) r) m
  let r := (Finset.univ.filter (fun i : Fin n => q ∣ m_cur i)).card
  compAllocLen (spec.take t.1) * (2 * (L - 1) * MCount q r (r * (q - 1) / L))

/-- Explicit indexed-sum expansion of `compAllocCost`, matching eq. (4.2) verbatim. -/
lemma compAllocCost_eq_sum {n : ℕ} (m : Fin n → ℕ) (spec : List (ℕ × ℕ)) (k' : ℕ) :
    compAllocCost m spec k' =
      (∑ t : Fin spec.length, compAllocLayerTerm m spec t) + (k' - 1) * compAllocLen spec := by
  induction spec generalizing m with
  | nil =>
    simp [compAllocCost, compAllocLen]
  | cons x rest ih =>
    rcases x with ⟨q, a⟩
    let m' : Fin n → ℕ := fun i => m i / Nat.gcd (m i) q
    have hih := ih m'
    simp only [compAllocCost, compAllocLen, List.length_cons, Fin.sum_univ_succ]
    have h0 : compAllocLayerTerm m ((q, a) :: rest) 0 =
        2 * (q ^ (1 + a) - 1) *
          MCount q (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card
            ((Finset.univ.filter (fun i : Fin n => q ∣ m i)).card * (q - 1) / q ^ (1 + a)) := by
      simp [compAllocLayerTerm, compAllocLen]
    have htail :
        ∑ t : Fin rest.length, compAllocLayerTerm m ((q, a) :: rest) t.succ =
        q ^ (1 + a) * ∑ t : Fin rest.length, compAllocLayerTerm m' rest t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hget : ((q, a) :: rest).get t.succ = rest.get t := rfl
      simp only [compAllocLayerTerm, Fin.val_succ, List.take_succ_cons, compAllocLen,
        hget, List.map_cons, List.foldl_cons, m']
      ring
    rw [hih, h0, htail]
    ring

/-- Helper: `∏_t q_t ∣ compAllocLen spec`. -/
lemma prod_fst_dvd_compAllocLen (spec : List (ℕ × ℕ)) :
    (spec.map Prod.fst).prod ∣ compAllocLen spec := by
  induction spec with
  | nil => simp [compAllocLen]
  | cons x rest ih =>
    rcases x with ⟨q, a⟩
    simp only [List.map_cons, List.prod_cons, compAllocLen]
    exact mul_dvd_mul (dvd_pow_self q (by omega : 1 + a ≠ 0)) ih

/-- Helper: `compAllocLen spec > 0` when all first coordinates are prime. -/
lemma compAllocLen_pos (spec : List (ℕ × ℕ)) (hp : ∀ x ∈ spec, x.1.Prime) :
    0 < compAllocLen spec := by
  induction spec with
  | nil => simp [compAllocLen]
  | cons x rest ih =>
    rcases x with ⟨q, a⟩
    simp only [compAllocLen]
    exact Nat.mul_pos (pow_pos (hp (q, a) (List.mem_cons_self ..)).pos _)
      (ih fun y hy => hp y (List.mem_cons_of_mem _ hy))

/-- **Theorem 4(c) (`thm:lucas`(c)), eq. (4.2)**:
Composite length allocations for general finite abelian groups `G = Pi i : Fin n, ZMod (m i)`.
Given prime-layer pairs `(q_t, a_t)` with `∏_t q_t = lcm_i m_i` and multiplier `k' >= 1`,
setting `L = k' * ∏_t q_t ^ (1 + a_t) = k * lcm_i m_i` gives
`s_L(G) - 1 <= compAllocCost m spec k'`. -/
theorem sLenConst_compAlloc_le {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (spec : List (ℕ × ℕ)) (hprimes : ∀ x ∈ spec, x.1.Prime)
    (hprod : (spec.map Prod.fst).prod = Finset.univ.lcm m)
    (k' : ℕ) (hk' : 1 ≤ k') :
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    sLenConst (∀ i : Fin n, ZMod (m i)) (k' * compAllocLen spec) - 1 ≤
      compAllocCost m spec k' := by
  induction spec generalizing m with
  | nil =>
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    simp only [List.map_nil, List.prod_nil] at hprod
    have hexp1 : AddMonoid.exponent (∀ i : Fin n, ZMod (m i)) = 1 := by
      rw [addMonoidExponent_pi_zmod m hm, ← hprod]
    have htriv : ∀ x : (∀ i : Fin n, ZMod (m i)), x = 0 := fun x => by
      have h := AddMonoid.exponent_nsmul_eq_zero (g := x)
      rw [hexp1, one_nsmul] at h
      exact h
    have hhas : HasZeroSumLen (∀ i : Fin n, ZMod (m i)) k' k' := fun seq =>
      ⟨Finset.univ, by simp, by simp [htriv]⟩
    have hle := sLenConst_le hhas
    simp only [compAllocLen, mul_one, compAllocCost]
    omega
  | cons x rest ih =>
    rcases x with ⟨q, a⟩
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    have hq_prime : q.Prime := hprimes (q, a) (List.mem_cons_self ..)
    have : Fact q.Prime := ⟨hq_prime⟩
    have hrest_primes : ∀ y ∈ rest, y.1.Prime := fun y hy =>
      hprimes y (List.mem_cons_of_mem _ hy)
    have hq_dvd_lcm : q ∣ Finset.univ.lcm m := by
      rw [← hprod, List.map_cons, List.prod_cons]
      exact dvd_mul_right q _
    let m' : Fin n → ℕ := fun i => m i / Nat.gcd (m i) q
    have hm' : ∀ i, 0 < m' i := fun i =>
      Nat.div_pos (Nat.le_of_dvd (hm i) (Nat.gcd_dvd_left (m i) q))
        (Nat.gcd_pos_of_pos_left q (hm i))
    have : ∀ i, NeZero (m' i) := fun i => ⟨(hm' i).ne'⟩
    have hlcm_eq : Finset.univ.lcm m' * q = Finset.univ.lcm m :=
      lcm_div_gcd_prime hq_prime m hm hq_dvd_lcm
    have hrest_prod : (rest.map Prod.fst).prod = Finset.univ.lcm m' := by
      rw [List.map_cons, List.prod_cons] at hprod
      have hmul : q * (rest.map Prod.fst).prod = q * Finset.univ.lcm m' := by
        rw [hprod, ← hlcm_eq, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hq_prime.pos hmul
    set r := (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card
    have hr_pos : 0 < r := by
      by_contra h0
      have hempty : Finset.univ.filter (fun i : Fin n => q ∣ m i) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hm'_eq : m' = m := by
        ext i
        have hnot : ¬ q ∣ m i := fun hd => by
          have : i ∈ Finset.univ.filter (fun j : Fin n => q ∣ m j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩
          rw [hempty] at this
          exact Finset.notMem_empty i this
        simp [m', ((hq_prime.coprime_iff_not_dvd.mpr hnot).symm).gcd_eq_one]
      rw [hm'_eq] at hlcm_eq
      have hlcm_pos : 0 < Finset.univ.lcm m := Nat.pos_of_ne_zero fun h0 => by
        rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, _, hi⟩
        exact (hm i).ne' hi
      have hq1 : q = 1 := Nat.eq_of_mul_eq_mul_left hlcm_pos (by simpa using hlcm_eq)
      exact hq_prime.ne_one hq1
    let G := ∀ i : Fin n, ZMod (m i)
    let H := nsmulSubgroup G q
    have eQ : (G ⧸ H) ≃+ (Fin r → ZMod q) :=
      (piZModQuotNsmulEquiv m hm hq_prime.pos).trans (piZModGcdPrimeEquiv hq_prime m)
    have eH : H ≃+ (∀ i : Fin n, ZMod (m' i)) := piZModNsmulEquiv m hm hq_prime.pos
    have : Fintype (G ⧸ H) := Fintype.ofEquiv _ eQ.symm.toEquiv
    have : Fintype H := Fintype.ofEquiv _ eH.symm.toEquiv
    set L₀ := q ^ (1 + a)
    set B := k' * compAllocLen rest
    have hL₀_pos : 0 < L₀ := pow_pos hq_prime.pos (1 + a)
    have hB_pos : 0 < B := Nat.mul_pos (by omega) (compAllocLen_pos rest hrest_primes)
    have hexpQ_dvd : AddMonoid.exponent (G ⧸ H) ∣ L₀ := by
      rw [addMonoidExponent_eq_of_addEquiv eQ, addMonoidExponent_fin_zmod hr_pos hq_prime.pos]
      exact dvd_pow_self q (by omega : 1 + a ≠ 0)
    have hexpH_dvd : AddMonoid.exponent H ∣ B := by
      rw [addMonoidExponent_eq_of_addEquiv eH, addMonoidExponent_pi_zmod m' hm', ← hrest_prod]
      exact (prod_fst_dvd_compAllocLen rest).trans (dvd_mul_left _ k')
    have hsub := sLenConst_submult H hL₀_pos hB_pos hexpQ_dvd hexpH_dvd
    rw [sLenConst_eq_of_addEquiv eQ, sLenConst_eq_of_addEquiv eH] at hsub
    have hlen_eq : k' * compAllocLen ((q, a) :: rest) = L₀ * B := by
      simp only [compAllocLen, L₀, B]; ring
    rw [hlen_eq]
    -- Bound on `s_{L₀}(Fin r -> ZMod q)` via `sLenConst_mixed_pgroup_primePow_le`
    have hQ_bound : sLenConst (Fin r → ZMod q) L₀ - 1 ≤
        2 * (L₀ - 1) * MCount q r (r * (q - 1) / L₀) := by
      let e1 : Fin r → ℕ := fun _ => 1
      have he1 : ∀ i, e1 i ≤ 1 + a := fun _ => by simp [e1]
      have hpg := sLenConst_mixed_pgroup_primePow_le (p := q) (k := 1 + a) e1 he1
      have eqv1 : PGroup q e1 ≃+ (Fin r → ZMod q) :=
        AddEquiv.piCongrRight fun _ => (ZMod.ringEquivCongr (pow_one q)).toAddEquiv
      have hq1 : qOf q e1 = fun _ => q := by ext i; simp [qOf, e1]
      have hS1 : olsonCap (qOf q e1) = r * (q - 1) := by
        rw [hq1]; unfold olsonCap; simp
      have hbox1 : boxCount (qOf q e1) (olsonCap (qOf q e1) / L₀) =
          MCount q r (r * (q - 1) / L₀) := by
        rw [hS1, hq1]; rfl
      dsimp only at hpg
      rw [sLenConst_eq_of_addEquiv eqv1] at hpg
      change sLenConst (Fin r → ZMod q) L₀ ≤ 1 + 2 * (L₀ - 1) * boxCount (qOf q e1) (olsonCap (qOf q e1) / L₀) at hpg
      rw [hbox1] at hpg
      omega
    have hH_bound : sLenConst (∀ i : Fin n, ZMod (m' i)) B - 1 ≤ compAllocCost m' rest k' :=
      ih m' hm' hrest_primes hrest_prod
    simp only [compAllocCost]
    exact hsub.trans (Nat.add_le_add hQ_bound (Nat.mul_le_mul_left L₀ hH_bound))

end CompositeLengthAllocations

end EGZBelow4
