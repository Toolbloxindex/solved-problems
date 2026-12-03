import OMAStatements.S_mo_470969

namespace OMA.P_mo_470969

open OMA.S_mo_470969

lemma prime_factor_mod_four (n : ℕ) (hn : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hp3, hpd⟩
    obtain ⟨k, hk⟩ := hpd
    have hkpos : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro hz
      simp [hz] at hk
      omega
    have hkle : 2 * k ≤ n := by
      rw [hk]
      exact Nat.mul_le_mul_right k hp.two_le
    have hklt : k < n := by omega
    have hmod : (p % 4 * (k % 4)) % 4 = 3 := by
      rwa [← Nat.mul_mod, ← hk]
    have hk3 : k % 4 = 3 := by
      have hpbound : p % 4 < 4 := Nat.mod_lt _ (by decide)
      have hkbound : k % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases (p % 4) <;> interval_cases (k % 4) <;>
        norm_num at *
    obtain ⟨q, hq, hq3, hqd⟩ := ih k hklt hk3
    refine ⟨q, hq, hq3, ?_⟩
    rw [hk]
    exact dvd_mul_of_dvd_right hqd p

lemma infinite_primes_mod_four : {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := by
  classical
  intro hfin
  let s := hfin.toFinset
  let N := s.prod id
  have hN : 0 < N := by
    apply Finset.prod_pos
    intro p hp
    exact (hfin.mem_toFinset.mp hp).1.pos
  let n := 4 * N - 1
  have hn : n % 4 = 3 := by dsimp [n]; omega
  obtain ⟨p, hp, hp3, hpd⟩ := prime_factor_mod_four n hn
  have hps : p ∈ s := hfin.mem_toFinset.mpr ⟨hp, hp3⟩
  have hpN : p ∣ N := Finset.dvd_prod_of_mem id hps
  have hn1 : 4 * N = n + 1 := by dsimp [n]; omega
  have hpadd : p ∣ n + 1 := hn1 ▸ dvd_mul_of_dvd_right hpN 4
  have hdiff := Nat.dvd_sub hpadd hpd
  have hone : n + 1 - n = 1 := by omega
  rw [hone] at hdiff
  exact hp.not_dvd_one hdiff

lemma squares_add_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3)
    {a b : ZMod p} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hbn
    have hs : (a / b) ^ 2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hbn), neg_one_mul]
      linear_combination h
    have hsquare : IsSquare (-1 : ZMod p) :=
      ⟨a / b, by simpa only [pow_two] using hs.symm⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsquare) hp3
  exact ⟨by simpa [hb] using h, hb⟩

lemma count_mod_four (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    count p = 1 := by
  unfold count
  rw [show (Finset.univ.filter fun v : ZMod p × ZMod p × ZMod p =>
      v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧
        v.2.1 ^ 2 + v.2.2 ^ 2 = 0) = {(0, 0, 0)} by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨hx, hy⟩ := squares_add_eq_zero hp3 h.1
      have hz := (squares_add_eq_zero hp3 h.2.2).2
      simp [hx, hy, hz]
    · rintro h
      cases h
      simp]
  exact Finset.card_singleton _

lemma count_two : @count 2 ⟨by decide⟩ = 2 := by
  unfold count
  decide +kernel

end OMA.P_mo_470969

open OMA.P_mo_470969 in
theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra! h
  have hroot : {x : ℚ | (P - 1).IsRoot x}.Infinite := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℚ)) := Nat.cast_injective
    apply (infinite_primes_mod_four.image hinj.injOn).mono
    rintro _ ⟨p, hp, rfl⟩
    change (P - 1).eval (p : ℚ) = 0
    let : Fact p.Prime := ⟨hp.1⟩
    rw [Polynomial.eval_sub, Polynomial.eval_one, h p hp.1, count_mod_four p hp.2]
    norm_num
  have heq : P = 1 := sub_eq_zero.mp ((P - 1).eq_zero_of_infinite_isRoot hroot)
  have h2 := h 2 (by decide)
  rw [heq, Polynomial.eval_one, count_two] at h2
  norm_num at h2
