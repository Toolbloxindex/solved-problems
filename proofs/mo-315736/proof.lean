import OMAStatements.S_mo_315736

open OMA.S_mo_315736
open scoped Pointwise

namespace OMA.Mo315736

lemma small_twist (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (p : ℤ_[p]) ^ (n + 1) ∣ (1 + (p : ℤ_[p])) ^ (p ^ n) - 1 := by
  let r : ℤ_[p] := p
  let J : Ideal ℤ_[p] := Ideal.span {r}
  let toQ := Ideal.Quotient.mk J
  have hr : toQ r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  change r ^ (n + 1) ∣ (1 + r) ^ (p ^ n) - 1
  induction n with
  | zero => simp
  | succ n ih =>
    let x := (1 + r) ^ (p ^ n)
    obtain ⟨b, hb⟩ : r ^ (n + 1) ∣ x - 1 := ih
    have hx : toQ x = 1 := by
      have h := congrArg toQ hb
      simp only [map_sub, map_one, map_mul, map_pow, hr, zero_pow (Nat.succ_ne_zero n),
        zero_mul] at h
      exact sub_eq_zero.mp h
    obtain ⟨d, hd⟩ : r ∣ ∑ i ∈ Finset.range p, x ^ i := by
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
      change toQ (∑ i ∈ Finset.range p, x ^ i) = 0
      calc
        _ = (p : ℤ_[p] ⧸ J) := by
          simp only [map_sum, map_pow, hx, one_pow, Finset.sum_const, Finset.card_range,
            nsmul_one]
        _ = toQ r := (map_natCast toQ p).symm
        _ = 0 := hr
    rw [pow_succ p]
    change r ^ (n + 1 + 1) ∣ (1 + r) ^ (p ^ n * p) - 1
    rw [pow_mul]
    change r ^ (n + 1 + 1) ∣ x ^ p - 1
    rw [← geom_sum_mul, hb, hd, pow_succ r]
    exact ⟨d * b, by ring⟩

lemma series_factor {R : Type*} [CommRing R] {a : PowerSeries R} (ha : a ≠ 0) :
    ∃ d : ℕ, ∃ g : PowerSeries R, a = PowerSeries.X ^ d * g ∧
      PowerSeries.constantCoeff g ≠ 0 := by
  let d := a.order.toNat
  have hdiv : PowerSeries.X ^ d ∣ a := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro m hm
    apply PowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr hm) (ENat.natCast_toNat_le_self _)
  obtain ⟨g, hg⟩ := hdiv
  refine ⟨d, g, hg, ?_⟩
  have h := PowerSeries.coeff_order ha
  change PowerSeries.coeff d a ≠ 0 at h
  rw [hg] at h
  intro hg0
  apply h
  calc
    _ = PowerSeries.coeff (0 + d) (PowerSeries.X ^ d * g) := by rw [zero_add]
    _ = PowerSeries.coeff 0 g := PowerSeries.coeff_X_pow_mul g d 0
    _ = 0 := by simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hg0

lemma common_annihilator {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (ht : Module.IsTorsion R M) :
    ∃ a : R, a ≠ 0 ∧ ∀ x : M, a • x = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  have ht' (x : M) : ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
    obtain ⟨r, hr⟩ := ht (x := x)
    exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp r.prop, hr⟩
  choose r hr0 hr using ht'
  let a := ∏ x ∈ s, r x
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hr0 x)
  refine ⟨a, ha0, fun x => ?_⟩
  let L := LinearMap.ker (LinearMap.lsmul R M a)
  have hL : Submodule.span R (↑s : Set M) ≤ L := by
    apply Submodule.span_le.mpr
    intro y hy
    change a • y = 0
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem r hy
    change a = r y * b at hb
    rw [hb, mul_comm, mul_smul, hr, smul_zero]
  rw [hs] at hL
  exact hL Submodule.mem_top

lemma cast_exponent_modEq (p : ℕ) (n : ℕ) :
    Int.ModEq ((p : ℤ) - 1) (↑(p ^ n : ℕ)) 1 := by
  have h : Int.ModEq ((p : ℤ) - 1) (p : ℤ) 1 := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by ring⟩
  simpa only [Nat.cast_pow, one_pow] using h.pow n

end OMA.Mo315736

open OMA.Mo315736

theorem OMA.solution : type_of% @OMA.S_mo_315736.main := by
  intro p hp _ M _ _ hfinite htorsion hfree
  letI : Fact p.Prime := hp
  letI : Module.Finite (IwasawaAlgebra p) M := hfinite
  change iwasawaMu p M = 0
  classical
  let A := IwasawaAlgebra p
  obtain ⟨a, ha0, haM⟩ := common_annihilator (R := A) htorsion
  obtain ⟨d, g, ha, hg0⟩ := series_factor ha0
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hinv : (p : ℝ)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one (by positivity)).mpr hpR
  -- The admissible exponents p ^ n give arbitrarily small specialization constants.
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hg0) hinv
  let c : ℤ_[p] := (1 + (p : ℤ_[p])) ^ (p ^ n) - 1
  have hc : c ≠ 0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    have hcNat : (1 + p) ^ (p ^ n) = 1 := by
      exact_mod_cast he
    have hlt : 1 < (1 + p) ^ (p ^ n) :=
      one_lt_pow₀ (by have := hp.out.pos; omega) (pow_ne_zero _ hp.out.ne_zero)
    exact hlt.ne hcNat.symm
  have hsmall : ‖c‖ < ‖PowerSeries.constantCoeff g‖ := by
    obtain ⟨b, hb⟩ := small_twist p n
    change c = (p : ℤ_[p]) ^ (n + 1) * b at hb
    rw [hb, norm_mul, norm_pow, PadicInt.norm_p, pow_succ]
    calc
      _ ≤ (p : ℝ)⁻¹ ^ n * (p : ℝ)⁻¹ :=
        mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one b)
      _ ≤ (p : ℝ)⁻¹ ^ n := mul_le_of_le_one_right (by positivity) hinv.le
      _ < _ := hn
  have hndvd : ¬ c ∣ PowerSeries.constantCoeff g := by
    rintro ⟨b, hb⟩
    rw [hb, norm_mul] at hsmall
    exact hsmall.not_ge (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one b))
  let k : ℤ := ↑(p ^ n : ℕ)
  let F : A := PowerSeries.X - PowerSeries.C c
  have hvalue : ((cyclotomicGeneratorValue p ^ k : ℤ_[p]ˣ) : ℤ_[p]) =
      (1 + (p : ℤ_[p])) ^ (p ^ n) := by
    dsimp only [k]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, cyclotomicGeneratorValue, IsUnit.unit_spec]
    simp only [Nat.cast_add, Nat.cast_one, add_comm]
  let S := twistSubmodule p M k
  have hS : S = (LinearMap.lsmul A M F).range := by
    change (LinearMap.lsmul A M (PowerSeries.X + 1 -
      PowerSeries.C (↑(cyclotomicGeneratorValue p ^ k) : ℤ_[p]))).range = _
    rw [hvalue]
    have hf : (PowerSeries.X + 1 - PowerSeries.C ((1 + (p : ℤ_[p])) ^ (p ^ n)) : A) = F := by
      dsimp [F, c]
      rw [map_sub, map_one]
      ring
    rw [hf]
  let Q := M ⧸ S
  letI : Module ℤ_[p] Q := Module.compHom Q PowerSeries.C
  letI : Module.Free ℤ_[p] Q := hfree k (cast_exponent_modEq p n)
  have hX (q : Q) : (PowerSeries.X : A) • q = c • q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    have hz : F • (Submodule.Quotient.mk x : Q) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hS]
      exact ⟨x, rfl⟩
    change (PowerSeries.X - PowerSeries.C c : A) • (Submodule.Quotient.mk x : Q) = 0 at hz
    rw [sub_smul] at hz
    exact sub_eq_zero.mp hz
  have hXpow (e : ℕ) (q : Q) : (PowerSeries.X ^ e : A) • q = c ^ e • q := by
    induction e with
    | zero => simp
    | succ e ih =>
      calc
        _ = (PowerSeries.X : A) • ((PowerSeries.X ^ e : A) • q) := by
          rw [pow_succ', mul_smul]
        _ = c • (c ^ e • q) := by rw [hX, ih]
        _ = _ := by rw [pow_succ', mul_smul]
  have hg (q : Q) : g • q = 0 := by
    have hz : a • q = 0 := by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
      rw [← Submodule.Quotient.mk_smul, haM, Submodule.Quotient.mk_zero]
    rw [ha, mul_smul, hXpow, smul_eq_zero] at hz
    exact hz.resolve_left (pow_ne_zero _ hc)
  obtain ⟨w, hw⟩ : PowerSeries.X ∣ g - PowerSeries.C (PowerSeries.constantCoeff g) :=
    PowerSeries.X_dvd_iff.mpr (by simp)
  have hsplit : g = PowerSeries.C (PowerSeries.constantCoeff g) + PowerSeries.X * w := by
    rw [← hw]
    ring
  -- A basis coordinate would make the constant coefficient of g divisible by c.
  haveI : Subsingleton Q := by
    let B := Module.Free.chooseBasis ℤ_[p] Q
    by_cases h : Nonempty (Module.Free.ChooseBasisIndex ℤ_[p] Q)
    · obtain ⟨i⟩ := h
      have hz := hg (B i)
      rw [hsplit, add_smul, mul_smul, hX] at hz
      change PowerSeries.constantCoeff g • B i + c • (w • B i) = 0 at hz
      have he : PowerSeries.constantCoeff g • B i = c • (-(w • B i)) := by
        rw [smul_neg]
        exact eq_neg_of_add_eq_zero_left hz
      have hc' := congrArg (B.coord i) he
      apply False.elim
      apply hndvd
      exact ⟨B.coord i (-(w • B i)), by
        simpa [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self] using hc'⟩
    · haveI : IsEmpty (Module.Free.ChooseBasisIndex ℤ_[p] Q) := not_nonempty_iff.mp h
      exact ⟨fun x y => B.repr.injective (Subsingleton.elim _ _)⟩
  have hsur : Function.Surjective fun x : M => F • x := by
    intro x
    have hz : (Submodule.Quotient.mk x : Q) = 0 := Subsingleton.elim _ _
    have hx := (Submodule.Quotient.mk_eq_zero S).mp hz
    rwa [hS] at hx
  have hF : ¬ IsUnit F := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hconst : PowerSeries.constantCoeff F = -c := by
      simp [F]
    rw [hconst, PadicInt.isUnit_iff, norm_neg]
    exact (hsmall.trans_le (PadicInt.norm_le_one _)).ne
  -- Nakayama applies because the specialization factor is in the Jacobson radical.
  have hrad : F ∈ (⊥ : Ideal A).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact (IsLocalRing.mem_maximalIdeal F).mpr hF
  have htop : (⊤ : Submodule A M) ≤ F • (⊤ : Submodule A M) := by
    intro x _
    obtain ⟨y, hy⟩ := hsur x
    exact (Submodule.mem_smul_pointwise_iff_exists x F ⊤).mpr ⟨y, Submodule.mem_top, hy⟩
  have hbot : (⊤ : Submodule A M) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {F}) ⊤ Module.Finite.fg_top
      (by rw [Submodule.ideal_span_singleton_smul]; exact htop)
      ((Ideal.span_singleton_le_iff_mem _).mpr hrad)
  have hzero (x : M) : x = 0 := by
    have hx : x ∈ (⊥ : Submodule A M) := hbot ▸ Submodule.mem_top
    simpa using hx
  haveI : Subsingleton M := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  unfold iwasawaMu
  exact Module.length_eq_zero
