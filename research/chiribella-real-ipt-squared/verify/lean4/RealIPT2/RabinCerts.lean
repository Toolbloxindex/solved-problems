import RealIPT2.CertData
import RealIPT2.RabinCertData
import RealIPT2.DedekindGalois

/-!
# Modular Rabin Irreducibility Certificates and `Gal(f/ℚ) = S_16`

This file defines the exact characteristic polynomial `f_rat ∈ ℚ[X]` (Table 1 of the manuscript)
and its monic integer rescaling `g_int(y) = D_f^16 f_rat(y / D_f) ∈ ℤ[X]`, certifies the modular
irreducible factorizations at primes `p = 97` (`[16]`), `p = 19` (`[1, 15]`), and `p = 43`
(`[1, 2, 13]`) strictly inside the Lean 4 kernel, deduces irreducibility
of `f_rat` over `ℚ`, and applies Dedekind's Frobenius theorem to prove `Gal(f_rat/ℚ) = S_16`.
-/

namespace RealIPT2.Galois

open Polynomial RealIPT2.Cert

/-!
## Part 1: Pure-Kernel Rabin Irreducibility Certificates at `p = 97, 19, 43`
-/

/-- Helper: `toZModPoly p cs = X ^ d + toZModPoly p (cs.take d)` when `cs` is monic of length `d + 1`. -/
lemma toZModPoly_monic_split {p d : ℕ} {cs : List ℕ}
    (hlen : cs.length = d + 1) (hlead : cs.getD d 0 % p = 1) :
    toZModPoly p cs = X ^ d + toZModPoly p (cs.take d) := by
  have h := list_take_split p d cs (le_of_eq hlen)
  have h1 : (cs.getD d 0 : ZMod p) = 1 := by
    rw [← ZMod.natCast_mod, hlead]; simp
  rw [h, h1, map_one, one_mul, add_comm]

lemma toZModPoly_monic_deg {p d : ℕ} (hp : p.Prime) {cs : List ℕ}
    (hlen : cs.length = d + 1) (hlead : cs.getD d 0 % p = 1) :
    (toZModPoly p cs).Monic ∧ (toZModPoly p cs).natDegree = d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [toZModPoly_monic_split hlen hlead]
  have hlt : (toZModPoly p (cs.take d)).degree < (X ^ d : Polynomial (ZMod p)).degree := by
    rw [degree_X_pow]
    by_cases h0 : toZModPoly p (cs.take d) = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe d
    · rw [degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (natDegree_lt_iff_degree_lt h0 |>.mpr (by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        exact toZModPoly_natDegree_lt p (cs.take d) d (List.length_take_le d cs) k hk))
  refine ⟨(monic_X_pow d).add_of_left hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

/-- Pure-kernel irreducibility of `f mod 97` (degree 16). -/
theorem f_mod_97_irreducible : Irreducible (toZModPoly 97 f_mod_97_list) := by
  have hmd := toZModPoly_monic_deg (p := 97) (d := 16) (by decide) (cs := f_mod_97_list) rfl rfl
  have hX : toZModPoly 97 [0, 1] = X := by simp
  have hx1 : toZModPoly 97 f_mod_97_list ∣ X ^ 1 - toZModPoly 97 [0, 1] := by simp
  have hx2 : toZModPoly 97 f_mod_97_list ∣ X ^ 2 - toZModPoly 97 c97_x2 :=
    polyMul_mod_step hx1 hx1 rfl (q := c97_q2) (by decide)
  have hx4 : toZModPoly 97 f_mod_97_list ∣ X ^ 4 - toZModPoly 97 c97_x4 :=
    polyMul_mod_step hx2 hx2 rfl (q := c97_q4) (by decide)
  have hx8 : toZModPoly 97 f_mod_97_list ∣ X ^ 8 - toZModPoly 97 c97_x8 :=
    polyMul_mod_step hx4 hx4 rfl (q := c97_q8) (by decide)
  have hx16 : toZModPoly 97 f_mod_97_list ∣ X ^ 16 - toZModPoly 97 c97_x16 :=
    polyMul_mod_step hx8 hx8 rfl (q := c97_q16) (by decide)
  have hx32 : toZModPoly 97 f_mod_97_list ∣ X ^ 32 - toZModPoly 97 c97_x32 :=
    polyMul_mod_step hx16 hx16 rfl (q := c97_q32) (by decide)
  have hx64 : toZModPoly 97 f_mod_97_list ∣ X ^ 64 - toZModPoly 97 c97_x64 :=
    polyMul_mod_step hx32 hx32 rfl (q := c97_q64) (by decide)
  have hx96 : toZModPoly 97 f_mod_97_list ∣ X ^ 96 - toZModPoly 97 c97_x96 :=
    polyMul_mod_step hx64 hx32 rfl (q := c97_q96) (by decide)
  have hr1 : toZModPoly 97 f_mod_97_list ∣ X ^ (97 ^ 1) - toZModPoly 97 c97_x97 :=
    polyMul_mod_step hx96 hx1 rfl (q := c97_q97) (by decide)
  have hr2 : toZModPoly 97 f_mod_97_list ∣ X ^ (97 ^ 2) - toZModPoly 97 c97_r2 :=
    frob_comp_step_cert (by decide) (k := 1) (l := 1) (n := 2) hr1 hr1 rfl c97_s2 (by decide)
  have hr4 : toZModPoly 97 f_mod_97_list ∣ X ^ (97 ^ 4) - toZModPoly 97 c97_r4 :=
    frob_comp_step_cert (by decide) (k := 2) (l := 2) (n := 4) hr2 hr2 rfl c97_s4 (by decide)
  have hr8 : toZModPoly 97 f_mod_97_list ∣ X ^ (97 ^ 8) - toZModPoly 97 c97_r8 :=
    frob_comp_step_cert (by decide) (k := 4) (l := 4) (n := 8) hr4 hr4 rfl c97_s8 (by decide)
  have hr16 : toZModPoly 97 f_mod_97_list ∣ X ^ (97 ^ 16) - toZModPoly 97 c97_r16 :=
    frob_comp_step_cert (by decide) (k := 8) (l := 8) (n := 16) hr8 hr8 rfl c97_s16 (by decide)
  have hr16_eq : toZModPoly 97 c97_r16 = X := by
    rw [← hX]; exact toZModPoly_eq_of_polyEqMod 97 c97_r16 [0, 1] (by decide)
  have hbez8 : toZModPoly 97 u_97_8_list * toZModPoly 97 f_mod_97_list +
      toZModPoly 97 w_97_8_list * (toZModPoly 97 c97_r8 - X) = 1 := by
    have h1 : toZModPoly 97 [1] = (1 : Polynomial (ZMod 97)) := by simp
    rw [← h1, ← hX, ← toZModPoly_subMod 97 (by decide), ← toZModPoly_mulMod,
      ← toZModPoly_mulMod, ← toZModPoly_addMod]
    exact toZModPoly_eq_of_polyEqMod 97 _ [1] (by decide)
  have hr16' : toZModPoly 97 f_mod_97_list ∣ X ^ (97 ^ 16) - X := by
    rw [hr16_eq] at hr16; exact hr16
  refine irreducible_of_rabin (p := 97) (d := 16) (by decide) hmd.1 hmd.2 (by decide) hr16' ?_
  intro q hq hqdvd
  have hq2 : q = 2 := by
    have hle : q ≤ 16 := Nat.le_of_dvd (by decide) hqdvd
    have hge : 2 ≤ q := hq.two_le
    interval_cases q <;> first | rfl | (exfalso; revert hq hqdvd; decide)
  subst hq2
  rw [show 16 / 2 = 8 from rfl]
  exact isCoprime_of_bezout hr8 hbez8

/-- Pure-kernel irreducibility of `h19_15` over `ZMod 19` (degree 15). -/
theorem h19_15_irreducible : Irreducible (toZModPoly 19 h19_15_list) := by
  have hmd := toZModPoly_monic_deg (p := 19) (d := 15) (by decide) (cs := h19_15_list) rfl rfl
  have hX : toZModPoly 19 [0, 1] = X := by simp
  have hx1 : toZModPoly 19 h19_15_list ∣ X ^ 1 - toZModPoly 19 [0, 1] := by simp
  have hx2 : toZModPoly 19 h19_15_list ∣ X ^ 2 - toZModPoly 19 c19_x2 :=
    polyMul_mod_step hx1 hx1 rfl (q := c19_q2) (by decide)
  have hx4 : toZModPoly 19 h19_15_list ∣ X ^ 4 - toZModPoly 19 c19_x4 :=
    polyMul_mod_step hx2 hx2 rfl (q := c19_q4) (by decide)
  have hx8 : toZModPoly 19 h19_15_list ∣ X ^ 8 - toZModPoly 19 c19_x8 :=
    polyMul_mod_step hx4 hx4 rfl (q := c19_q8) (by decide)
  have hx16 : toZModPoly 19 h19_15_list ∣ X ^ 16 - toZModPoly 19 c19_x16 :=
    polyMul_mod_step hx8 hx8 rfl (q := c19_q16) (by decide)
  have hx18 : toZModPoly 19 h19_15_list ∣ X ^ 18 - toZModPoly 19 c19_x18 :=
    polyMul_mod_step hx16 hx2 rfl (q := c19_q18) (by decide)
  have hr1 : toZModPoly 19 h19_15_list ∣ X ^ (19 ^ 1) - toZModPoly 19 c19_x19 :=
    polyMul_mod_step hx18 hx1 rfl (q := c19_q19) (by decide)
  have hr2 : toZModPoly 19 h19_15_list ∣ X ^ (19 ^ 2) - toZModPoly 19 c19_r2 :=
    frob_comp_step_cert (by decide) (k := 1) (l := 1) (n := 2) hr1 hr1 rfl c19_s2 (by decide)
  have hr3 : toZModPoly 19 h19_15_list ∣ X ^ (19 ^ 3) - toZModPoly 19 c19_r3 :=
    frob_comp_step_cert (by decide) (k := 2) (l := 1) (n := 3) hr2 hr1 rfl c19_s3 (by decide)
  have hr5 : toZModPoly 19 h19_15_list ∣ X ^ (19 ^ 5) - toZModPoly 19 c19_r5 :=
    frob_comp_step_cert (by decide) (k := 3) (l := 2) (n := 5) hr3 hr2 rfl c19_s5 (by decide)
  have hr10 : toZModPoly 19 h19_15_list ∣ X ^ (19 ^ 10) - toZModPoly 19 c19_r10 :=
    frob_comp_step_cert (by decide) (k := 5) (l := 5) (n := 10) hr5 hr5 rfl c19_s10 (by decide)
  have hr15 : toZModPoly 19 h19_15_list ∣ X ^ (19 ^ 15) - toZModPoly 19 c19_r15 :=
    frob_comp_step_cert (by decide) (k := 10) (l := 5) (n := 15) hr10 hr5 rfl c19_s15 (by decide)
  have hr15_eq : toZModPoly 19 c19_r15 = X := by
    rw [← hX]; exact toZModPoly_eq_of_polyEqMod 19 c19_r15 [0, 1] (by decide)
  have hbez3 : toZModPoly 19 u_19_3_list * toZModPoly 19 h19_15_list +
      toZModPoly 19 w_19_3_list * (toZModPoly 19 c19_r3 - X) = 1 := by
    have h1 : toZModPoly 19 [1] = (1 : Polynomial (ZMod 19)) := by simp
    rw [← h1, ← hX, ← toZModPoly_subMod 19 (by decide), ← toZModPoly_mulMod,
      ← toZModPoly_mulMod, ← toZModPoly_addMod]
    exact toZModPoly_eq_of_polyEqMod 19 _ [1] (by decide)
  have hbez5 : toZModPoly 19 u_19_5_list * toZModPoly 19 h19_15_list +
      toZModPoly 19 w_19_5_list * (toZModPoly 19 c19_r5 - X) = 1 := by
    have h1 : toZModPoly 19 [1] = (1 : Polynomial (ZMod 19)) := by simp
    rw [← h1, ← hX, ← toZModPoly_subMod 19 (by decide), ← toZModPoly_mulMod,
      ← toZModPoly_mulMod, ← toZModPoly_addMod]
    exact toZModPoly_eq_of_polyEqMod 19 _ [1] (by decide)
  have hr15' : toZModPoly 19 h19_15_list ∣ X ^ (19 ^ 15) - X := by
    rw [hr15_eq] at hr15; exact hr15
  refine irreducible_of_rabin (p := 19) (d := 15) (by decide) hmd.1 hmd.2 (by decide) hr15' ?_
  intro q hq hqdvd
  have hq35 : q = 3 ∨ q = 5 := by
    have hle : q ≤ 15 := Nat.le_of_dvd (by decide) hqdvd
    have hge : 2 ≤ q := hq.two_le
    interval_cases q <;> first | (left; rfl) | (right; rfl) | (exfalso; revert hq hqdvd; decide)
  rcases hq35 with rfl | rfl
  · rw [show 15 / 3 = 5 from rfl]
    exact isCoprime_of_bezout hr5 hbez5
  · rw [show 15 / 5 = 3 from rfl]
    exact isCoprime_of_bezout hr3 hbez3

/-- Pure-kernel irreducibility of `h43_2` over `ZMod 43` (degree 2). -/
theorem h43_2_irreducible : Irreducible (toZModPoly 43 h43_2_list) := by
  have hmd := toZModPoly_monic_deg (p := 43) (d := 2) (by decide) (cs := h43_2_list) rfl rfl
  have hX : toZModPoly 43 [0, 1] = X := by simp
  have hx1 : toZModPoly 43 h43_2_list ∣ X ^ 1 - toZModPoly 43 [0, 1] := by simp
  have hx2 : toZModPoly 43 h43_2_list ∣ X ^ 2 - toZModPoly 43 c43_2_x2 :=
    polyMul_mod_step hx1 hx1 rfl (q := c43_2_q2) (by decide)
  have hx4 : toZModPoly 43 h43_2_list ∣ X ^ 4 - toZModPoly 43 c43_2_x4 :=
    polyMul_mod_step hx2 hx2 rfl (q := c43_2_q4) (by decide)
  have hx8 : toZModPoly 43 h43_2_list ∣ X ^ 8 - toZModPoly 43 c43_2_x8 :=
    polyMul_mod_step hx4 hx4 rfl (q := c43_2_q8) (by decide)
  have hx16 : toZModPoly 43 h43_2_list ∣ X ^ 16 - toZModPoly 43 c43_2_x16 :=
    polyMul_mod_step hx8 hx8 rfl (q := c43_2_q16) (by decide)
  have hx32 : toZModPoly 43 h43_2_list ∣ X ^ 32 - toZModPoly 43 c43_2_x32 :=
    polyMul_mod_step hx16 hx16 rfl (q := c43_2_q32) (by decide)
  have hx40 : toZModPoly 43 h43_2_list ∣ X ^ 40 - toZModPoly 43 c43_2_x40 :=
    polyMul_mod_step hx32 hx8 rfl (q := c43_2_q40) (by decide)
  have hx42 : toZModPoly 43 h43_2_list ∣ X ^ 42 - toZModPoly 43 c43_2_x42 :=
    polyMul_mod_step hx40 hx2 rfl (q := c43_2_q42) (by decide)
  have hr1 : toZModPoly 43 h43_2_list ∣ X ^ (43 ^ 1) - toZModPoly 43 c43_2_x43 :=
    polyMul_mod_step hx42 hx1 rfl (q := c43_2_q43) (by decide)
  have hr2 : toZModPoly 43 h43_2_list ∣ X ^ (43 ^ 2) - toZModPoly 43 c43_2_r2 :=
    frob_comp_step_cert (by decide) (k := 1) (l := 1) (n := 2) hr1 hr1 rfl c43_2_s2 (by decide)
  have hr2_eq : toZModPoly 43 c43_2_r2 = X := by
    rw [← hX]; exact toZModPoly_eq_of_polyEqMod 43 c43_2_r2 [0, 1] (by decide)
  have hbez1 : toZModPoly 43 u_43_2_1_list * toZModPoly 43 h43_2_list +
      toZModPoly 43 w_43_2_1_list * (toZModPoly 43 c43_2_x43 - X) = 1 := by
    have h1 : toZModPoly 43 [1] = (1 : Polynomial (ZMod 43)) := by simp
    rw [← h1, ← hX, ← toZModPoly_subMod 43 (by decide), ← toZModPoly_mulMod,
      ← toZModPoly_mulMod, ← toZModPoly_addMod]
    exact toZModPoly_eq_of_polyEqMod 43 _ [1] (by decide)
  have hr2' : toZModPoly 43 h43_2_list ∣ X ^ (43 ^ 2) - X := by
    rw [hr2_eq] at hr2; exact hr2
  refine irreducible_of_rabin (p := 43) (d := 2) (by decide) hmd.1 hmd.2 (by decide) hr2' ?_
  intro q hq hqdvd
  have hq2 : q = 2 := by
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hqdvd
    have hge : 2 ≤ q := hq.two_le
    omega
  subst hq2
  rw [show 2 / 2 = 1 from rfl]
  exact isCoprime_of_bezout hr1 hbez1

/-- Pure-kernel irreducibility of `h43_13` over `ZMod 43` (degree 13). -/
theorem h43_13_irreducible : Irreducible (toZModPoly 43 h43_13_list) := by
  have hmd := toZModPoly_monic_deg (p := 43) (d := 13) (by decide) (cs := h43_13_list) rfl rfl
  have hX : toZModPoly 43 [0, 1] = X := by simp
  have hx1 : toZModPoly 43 h43_13_list ∣ X ^ 1 - toZModPoly 43 [0, 1] := by simp
  have hx2 : toZModPoly 43 h43_13_list ∣ X ^ 2 - toZModPoly 43 c43_13_x2 :=
    polyMul_mod_step hx1 hx1 rfl (q := c43_13_q2) (by decide)
  have hx4 : toZModPoly 43 h43_13_list ∣ X ^ 4 - toZModPoly 43 c43_13_x4 :=
    polyMul_mod_step hx2 hx2 rfl (q := c43_13_q4) (by decide)
  have hx8 : toZModPoly 43 h43_13_list ∣ X ^ 8 - toZModPoly 43 c43_13_x8 :=
    polyMul_mod_step hx4 hx4 rfl (q := c43_13_q8) (by decide)
  have hx16 : toZModPoly 43 h43_13_list ∣ X ^ 16 - toZModPoly 43 c43_13_x16 :=
    polyMul_mod_step hx8 hx8 rfl (q := c43_13_q16) (by decide)
  have hx32 : toZModPoly 43 h43_13_list ∣ X ^ 32 - toZModPoly 43 c43_13_x32 :=
    polyMul_mod_step hx16 hx16 rfl (q := c43_13_q32) (by decide)
  have hx40 : toZModPoly 43 h43_13_list ∣ X ^ 40 - toZModPoly 43 c43_13_x40 :=
    polyMul_mod_step hx32 hx8 rfl (q := c43_13_q40) (by decide)
  have hx42 : toZModPoly 43 h43_13_list ∣ X ^ 42 - toZModPoly 43 c43_13_x42 :=
    polyMul_mod_step hx40 hx2 rfl (q := c43_13_q42) (by decide)
  have hr1 : toZModPoly 43 h43_13_list ∣ X ^ (43 ^ 1) - toZModPoly 43 c43_13_x43 :=
    polyMul_mod_step hx42 hx1 rfl (q := c43_13_q43) (by decide)
  have hr2 : toZModPoly 43 h43_13_list ∣ X ^ (43 ^ 2) - toZModPoly 43 c43_13_r2 :=
    frob_comp_step_cert (by decide) (k := 1) (l := 1) (n := 2) hr1 hr1 rfl c43_13_s2 (by decide)
  have hr4 : toZModPoly 43 h43_13_list ∣ X ^ (43 ^ 4) - toZModPoly 43 c43_13_r4 :=
    frob_comp_step_cert (by decide) (k := 2) (l := 2) (n := 4) hr2 hr2 rfl c43_13_s4 (by decide)
  have hr8 : toZModPoly 43 h43_13_list ∣ X ^ (43 ^ 8) - toZModPoly 43 c43_13_r8 :=
    frob_comp_step_cert (by decide) (k := 4) (l := 4) (n := 8) hr4 hr4 rfl c43_13_s8 (by decide)
  have hr12 : toZModPoly 43 h43_13_list ∣ X ^ (43 ^ 12) - toZModPoly 43 c43_13_r12 :=
    frob_comp_step_cert (by decide) (k := 8) (l := 4) (n := 12) hr8 hr4 rfl c43_13_s12 (by decide)
  have hr13 : toZModPoly 43 h43_13_list ∣ X ^ (43 ^ 13) - toZModPoly 43 c43_13_r13 :=
    frob_comp_step_cert (by decide) (k := 12) (l := 1) (n := 13) hr12 hr1 rfl c43_13_s13 (by decide)
  have hr13_eq : toZModPoly 43 c43_13_r13 = X := by
    rw [← hX]; exact toZModPoly_eq_of_polyEqMod 43 c43_13_r13 [0, 1] (by decide)
  have hbez1 : toZModPoly 43 u_43_13_1_list * toZModPoly 43 h43_13_list +
      toZModPoly 43 w_43_13_1_list * (toZModPoly 43 c43_13_x43 - X) = 1 := by
    have h1 : toZModPoly 43 [1] = (1 : Polynomial (ZMod 43)) := by simp
    rw [← h1, ← hX, ← toZModPoly_subMod 43 (by decide), ← toZModPoly_mulMod,
      ← toZModPoly_mulMod, ← toZModPoly_addMod]
    exact toZModPoly_eq_of_polyEqMod 43 _ [1] (by decide)
  have hr13' : toZModPoly 43 h43_13_list ∣ X ^ (43 ^ 13) - X := by
    rw [hr13_eq] at hr13; exact hr13
  refine irreducible_of_rabin (p := 43) (d := 13) (by decide) hmd.1 hmd.2 (by decide) hr13' ?_
  intro q hq hqdvd
  have hq13 : q = 13 := by
    have hle : q ≤ 13 := Nat.le_of_dvd (by decide) hqdvd
    have hge : 2 ≤ q := hq.two_le
    interval_cases q <;> first | rfl | (exfalso; revert hq hqdvd; decide)
  subst hq13
  rw [show 13 / 13 = 1 from rfl]
  exact isCoprime_of_bezout hr1 hbez1

/-!
## Part 2: Characteristic Polynomial `f_rat`, Integer Rescaling `g_int`, and `Gal(f/ℚ) = S_16`
-/

instance : Fact (Nat.Prime 97) := ⟨by decide⟩
instance : Fact (Nat.Prime 19) := ⟨by decide⟩
instance : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- The exact monic degree-16 characteristic polynomial `f(z) = det(z I - N_1) ∈ ℚ[z]`. -/
noncomputable def f_rat : Polynomial ℚ :=
  ∑ k : Fin 17, Polynomial.monomial (k : ℕ) ((f_int k : ℚ) / (D_f : ℚ))

/-- Monic degree-16 integer polynomial `g_int(y) = D_f^16 f_rat(y / D_f) ∈ ℤ[y]`. -/
noncomputable def g_int : Polynomial ℤ :=
  X ^ 16 + ∑ k : Fin 16, Polynomial.monomial (k : ℕ) (f_int k.castSucc * D_f ^ (15 - (k : ℕ)))

/-- Rational cast `g_rat = g_int.map (Int.castRingHom ℚ) ∈ ℚ[y]`. -/
noncomputable def g_rat : Polynomial ℚ :=
  g_int.map (Int.castRingHom ℚ)

lemma f_rat_coeff (k : ℕ) :
    f_rat.coeff k = if h : k < 17 then (f_int ⟨k, h⟩ : ℚ) / (D_f : ℚ) else 0 := by
  simp only [f_rat, Polynomial.finsetSum_coeff, coeff_monomial]
  by_cases h : k < 17
  · rw [dif_pos h]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb; simp [Fin.val_ne_of_ne hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : (b : ℕ) ≠ k := fun heq => h (heq ▸ b.isLt)
    simp [hne]

lemma f_rat_monic_and_deg : f_rat.Monic ∧ f_rat.natDegree = 16 := by
  have h16 : f_rat.coeff 16 = 1 := by
    rw [f_rat_coeff, dif_pos (by decide)]
    have : f_int ⟨16, by decide⟩ = D_f := by decide
    rw [this]; norm_num [D_f]
  have hgt : ∀ k > 16, f_rat.coeff k = 0 := by
    intro k hk; rw [f_rat_coeff, dif_neg (by omega)]
  have hdeg : f_rat.natDegree = 16 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [h16]; norm_num)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, h16], hdeg⟩

lemma g_int_coeff (k : ℕ) :
    g_int.coeff k =
      if k = 16 then 1
      else if h : k < 16 then f_int ⟨k, by omega⟩ * D_f ^ (15 - k)
      else 0 := by
  simp only [g_int, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff, coeff_monomial]
  by_cases h16 : k = 16
  · subst h16
    simp only [if_true]
    have h0 : (∑ x : Fin 16, if (x : ℕ) = 16 then f_int x.castSucc * D_f ^ (15 - (x : ℕ)) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => if_neg (ne_of_lt x.isLt)
    rw [h0, add_zero]
  · simp only [h16, if_false, zero_add]
    by_cases hlt : k < 16
    · rw [dif_pos hlt]
      rw [Finset.sum_eq_single ⟨k, hlt⟩]
      · simp
      · intro b _ hb; simp [Fin.val_ne_of_ne hb]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [dif_neg hlt]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : (b : ℕ) ≠ k := fun heq => hlt (heq ▸ b.isLt)
      simp [hne]

lemma g_int_monic_and_deg : g_int.Monic ∧ g_int.natDegree = 16 := by
  have h16 : g_int.coeff 16 = 1 := by rw [g_int_coeff]; simp
  have hgt : ∀ k > 16, g_int.coeff k = 0 := by
    intro k hk; rw [g_int_coeff, if_neg (by omega), dif_neg (by omega)]
  have hdeg : g_int.natDegree = 16 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [h16]; norm_num)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, h16], hdeg⟩

/-- Monic linear rescaling `P ↦ u^(deg P) * P(u⁻¹ X)` over a field `K`. -/
noncomputable def rescalePoly {K : Type*} [Field K] (u : K) (P : Polynomial K) : Polynomial K :=
  C (u ^ P.natDegree) * P.comp (C u⁻¹ * X)

lemma rescalePoly_coeff {K : Type*} [Field K] {u : K} (P : Polynomial K) (k : ℕ) :
    (rescalePoly u P).coeff k = u ^ P.natDegree * (u⁻¹) ^ k * P.coeff k := by
  have hcomp : ∀ Q : Polynomial K, (Q.comp (C u⁻¹ * X)).coeff k = (u⁻¹) ^ k * Q.coeff k := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => simp [add_comp, ha, hb, mul_add]
    | monomial n c =>
      rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
      by_cases h : k = n
      · subst h; simp; ring
      · have h' : n ≠ k := Ne.symm h
        simp [h, h']
  rw [rescalePoly, coeff_C_mul, hcomp]; ring

lemma rescalePoly_monic_and_deg {K : Type*} [Field K] {u : K} (hu : u ≠ 0) {P : Polynomial K}
    (hmon : P.Monic) :
    (rescalePoly u P).Monic ∧ (rescalePoly u P).natDegree = P.natDegree := by
  have hlead : (rescalePoly u P).coeff P.natDegree = 1 := by
    rw [rescalePoly_coeff, hmon.coeff_natDegree, mul_one, ← mul_pow, mul_inv_cancel₀ hu, one_pow]
  have hgt : ∀ k > P.natDegree, (rescalePoly u P).coeff k = 0 := by
    intro k hk; rw [rescalePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  have hdeg : (rescalePoly u P).natDegree = P.natDegree := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hlead], hdeg⟩

lemma rescalePoly_mul {K : Type*} [Field K] {u : K} {P Q : Polynomial K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    rescalePoly u (P * Q) = rescalePoly u P * rescalePoly u Q := by
  simp only [rescalePoly, mul_comp, Polynomial.natDegree_mul hP hQ, pow_add, map_mul]
  ring

lemma rescalePoly_inv {K : Type*} [Field K] {u : K} (hu : u ≠ 0) {P : Polynomial K}
    (hmon : P.Monic) :
    rescalePoly u⁻¹ (rescalePoly u P) = P := by
  ext k
  have hdeg := (rescalePoly_monic_and_deg hu hmon).2
  rw [rescalePoly_coeff, rescalePoly_coeff, hdeg, inv_inv]
  calc
    (u⁻¹) ^ P.natDegree * u ^ k * (u ^ P.natDegree * (u⁻¹) ^ k * P.coeff k)
      = ((u⁻¹ * u) ^ P.natDegree) * ((u * u⁻¹) ^ k) * P.coeff k := by
          rw [mul_pow, mul_pow]; ring
    _ = P.coeff k := by rw [inv_mul_cancel₀ hu, mul_inv_cancel₀ hu, one_pow, one_pow, one_mul, one_mul]

lemma rescalePoly_irreducible {K : Type*} [Field K] {u : K} (hu : u ≠ 0) {P : Polynomial K}
    (hirr : Irreducible P) : Irreducible (rescalePoly u P) := by
  -- Scaling `X ↦ C u⁻¹ * X` is an `AlgEquiv` of `K[X]`, and `C (u ^ deg)` is a unit!
  let e : Polynomial K ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom (Polynomial.aeval (C u⁻¹ * X)) (Polynomial.aeval (C u * X))
      (by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C, aeval_X,
          Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul])
      (by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C, aeval_X,
          Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul])
  have heP : e P = P.comp (C u⁻¹ * X) := by
    change Polynomial.aeval (C u⁻¹ * X) P = P.comp (C u⁻¹ * X)
    rw [Polynomial.aeval_def, Polynomial.comp, Polynomial.algebraMap_eq]
  have hirr_e : Irreducible (e P) := by
    refine ⟨fun hu_e => hirr.not_isUnit ?_, fun a b hab => ?_⟩
    · rcases hu_e with ⟨v, hv⟩
      refine isUnit_iff_exists_inv.mpr ⟨e.symm (v⁻¹ : (Polynomial K)ˣ).val, ?_⟩
      apply e.injective
      rw [map_mul, e.apply_symm_apply, ← hv, Units.mul_inv, map_one]
    · have hab' : P = e.symm a * e.symm b := by
        apply e.injective
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hab]
      rcases hirr.isUnit_or_isUnit hab' with ha | hb
      · left; exact (e.apply_symm_apply a) ▸ ha.map e.toMonoidHom
      · right; exact (e.apply_symm_apply b) ▸ hb.map e.toMonoidHom
  rw [heP] at hirr_e
  have hunit : IsUnit (C (u ^ P.natDegree)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hu))
  have hassoc : Associated (P.comp (C u⁻¹ * X)) (rescalePoly u P) :=
    ⟨hunit.unit, by rw [rescalePoly, mul_comm]; rfl⟩
  exact hassoc.irreducible hirr_e

lemma g_rat_eq_rescale_f_rat : g_rat = rescalePoly (D_f : ℚ) f_rat := by
  have hD : (D_f : ℚ) ≠ 0 := by norm_num [D_f]
  ext k
  rw [g_rat, Polynomial.coeff_map, g_int_coeff, rescalePoly_coeff, f_rat_monic_and_deg.2, f_rat_coeff]
  by_cases h16 : k = 16
  · subst h16
    simp only [if_true, dif_pos (by decide : 16 < 17), map_one]
    have h16f : f_int ⟨16, by decide⟩ = D_f := by decide
    rw [h16f]; field_simp [hD]
  · simp only [h16, if_false]
    by_cases hlt : k < 16
    · have hlt17 : k < 17 := by omega
      rw [dif_pos hlt, dif_pos hlt17]
      have hpow : (D_f : ℚ) ^ 16 * ((D_f : ℚ)⁻¹) ^ k * ((f_int ⟨k, hlt17⟩ : ℚ) / (D_f : ℚ)) =
          (f_int ⟨k, hlt17⟩ : ℚ) * (D_f : ℚ) ^ (15 - k) := by
        have hk : 16 = (15 - k) + 1 + k := by omega
        conv_lhs => rw [hk]
        rw [pow_add, pow_add, pow_one]
        have hinv : (D_f : ℚ) ^ k * ((D_f : ℚ)⁻¹) ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
        calc
          (D_f : ℚ) ^ (15 - k) * (D_f : ℚ) * (D_f : ℚ) ^ k * ((D_f : ℚ)⁻¹) ^ k *
              ((f_int ⟨k, hlt17⟩ : ℚ) / (D_f : ℚ))
            = (D_f : ℚ) ^ (15 - k) * ((D_f : ℚ) ^ k * ((D_f : ℚ)⁻¹) ^ k) *
                ((D_f : ℚ) * ((f_int ⟨k, hlt17⟩ : ℚ) / (D_f : ℚ))) := by ring
          _ = (f_int ⟨k, hlt17⟩ : ℚ) * (D_f : ℚ) ^ (15 - k) := by
                rw [hinv, mul_div_cancel₀ _ hD]; ring
      simpa using hpow.symm
    · have hge17 : ¬ k < 17 := by omega
      rw [dif_neg hlt, dif_neg hge17]; simp

/-- Reduction of `g_int` mod `p` equals `rescalePoly (D_f : ZMod p) (toZModPoly p f_mod_list)`
whenever `f_mod_list` satisfies `(D_f : ZMod p) * f_mod_list[k] = (f_int k : ZMod p)`. -/
lemma g_int_mod_eq_rescale {p : ℕ} [hp : Fact p.Prime] {flist : List ℕ}
    (hD : (D_f : ZMod p) ≠ 0) (hlen : flist.length = 17) (hlead : flist.getD 16 0 % p = 1)
    (hmatch : ∀ k : Fin 17, (D_f : ZMod p) * (flist.getD k.val 0 : ZMod p) = (f_int k : ZMod p)) :
    g_int.map (Int.castRingHom (ZMod p)) = rescalePoly (D_f : ZMod p) (toZModPoly p flist) := by
  have hmd := toZModPoly_monic_deg (hp := hp.out) hlen hlead
  ext k
  rw [Polynomial.coeff_map, g_int_coeff, rescalePoly_coeff, hmd.2, toZModPoly_coeff]
  by_cases h16 : k = 16
  · subst h16
    simp only [if_true, map_one]
    have hfl16 : (flist.getD 16 0 : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hlead]; simp
    rw [hfl16, mul_one, ← mul_pow, mul_inv_cancel₀ hD, one_pow]
  · simp only [h16, if_false]
    by_cases hlt : k < 16
    · rw [dif_pos hlt]
      have hk17 : k < 17 := by omega
      have hm := hmatch ⟨k, hk17⟩
      have hpow : (D_f : ZMod p) ^ 16 * ((D_f : ZMod p)⁻¹) ^ k * (flist.getD k 0 : ZMod p) =
          (f_int ⟨k, hk17⟩ : ZMod p) * (D_f : ZMod p) ^ (15 - k) := by
        have hk : 16 = (15 - k) + 1 + k := by omega
        conv_lhs => rw [hk]
        rw [pow_add, pow_add, pow_one]
        have hinv : (D_f : ZMod p) ^ k * ((D_f : ZMod p)⁻¹) ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
        calc
          (D_f : ZMod p) ^ (15 - k) * (D_f : ZMod p) * (D_f : ZMod p) ^ k *
              ((D_f : ZMod p)⁻¹) ^ k * (flist.getD k 0 : ZMod p)
            = (D_f : ZMod p) ^ (15 - k) * ((D_f : ZMod p) ^ k * ((D_f : ZMod p)⁻¹) ^ k) *
                ((D_f : ZMod p) * (flist.getD k 0 : ZMod p)) := by ring
          _ = (f_int ⟨k, hk17⟩ : ZMod p) * (D_f : ZMod p) ^ (15 - k) := by
                rw [hinv, hm]; ring
      simpa using hpow.symm
    · rw [dif_neg hlt]
      have hnone : flist[k]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD, hnone]

/-- `g_int mod 97` is irreducible of degree 16. -/
theorem g_int_mod_97_irreducible : Irreducible (g_int.map (Int.castRingHom (ZMod 97))) := by
  have hD : (D_f : ZMod 97) ≠ 0 := by decide
  have hmatch : ∀ k : Fin 17, (D_f : ZMod 97) * (f_mod_97_list.getD k.val 0 : ZMod 97) = (f_int k : ZMod 97) := by
    decide
  rw [g_int_mod_eq_rescale hD rfl rfl hmatch]
  exact rescalePoly_irreducible hD f_mod_97_irreducible

/-- `g_rat` and `f_rat` are irreducible over `ℚ`! -/
theorem g_rat_irreducible : Irreducible g_rat :=
  irreducible_map_rat_of_mod_p g_int_monic_and_deg.1 g_int_mod_97_irreducible

theorem f_rat_irreducible : Irreducible f_rat := by
  have hD : (D_f : ℚ) ≠ 0 := by norm_num [D_f]
  have hinv : rescalePoly (D_f : ℚ)⁻¹ g_rat = f_rat := by
    rw [g_rat_eq_rescale_f_rat]
    exact rescalePoly_inv hD f_rat_monic_and_deg.1
  rw [← hinv]
  exact rescalePoly_irreducible (inv_ne_zero hD) g_rat_irreducible

/-- Exact splitting field `L_field` of `g_rat` (and `f_rat`) over `ℚ`, with Galois group `S_16`! -/
abbrev L_field := g_rat.SplittingField

/-- The 16 roots `y_L` of `g_rat` in `L_field`, indexed by `Fin 16`. -/
noncomputable def roots_g_equiv : Fin 16 ≃ g_rat.rootSet L_field := by
  classical
  have hsep : g_rat.Separable := g_rat_irreducible.separable
  have hsplit : (g_rat.map (algebraMap ℚ L_field)).Splits := Polynomial.SplittingField.splits g_rat
  have hcard : Fintype.card (g_rat.rootSet L_field) = 16 := by
    have h1 : Fintype.card (g_rat.rootSet L_field) =
        (g_rat.map (algebraMap ℚ L_field)).roots.toFinset.card := by
      change Fintype.card ↑(g_rat.aroots L_field).toFinset = (g_rat.aroots L_field).toFinset.card
      exact Fintype.card_coe (g_rat.aroots L_field).toFinset
    rw [h1,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map),
      ← Polynomial.Splits.natDegree_eq_card_roots hsplit,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L_field).injective,
      g_rat, Polynomial.natDegree_map_eq_of_injective (Int.cast_injective)]
    exact g_int_monic_and_deg.2
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- The 16 distinct roots `λ_L i = D_f⁻¹ * y_L i` of `f_rat` in `L_field`. -/
noncomputable def lambda_L (i : Fin 16) : L_field :=
  (D_f : L_field)⁻¹ * (roots_g_equiv i).1

lemma lambda_L_isRoot (i : Fin 16) : Polynomial.aeval (lambda_L i) f_rat = 0 := by
  have hD : (D_f : ℚ) ≠ 0 := by norm_num [D_f]
  have hDL : (D_f : L_field) ≠ 0 := by exact_mod_cast hD
  have hg0 : Polynomial.aeval (roots_g_equiv i).1 g_rat = 0 :=
    (Polynomial.mem_rootSet.mp (roots_g_equiv i).2).2
  have hg0' : Polynomial.aeval (roots_g_equiv i).1 (rescalePoly (D_f : ℚ) f_rat) = 0 := by
    rw [← g_rat_eq_rescale_f_rat]; exact hg0
  rw [rescalePoly, map_mul, aeval_C, aeval_comp, map_mul, aeval_C, aeval_X,
    f_rat_monic_and_deg.2] at hg0'
  have hpow : (algebraMap ℚ L_field) ((D_f : ℚ) ^ 16) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero 16 (by simpa using hDL)
  have h0 := (mul_eq_zero.mp hg0').resolve_left hpow
  have harg : (algebraMap ℚ L_field) (D_f : ℚ)⁻¹ * (roots_g_equiv i).1 = lambda_L i := by
    simp [lambda_L]
  rwa [harg] at h0

lemma lambda_L_injective : Function.Injective lambda_L := by
  intro i j hij
  have hD : (D_f : L_field) ≠ 0 := by norm_num [D_f]
  have h1 : (roots_g_equiv i).1 = (roots_g_equiv j).1 :=
    mul_left_cancel₀ (inv_ne_zero hD) hij
  exact roots_g_equiv.injective (Subtype.ext h1)

/-- **Theorem (`Gal(f/ℚ) = S_16`)**:
Every permutation `τ : Equiv.Perm (Fin 16)` is realized by a `ℚ`-automorphism
`σ : L_field ≃ₐ[ℚ] L_field` acting on the 16 roots `lambda_L` of `f_rat`. -/
theorem gal_f_surjective_S16 :
    ∀ τ : Equiv.Perm (Fin 16), ∃ σ : L_field ≃ₐ[ℚ] L_field,
      ∀ i : Fin 16, σ (lambda_L i) = lambda_L (τ i) := by
  classical
  -- Subgroup `H ≤ Equiv.Perm (Fin 16)` of permutations realized by `Gal(L_field/ℚ)` on `roots_g_equiv`
  let H : Subgroup (Equiv.Perm (Fin 16)) :=
    { carrier := {π | ∃ σ : L_field ≃ₐ[ℚ] L_field, ∀ i, σ (roots_g_equiv i).1 = (roots_g_equiv (π i)).1}
      one_mem' := ⟨AlgEquiv.refl, fun _ => rfl⟩
      mul_mem' := by
        rintro π₁ π₂ ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
        exact ⟨σ₂.trans σ₁, fun i => by simp [h₁, h₂]⟩
      inv_mem' := by
        rintro π ⟨σ, h⟩
        refine ⟨σ.symm, fun i => ?_⟩
        apply σ.injective
        rw [σ.apply_symm_apply, h (π⁻¹ i), Equiv.Perm.inv_def, π.apply_symm_apply] }
  have : Normal ℚ L_field := Polynomial.SplittingField.instNormal g_rat
  have : IsGalois ℚ L_field := ⟨⟩
  have hsep : g_rat.Separable := g_rat_irreducible.separable
  have hsplit : (g_rat.map (algebraMap ℚ L_field)).Splits := Polynomial.SplittingField.splits g_rat
  have hdeg_g : g_int.natDegree = 16 := g_int_monic_and_deg.2
  have hmon_g : g_int.Monic := g_int_monic_and_deg.1
  -- 1. Prime `p = 97`: single degree-16 irreducible factor `[16]`
  obtain ⟨σ97, π97, part97, hσ97, -, -, -, h97_tr_all⟩ :=
    exists_gal_frob_of_mod_p (p := 97) (r := 1) hmon_g hdeg_g hsep hsplit roots_g_equiv
      (h := fun _ => g_int.map (Int.castRingHom (ZMod 97)))
      (d := fun _ => 16)
      (fun _ => hmon_g.map _)
      (fun _ => g_int_mod_97_irreducible)
      (fun _ => by rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simp [hmon_g.leadingCoeff]), hdeg_g])
      (fun k₁ k₂ _ => Subsingleton.elim k₁ k₂)
      (by simp)
  have h97_mem : π97 ∈ H := ⟨σ97, hσ97⟩
  have h97_tr : ∀ i j : Fin 16, ∃ m < 16, (π97 ^ m) i = j :=
    fun i j => h97_tr_all 0 i j (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  -- 2. Prime `p = 19`: irreducible factors of degrees `[1, 15]`
  have hD19 : (D_f : ZMod 19) ≠ 0 := by decide
  have h19_prod_list : polyEqMod 19 (polyMulMod 19 h19_1_list h19_15_list)
      [15, 8, 16, 12, 13, 12, 15, 5, 11, 4, 0, 3, 9, 14, 6, 1, 1] = true := by decide
  have h19_match : ∀ k : Fin 17,
      (D_f : ZMod 19) * ((([15, 8, 16, 12, 13, 12, 15, 5, 11, 4, 0, 3, 9, 14, 6, 1, 1] : List ℕ).getD k.val 0) : ZMod 19) =
        (f_int k : ZMod 19) := by decide
  let q19_0 : Polynomial (ZMod 19) := rescalePoly (D_f : ZMod 19) (toZModPoly 19 h19_1_list)
  let q19_1 : Polynomial (ZMod 19) := rescalePoly (D_f : ZMod 19) (toZModPoly 19 h19_15_list)
  have hq19_0_md := toZModPoly_monic_deg (p := 19) (d := 1) (by decide) (cs := h19_1_list) rfl rfl
  have hq19_1_md := toZModPoly_monic_deg (p := 19) (d := 15) (by decide) (cs := h19_15_list) rfl rfl
  have hq19_0_deg : q19_0.natDegree = 1 :=
    (rescalePoly_monic_and_deg hD19 hq19_0_md.1).2.trans hq19_0_md.2
  have hq19_1_deg : q19_1.natDegree = 15 :=
    (rescalePoly_monic_and_deg hD19 hq19_1_md.1).2.trans hq19_1_md.2
  have hq19_0_irr : Irreducible (toZModPoly 19 h19_1_list) :=
    Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hq19_0_md.1.ne_zero, hq19_0_md.2]; rfl)
  let h19 : Fin 2 → Polynomial (ZMod 19) := fun k => match k with | 0 => q19_0 | 1 => q19_1
  let d19 : Fin 2 → ℕ := fun k => match k with | 0 => 1 | 1 => 15
  have hfac19 : g_int.map (Int.castRingHom (ZMod 19)) = ∏ k : Fin 2, h19 k := by
    rw [Fin.prod_univ_two]
    change g_int.map (Int.castRingHom (ZMod 19)) = q19_0 * q19_1
    rw [g_int_mod_eq_rescale (flist := [15, 8, 16, 12, 13, 12, 15, 5, 11, 4, 0, 3, 9, 14, 6, 1, 1]) hD19 rfl rfl h19_match,
      ← toZModPoly_eq_of_polyEqMod 19 _ _ h19_prod_list, toZModPoly_mulMod,
      rescalePoly_mul hq19_0_md.1.ne_zero hq19_1_md.1.ne_zero]
  obtain ⟨σ19, π19, part19, hσ19, h19_inv, h19_card, h19_pow, h19_tr_all⟩ :=
    exists_gal_frob_of_mod_p (p := 19) (r := 2) hmon_g hdeg_g hsep hsplit roots_g_equiv
      (h := h19) (d := d19)
      (fun k => by
        fin_cases k
        · exact (rescalePoly_monic_and_deg hD19 hq19_0_md.1).1
        · exact (rescalePoly_monic_and_deg hD19 hq19_1_md.1).1)
      (fun k => by
        fin_cases k
        · exact rescalePoly_irreducible hD19 hq19_0_irr
        · exact rescalePoly_irreducible hD19 h19_15_irreducible)
      (fun k => by
        fin_cases k
        · exact hq19_0_deg
        · exact hq19_1_deg)
      (fun k₁ k₂ heq => by
        have hd : (h19 k₁).natDegree = (h19 k₂).natDegree := congrArg Polynomial.natDegree heq
        fin_cases k₁ <;> fin_cases k₂
        · rfl
        · exfalso; change q19_0.natDegree = q19_1.natDegree at hd; rw [hq19_0_deg, hq19_1_deg] at hd; omega
        · exfalso; change q19_1.natDegree = q19_0.natDegree at hd; rw [hq19_1_deg, hq19_0_deg] at hd; omega
        · rfl)
      hfac19
  have h19_mem : π19 ∈ H := ⟨σ19, hσ19⟩
  -- 3. Prime `p = 43`: irreducible factors of degrees `[1, 2, 13]`
  have hD43 : (D_f : ZMod 43) ≠ 0 := by decide
  have h43_prod_list : polyEqMod 43 (polyMulMod 43 (polyMulMod 43 h43_1_list h43_2_list) h43_13_list)
      [14, 28, 37, 38, 41, 32, 29, 13, 38, 7, 27, 39, 21, 7, 40, 39, 1] = true := by decide
  have h43_match : ∀ k : Fin 17,
      (D_f : ZMod 43) * ((([14, 28, 37, 38, 41, 32, 29, 13, 38, 7, 27, 39, 21, 7, 40, 39, 1] : List ℕ).getD k.val 0) : ZMod 43) =
        (f_int k : ZMod 43) := by decide
  let q43_0 : Polynomial (ZMod 43) := rescalePoly (D_f : ZMod 43) (toZModPoly 43 h43_1_list)
  let q43_1 : Polynomial (ZMod 43) := rescalePoly (D_f : ZMod 43) (toZModPoly 43 h43_2_list)
  let q43_2 : Polynomial (ZMod 43) := rescalePoly (D_f : ZMod 43) (toZModPoly 43 h43_13_list)
  have hq43_0_md := toZModPoly_monic_deg (p := 43) (d := 1) (by decide) (cs := h43_1_list) rfl rfl
  have hq43_1_md := toZModPoly_monic_deg (p := 43) (d := 2) (by decide) (cs := h43_2_list) rfl rfl
  have hq43_2_md := toZModPoly_monic_deg (p := 43) (d := 13) (by decide) (cs := h43_13_list) rfl rfl
  have hq43_0_deg : q43_0.natDegree = 1 :=
    (rescalePoly_monic_and_deg hD43 hq43_0_md.1).2.trans hq43_0_md.2
  have hq43_1_deg : q43_1.natDegree = 2 :=
    (rescalePoly_monic_and_deg hD43 hq43_1_md.1).2.trans hq43_1_md.2
  have hq43_2_deg : q43_2.natDegree = 13 :=
    (rescalePoly_monic_and_deg hD43 hq43_2_md.1).2.trans hq43_2_md.2
  have hq43_0_irr : Irreducible (toZModPoly 43 h43_1_list) :=
    Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hq43_0_md.1.ne_zero, hq43_0_md.2]; rfl)
  let h43 : Fin 3 → Polynomial (ZMod 43) := fun k => match k with | 0 => q43_0 | 1 => q43_1 | 2 => q43_2
  let d43 : Fin 3 → ℕ := fun k => match k with | 0 => 1 | 1 => 2 | 2 => 13
  have hfac43 : g_int.map (Int.castRingHom (ZMod 43)) = ∏ k : Fin 3, h43 k := by
    rw [Fin.prod_univ_three]
    change g_int.map (Int.castRingHom (ZMod 43)) = q43_0 * q43_1 * q43_2
    rw [g_int_mod_eq_rescale (flist := [14, 28, 37, 38, 41, 32, 29, 13, 38, 7, 27, 39, 21, 7, 40, 39, 1]) hD43 rfl rfl h43_match,
      ← toZModPoly_eq_of_polyEqMod 43 _ _ h43_prod_list, toZModPoly_mulMod, toZModPoly_mulMod,
      rescalePoly_mul (mul_ne_zero hq43_0_md.1.ne_zero hq43_1_md.1.ne_zero) hq43_2_md.1.ne_zero,
      rescalePoly_mul hq43_0_md.1.ne_zero hq43_1_md.1.ne_zero]
  obtain ⟨σ43, π43, part43, hσ43, -, h43_card, h43_pow, h43_tr_all⟩ :=
    exists_gal_frob_of_mod_p (p := 43) (r := 3) hmon_g hdeg_g hsep hsplit roots_g_equiv
      (h := h43) (d := d43)
      (fun k => by
        fin_cases k
        · exact (rescalePoly_monic_and_deg hD43 hq43_0_md.1).1
        · exact (rescalePoly_monic_and_deg hD43 hq43_1_md.1).1
        · exact (rescalePoly_monic_and_deg hD43 hq43_2_md.1).1)
      (fun k => by
        fin_cases k
        · exact rescalePoly_irreducible hD43 hq43_0_irr
        · exact rescalePoly_irreducible hD43 h43_2_irreducible
        · exact rescalePoly_irreducible hD43 h43_13_irreducible)
      (fun k => by
        fin_cases k
        · exact hq43_0_deg
        · exact hq43_1_deg
        · exact hq43_2_deg)
      (fun k₁ k₂ heq => by
        have hd : (h43 k₁).natDegree = (h43 k₂).natDegree := congrArg Polynomial.natDegree heq
        fin_cases k₁ <;> fin_cases k₂
        · rfl
        · exfalso; change q43_0.natDegree = q43_1.natDegree at hd; rw [hq43_0_deg, hq43_1_deg] at hd; omega
        · exfalso; change q43_0.natDegree = q43_2.natDegree at hd; rw [hq43_0_deg, hq43_2_deg] at hd; omega
        · exfalso; change q43_1.natDegree = q43_0.natDegree at hd; rw [hq43_1_deg, hq43_0_deg] at hd; omega
        · rfl
        · exfalso; change q43_1.natDegree = q43_2.natDegree at hd; rw [hq43_1_deg, hq43_2_deg] at hd; omega
        · exfalso; change q43_2.natDegree = q43_0.natDegree at hd; rw [hq43_2_deg, hq43_0_deg] at hd; omega
        · exfalso; change q43_2.natDegree = q43_1.natDegree at hd; rw [hq43_2_deg, hq43_1_deg] at hd; omega
        · rfl)
      hfac43
  have h43_mem : π43 ∈ H := ⟨σ43, hσ43⟩
  -- 4. Combine via `perm_fin16_eq_top_of_16_15_13`!
  have hH_top : H = ⊤ := perm_fin16_eq_top_of_16_15_13 H h97_mem h19_mem h43_mem h97_tr
    h19_inv (h19_card 0) (fun i hi => by simpa [d19] using h19_pow 0 i hi) (h19_tr_all 1)
    (h43_card 1) (fun i hi => by simpa [d43] using h43_pow 0 i hi) (h43_pow 1) (h43_tr_all 1) (h43_pow 2)
  intro τ
  have hτ : τ ∈ H := hH_top ▸ Subgroup.mem_top τ
  rcases hτ with ⟨σ, hσ⟩
  refine ⟨σ, fun i => ?_⟩
  simp only [lambda_L, map_mul, map_inv₀, map_intCast, hσ i]

end RealIPT2.Galois
