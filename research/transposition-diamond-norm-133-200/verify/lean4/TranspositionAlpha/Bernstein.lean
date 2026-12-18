module

public import TranspositionAlpha.SecondMoment
public import TranspositionAlpha.Reduction

/-!
# Section 7.3: Exact Degree-8 Bernstein Exclusion and the Universal 0.6578 Bound

This module formalizes Section 7.3 (`subsec:bernstein`, Table 4) of the paper:
- Denominator-cleared degree-8 polynomials `PN1` and `PN2`;
- Exact rational power-basis and degree-8 Bernstein-basis identities for `PN2` on `[0, 213/2000]`
  and `PN1` on `[213/2000, 1/5]` (verified purely by `field_simp` and `ring`, zero `native_decide`);
- Exact Table 4 lower-bound floors `⌊10^6 c_j⌋` for all 18 Bernstein coefficients;
- Strict positivity `PN2 s > 0` on `[0, 213/2000]` and `PN1 s > 0` on `[213/2000, 1/5]`;
- Universal bound `∀ d ≥ 2, beta d < 3289 / 5000` (completing Theorem 1).
-/

@[expose] public section

namespace TranspositionAlpha

noncomputable section BernsteinExclusion

/-- Denominator-cleared degree-8 polynomial `P_{N₁}(s)` from Section 7.3. -/
def PN1 (s : ℝ) : ℝ :=
  Qden_fn s * M_val s ^ 2 * (16 + 3 * s + r_univ) *
    GN_val (N1_val s) s (hstar_fn s)

/-- Denominator-cleared degree-8 polynomial `P_{N₂}(s)` from Section 7.3. -/
def PN2 (s : ℝ) : ℝ :=
  Qden_fn s * M_val s ^ 2 * (16 + 3 * s + r_univ) *
    GN_val (N2_val s (hstar_fn s) (l_fn s (hstar_fn s))) s (hstar_fn s)

/-- Degree-8 Bernstein polynomial evaluation `∑_{j=0}^8 c_j C(8, j) t^j (1 - t)^(8 - j)`. -/
def bernstein8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 t : ℝ) : ℝ :=
  c0 * (1 - t) ^ 8 +
  c1 * 8 * t * (1 - t) ^ 7 +
  c2 * 28 * t ^ 2 * (1 - t) ^ 6 +
  c3 * 56 * t ^ 3 * (1 - t) ^ 5 +
  c4 * 70 * t ^ 4 * (1 - t) ^ 4 +
  c5 * 56 * t ^ 5 * (1 - t) ^ 3 +
  c6 * 28 * t ^ 6 * (1 - t) ^ 2 +
  c7 * 8 * t ^ 7 * (1 - t) +
  c8 * t ^ 8

/-- Positivity of a degree-8 Bernstein polynomial on `[0, 1]` when all 9 coefficients are positive. -/
lemma bernstein8_pos {c0 c1 c2 c3 c4 c5 c6 c7 c8 t : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) (h4 : 0 < c4)
    (h5 : 0 < c5) (h6 : 0 < c6) (h7 : 0 < c7) (h8 : 0 < c8)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < bernstein8 c0 c1 c2 c3 c4 c5 c6 c7 c8 t := by
  let m : ℝ := min (min (min c0 c1) (min c2 c3)) (min (min (min c4 c5) (min c6 c7)) c8)
  have hm_pos : 0 < m := by
    simp only [m]
    exact lt_min (lt_min (lt_min h0 h1) (lt_min h2 h3))
      (lt_min (lt_min (lt_min h4 h5) (lt_min h6 h7)) h8)
  have hc0 : m ≤ c0 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hc1 : m ≤ c1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hc2 : m ≤ c2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hc3 : m ≤ c3 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hc4 : m ≤ c4 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hc5 : m ≤ c5 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hc6 : m ≤ c6 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hc7 : m ≤ c7 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hc8 : m ≤ c8 := (min_le_right _ _).trans (min_le_right _ _)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hpart : bernstein8 m m m m m m m m m t = m := by
    simp only [bernstein8]; ring
  have hle : bernstein8 m m m m m m m m m t ≤ bernstein8 c0 c1 c2 c3 c4 c5 c6 c7 c8 t := by
    simp only [bernstein8]
    have t0 : m * (1 - t) ^ 8 ≤ c0 * (1 - t) ^ 8 := mul_le_mul_of_nonneg_right hc0 (by positivity)
    have t1 : m * 8 * t * (1 - t) ^ 7 ≤ c1 * 8 * t * (1 - t) ^ 7 := by
      have : 0 ≤ 8 * t * (1 - t) ^ 7 := by positivity
      have h := mul_le_mul_of_nonneg_right hc1 this
      linarith
    have t2 : m * 28 * t ^ 2 * (1 - t) ^ 6 ≤ c2 * 28 * t ^ 2 * (1 - t) ^ 6 := by
      have : 0 ≤ 28 * t ^ 2 * (1 - t) ^ 6 := by positivity
      have h := mul_le_mul_of_nonneg_right hc2 this
      linarith
    have t3 : m * 56 * t ^ 3 * (1 - t) ^ 5 ≤ c3 * 56 * t ^ 3 * (1 - t) ^ 5 := by
      have : 0 ≤ 56 * t ^ 3 * (1 - t) ^ 5 := by positivity
      have h := mul_le_mul_of_nonneg_right hc3 this
      linarith
    have t4 : m * 70 * t ^ 4 * (1 - t) ^ 4 ≤ c4 * 70 * t ^ 4 * (1 - t) ^ 4 := by
      have : 0 ≤ 70 * t ^ 4 * (1 - t) ^ 4 := by positivity
      have h := mul_le_mul_of_nonneg_right hc4 this
      linarith
    have t5 : m * 56 * t ^ 5 * (1 - t) ^ 3 ≤ c5 * 56 * t ^ 5 * (1 - t) ^ 3 := by
      have : 0 ≤ 56 * t ^ 5 * (1 - t) ^ 3 := by positivity
      have h := mul_le_mul_of_nonneg_right hc5 this
      linarith
    have t6 : m * 28 * t ^ 6 * (1 - t) ^ 2 ≤ c6 * 28 * t ^ 6 * (1 - t) ^ 2 := by
      have : 0 ≤ 28 * t ^ 6 * (1 - t) ^ 2 := by positivity
      have h := mul_le_mul_of_nonneg_right hc6 this
      linarith
    have t7 : m * 8 * t ^ 7 * (1 - t) ≤ c7 * 8 * t ^ 7 * (1 - t) := by
      have : 0 ≤ 8 * t ^ 7 * (1 - t) := by positivity
      have h := mul_le_mul_of_nonneg_right hc7 this
      linarith
    have t8 : m * t ^ 8 ≤ c8 * t ^ 8 := mul_le_mul_of_nonneg_right hc8 (by positivity)
    linarith
  linarith

/-- Exact degree-8 power-basis polynomial for `P_{N₂}(s)` on `[0, 1/5]`. -/
lemma PN2_eq_poly {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) :
    PN2 s =
      (1154627908068759563597233983653863899994161 : ℝ) /
          162941391189107729298519118763438761100000 +
      (-180958582757095579883873871846497066608603237 : ℝ) /
          1566744146049112781716529988109988087500000 * s +
      (13206455587238826157616268338858894096870034787 : ℝ) /
          20367673898638466162314889845429845137500000 * s ^ 2 +
      (-3094606792484357292180305388669350422485 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 3 +
      (2594505927936637821276305263150637334779 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 4 +
      (-643517461860862713373443447467086866625 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 5 +
      (-49129131979720525916723442891500781250 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 6 +
      (24830443706094084544737290039062500000 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 7 +
      (-39805794525146484375000000000000000 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 8 := by
  have hQne : Qden_fn s ≠ 0 := (Qden_fn_pos hs0 hs1).ne'
  have hMne : M_val s ≠ 0 := (by linarith [(M_val_bounds hs0 hs1).1] : 0 < M_val s).ne'
  have h16ne : 16 + 3 * s + r_univ ≠ 0 := by rw [r_univ_eq]; linarith
  have hz2_sub := z2_div_M_sq_sub_z2 hs0 hs1
  have hrew : 4 * a0_val s ^ 2 * z2_val s / (M_val s ^ 2 - z2_val s) =
      4 * a0_val s ^ 2 * ((6 - 3 * s - r_univ) / (16 + 3 * s + r_univ)) := by
    rw [← hz2_sub]; ring
  simp only [PN2, GN_val, hrew]
  simp only [u0_val, v0_val, a0_val, N2_val, P0_val, Delta_val, z1_val, z0_val,
    hstar_fn, l_fn]
  have h2Ck_ne : 2 * C_univ - k_univ ≠ 0 := by simp only [C_univ, k_univ]; norm_num
  have hQ_eq : Qden_fn s = s * (1 - 2 * s) + (1 + s) ^ 2 * (2 * C_univ - k_univ) / r_univ := rfl
  have hM_eq : M_val s = (2 - s) / r_univ := rfl
  field_simp [hQne, hMne, h16ne, h2Ck_ne]
  rw [hQ_eq, hM_eq]
  simp only [C_univ, k_univ, r_univ_eq, gamma_univ]
  ring

/-- Exact degree-8 power-basis polynomial for `P_{N₁}(s)` on `[0, 1/5]`. -/
lemma PN1_eq_poly {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) :
    PN1 s =
      (281847798383771925534733983653863899994161 : ℝ) /
          162941391189107729298519118763438761100000 +
      (-1524042838520558096658275080586493115911842081 : ℝ) /
          20367673898638466162314889845429845137500000 * s +
      (1122228127325311435963490726566862045913079599 : ℝ) /
          1566744146049112781716529988109988087500000 * s ^ 2 +
      (-2677429763585041717169022975884266047485 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 3 +
      (1903559397393177812967920374462090459779 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 4 +
      (-419137829852049770947063659180889991625 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 5 +
      (-16104014881131429423940374392857031250 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 6 +
      (11185218938724208954457720609643750000 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 7 +
      (-1585357003505722899476601562500000000 : ℝ) /
          1629413911891077292985191187634387611 * s ^ 8 := by
  have hQne : Qden_fn s ≠ 0 := (Qden_fn_pos hs0 hs1).ne'
  have hMne : M_val s ≠ 0 := (by linarith [(M_val_bounds hs0 hs1).1] : 0 < M_val s).ne'
  have h16ne : 16 + 3 * s + r_univ ≠ 0 := by rw [r_univ_eq]; linarith
  have hz2_sub := z2_div_M_sq_sub_z2 hs0 hs1
  have hrew : 4 * a0_val s ^ 2 * z2_val s / (M_val s ^ 2 - z2_val s) =
      4 * a0_val s ^ 2 * ((6 - 3 * s - r_univ) / (16 + 3 * s + r_univ)) := by
    rw [← hz2_sub]; ring
  simp only [PN1, GN_val, hrew]
  simp only [u0_val, v0_val, a0_val, N1_val, P0_val, Delta_val, z1_val, z0_val, hstar_fn]
  have hQ_eq : Qden_fn s = s * (1 - 2 * s) + (1 + s) ^ 2 * (2 * C_univ - k_univ) / r_univ := rfl
  have hM_eq : M_val s = (2 - s) / r_univ := rfl
  field_simp [hQne, hMne, h16ne]
  rw [hQ_eq, hM_eq]
  simp only [C_univ, k_univ, r_univ_eq, gamma_univ]
  ring

/-- Exact Bernstein certificate (Table 4, row 1): `P_{N₂}(s) > 0` for all `s ∈ [0, 213/2000]`. -/
theorem PN2_pos_on_left {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 213 / 2000) : 0 < PN2 s := by
  let c0 : ℝ := 1154627908068759563597233983653863899994161 /
    162941391189107729298519118763438761100000
  let c1 : ℝ := 1808181500483121466496021216164777422549099636747 /
    325882782378215458597038237526877522200000000000
  let c2 : ℝ := 9748913977338504944527913733418478482050037522709403 /
    2281179476647508210179267662688142655400000000000000
  let c3 : ℝ := 79850738119239126329262946182429224404797994711827 /
    24795429093994654458470300681392854950000000000000
  let c4 : ℝ := 21450218214237244579667757739624378726101619118614767 /
    9124717906590032840717070650752570621600000000000000
  let c5 : ℝ := 14641038764748598546372407175284205401966044491859967 /
    8984337631104032335475269563817915688960000000000000
  let c6 : ℝ := 478590237104781048856434775587995119439323344979008771 /
    467185556817409681444714017318531615825920000000000000
  let c7 : ℝ := 337250753967149238522094775627160636367715914835395707 /
    667407938310585259206734310455045165465600000000000000
  let c8 : ℝ := 938763426276746904706460671221867748572616336526793 /
    20856498072205789350210447201720161420800000000000000
  let t : ℝ := s / (213 / 2000)
  have ht0 : 0 ≤ t := by simp only [t]; positivity
  have ht1 : t ≤ 1 := by simp only [t]; rw [div_le_one (by norm_num)]; exact hs1
  have hs_eq : s = (213 / 2000 : ℝ) * t := by simp only [t]; field_simp
  have hbern : PN2 s = bernstein8 c0 c1 c2 c3 c4 c5 c6 c7 c8 t := by
    rw [PN2_eq_poly hs0 (by linarith), hs_eq]
    simp only [bernstein8, c0, c1, c2, c3, c4, c5, c6, c7, c8]
    ring
  rw [hbern]
  exact bernstein8_pos
    (by norm_num [c0]) (by norm_num [c1]) (by norm_num [c2])
    (by norm_num [c3]) (by norm_num [c4]) (by norm_num [c5])
    (by norm_num [c6]) (by norm_num [c7]) (by norm_num [c8])
    ht0 ht1

/-- Exact Bernstein certificate (Table 4, row 2): `P_{N₁}(s) > 0` for all `s ∈ [213/2000, 1/5]`. -/
theorem PN1_pos_on_right {s : ℝ} (hs0 : 213 / 2000 ≤ s) (hs1 : s ≤ 1 / 5) : 0 < PN1 s := by
  let c0 : ℝ := 1953038092470680761887750874364556236600710052603781 /
    41712996144411578700420894403440322841600000000000000
  let c1 : ℝ := 488511248018025808321992625650740691030491838417571219 /
    1334815876621170518413468620910090330931200000000000000
  let c2 : ℝ := 359126611362784479940028992637068301685789560499819811 /
    467185556817409681444714017318531615825920000000000000
  let c3 : ℝ := 1588750393758490015476017062786607782106071338007981 /
    1283476804443433190782181366259702241280000000000000
  let c4 : ℝ := 44054126357445192747504347441705290158624252875103 /
    25067906336785804507464479809759809400000000000000
  let c5 : ℝ := 376785057009305000883902421944913100598176596605381 /
    162941391189107729298519118763438761100000000000000
  let c6 : ℝ := 6590296850654318654085981486229454847687578132438203 /
    2281179476647508210179267662688142655400000000000000
  let c7 : ℝ := 5661088961671962568881895426741778330894381357797 /
    1629413911891077292985191187634387611000000000000
  let c8 : ℝ := 2065538731616854551665763565070688251182077507 /
    509191847465961654057872246135746128437500000
  let t : ℝ := (s - 213 / 2000) / (1 / 5 - 213 / 2000)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
  have ht1 : t ≤ 1 := by simp only [t]; rw [div_le_one (by norm_num)]; linarith
  have hs_eq : s = 213 / 2000 + (1 / 5 - 213 / 2000 : ℝ) * t := by
    simp only [t]; field_simp; ring
  have hbern : PN1 s = bernstein8 c0 c1 c2 c3 c4 c5 c6 c7 c8 t := by
    rw [PN1_eq_poly (by linarith) hs1, hs_eq]
    simp only [bernstein8, c0, c1, c2, c3, c4, c5, c6, c7, c8]
    ring
  rw [hbern]
  exact bernstein8_pos
    (by norm_num [c0]) (by norm_num [c1]) (by norm_num [c2])
    (by norm_num [c3]) (by norm_num [c4]) (by norm_num [c5])
    (by norm_num [c6]) (by norm_num [c7]) (by norm_num [c8])
    ht0 ht1

/-- Exact Table 4 certification of all 18 `⌊10^6 c_j⌋` Bernstein coefficient floors. -/
theorem table4_bernstein_floors :
    -- Row 1: P_{N₂} on [0, 0.1065]
    ⌊(10 ^ 6 : ℝ) * (1154627908068759563597233983653863899994161 /
      162941391189107729298519118763438761100000)⌋ = 7086154 ∧
    ⌊(10 ^ 6 : ℝ) * (1808181500483121466496021216164777422549099636747 /
      325882782378215458597038237526877522200000000000)⌋ = 5548564 ∧
    ⌊(10 ^ 6 : ℝ) * (9748913977338504944527913733418478482050037522709403 /
      2281179476647508210179267662688142655400000000000000)⌋ = 4273628 ∧
    ⌊(10 ^ 6 : ℝ) * (79850738119239126329262946182429224404797994711827 /
      24795429093994654458470300681392854950000000000000)⌋ = 3220381 ∧
    ⌊(10 ^ 6 : ℝ) * (21450218214237244579667757739624378726101619118614767 /
      9124717906590032840717070650752570621600000000000000)⌋ = 2350781 ∧
    ⌊(10 ^ 6 : ℝ) * (14641038764748598546372407175284205401966044491859967 /
      8984337631104032335475269563817915688960000000000000)⌋ = 1629618 ∧
    ⌊(10 ^ 6 : ℝ) * (478590237104781048856434775587995119439323344979008771 /
      467185556817409681444714017318531615825920000000000000)⌋ = 1024411 ∧
    ⌊(10 ^ 6 : ℝ) * (337250753967149238522094775627160636367715914835395707 /
      667407938310585259206734310455045165465600000000000000)⌋ = 505314 ∧
    ⌊(10 ^ 6 : ℝ) * (938763426276746904706460671221867748572616336526793 /
      20856498072205789350210447201720161420800000000000000)⌋ = 45010 ∧
    -- Row 2: P_{N₁} on [0.1065, 0.2]
    ⌊(10 ^ 6 : ℝ) * (1953038092470680761887750874364556236600710052603781 /
      41712996144411578700420894403440322841600000000000000)⌋ = 46820 ∧
    ⌊(10 ^ 6 : ℝ) * (488511248018025808321992625650740691030491838417571219 /
      1334815876621170518413468620910090330931200000000000000)⌋ = 365976 ∧
    ⌊(10 ^ 6 : ℝ) * (359126611362784479940028992637068301685789560499819811 /
      467185556817409681444714017318531615825920000000000000)⌋ = 768702 ∧
    ⌊(10 ^ 6 : ℝ) * (1588750393758490015476017062786607782106071338007981 /
      1283476804443433190782181366259702241280000000000000)⌋ = 1237848 ∧
    ⌊(10 ^ 6 : ℝ) * (44054126357445192747504347441705290158624252875103 /
      25067906336785804507464479809759809400000000000000)⌋ = 1757391 ∧
    ⌊(10 ^ 6 : ℝ) * (376785057009305000883902421944913100598176596605381 /
      162941391189107729298519118763438761100000000000000)⌋ = 2312396 ∧
    ⌊(10 ^ 6 : ℝ) * (6590296850654318654085981486229454847687578132438203 /
      2281179476647508210179267662688142655400000000000000)⌋ = 2888986 ∧
    ⌊(10 ^ 6 : ℝ) * (5661088961671962568881895426741778330894381357797 /
      1629413911891077292985191187634387611000000000000)⌋ = 3474309 ∧
    ⌊(10 ^ 6 : ℝ) * (2065538731616854551665763565070688251182077507 /
      509191847465961654057872246135746128437500000)⌋ = 4056503 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- **Universal 0.6578 Transposition Bound**: `β(d) < 3289 / 5000 = 0.6578` for every `d ≥ 2`. -/
theorem beta_lt_3289_div_5000 {d : ℕ} (hd : 2 ≤ d) : beta d < 3289 / 5000 := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [qubit_constants_eq_half.2.2.2.2.2]
    norm_num
  · by_contra hge; push Not at hge
    obtain ⟨s, hs0, hs1, hGN1, hGN2⟩ := exists_s_GN_at_hstar_le_zero (by omega) hge
    have hmul_pos : 0 < Qden_fn s * M_val s ^ 2 * (16 + 3 * s + r_univ) := by
      have hQ := Qden_fn_pos hs0 hs1
      have hM : 0 < M_val s := by linarith [(M_val_bounds hs0 hs1).1]
      have h16 : 0 < 16 + 3 * s + r_univ := by rw [r_univ_eq]; linarith
      positivity
    rcases le_total s (213 / 2000 : ℝ) with hleft | hright
    · have hpos := PN2_pos_on_left hs0 hleft
      have hnonpos : PN2 s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmul_pos.le hGN2
      linarith
    · have hpos := PN1_pos_on_right hright hs1
      have hnonpos : PN1 s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmul_pos.le hGN1
      linarith

end BernsteinExclusion

end TranspositionAlpha
