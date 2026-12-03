import OMAStatements.S_mo_68233

namespace OMA.OreCounterexample

/- The ambient operators realize Laurent monomials with two exponent vectors.
The integer grade shifts the vectors, and the pairing contributes the quantum
torus scalar. Acting on the origin recovers every coefficient. -/

abbrev Exponents := ℤ →₀ ℤ
abbrev Key := Exponents × Exponents × ℤ
abbrev Coeffs := Key →₀ ℚ
abbrev Operators := Module.End ℚ Coeffs

def shift (n : ℤ) : Exponents ≃+ Exponents :=
  Finsupp.domCongr (Equiv.addRight n)

@[simp] theorem shift_apply (n i : ℤ) (p : Exponents) :
    shift n p i = p (i - n) := by
  simp [shift, Finsupp.domCongr_apply, sub_eq_add_neg]

@[simp] theorem shift_zero (p : Exponents) : shift 0 p = p := by
  ext i
  simp

@[simp] theorem shift_shift (m n : ℤ) (p : Exponents) :
    shift m (shift n p) = shift (m + n) p := by
  ext i
  simp only [shift_apply]
  congr 1
  omega

noncomputable def e (i : ℤ) : Exponents := Finsupp.single i 1

@[simp] theorem e_apply (i j : ℤ) : e i j = if i = j then 1 else 0 :=
  Finsupp.single_apply

@[simp] theorem shift_e (n i : ℤ) : shift n (e i) = e (i + n) := by
  ext j
  simp only [shift_apply, e_apply]
  split <;> split <;> first | rfl | omega

def pairing (a b : Exponents) : ℤ := a.sum fun i v => v * b i

@[simp] theorem pairing_zero_left (b : Exponents) : pairing 0 b = 0 := by
  simp [pairing]

@[simp] theorem pairing_zero_right (a : Exponents) : pairing a 0 = 0 := by
  simp [pairing]

@[simp] theorem pairing_e_left (i : ℤ) (b : Exponents) : pairing (e i) b = b i := by
  simp [pairing, e, Finsupp.sum_single_index]

theorem pairing_add_left (a b c : Exponents) :
    pairing (a + b) c = pairing a c + pairing b c := by
  exact Finsupp.sum_add_index (by simp) (by simp [add_mul])

theorem pairing_add_right (a b c : Exponents) :
    pairing a (b + c) = pairing a b + pairing a c := by
  simp [pairing, Finsupp.sum, mul_add, Finset.sum_add_distrib]

@[simp] theorem pairing_e_right (a : Exponents) (i : ℤ) : pairing a (e i) = a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [pairing_add_left, ha, hb]
  | single j z =>
    by_cases h : j = i
    · subst j
      simp [pairing]
      aesop
    · have h' : i ≠ j := Ne.symm h
      simp [pairing, h']

theorem pairing_shift (n : ℤ) (a b : Exponents) :
    pairing (shift n a) (shift n b) = pairing a b := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hc => simp [pairing_add_left, ha, hc]
  | single i z =>
    have h : shift n (Finsupp.single i z) = Finsupp.single (i + n) z := by
      ext j
      simp only [shift_apply, Finsupp.single_apply]
      split <;> split <;> first | rfl | omega
    rw [h]
    simp [pairing, Finsupp.sum_single_index]

noncomputable def combine (a b : Key) : Key :=
  (a.1 + shift a.2.2 b.1, a.2.1 + shift a.2.2 b.2.1, a.2.2 + b.2.2)

noncomputable def phase (a b : Key) : ℤ := pairing a.2.1 (shift a.2.2 b.1)

theorem combine_assoc (a b c : Key) :
    combine (combine a b) c = combine a (combine b c) := by
  simp [combine, map_add, add_assoc]

theorem phase_assoc (a b c : Key) :
    phase a b + phase (combine a b) c = phase b c + phase a (combine b c) := by
  simp only [phase, combine, map_add, pairing_add_left, pairing_add_right]
  rw [← shift_shift a.2.2 b.2.2 c.1, pairing_shift]
  omega

def origin : Key := (0, 0, 0)

@[simp] theorem combine_origin (k : Key) : combine k origin = k := by
  simp [combine, origin]

@[simp] theorem origin_combine (k : Key) : combine origin k = k := by
  simp [combine, origin]

@[simp] theorem phase_origin (k : Key) : phase k origin = 0 := by
  simp [phase, origin]

@[simp] theorem origin_phase (k : Key) : phase origin k = 0 := by
  simp [phase, origin]

def weight (n : ℤ) : ℚ := 2 ^ n

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

theorem weight_add (m n : ℤ) : weight (m + n) = weight m * weight n :=
  zpow_add₀ (by norm_num) m n

theorem weight_ne_zero (n : ℤ) : weight n ≠ 0 := by
  exact zpow_ne_zero _ (by norm_num)

theorem weight_injective : Function.Injective weight :=
  (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective

noncomputable def word (k : Key) : Operators :=
  Finsupp.lsum ℚ fun l => (weight (phase k l)) • Finsupp.lsingle (combine k l)

@[simp] theorem word_single (k l : Key) (q : ℚ) :
    word k (Finsupp.single l q) = Finsupp.single (combine k l) (weight (phase k l) * q) := by
  simp [word, Finsupp.lsum_single]

@[simp] theorem word_origin : word origin = 1 := by
  apply Finsupp.lhom_ext
  intro k q
  simp

theorem word_mul (k l : Key) :
    word k * word l = weight (phase k l) • word (combine k l) := by
  apply Finsupp.lhom_ext
  intro m q
  change word k (word l (Finsupp.single m q)) = _
  rw [word_single, word_single]
  simp only [LinearMap.smul_apply, word_single, Finsupp.smul_single, smul_eq_mul,
    combine_assoc, ← mul_assoc, ← weight_add]
  rw [add_comm (phase k (combine l m)), ← phase_assoc]

noncomputable def assemble : Coeffs →ₗ[ℚ] Operators :=
  Finsupp.lsum ℚ fun k => LinearMap.toSpanSingleton ℚ Operators (word k)

@[simp] theorem assemble_single (k : Key) (q : ℚ) :
    assemble (Finsupp.single k q) = q • word k := by
  simp [assemble, Finsupp.lsum_single]

noncomputable def raw (a : Operators) : Coeffs := a (Finsupp.single origin 1)

@[simp] theorem raw_zero : raw 0 = 0 := rfl
@[simp] theorem raw_add (a b : Operators) : raw (a + b) = raw a + raw b := rfl
@[simp] theorem raw_sub (a b : Operators) : raw (a - b) = raw a - raw b := rfl
@[simp] theorem raw_smul (q : ℚ) (a : Operators) : raw (q • a) = q • raw a := rfl
@[simp] theorem raw_word (k : Key) : raw (word k) = Finsupp.single k 1 := by
  simp [raw]

@[simp] theorem raw_assemble (f : Coeffs) : raw (assemble f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single k q => simp [Finsupp.smul_single, smul_eq_mul]

theorem assemble_injective : Function.Injective assemble :=
  Function.LeftInverse.injective raw_assemble


def Region (P : Key → Prop) (a : Operators) : Prop :=
  assemble (raw a) = a ∧ ∀ k, raw a k ≠ 0 → P k

theorem region_mono {P Q : Key → Prop} {a : Operators} (h : Region P a)
    (imp : ∀ k, P k → Q k) : Region Q a :=
  ⟨h.1, fun k hk => imp k (h.2 k hk)⟩

theorem region_zero (P : Key → Prop) : Region P 0 := by
  simp [Region]

theorem region_add {P : Key → Prop} {a b : Operators}
    (ha : Region P a) (hb : Region P b) : Region P (a + b) := by
  refine ⟨by simp [ha.1, hb.1], fun k hk => ?_⟩
  by_cases h : raw a k = 0
  · apply hb.2
    simpa [Finsupp.add_apply, h] using hk
  · exact ha.2 k h

@[simp] theorem raw_neg (a : Operators) : raw (-a) = -raw a := rfl

theorem region_neg {P : Key → Prop} {a : Operators}
    (ha : Region P a) : Region P (-a) :=
  ⟨by simp [ha.1], fun k hk => ha.2 k (by simpa using hk)⟩

theorem region_sub {P : Key → Prop} {a b : Operators}
    (ha : Region P a) (hb : Region P b) : Region P (a - b) := by
  rw [sub_eq_add_neg]
  exact region_add ha (region_neg hb)

theorem region_smul {P : Key → Prop} {a : Operators}
    (ha : Region P a) (q : ℚ) : Region P (q • a) := by
  refine ⟨by simp [ha.1], fun k hk => ha.2 k ?_⟩
  intro h
  simp [Finsupp.smul_apply, h] at hk

theorem region_word {P : Key → Prop} {k : Key} (hk : P k) : Region P (word k) := by
  refine ⟨by simp, fun l hl => ?_⟩
  by_cases h : k = l
  · simpa [← h] using hk
  · simp [Finsupp.single_apply, h] at hl

theorem region_induction {P : Key → Prop} {a : Operators} (ha : Region P a)
    {Q : Operators → Prop} (h0 : Q 0)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hword : ∀ k, P k → ∀ q : ℚ, Q (q • word k)) : Q a := by
  suffices hh : ∀ f : Coeffs, (∀ k, f k ≠ 0 → P k) → Q (assemble f) by
    rw [← ha.1]
    exact hh _ ha.2
  intro f
  induction f using Finsupp.induction with
  | zero => intro; simpa using h0
  | single_add k q f hk hq ih =>
    intro h
    have hz : f k = 0 := Finsupp.notMem_support_iff.mp hk
    have hp : P k := h k (by simpa [Finsupp.add_apply, hz] using hq)
    rw [map_add, assemble_single]
    refine hadd _ _ (hword k hp q) (ih fun l hl => h l ?_)
    have hkl : k ≠ l := by
      intro he
      subst l
      exact hl hz
    simpa [Finsupp.add_apply, Finsupp.single_apply, hkl] using hl

theorem region_mul {P Q S : Key → Prop} {a b : Operators}
    (ha : Region P a) (hb : Region Q b)
    (hm : ∀ k l, P k → Q l → S (combine k l)) : Region S (a * b) := by
  refine region_induction ha (Q := fun p => Region S (p * b)) ?_ ?_ ?_
  · simpa using region_zero S
  · intro a c ha hc
    rw [add_mul]
    exact region_add ha hc
  · intro k hk q
    refine region_induction hb (Q := fun p => Region S ((q • word k) * p)) ?_ ?_ ?_
    · simpa using region_zero S
    · intro b c hb hc
      rw [mul_add]
      exact region_add hb hc
    · intro l hl r
      rw [smul_mul_assoc, mul_smul_comm, word_mul]
      exact region_smul (region_smul (region_smul (region_word (hm k l hk hl)) _) _) _

def Bound (n : ℤ) (k : Key) : Prop :=
  ∀ i : ℤ, i < n → k.1 i = 0 ∧ k.2.1 i = 0

theorem bound_combine {k l : Key} {n : ℤ}
    (hk : Bound n k) (hl : Bound (n - k.2.2) l) : Bound n (combine k l) := by
  intro i hi
  obtain ⟨ha, hb⟩ := hk i hi
  obtain ⟨hc, hd⟩ := hl (i - k.2.2) (by omega)
  simp [combine, Finsupp.add_apply, ha, hb, hc, hd]

theorem bound_mono {n m : ℤ} {k : Key} (hnm : n ≤ m) (hk : Bound m k) :
    Bound n k := fun i hi => hk i (by omega)

/- The coefficient ring has nonpositive grades. At grade g its exponent
vectors are supported at indices at least g. -/
def RKey (k : Key) : Prop := k.2.2 ≤ 0 ∧ Bound k.2.2 k

theorem rkey_combine {k l : Key} (hk : RKey k) (hl : RKey l) :
    RKey (combine k l) := by
  have h₁ := hk.1
  have h₂ := hl.1
  refine ⟨by change k.2.2 + l.2.2 ≤ 0; omega, ?_⟩
  change Bound (k.2.2 + l.2.2) (combine k l)
  exact bound_combine (bound_mono (by omega) hk.2) (bound_mono (by omega) hl.2)

noncomputable def R : Subring Operators where
  carrier := {a | Region RKey a}
  zero_mem' := region_zero _
  add_mem' := region_add
  neg_mem' := region_neg
  one_mem' := word_origin ▸ region_word (by simp [RKey, Bound, origin])
  mul_mem' ha hb := region_mul ha hb (fun _ _ => rkey_combine)

theorem mem_R {a : Operators} : a ∈ R ↔ Region RKey a := Iff.rfl

noncomputable def T (n : ℤ) : Operators := word (0, 0, n)
noncomputable def U (i : ℤ) (v : ℤ) : Operators := word (Finsupp.single i v, 0, 0)
noncomputable def V (i : ℤ) (v : ℤ) : Operators := word (0, Finsupp.single i v, 0)

noncomputable def X : Operators := (U 0 1 - 1) * T 1

@[simp] theorem T_zero : T 0 = 1 := word_origin

theorem T_mul (i j : ℤ) : T i * T j = T (i + j) := by
  simp [T, word_mul, phase, combine]

theorem T_mem_R (n : ℤ) (h : n ≤ 0) : T n ∈ R :=
  region_word (by simp [RKey, Bound, h])

theorem U_mem_R (i v : ℤ) (h : 0 ≤ i) : U i v ∈ R := by
  apply region_word
  refine ⟨le_rfl, fun j hj => ?_⟩
  change j < 0 at hj
  have hn : i ≠ j := by omega
  simp [hn]

theorem V_mem_R (i v : ℤ) (h : 0 ≤ i) : V i v ∈ R := by
  apply region_word
  refine ⟨le_rfl, fun j hj => ?_⟩
  change j < 0 at hj
  have hn : i ≠ j := by omega
  simp [hn]

noncomputable def grade (g : ℤ) : Operators →+ Operators where
  toFun a := assemble ((raw a).filter (fun k => k.2.2 = g))
  map_zero' := by
    change assemble ((0 : Coeffs).filter _) = 0
    rw [show (0 : Coeffs).filter (fun k => k.2.2 = g) = 0 by ext k; simp [Finsupp.filter_apply]]
    simp
  map_add' a b := by simp [Finsupp.filter_add]

@[simp] theorem grade_word (g : ℤ) (k : Key) :
    grade g (word k) = if k.2.2 = g then word k else 0 := by
  classical
  change assemble ((raw (word k)).filter _) = _
  rw [raw_word]
  have he : (Finsupp.single k (1 : ℚ)).filter (fun l => l.2.2 = g) =
      if k.2.2 = g then Finsupp.single k 1 else 0 := by
    ext l
    by_cases hkl : k = l
    · subst l
      split <;> simp [*]
    · split <;> simp [Finsupp.filter_apply, Finsupp.single_apply, hkl]
  rw [he]
  split <;> simp

theorem grade_smul (g : ℤ) (a : Operators) (q : ℚ) :
    grade g (q • a) = q • grade g a := by
  change assemble ((q • raw a).filter _) = q • assemble ((raw a).filter _)
  rw [← map_smul]
  congr 1
  ext k
  by_cases h : k.2.2 = g <;> simp [Finsupp.filter_apply, Finsupp.smul_apply, h]

theorem grade_mul_zero {a b : Operators} (ha : Region RKey a) (hb : Region RKey b) :
    grade 0 (a * b) = grade 0 a * grade 0 b := by
  refine region_induction ha (Q := fun p => grade 0 (p * b) = grade 0 p * grade 0 b) ?_ ?_ ?_
  · simp
  · intro a c ha hc
    simp [add_mul, ha, hc]
  · intro k hk q
    refine region_induction hb (Q := fun p => grade 0 ((q • word k) * p) = grade 0 (q • word k) * grade 0 p) ?_ ?_ ?_
    · simp
    · intro b c hb hc
      simp only [mul_add, map_add, hb, hc]
    · intro l hl r
      simp only [smul_mul_assoc, mul_smul_comm, grade_smul, word_mul, grade_word]
      have h : (combine k l).2.2 = 0 ↔ k.2.2 = 0 ∧ l.2.2 = 0 := by
        change k.2.2 + l.2.2 = 0 ↔ _
        have hk' := hk.1
        have hl' := hl.1
        omega
      by_cases h₁ : k.2.2 = 0 <;> by_cases h₂ : l.2.2 = 0 <;>
        simp [h, h₁, h₂, word_mul, smul_mul_assoc, mul_smul_comm]

noncomputable def plusOne (a : Operators) : Operators := T 1 * a * T (-1)

theorem plusOne_mul (a b : Operators) : plusOne (a * b) = plusOne a * plusOne b := by
  have h : T (-1) * T 1 = 1 := by rw [T_mul]; norm_num
  simp only [plusOne, mul_assoc]
  rw [← mul_assoc (T (-1)), h, one_mul]

theorem plusOne_word (k : Key) :
    plusOne (word k) = word (shift 1 k.1, shift 1 k.2.1, k.2.2) := by
  simp [plusOne, T, word_mul, phase, combine]

theorem sigma_region {a : Operators} (ha : Region RKey a) :
    plusOne (grade 0 a) ∈ R := by
  refine region_induction ha (Q := fun p => plusOne (grade 0 p) ∈ R) ?_ ?_ ?_
  · simpa [plusOne] using R.zero_mem
  · intro a b ha hb
    simpa [plusOne, mul_add, add_mul] using R.add_mem ha hb
  · intro k hk r
    rw [grade_smul]
    by_cases h : k.2.2 = 0
    · have hword : Region RKey (plusOne (word k)) := by
        rw [plusOne_word]
        apply region_word
        refine ⟨hk.1, fun j hj => ?_⟩
        change j < k.2.2 at hj
        have hp := hk.2 (j - 1) (by omega)
        simpa using hp
      exact (mem_R).mpr (by
        simpa [plusOne, smul_mul_assoc, mul_smul_comm, grade_word, h] using region_smul hword r)
    · simpa [grade_word, h, plusOne] using R.zero_mem

noncomputable def sigma : R →+* R where
  toFun a := ⟨plusOne (grade 0 a.val), sigma_region a.property⟩
  map_zero' := by apply Subtype.ext; simp [plusOne]
  map_one' := by
    apply Subtype.ext
    have h : grade 0 (1 : Operators) = 1 := by rw [← word_origin, grade_word]; simp [origin]
    simp [plusOne, h, T_mul]
  map_add' a b := by apply Subtype.ext; simp [plusOne, mul_add, add_mul]
  map_mul' a b := by
    apply Subtype.ext
    exact (congrArg plusOne (grade_mul_zero a.property b.property)).trans (plusOne_mul _ _)

theorem X_region : Region (fun k => k.2.2 = 1 ∧ Bound 0 k) X := by
  apply region_mul (region_sub (region_word (P := fun k => k.2.2 = 0 ∧ Bound 0 k)
    (k := (e 0, 0, 0)) (by simp [Bound, e_apply]; omega))
    (word_origin ▸ region_word (by simp [origin, Bound])))
    (region_word (P := fun k => k.2.2 = 1 ∧ Bound 0 k) (k := (0, 0, 1)) (by simp [Bound]))
  intro k l hk hl
  refine ⟨by simp [combine, hk.1, hl.1], ?_⟩
  apply bound_combine hk.2
  simpa [hk.1] using hl.2

theorem word_shift_commute {k : Key} (hg : k.2.2 = 0) (hk : Bound 0 k) :
    X * word k = plusOne (word k) * X := by
  have ht : T 1 * word k = plusOne (word k) * T 1 := by
    simp [plusOne, mul_assoc, T_mul]
  have hc : U 0 1 * plusOne (word k) = plusOne (word k) * U 0 1 := by
    have hz : k.2.1 (-1) = 0 := (hk (-1) (by omega)).2
    rw [plusOne_word]
    change word (e 0, 0, 0) * _ = _ * word (e 0, 0, 0)
    simp [word_mul, phase, combine, hg, hz, add_comm (e 0)]
  simp only [X, mul_assoc, ht, sub_mul, mul_sub, one_mul]
  rw [← mul_assoc, hc, mul_assoc]

theorem delta_region (a : R) : X * a.val - (sigma a).val * X ∈ R := by
  change X * a.val - plusOne (grade 0 a.val) * X ∈ R
  refine region_induction a.property (Q := fun p => X * p - plusOne (grade 0 p) * X ∈ R) ?_ ?_ ?_
  · simpa [plusOne] using R.zero_mem
  · intro a b ha hb
    simpa [plusOne, mul_add, add_mul, add_sub_add_comm] using R.add_mem ha hb
  · intro k hk q
    have hlin : plusOne (q • grade 0 (word k)) = q • plusOne (grade 0 (word k)) := by
      simp [plusOne, smul_mul_assoc, mul_smul_comm]
    rw [grade_smul, hlin, mul_smul_comm, smul_mul_assoc]
    rw [← smul_sub q (X * word k) (plusOne (grade 0 (word k)) * X)]
    apply region_smul
    by_cases h : k.2.2 = 0
    · simpa [grade_word, h, word_shift_commute h (h ▸ hk.2)] using region_zero RKey
    · simp only [grade_word, if_neg h, plusOne, mul_zero, zero_mul, sub_zero]
      refine region_mul X_region (region_word (P := fun l => l = k) rfl) ?_
      intro l k' hl he
      subst k'
      have hlt : k.2.2 < 0 := lt_of_le_of_ne hk.1 h
      refine ⟨by simp [combine, hl.1]; omega, ?_⟩
      change Bound (l.2.2 + k.2.2) (combine l k)
      apply bound_combine
      · exact bound_mono (by omega) hl.2
      · simpa using hk.2

noncomputable def delta : R →+ R where
  toFun a := ⟨X * a.val - (sigma a).val * X, delta_region a⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by
    apply Subtype.ext
    change X * (a.val + b.val) - (sigma (a + b)).val * X =
      (X * a.val - (sigma a).val * X) + (X * b.val - (sigma b).val * X)
    rw [map_add]
    change X * (a.val + b.val) - ((sigma a).val + (sigma b).val) * X = _
    simp [mul_add, add_mul, add_sub_add_comm]

theorem ore_operators (a : R) :
    X * a.val = (sigma a).val * X + (delta a).val := by
  change _ = _ + (_ - _)
  abel

theorem delta_mul (a b : R) : delta (a * b) = sigma a * delta b + delta a * b := by
  apply Subtype.ext
  change X * (a.val * b.val) - (sigma (a * b)).val * X =
    (sigma a).val * (X * b.val - (sigma b).val * X) +
      (X * a.val - (sigma a).val * X) * b.val
  rw [map_mul]
  change X * (a.val * b.val) - ((sigma a).val * (sigma b).val) * X = _
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

noncomputable def evalX : (ℕ →₀ R) →+ Operators where
  toFun f := f.sum (fun n r => r.val * X ^ n)
  map_zero' := by simp
  map_add' f g := Finsupp.sum_add_index (by simp) (by simp [add_mul])

@[simp] theorem evalX_single (n : ℕ) (r : R) :
    evalX (Finsupp.single n r) = r.val * X ^ n := by
  change (Finsupp.single n r).sum (fun n r => r.val * X ^ n) = _
  exact Finsupp.sum_single_index (by simp)

theorem evalX_induction {P : Operators → Prop} (h0 : P 0)
    (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (n : ℕ) (r : R), P (r.val * X ^ n))
    {a : Operators} (h : a ∈ evalX.range) : P a := by
  obtain ⟨f, rfl⟩ := h
  induction f using Finsupp.induction_linear with
  | zero => simpa
  | add a b ha' hb' => rw [map_add]; exact ha _ _ ha' hb'
  | single n r => simpa using hs n r

theorem monomial_range (n : ℕ) (r : R) : r.val * X ^ n ∈ evalX.range :=
  ⟨Finsupp.single n r, evalX_single n r⟩

theorem coeff_range (r : R) : r.val ∈ evalX.range := by
  simpa using monomial_range 0 r

theorem range_mul_X {a : Operators} (ha : a ∈ evalX.range) : a * X ∈ evalX.range := by
  refine evalX_induction (P := fun p => p * X ∈ evalX.range) (by simp) (fun a b ha hb => ?_) (fun n r => ?_) ha
  · rw [add_mul]
    exact evalX.range.add_mem ha hb
  · rw [mul_assoc, ← pow_succ]
    exact monomial_range _ _

theorem X_mul_range {a : Operators} (ha : a ∈ evalX.range) : X * a ∈ evalX.range := by
  refine evalX_induction (P := fun p => X * p ∈ evalX.range) (by simp) (fun a b ha hb => ?_) (fun n r => ?_) ha
  · rw [mul_add]
    exact evalX.range.add_mem ha hb
  · rw [← mul_assoc, ore_operators, add_mul, mul_assoc, ← pow_succ']
    exact evalX.range.add_mem (monomial_range _ _) (monomial_range _ _)

theorem coeff_mul_range {a : Operators} (r : R) (ha : a ∈ evalX.range) :
    r.val * a ∈ evalX.range := by
  refine evalX_induction (P := fun p => r.val * p ∈ evalX.range) (by simp) (fun a b ha hb => ?_) (fun n s => ?_) ha
  · rw [mul_add]
    exact evalX.range.add_mem ha hb
  · rw [← mul_assoc]
    exact monomial_range n (r * s)

theorem range_mul_coeff {a : Operators} (r : R) (ha : a ∈ evalX.range) :
    a * r.val ∈ evalX.range := by
  refine evalX_induction (P := fun p => p * r.val ∈ evalX.range) (by simp) (fun a b ha hb => ?_) (fun n s => ?_) ha
  · rw [add_mul]
    exact evalX.range.add_mem ha hb
  · rw [mul_assoc]
    apply coeff_mul_range
    induction n with
    | zero => simpa using coeff_range r
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact X_mul_range ih

theorem range_mul {a b : Operators} (ha : a ∈ evalX.range) (hb : b ∈ evalX.range) :
    a * b ∈ evalX.range := by
  refine evalX_induction (P := fun p => a * p ∈ evalX.range) (by simp) (fun b c hb hc => ?_) (fun n r => ?_) hb
  · rw [mul_add]
    exact evalX.range.add_mem hb hc
  · rw [← mul_assoc]
    induction n with
    | zero => simpa using range_mul_coeff r ha
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact range_mul_X ih

noncomputable def A : Subring Operators where
  toAddSubgroup := evalX.range
  one_mem' := coeff_range (1 : R)
  mul_mem' := range_mul

noncomputable def iota : R →+* A where
  toFun a := ⟨a.val, coeff_range a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def x : A := ⟨X, by
  change X ∈ evalX.range
  simpa using monomial_range 1 (1 : R)⟩

theorem eval_as_operator (f : ℕ →₀ R) :
    (f.sum (fun n r => iota r * x ^ n) : A).val = evalX f := by
  change A.subtype (f.sum _) = _
  rw [Finsupp.sum, map_sum]
  rfl

theorem sigma_not_injective : ¬ Function.Injective sigma := by
  intro hi
  let t : R := ⟨T (-1), T_mem_R _ (by omega)⟩
  have ht : sigma t = sigma 0 := by
    apply Subtype.ext
    change plusOne (grade 0 (T (-1))) = _
    rw [map_zero]
    simp [T, grade_word, plusOne]
  have hz : T (-1) = 0 := congrArg Subtype.val (hi ht)
  have he := congrArg (fun a => raw a (0, 0, -1)) hz
  simp [T] at he

theorem ore (hinj : Function.Injective evalX) :
    OMA.S_mo_68233.IsOreExtension sigma delta iota x := by
  refine ⟨delta_mul, ?_, ?_, ?_⟩
  · intro r
    apply Subtype.ext
    exact ore_operators r
  · intro f g h
    apply hinj
    simpa only [eval_as_operator] using congrArg Subtype.val h
  · intro a
    obtain ⟨f, hf⟩ := a.property
    exact ⟨f, Subtype.ext ((eval_as_operator f).trans hf)⟩

@[simp] theorem raw_grade (g : ℤ) (a : Operators) :
    raw (grade g a) = (raw a).filter (fun k => k.2.2 = g) :=
  raw_assemble _

theorem grade_region {P : Key → Prop} {a : Operators} (ha : Region P a) (g : ℤ) :
    Region (fun k => k.2.2 = g ∧ P k) (grade g a) := by
  refine ⟨by rw [raw_grade]; rfl, fun k hk => ?_⟩
  rw [raw_grade, Finsupp.filter_apply] at hk
  split at hk
  · exact ⟨by assumption, ha.2 k hk⟩
  · exact False.elim (hk rfl)

theorem grade_eq {a : Operators} {g : ℤ} (ha : Region (fun k => k.2.2 = g) a) :
    grade g a = a := by
  change assemble ((raw a).filter _) = a
  rw [← ha.1]
  congr 1
  simp only [raw_assemble]
  ext k
  rw [Finsupp.filter_apply]
  by_cases hk : raw a k = 0
  · simp [hk]
  · simp [ha.2 k hk]

theorem grade_ne {a : Operators} {g z : ℤ}
    (ha : Region (fun k => k.2.2 = g) a) (h : g ≠ z) : grade z a = 0 := by
  change assemble ((raw a).filter _) = 0
  rw [show (raw a).filter (fun k => k.2.2 = z) = 0 by
    ext k
    rw [Finsupp.filter_apply]
    by_cases hk : raw a k = 0
    · simp [hk]
    · simp [ha.2 k hk, h]]
  simp

theorem grade_mul_right {a b : Operators} {P : Key → Prop} {g z : ℤ}
    (ha : Region P a) (hb : Region (fun k => k.2.2 = z) b) :
    grade g (a * b) = grade (g - z) a * b := by
  refine region_induction ha (Q := fun p => grade g (p * b) = grade (g - z) p * b)
    (by simp) (fun p q hp hq => by simp [add_mul, hp, hq]) ?_
  intro k hk r
  have hr := region_mul (region_smul (region_word (P := fun l => l.2.2 = k.2.2) rfl) r) hb
    (S := fun l => l.2.2 = k.2.2 + z) (by intro l m hl hm; simp [combine, hl, hm])
  rw [grade_smul, grade_word]
  by_cases he : k.2.2 = g - z
  · have hh : k.2.2 + z = g := by omega
    rw [if_pos he, ← hh]
    exact grade_eq hr
  · rw [if_neg he, smul_zero, zero_mul]
    exact grade_ne hr (by omega)

theorem X_pow_region (m : ℕ) :
    Region (fun k => k.2.2 = (m : ℤ) ∧ Bound 0 k) (X ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, ← word_origin]
    exact region_word (by simp [origin, Bound])
  | succ m ih =>
    rw [pow_succ]
    apply region_mul ih X_region
    intro k l hk hl
    refine ⟨by simp [combine, hk.1, hl.1], ?_⟩
    exact bound_combine hk.2 (bound_mono (by have := hk.1; omega) hl.2)

theorem coeff_grade_region (r : R) (g : ℤ) :
    Region (fun k => k.2.2 = g ∧ Bound g k) (grade g r.val) :=
  region_mono (grade_region r.property g) fun k hk => ⟨hk.1, hk.1 ▸ hk.2.2⟩

theorem grade_term_bound (r : R) (g : ℤ) (m : ℕ) :
    Region (fun k => Bound (g - (m : ℤ)) k) (grade g (r.val * X ^ m)) := by
  rw [grade_mul_right r.property (region_mono (X_pow_region m) fun _ h => h.1)]
  refine region_mul (coeff_grade_region r _) (X_pow_region m) ?_
  intro k l hk hl
  apply bound_combine hk.2
  simpa [hk.1] using hl.2

theorem word_mul_X (p q : Exponents) (g : ℤ) :
    word (p, q, g) * X = weight (q g) • word (p + e g, q, g + 1) - word (p, q, g + 1) := by
  change word (p, q, g) * ((word (e 0, 0, 0) - 1) * word (0, 0, 1)) = _
  rw [← mul_assoc, mul_sub, sub_mul, mul_one]
  simp [word_mul, phase, combine, smul_mul_assoc]

theorem raw_mul_X {a : Operators} {g : ℤ}
    (ha : Region (fun l => l.2.2 = g) a) (p q : Exponents) :
    raw (a * X) (p, q, g + 1) =
      weight (q g) * raw a (p - e g, q, g) - raw a (p, q, g) := by
  refine region_induction ha (Q := fun b =>
    raw (b * X) (p, q, g + 1) =
      weight (q g) * raw b (p - e g, q, g) - raw b (p, q, g)) (by simp) ?_ ?_
  · intro b c hb hc
    simp only [add_mul, raw_add, Finsupp.add_apply, hb, hc, mul_add]
    ring
  · rintro ⟨p', q', z⟩ hz r
    change z = g at hz
    subst z
    rw [smul_mul_assoc, word_mul_X, raw_smul, raw_sub, raw_smul]
    simp only [raw_smul, raw_word, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, Finsupp.single_apply,
      Prod.mk.injEq, and_true]
    by_cases hq : q' = q
    · subst q'
      have he : p' + e g = p ↔ p' = p - e g := by
        rw [eq_sub_iff_add_eq]
      simp only [he, true_and, and_true]
      ring
    · simp [hq]

theorem grade_right_X {a : Operators} {g : ℤ}
    (ha : Region (fun l => l.2.2 = g) a) :
    Region (fun l => l.2.2 = g + 1) (a * X) :=
  region_mul ha X_region fun k l hk hl => by simp [combine, hk, hl.1]

theorem right_X_extremes {a : Operators} {g : ℤ}
    (ha : Region (fun l => l.2.2 = g) a)
    (P : Exponents → Exponents → Prop)
    (hP : ∀ p q, P (p + e g) q ↔ P p q)
    (h : ∃ k : Key, raw a k ≠ 0 ∧ P k.1 k.2.1) :
    ∃ k l : Key, raw (a * X) k ≠ 0 ∧ raw (a * X) l ≠ 0 ∧
      P k.1 k.2.1 ∧ P l.1 l.2.1 ∧ k.1 g ≠ l.1 g := by
  classical
  let S := (raw a).support.filter (fun k => P k.1 k.2.1)
  have hS (k : Key) : k ∈ S ↔ raw a k ≠ 0 ∧ P k.1 k.2.1 := by
    simp [S, Finsupp.mem_support_iff]
  let L := S.image (fun k => k.1 g)
  have hn : L.Nonempty := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k.1 g, Finset.mem_image.mpr ⟨k, (hS k).mpr hk, rfl⟩⟩
  obtain ⟨⟨p, q, z⟩, hmax, hp⟩ := Finset.mem_image.mp (Finset.max'_mem L hn)
  obtain ⟨⟨p', q', z'⟩, hmin, hp'⟩ := Finset.mem_image.mp (Finset.min'_mem L hn)
  obtain ⟨ha₁, hP₁⟩ := (hS _).mp hmax
  obtain ⟨ha₂, hP₂⟩ := (hS _).mp hmin
  have hz : z = g := ha.2 _ ha₁
  have hz' : z' = g := ha.2 _ ha₂
  subst z
  subst z'
  have hu : raw a (p + e g, q, g) = 0 := by
    by_contra hh
    have hm : (p + e g) g ∈ L := Finset.mem_image.mpr
      ⟨(p + e g, q, g), (hS _).mpr ⟨hh, (hP _ _).mpr hP₁⟩, rfl⟩
    have hs := Finset.le_max' L _ hm
    change p g = L.max' hn at hp
    simp [Finsupp.add_apply] at hs
    omega
  have hd : raw a (p' - e g, q', g) = 0 := by
    by_contra hh
    have hPm : P (p' - e g) q' := (hP _ _).mp (by simpa using hP₂)
    have hm : (p' - e g) g ∈ L := Finset.mem_image.mpr
      ⟨(p' - e g, q', g), (hS _).mpr ⟨hh, hPm⟩, rfl⟩
    have hs := Finset.min'_le L _ hm
    change p' g = L.min' hn at hp'
    simp [Finsupp.sub_apply] at hs
    omega
  refine ⟨(p + e g, q, g + 1), (p', q', g + 1), ?_, ?_, (hP _ _).mpr hP₁, hP₂, ?_⟩
  · rw [raw_mul_X ha, add_sub_cancel_right, hu, sub_zero]
    exact mul_ne_zero (weight_ne_zero _) ha₁
  · rw [raw_mul_X ha, hd, mul_zero, zero_sub]
    exact neg_ne_zero.mpr ha₂
  · have hle : L.min' hn ≤ L.max' hn := Finset.min'_le L _ (Finset.max'_mem L hn)
    change p g = L.max' hn at hp
    change p' g = L.min' hn at hp'
    change (p + e g) g ≠ p' g
    simp [Finsupp.add_apply]
    omega

theorem right_X_off_coordinate {a : Operators} {g : ℤ}
    (ha : Region (fun l => l.2.2 = g) a) (hne : a ≠ 0) :
    ∃ k, raw (a * X) k ≠ 0 ∧ k.1 g ≠ 0 := by
  have hex : ∃ k : Key, raw a k ≠ 0 ∧ True := by
    by_contra! h
    apply hne
    have he : raw a = 0 := by ext k; simpa using h k
    rw [← ha.1, he, map_zero]
  obtain ⟨k, l, hk, hl, _, _, hkl⟩ := right_X_extremes ha (fun _ _ => True) (by simp) hex
  by_cases h : k.1 g = 0
  · exact ⟨l, hl, by intro he; exact hkl (h.trans he.symm)⟩
  · exact ⟨k, hk, h⟩

theorem right_X_keep_coordinate {a : Operators} {g j : ℤ}
    (ha : Region (fun l => l.2.2 = g) a) (hj : g ≠ j)
    (h : ∃ k, raw a k ≠ 0 ∧ k.1 j ≠ 0) :
    ∃ k, raw (a * X) k ≠ 0 ∧ k.1 j ≠ 0 := by
  obtain ⟨k, _, hk, _, hk', _, _⟩ := right_X_extremes ha
    (fun p _ => p j ≠ 0) (by intro p q; simp [hj, Finsupp.add_apply]) h
  exact ⟨k, hk, hk'⟩

theorem right_X_pow_off_coordinate {a : Operators} {g : ℤ}
    (ha : Region (fun l => l.2.2 = g) a) (hne : a ≠ 0) (n : ℕ) :
    ∃ k, raw (a * X ^ (n + 1)) k ≠ 0 ∧ k.1 g ≠ 0 := by
  induction n with
  | zero => simpa using right_X_off_coordinate ha hne
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    have hr : Region (fun l => l.2.2 = g + ((n + 1 : ℕ) : ℤ)) (a * X ^ (n + 1)) :=
      region_mul ha (X_pow_region (n + 1)) (by intro k l hk hl; simp [combine, hk, hl.1])
    exact right_X_keep_coordinate hr (by omega) ih

/- At the largest occurring power of X, a nonzero grade-g coefficient
contributes a nonzero exponent at index g. In that same resulting grade,
every lower power has both exponent vectors zero at g. -/
theorem evalX_injective : Function.Injective evalX := by
  apply (injective_iff_map_eq_zero evalX).mpr
  intro f hf
  by_contra hf'
  classical
  have hn : f.support.Nonempty := by
    by_contra h
    apply hf'
    apply Finsupp.ext
    intro n
    exact Finsupp.notMem_support_iff.mp (fun hn => h ⟨n, hn⟩)
  let m := f.support.max' hn
  have hm : m ∈ f.support := Finset.max'_mem _ _
  have hr : f m ≠ 0 := Finsupp.mem_support_iff.mp hm
  by_cases hm0 : m = 0
  · have he : f = Finsupp.single m (f m) := by
      ext n
      by_cases h : m = n
      · simp [← h]
      · have hz : f n = 0 := by
          apply Finsupp.notMem_support_iff.mp
          intro hmem
          have hle : n ≤ m := Finset.le_max' _ _ hmem
          omega
        simp [Finsupp.single_apply, h, hz]
    rw [he, evalX_single, show X ^ m = 1 by rw [hm0, pow_zero], mul_one] at hf
    exact hr (Subtype.ext hf)
  have hraw : ∃ k : Key, raw (f m).val k ≠ 0 := by
    by_contra! h
    apply hr
    apply Subtype.ext
    have hz : raw (f m).val = 0 := by ext k; exact h k
    change (f m).val = (0 : Operators)
    rw [← (f m).property.1, hz, map_zero]
  obtain ⟨k, hk⟩ := hraw
  let g := k.2.2
  have hgrade : grade g (f m).val ≠ 0 := by
    intro he
    have hz := congrArg (fun a => raw a k) he
    exact hk (by simpa [g, Finsupp.filter_apply] using hz)
  let z := g + (m : ℤ)
  obtain ⟨l, hl, hcoord⟩ : ∃ l, raw (grade z ((f m).val * X ^ m)) l ≠ 0 ∧ l.1 g ≠ 0 := by
    rw [grade_mul_right (f m).property (region_mono (X_pow_region m) fun _ h => h.1)]
    have he : z - (m : ℤ) = g := by dsimp [z]; omega
    rw [he]
    obtain ⟨n, hmn⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    rw [show X ^ m = X ^ (n + 1) by rw [hmn]]
    exact right_X_pow_off_coordinate (region_mono (coeff_grade_region (f m) g) (fun _ h => h.1))
      hgrade n
  have heval : (∑ n ∈ f.support, raw (grade z ((f n).val * X ^ n)) l) = 0 := by
    have hh := congrArg (fun a => raw (grade z a) l) hf
    change raw (grade z (∑ n ∈ f.support, (f n).val * X ^ n)) l = _ at hh
    simpa [map_sum, raw, LinearMap.sum_apply, Finsupp.finsetSum_apply] using hh
  rw [Finset.sum_eq_single m] at heval
  · exact hl heval
  · intro n hn hnm
    by_contra h
    have hb := (grade_term_bound (f n) z n).2 l h
    have hle : n ≤ m := Finset.le_max' _ _ hn
    exact hcoord (hb g (by dsimp [z]; omega)).1
  · exact fun h => False.elim (h hm)

theorem raw_U_mul {a : Operators} {P : Key → Prop} (ha : Region P a)
    (i : ℤ) (p q : Exponents) (g : ℤ) :
    raw (U i 1 * a) (p, q, g) = raw a (p - e i, q, g) := by
  refine region_induction ha (Q := fun b =>
    raw (U i 1 * b) (p, q, g) = raw b (p - e i, q, g)) (by simp) ?_ ?_
  · intro b c hb hc
    simp only [mul_add, raw_add, Finsupp.add_apply, hb, hc]
  · rintro ⟨p', q', z⟩ _ r
    have hu : U i 1 * word (p', q', z) = word (e i + p', q', z) := by
      change word (e i, 0, 0) * _ = _
      simp [word_mul, phase, combine]
    rw [mul_smul_comm, hu, raw_smul, raw_smul, raw_word, raw_word]
    simp [Finsupp.single_apply, Prod.mk.injEq, eq_sub_iff_add_eq, add_comm (e i)]

theorem raw_mul_U {a : Operators} {P : Key → Prop} (ha : Region P a)
    (i : ℤ) (p q : Exponents) (g : ℤ) :
    raw (a * U i 1) (p, q, g) =
      weight (q (i + g)) * raw a (p - e (i + g), q, g) := by
  refine region_induction ha (Q := fun b =>
    raw (b * U i 1) (p, q, g) =
      weight (q (i + g)) * raw b (p - e (i + g), q, g)) (by simp) ?_ ?_
  · intro b c hb hc
    simp only [add_mul, raw_add, Finsupp.add_apply, hb, hc, mul_add]
  · rintro ⟨p', q', z⟩ _ r
    have hu : word (p', q', z) * U i 1 =
        weight (q' (i + z)) • word (p' + e (i + z), q', z) := by
      change _ * word (e i, 0, 0) = _
      simp [word_mul, phase, combine]
    rw [smul_mul_assoc, hu, raw_smul, raw_smul, raw_smul, raw_word, raw_word]
    by_cases hz : z = g
    · subst z
      by_cases hq : q' = q
      · subst q'
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq,
          true_and, and_true, eq_sub_iff_add_eq]
        ring
      · simp [Finsupp.single_apply, hq]
    · simp [Finsupp.single_apply, hz]

theorem raw_has_bound (a : Operators) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ k, raw a k ≠ 0 → ∀ i : ℤ, |i| ≥ B →
      k.1 i = 0 ∧ k.2.1 i = 0 := by
  classical
  let S := (raw a).support.biUnion fun k => k.1.support ∪ k.2.1.support
  let B : ℤ := (∑ i ∈ S, |i|) + 1
  have hn : 0 ≤ ∑ i ∈ S, |i| := Finset.sum_nonneg fun i _ => abs_nonneg i
  refine ⟨B, by dsimp [B]; omega, fun k hk i hi => ?_⟩
  have hnot : i ∉ S := by
    intro hm
    have hle : |i| ≤ ∑ j ∈ S, |j| := Finset.single_le_sum (fun j _ => abs_nonneg j) hm
    dsimp [B] at hi
    omega
  have hu : i ∉ k.1.support ∪ k.2.1.support := by
    intro hh
    exact hnot (Finset.mem_biUnion.mpr ⟨k, Finsupp.mem_support_iff.mpr hk, hh⟩)
  exact ⟨Finsupp.notMem_support_iff.mp (fun h => hu (Finset.mem_union_left _ h)),
    Finsupp.notMem_support_iff.mp (fun h => hu (Finset.mem_union_right _ h))⟩

theorem raw_exists_ne_zero {P : Key → Prop} {a : Operators}
    (ha : Region P a) (hne : a ≠ 0) : ∃ k, raw a k ≠ 0 := by
  by_contra! h
  apply hne
  have hz : raw a = 0 := by ext k; exact h k
  rw [← ha.1, hz, map_zero]

theorem U_sub_one_mul_nonzero {P : Key → Prop} {a : Operators}
    (ha : Region P a) (hne : a ≠ 0) (i : ℤ) : (U i 1 - 1) * a ≠ 0 := by
  classical
  let L := (raw a).support.image (fun k => k.1 i)
  have hn : L.Nonempty := by
    obtain ⟨k, hk⟩ := raw_exists_ne_zero ha hne
    exact ⟨_, Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hk, rfl⟩⟩
  obtain ⟨⟨p, q, g⟩, hmem, hp⟩ := Finset.mem_image.mp (Finset.max'_mem L hn)
  have hu : raw a (p + e i, q, g) = 0 := by
    by_contra hh
    have hm : (p + e i) i ∈ L := Finset.mem_image.mpr
      ⟨(p + e i, q, g), Finsupp.mem_support_iff.mpr hh, rfl⟩
    have hs := Finset.le_max' L _ hm
    change p i = L.max' hn at hp
    simp [Finsupp.add_apply] at hs
    omega
  intro hz
  have he := congrArg (fun a => raw a (p + e i, q, g)) hz
  simp only [sub_mul, one_mul, raw_sub, Finsupp.sub_apply, raw_zero, Finsupp.zero_apply,
    raw_U_mul ha, add_sub_cancel_right, hu, sub_zero] at he
  exact (Finsupp.mem_support_iff.mp hmem) he

theorem T_region (n : ℤ) (P : Key → Prop) (h : P (0, 0, n)) :
    Region P (T n) := region_word h

theorem T_mul_ne_zero {a : Operators} (ha : a ≠ 0) (n : ℤ) : T n * a ≠ 0 := by
  intro h
  apply ha
  have he := congrArg (fun b => T (-n) * b) h
  rw [← mul_assoc, T_mul, neg_add_cancel, T_zero, one_mul, mul_zero] at he
  exact he

theorem mul_T_ne_zero {a : Operators} (ha : a ≠ 0) (n : ℤ) : a * T n ≠ 0 := by
  intro h
  apply ha
  have he := congrArg (fun b => b * T (-n)) h
  rw [mul_assoc, T_mul, add_neg_cancel, T_zero, mul_one, zero_mul] at he
  exact he

theorem X_mul_ne_zero {P : Key → Prop} {a : Operators}
    (ha : Region P a) (hne : a ≠ 0) : X * a ≠ 0 := by
  rw [X, mul_assoc]
  have hr := region_mul (T_region 1 (fun _ => True) trivial) ha
    (S := fun _ => True) (by simp)
  exact U_sub_one_mul_nonzero hr (T_mul_ne_zero hne 1) 0

theorem X_pow_mul_ne_zero {P : Key → Prop} {a : Operators}
    (ha : Region P a) (hne : a ≠ 0) (n : ℕ) : X ^ n * a ≠ 0 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact X_mul_ne_zero
      (region_mul (X_pow_region n) ha (S := fun _ => True) (by simp)) ih

theorem region_A (a : A) : Region (fun _ => True) a.val := by
  refine evalX_induction (P := fun p => Region (fun _ => True) p)
    (region_zero _) (fun _ _ => region_add) ?_ a.property
  intro n r
  exact region_mul r.property (X_pow_region n) (by simp)

noncomputable def U_A (i v : ℤ) (hi : 0 ≤ i) : A := iota ⟨U i v, U_mem_R i v hi⟩
noncomputable def V_A (i v : ℤ) (hi : 0 ≤ i) : A := iota ⟨V i v, V_mem_R i v hi⟩
noncomputable def T_A (n : ℤ) (hn : n ≤ 0) : A := iota ⟨T n, T_mem_R n hn⟩
noncomputable def constant (q : ℚ) : A :=
  iota ⟨q • (1 : Operators), region_smul ((mem_R).mp R.one_mem) q⟩

theorem constant_mul (q : ℚ) (a : A) : (constant q * a).val = q • a.val := by
  change (q • (1 : Operators)) * a.val = q • a.val
  rw [smul_mul_assoc, one_mul]

theorem least_measure {P : A → Prop} (h : ∃ a : A, P a) (m : A → ℕ) :
    ∃ a : A, P a ∧ ∀ b : A, P b → m a ≤ m b := by
  classical
  have he : ∃ n : ℕ, ∃ a : A, P a ∧ m a = n := by
    obtain ⟨a, ha⟩ := h
    exact ⟨m a, a, ha, rfl⟩
  obtain ⟨a, ha, hma⟩ := Nat.find_spec he
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hma]
  exact Nat.find_min' he ⟨b, hb, rfl⟩

noncomputable def grades (a : Operators) : Finset ℤ :=
  (raw a).support.image fun k => k.2.2

theorem mem_grades {a : Operators} {g : ℤ} :
    g ∈ grades a ↔ ∃ p q : Exponents, raw a (p, q, g) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨⟨p, q, z⟩, hk, rfl⟩ := Finset.mem_image.mp h
    exact ⟨p, q, Finsupp.mem_support_iff.mp hk⟩
  · rintro ⟨p, q, h⟩
    exact Finset.mem_image.mpr ⟨(p, q, g), Finsupp.mem_support_iff.mpr h, rfl⟩

/- Commuting past a sufficiently distant variable distinguishes two grades
without changing the grading of either term. -/
theorem ideal_homogeneous (I : TwoSidedIdeal A) (h : ∃ a : A, a ∈ I ∧ a ≠ 0) :
    ∃ (a : A) (g : ℤ), a ∈ I ∧ a ≠ 0 ∧ Region (fun k => k.2.2 = g) a.val := by
  classical
  obtain ⟨a, ⟨haI, hane⟩, hmin⟩ := least_measure h (fun a => (grades a.val).card)
  have hraw := raw_exists_ne_zero (region_A a) (fun h => hane (Subtype.ext h))
  obtain ⟨⟨p₀, q₀, g₀⟩, h₀⟩ := hraw
  refine ⟨a, g₀, haI, hane, (region_A a).1, ?_⟩
  rintro ⟨p₁, q₁, g₁⟩ h₁
  change g₁ = g₀
  by_contra hne
  obtain ⟨B, hB, hbound⟩ := raw_has_bound a.val
  let i := B + |g₀| + |g₁|
  have hi : 0 ≤ i := by dsimp [i]; positivity
  have hi₀ : B ≤ i + g₀ := by dsimp [i]; have := neg_abs_le g₀; have := abs_nonneg g₁; omega
  have hi₁ : B ≤ i + g₁ := by dsimp [i]; have := neg_abs_le g₁; have := abs_nonneg g₀; omega
  have hab₀ : B ≤ |i + g₀| := hi₀.trans (le_abs_self _)
  have hab₁ : B ≤ |i + g₁| := hi₁.trans (le_abs_self _)
  let b := a * U_A i 1 hi - U_A (i + g₀) 1 (hB.trans hi₀) * a
  have hbI : b ∈ I := I.sub_mem (I.mul_mem_right _ _ haI) (I.mul_mem_left _ _ haI)
  have hb (p q : Exponents) (z : ℤ) :
      raw b.val (p, q, z) = weight (q (i + z)) * raw a.val (p - e (i + z), q, z) -
        raw a.val (p - e (i + g₀), q, z) := by
    change raw (a.val * U i 1 - U (i + g₀) 1 * a.val) _ = _
    rw [raw_sub, Finsupp.sub_apply, raw_mul_U (region_A a), raw_U_mul (region_A a)]
  have hb0 (p q : Exponents) : raw b.val (p, q, g₀) = 0 := by
    rw [hb]
    by_cases hk : raw a.val (p - e (i + g₀), q, g₀) = 0
    · simp [hk]
    · have hq : q (i + g₀) = 0 := (hbound _ hk _ hab₀).2
      simp [hq]
  have hb1 : raw b.val (p₁ + e (i + g₁), q₁, g₁) ≠ 0 := by
    rw [hb, add_sub_cancel_right]
    have hz : raw a.val (p₁ + e (i + g₁) - e (i + g₀), q₁, g₁) = 0 := by
      by_contra hh
      have hu : p₁ (i + g₁) = 0 := (hbound _ h₁ _ hab₁).1
      have hv : (p₁ + e (i + g₁) - e (i + g₀)) (i + g₁) = 0 :=
        (hbound _ hh _ hab₁).1
      have he : i + g₀ ≠ i + g₁ := by omega
      simp [Finsupp.sub_apply, Finsupp.add_apply, hu, he] at hv
    rw [hz, sub_zero]
    exact mul_ne_zero (weight_ne_zero _) h₁
  have hbne : b ≠ 0 := by
    intro he
    exact hb1 (by simp [he])
  have hsubset : grades b.val ⊆ grades a.val := by
    intro z hz
    obtain ⟨p, q, hq⟩ := mem_grades.mp hz
    rw [hb] at hq
    by_cases h : raw a.val (p - e (i + z), q, z) = 0
    · exact mem_grades.mpr ⟨_, q, by simpa [h] using hq⟩
    · exact mem_grades.mpr ⟨_, q, h⟩
  have hss : grades b.val ⊂ grades a.val := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
    intro he
    have hg₀ : g₀ ∈ grades a.val := mem_grades.mpr ⟨p₀, q₀, h₀⟩
    obtain ⟨p, q, hq⟩ := mem_grades.mp (he.symm ▸ hg₀) 
    exact hq (hb0 p q)
  exact (not_lt_of_ge (hmin b ⟨hbI, hbne⟩)) (Finset.card_lt_card hss)

def DKey (k : Key) : Prop := k.2.2 = 0 ∧ Bound 0 k

theorem dkey_rkey {k : Key} (h : DKey k) : RKey k :=
  ⟨h.1.le, h.1.symm ▸ h.2⟩

theorem ideal_meets_D (I : TwoSidedIdeal A) (h : ∃ a : A, a ∈ I ∧ a ≠ 0) :
    ∃ a : A, (a ∈ I ∧ a ≠ 0) ∧ Region DKey a.val := by
  obtain ⟨a, g, haI, hane, hreg⟩ := ideal_homogeneous I h
  obtain ⟨B, hB, hbound⟩ := raw_has_bound a.val
  let n := (B + |g|).toNat
  have hn : (n : ℤ) = B + |g| := Int.toNat_of_nonneg (by positivity)
  have hnB : B ≤ (n : ℤ) := by rw [hn]; have := abs_nonneg g; omega
  have hng : 0 ≤ (n : ℤ) + g := by rw [hn]; have := neg_abs_le g; omega
  let t := T_A (-((n : ℤ) + g)) (by omega)
  let b := x ^ n * a * t
  have hbI : b ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ haI)
  have hbr : Region (fun k => k.2.2 = g ∧ Bound (-B) k) a.val := by
    refine ⟨hreg.1, fun k hk => ⟨hreg.2 k hk, ?_⟩⟩
    intro i hi
    exact hbound k hk i (by have := neg_le_abs i; omega)
  have hmid : Region (fun k => k.2.2 = (n : ℤ) + g ∧ Bound 0 k) (X ^ n * a.val) := by
    apply region_mul (X_pow_region n) hbr
    intro k l hk hl
    refine ⟨by simp [combine, hk.1, hl.1], ?_⟩
    exact bound_combine hk.2 (bound_mono (by rw [hk.1]; omega) hl.2)
  refine ⟨b, ⟨hbI, ?_⟩, ?_⟩
  · intro hb
    have hz : X ^ n * a.val * T (-((n : ℤ) + g)) = 0 := congrArg Subtype.val hb
    exact mul_T_ne_zero (X_pow_mul_ne_zero hreg (fun ha => hane (Subtype.ext ha)) n) _ hz
  · change Region DKey (X ^ n * a.val * T (-((n : ℤ) + g)))
    apply region_mul hmid (T_region _ (fun k => k.2.2 = -((n : ℤ) + g) ∧
      ∀ i : ℤ, k.1 i = 0 ∧ k.2.1 i = 0) (by simp))
    intro k l hk hl
    refine ⟨by simp [combine, hk.1, hl.1], bound_combine hk.2 (fun i _ => hl.2 i)⟩

@[simp] theorem single_neg_one (i : ℤ) : Finsupp.single i (-1 : ℤ) = -e i := by
  ext j
  by_cases h : i = j <;> simp [e, Finsupp.single_apply, h]

theorem U_conjugate_word (i : ℤ) (p q : Exponents) :
    U i (-1) * (word (p, q, 0) * U i 1) = weight (q i) • word (p, q, 0) := by
  change word (Finsupp.single i (-1 : ℤ), 0, 0) * (word (p, q, 0) * word (e i, 0, 0)) = _
  have h : -(Finsupp.single i (1 : ℤ)) + (p + e i) = p := by
    change -e i + (p + e i) = p
    abel
  simp [word_mul, phase, combine, h]

theorem V_conjugate_word (i : ℤ) (p q : Exponents) :
    V i 1 * word (p, q, 0) * V i (-1) = weight (p i) • word (p, q, 0) := by
  change word (0, e i, 0) * word (p, q, 0) * word (0, Finsupp.single i (-1 : ℤ), 0) = _
  have h : e i + q + -(Finsupp.single i (1 : ℤ)) = q := by
    change e i + q + -e i = q
    abel
  simp [word_mul, phase, combine, h]

theorem conjugate_in_region {a l r : Operators} (ha : Region DKey a)
    (w : Key → ℚ)
    (hw' : ∀ k, DKey k → l * word k * r = w k • word k) :
    Region DKey (l * a * r) := by
  refine region_induction ha (Q := fun p => Region DKey (l * p * r)) (by simpa using region_zero DKey) ?_ ?_
  · intro p q hp hq
    simpa only [mul_add, add_mul] using region_add hp hq
  · intro k hk q
    rw [mul_smul_comm, smul_mul_assoc, hw' k hk]
    exact region_smul (region_smul (region_word hk) _) _

theorem conjugate_raw {a l r : Operators} (ha : Region DKey a)
    (w : Key → ℚ) (hw : ∀ k, DKey k → l * word k * r = w k • word k) (k : Key) :
    raw (l * a * r) k = w k * raw a k := by
  refine region_induction ha (Q := fun p => raw (l * p * r) k = w k * raw p k) (by simp) ?_ ?_
  · intro p q hp hq
    simp only [mul_add, add_mul, raw_add, Finsupp.add_apply, hp, hq]
  · intro j hj q
    rw [mul_smul_comm, smul_mul_assoc, hw j hj, raw_smul, raw_smul, raw_smul, raw_word]
    by_cases h : j = k
    · subst j
      simp [Finsupp.smul_apply, mul_comm, mul_assoc]
    · simp [Finsupp.smul_apply, Finsupp.single_apply, h]

theorem exponent_separates {k j : Key} (hk : DKey k) (hj : DKey j) (hne : k ≠ j) :
    ∃ (i : ℤ), 0 ≤ i ∧ (k.1 i ≠ j.1 i ∨ k.2.1 i ≠ j.2.1 i) := by
  by_contra! h
  apply hne
  have hcoords (i : ℤ) : k.1 i = j.1 i ∧ k.2.1 i = j.2.1 i := by
    by_cases hi : 0 ≤ i
    · exact h i hi
    · obtain ⟨hk₁, hk₂⟩ := hk.2 i (by omega)
      obtain ⟨hj₁, hj₂⟩ := hj.2 i (by omega)
      simp [hk₁, hk₂, hj₁, hj₂]
  exact Prod.ext (Finsupp.ext fun i => (hcoords i).1)
    (Prod.ext (Finsupp.ext fun i => (hcoords i).2) (hk.1.trans hj.1.symm))

theorem diagonal_separates {k j : Key} (hk : DKey k) (hj : DKey j) (hne : k ≠ j) :
    ∃ (l r : A) (w : Key → ℚ), w k ≠ w j ∧
      ∀ m : Key, DKey m → l.val * word m * r.val = w m • word m := by
  obtain ⟨i, hi, h | h⟩ := exponent_separates hk hj hne
  · refine ⟨V_A i 1 hi, V_A i (-1) hi, fun k => weight (k.1 i), fun he => h (weight_injective he), ?_⟩
    rintro ⟨p, q, z⟩ hz
    obtain rfl : z = 0 := hz.1
    exact V_conjugate_word i p q
  · refine ⟨U_A i (-1) hi, U_A i 1 hi, fun k => weight (k.2.1 i), fun he => h (weight_injective he), ?_⟩
    rintro ⟨p, q, z⟩ hz
    obtain rfl : z = 0 := hz.1
    change U i (-1) * word (p, q, 0) * U i 1 = _
    rw [mul_assoc]
    exact U_conjugate_word i p q

theorem word_left_inverse {k : Key} (hk : DKey k) :
    ∃ (l : A) (s : ℚ), s ≠ 0 ∧ l.val * word k = s • (1 : Operators) := by
  obtain ⟨p, q, z⟩ := k
  obtain rfl : z = 0 := hk.1
  let j : Key := (-p, -q, 0)
  have hj : DKey j := by
    refine ⟨rfl, fun i hi => ?_⟩
    obtain ⟨h₁, h₂⟩ := hk.2 i hi
    simp [j, h₁, h₂]
  refine ⟨iota ⟨word j, region_word (dkey_rkey hj)⟩, weight (phase j (p, q, 0)), weight_ne_zero _, ?_⟩
  change word j * word (p, q, 0) = _
  simp [word_mul, combine, j, origin, show word (0, 0, 0) = 1 from word_origin]

/- After shifting a homogeneous ideal element into the quantum torus on
nonnegative indices, diagonal conjugations isolate an invertible monomial. -/
theorem ideal_contains_one (I : TwoSidedIdeal A) (h : ∃ a : A, a ∈ I ∧ a ≠ 0) :
    (1 : A) ∈ I := by
  classical
  obtain ⟨a, ⟨⟨haI, hane⟩, hreg⟩, hmin⟩ := least_measure (ideal_meets_D I h)
    (fun a => (raw a.val).support.card)
  obtain ⟨k, hk⟩ := raw_exists_ne_zero hreg (fun h => hane (Subtype.ext h))
  have hs : ∀ j : Key, raw a.val j ≠ 0 → j = k := by
    intro j hj
    by_contra hne
    obtain ⟨l, r, w, hwne, hw⟩ := diagonal_separates (hreg.2 k hk) (hreg.2 j hj) (Ne.symm hne)
    let b := l * a * r - constant (w k) * a
    have hbI : b ∈ I := I.sub_mem (I.mul_mem_right _ _ (I.mul_mem_left _ _ haI))
      (I.mul_mem_left _ _ haI)
    have hbr : Region DKey b.val := by
      change Region DKey ((l * a * r).val - (constant (w k) * a).val)
      rw [constant_mul]
      exact region_sub (conjugate_in_region hreg w hw) (region_smul hreg _)
    have hb (m : Key) : raw b.val m = (w m - w k) * raw a.val m := by
      change raw ((l * a * r).val - (constant (w k) * a).val) m = _
      rw [constant_mul, raw_sub, Finsupp.sub_apply, raw_smul, Finsupp.smul_apply, smul_eq_mul]
      change raw (l.val * a.val * r.val) m - _ = _
      rw [conjugate_raw hreg w hw, sub_mul]
    have hbne : b ≠ 0 := by
      intro he
      have hh := hb j
      rw [he] at hh
      exact mul_ne_zero (sub_ne_zero.mpr hwne.symm) hj (by simpa using hh.symm)
    have hss : (raw b.val).support ⊂ (raw a.val).support := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro m hm
        rw [Finsupp.mem_support_iff, hb] at hm
        exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm)
      · intro he
        have hmem : k ∈ (raw a.val).support := Finsupp.mem_support_iff.mpr hk
        have hmem' : k ∈ (raw b.val).support := he.symm ▸ hmem
        simp [Finsupp.mem_support_iff, hb] at hmem'
    exact (not_lt_of_ge (hmin b ⟨⟨hbI, hbne⟩, hbr⟩)) (Finset.card_lt_card hss)
  have hf : raw a.val = Finsupp.single k (raw a.val k) := by
    ext j
    by_cases h : k = j
    · subst j
      simp
    · have hzero : raw a.val j = 0 := by
        by_contra hj
        exact h (hs j hj).symm
      simp [Finsupp.single_apply, h, hzero]
  have hae : a.val = raw a.val k • word k := by
    conv_lhs => rw [← hreg.1, hf, assemble_single]
  obtain ⟨l, s, hsne, hl⟩ := word_left_inverse (hreg.2 k hk)
  let b := constant ((raw a.val k * s)⁻¹) * (l * a)
  have hbI : b ∈ I := I.mul_mem_left _ _ (I.mul_mem_left _ _ haI)
  have hbe : b = 1 := by
    apply Subtype.ext
    change (constant _ * (l * a)).val = 1
    rw [constant_mul]
    change (raw a.val k * s)⁻¹ • (l.val * a.val) = _
    have hla : l.val * a.val = (raw a.val k * s) • (1 : Operators) := calc
      _ = l.val * (raw a.val k • word k) := congrArg (l.val * ·) hae
      _ = _ := by rw [mul_smul_comm, hl, smul_smul]
    rw [hla, smul_smul, inv_mul_cancel₀ (mul_ne_zero hk hsne), one_smul]
  exact hbe ▸ hbI

theorem simple_A : IsSimpleRing A := by
  apply (isSimpleRing_iff A).mpr
  constructor
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    apply I.eq_top
    apply ideal_contains_one
    by_contra! hh
    apply hI
    apply le_antisymm _ bot_le
    intro a ha
    exact (TwoSidedIdeal.mem_bot A).mpr (hh a ha)
end OMA.OreCounterexample

namespace OMA.OreCounterexample

universe u v

theorem simple_of_equiv {B : Type u} {C : Type v} [Ring B] [Ring C]
    (e : B ≃+* C) (h : IsSimpleRing C) : IsSimpleRing B := by
  let : Nontrivial B := e.symm.injective.nontrivial
  apply (isSimpleRing_iff B).mpr
  constructor
  intro I
  let J : TwoSidedIdeal C := TwoSidedIdeal.mk'
    {z | e.symm z ∈ I}
    (by simpa using I.zero_mem)
    (by intro a b ha hb; change e.symm (a + b) ∈ I; rw [map_add]; exact I.add_mem ha hb)
    (by intro a ha; change e.symm (-a) ∈ I; rw [map_neg]; exact I.neg_mem ha)
    (by intro a b hb; change e.symm (a * b) ∈ I; rw [map_mul]; exact I.mul_mem_left _ _ hb)
    (by intro a b ha; change e.symm (a * b) ∈ I; rw [map_mul]; exact I.mul_mem_right _ _ ha)
  have he (z : C) : z ∈ J ↔ e.symm z ∈ I := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  rcases IsSimpleOrder.eq_bot_or_eq_top J with hj | hj
  · left
    apply le_antisymm _ bot_le
    intro b hb
    have hm : e b ∈ J := (he _).mpr (by simpa using hb)
    have hz : e b = 0 := (TwoSidedIdeal.mem_bot C).mp (hj ▸ hm)
    exact (TwoSidedIdeal.mem_bot B).mpr (e.injective (by simpa using hz))
  · right
    apply I.eq_top
    have hm : (1 : C) ∈ J := hj ▸ TwoSidedIdeal.mem_top C
    simpa using (he 1).mp hm

def unlift {B : Type} [Ring B] : ULift.{u} B ≃+* B where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem lift_violation {B C : Type} [Ring B] [Ring C]
    {s : B →+* B} {d : B →+ B} {i : B →+* C} {y : C}
    (ho : OMA.S_mo_68233.IsOreExtension s d i y)
    (hs : IsSimpleRing C) (hn : ¬ Function.Injective s) :
    ¬ (type_of% @OMA.S_mo_68233.main.{u,v}) := by
  intro h
  let eB : ULift.{u} B ≃+* B := unlift
  let eC : ULift.{v} C ≃+* C := unlift
  let s' : ULift.{u} B →+* ULift.{u} B :=
    eB.symm.toRingHom.comp (s.comp eB.toRingHom)
  let d' : ULift.{u} B →+ ULift.{u} B :=
    eB.symm.toAddEquiv.toAddMonoidHom.comp (d.comp eB.toAddEquiv.toAddMonoidHom)
  let i' : ULift.{u} B →+* ULift.{v} C :=
    eC.symm.toRingHom.comp (i.comp eB.toRingHom)
  let y' : ULift.{v} C := eC.symm y
  have es (r : ULift.{u} B) : eB (s' r) = s (eB r) := eB.apply_symm_apply _
  have ed (r : ULift.{u} B) : eB (d' r) = d (eB r) := eB.apply_symm_apply _
  have ei (r : ULift.{u} B) : eC (i' r) = i (eB r) := eC.apply_symm_apply _
  have ey : eC y' = y := eC.apply_symm_apply _
  let fwd : (ℕ →₀ ULift.{u} B) → (ℕ →₀ B) := Finsupp.mapRange eB (map_zero eB)
  let back : (ℕ →₀ B) → (ℕ →₀ ULift.{u} B) := Finsupp.mapRange eB.symm (map_zero eB.symm)
  have ef (f : ℕ →₀ ULift.{u} B) :
      eC (f.sum (fun n r => i' r * y' ^ n)) =
        (fwd f).sum (fun n r => i r * y ^ n) := by
    change eC (f.sum _) = (Finsupp.mapRange eB (map_zero eB) f).sum _
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum, map_sum, map_mul, map_pow, ei, ey]
  have efb : Function.LeftInverse back fwd := by
    intro f
    apply Finsupp.ext
    intro n
    change (Finsupp.mapRange eB.symm (map_zero eB.symm) (fwd f)) n = _
    simp [fwd, Finsupp.mapRange_apply]
  have ebf : Function.RightInverse back fwd := by
    intro f
    apply Finsupp.ext
    intro n
    change (Finsupp.mapRange eB (map_zero eB) (back f)) n = _
    simp [back, Finsupp.mapRange_apply]
  have hO : OMA.S_mo_68233.IsOreExtension s' d' i' y' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      apply eB.injective
      simpa only [ed, es, map_mul, map_add] using ho.1 (eB a) (eB b)
    · intro a
      apply eC.injective
      simpa only [ed, es, ei, ey, map_mul, map_add] using ho.2.1 (eB a)
    · intro f g hfg
      apply efb.injective
      apply ho.2.2.1
      change (fwd f).sum (fun n r => i r * y ^ n) =
        (fwd g).sum (fun n r => i r * y ^ n)
      exact (ef f).symm.trans ((congrArg eC hfg).trans (ef g))
    · intro a
      obtain ⟨f, hf⟩ := ho.2.2.2 (eC a)
      refine ⟨back f, eC.injective ?_⟩
      rw [ef, ebf f]
      exact hf
  have hinj := h (ULift.{u} B) s' d' (ULift.{v} C) i' y' hO (simple_of_equiv eC hs)
  apply hn
  intro a b hab
  have hb : s' (eB.symm a) = s' (eB.symm b) := by
    apply eB.injective
    simpa only [es, eB.apply_symm_apply] using hab
  exact eB.symm.injective (hinj hb)

end OMA.OreCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68233.main) := by
  exact OMA.OreCounterexample.lift_violation
    (OMA.OreCounterexample.ore OMA.OreCounterexample.evalX_injective)
    OMA.OreCounterexample.simple_A OMA.OreCounterexample.sigma_not_injective
