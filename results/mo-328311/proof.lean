import OMAStatements.S_mo_328311

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OMA.S_mo_328311 (pointCodimension)

namespace OMA.Mo328311

universe u


-- The positive basis vectors decrease as their indices increase.
abbrev G := Lex (ℕ → ℤ)

def step (i : ℕ) : G := toLex (fun j => if j = i then 1 else 0)

lemma step_pos (i : ℕ) : 0 < step i := by
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    change (0 : ℤ) = if j = i then 1 else 0
    simp [ne_of_lt hj]
  · change (0 : ℤ) < if i = i then 1 else 0
    simp

lemma scale_step_lt {i j : ℕ} (h : i < j) (m : ℕ) : m • step j < step i := by
  refine ⟨i, ?_, ?_⟩
  · intro k hk
    change m • (if k = j then (1 : ℤ) else 0) = if k = i then 1 else 0
    simp [ne_of_lt hk, ne_of_lt (hk.trans h)]
  · change m • (if i = j then (1 : ℤ) else 0) < if i = i then 1 else 0
    simp [ne_of_lt h]

lemma step_anti {i j : ℕ} (h : i ≤ j) : step j ≤ step i := by
  rcases h.lt_or_eq with h | rfl
  · simpa only [one_nsmul] using (scale_step_lt h 1).le
  · exact le_rfl

lemma between_scales {g : G} (hg : 0 < g) :
    ∃ i m : ℕ, g ≤ m • step i ∧ step i ≤ 2 • g := by
  obtain ⟨i, hi, hgi⟩ := hg
  change 0 < ofLex g i at hgi
  let m := (ofLex g i).toNat + 1
  refine ⟨i, m, le_of_lt ⟨i, ?_, ?_⟩, le_of_lt ⟨i, ?_, ?_⟩⟩
  · intro j hj
    have hz : (0 : ℤ) = ofLex g j := hi j hj
    change ofLex g j = m • (if j = i then (1 : ℤ) else 0)
    simp [ne_of_lt hj, ← hz]
  · change ofLex g i < m • (if i = i then (1 : ℤ) else 0)
    simp [m]
  · intro j hj
    have hz : (0 : ℤ) = ofLex g j := hi j hj
    change (if j = i then (1 : ℤ) else 0) = 2 • ofLex g j
    simp [ne_of_lt hj, ← hz]
  · change (if i = i then (1 : ℤ) else 0) < 2 • ofLex g i
    simp only [two_nsmul]
    omega

abbrev F := HahnSeries G (ULift.{u} ℚ)

noncomputable def ord : AddValuation F.{u} (WithTop G) := HahnSeries.addVal _ _

noncomputable def A : Subring F.{u} where
  carrier := {x | 0 ≤ ord x}
  zero_mem' := by change 0 ≤ ord 0; simp
  one_mem' := by change 0 ≤ ord 1; simp
  add_mem' := by
    intro x y hx hy
    exact (le_min hx hy).trans (ord.map_add x y)
  mul_mem' := by
    intro x y hx hy
    change 0 ≤ ord (x * y)
    rw [ord.map_mul]
    exact add_nonneg hx hy
  neg_mem' := by
    intro x hx
    change 0 ≤ ord (-x)
    simpa using hx

noncomputable def value (x : A.{u}) : WithTop G := ord (x : F.{u})

lemma value_nonneg (x : A.{u}) : 0 ≤ value x := x.property

lemma value_zero : value (0 : A.{u}) = ⊤ := by simp [value]
lemma value_one : value (1 : A.{u}) = 0 := by simp [value]

lemma value_mul (x y : A.{u}) : value (x * y) = value x + value y := ord.map_mul _ _

lemma value_pow (x : A.{u}) (m : ℕ) : value (x ^ m) = m • value x := by
  induction m with
  | zero => simp [value_one]
  | succ m ih => rw [pow_succ, value_mul, ih, succ_nsmul]

lemma value_add (x y : A.{u}) : min (value x) (value y) ≤ value (x + y) := ord.map_add _ _

lemma ord_ne_top {x : F.{u}} (hx : x ≠ 0) : ord x ≠ ⊤ := by
  simpa [ord, HahnSeries.addVal_apply] using hx

lemma dvd_of_value_le {x y : A.{u}} (h : value x ≤ value y) : x ∣ y := by
  by_cases hx : (x : F.{u}) = 0
  · have hy : (y : F.{u}) = 0 := by
      by_contra hn
      apply ord_ne_top hn
      simpa [value, hx] using h
    exact ⟨0, Subtype.ext (by simpa using hy)⟩
  · let z : F.{u} := (y : F.{u}) / (x : F.{u})
    have he : (x : F.{u}) * z = (y : F.{u}) := by
      dsimp [z]
      rw [mul_comm, div_mul_cancel₀ _ hx]
    have hz : 0 ≤ ord z := by
      change ord (x : F.{u}) ≤ ord (y : F.{u}) at h
      rw [← he, ord.map_mul] at h
      apply (WithTop.add_le_add_iff_left (ord_ne_top hx)).mp
      simpa only [add_zero] using h
    exact ⟨⟨z, hz⟩, Subtype.ext he.symm⟩

noncomputable def mono (i : ℕ) : A.{u} :=
  ⟨HahnSeries.single (step i) 1, by
    change 0 ≤ ord (HahnSeries.single (step i) 1)
    simpa [ord, HahnSeries.addVal_apply, HahnSeries.orderTop_single] using (step_pos i).le⟩

lemma value_mono (i : ℕ) : value (mono i : A.{u}) = ((step i : G) : WithTop G) := by
  simp [value, mono, ord]

noncomputable def cut (k : ℕ) (m : ℕ) : WithTop G := ↑(m • step k)

-- This cut consists of values exceeding every multiple of the kth basis vector.
noncomputable def ideal (k : ℕ) : Ideal A.{u} where
  carrier := {x | ∀ m : ℕ, cut k m < value x}
  zero_mem' := by
    intro m
    rw [value_zero]
    exact WithTop.coe_lt_top _
  add_mem' := by
    intro x y hx hy m
    exact (lt_min (hx m) (hy m)).trans_le (value_add x y)
  smul_mem' := by
    intro x y hy m
    change cut k m < value (x * y)
    rw [value_mul]
    exact (hy m).trans_le (le_add_of_nonneg_left (value_nonneg x))

lemma mem_ideal {k : ℕ} {x : A.{u}} : x ∈ ideal k ↔ ∀ m : ℕ, cut k m < value x := Iff.rfl

lemma ideal_ne_top (k : ℕ) : (ideal k : Ideal A.{u}) ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  intro h
  have hm := mem_ideal.mp h 0
  simp [cut, value_one] at hm

lemma ideal_isPrime (k : ℕ) : (ideal k : Ideal A.{u}).IsPrime := by
  refine ⟨ideal_ne_top k, ?_⟩
  intro x y hxy
  by_contra! h
  obtain ⟨m, hm⟩ := not_forall.mp (mt mem_ideal.mpr h.1)
  obtain ⟨l, hl⟩ := not_forall.mp (mt mem_ideal.mpr h.2)
  have he : cut k m + cut k l = cut k (m + l) := by
    simp only [cut, add_nsmul, WithTop.coe_add]
  exact (not_lt_of_ge (by
    rw [value_mul, ← he]
    exact add_le_add (le_of_not_gt hm) (le_of_not_gt hl))) (mem_ideal.mp hxy (m + l))

noncomputable def prime (k : ℕ) : PrimeSpectrum A.{u} := ⟨ideal k, ideal_isPrime k⟩

lemma mono_mem_prime (i k : ℕ) : (mono i : A.{u}) ∈ (prime k).asIdeal ↔ i < k := by
  change (mono i : A.{u}) ∈ ideal k ↔ i < k
  rw [mem_ideal]
  simp only [cut, value_mono, WithTop.coe_lt_coe]
  refine ⟨fun h => ?_, fun h m => scale_step_lt h m⟩
  exact lt_of_not_ge (fun hk => (not_lt_of_ge (step_anti hk)) (by simpa using h 1))

lemma prime_mono {i j : ℕ} (h : i ≤ j) : (prime i : PrimeSpectrum A.{u}) ≤ prime j := by
  intro x hx
  change x ∈ ideal j
  intro m
  have hl : cut j m ≤ cut i m := WithTop.coe_le_coe.mpr (nsmul_le_nsmul_right (step_anti h) m)
  exact hl.trans_lt (mem_ideal.mp hx m)

lemma prime_le_iff {i j : ℕ} : (prime i : PrimeSpectrum A.{u}) ≤ prime j ↔ i ≤ j := by
  refine ⟨fun h => le_of_not_gt (fun hn => ?_), prime_mono⟩
  exact (Nat.lt_irrefl j) ((mono_mem_prime j j).mp (h ((mono_mem_prime j i).mpr hn)))

lemma prime_eq_of_first_omit (p : PrimeSpectrum A.{u}) (k : ℕ)
    (hout : (mono k : A.{u}) ∉ p.asIdeal) (hin : ∀ i < k, (mono i : A.{u}) ∈ p.asIdeal) :
    p = prime k := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro x
  change x ∈ p.asIdeal ↔ x ∈ ideal k
  constructor
  · intro hx
    apply mem_ideal.mpr
    intro m
    by_contra hn
    have hh : value x ≤ value ((mono k : A.{u}) ^ m) := by
      rw [value_pow, value_mono, ← WithTop.coe_nsmul]
      exact le_of_not_gt hn
    exact hout (p.isPrime.mem_of_pow_mem m (Ideal.mem_of_dvd p.asIdeal (dvd_of_value_le hh) hx))
  · intro hx
    by_cases hz : (x : F.{u}) = 0
    · have h' : x = 0 := Subtype.ext hz
      simp [h']
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (ord_ne_top hz)
    have hg : value x = (g : WithTop G) := hg.symm
    have hpos : 0 < g := by
      have h := mem_ideal.mp hx 0
      rw [cut, zero_nsmul, hg] at h
      exact WithTop.coe_lt_coe.mp h
    obtain ⟨i, m, hm, hi⟩ := between_scales hpos
    have hik : i < k := by
      by_contra hn
      have hbad : g ≤ m • step k := hm.trans (nsmul_le_nsmul_right (step_anti (le_of_not_gt hn)) m)
      exact (not_lt_of_ge hbad) (by simpa only [cut, hg, WithTop.coe_lt_coe] using mem_ideal.mp hx m)
    have hdiv : (mono i : A.{u}) ∣ x ^ 2 := dvd_of_value_le (by
      rw [value_pow, value_mono, hg, ← WithTop.coe_nsmul]
      exact WithTop.coe_le_coe.mpr hi)
    exact p.isPrime.mem_of_pow_mem 2 (Ideal.mem_of_dvd p.asIdeal hdiv (hin i hik))

lemma exists_prime_eq_of_omit (p : PrimeSpectrum A.{u})
    (h : ∃ k : ℕ, (mono k : A.{u}) ∉ p.asIdeal) : ∃ k, p = prime k := by
  classical
  refine ⟨Nat.find h, prime_eq_of_first_omit p _ (Nat.find_spec h) ?_⟩
  exact fun i hi => not_not.mp (Nat.find_min h hi)


noncomputable def pointClose (X : Scheme.{u}) (x : X) : IrreducibleCloseds X :=
  ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩

lemma pointClose_le {X : Scheme.{u}} {x y : X} :
    pointClose X y ≤ pointClose X x ↔ x ⤳ y := by
  rw [specializes_iff_mem_closure]
  change closure ({y} : Set X) ⊆ closure ({x} : Set X) ↔ y ∈ closure ({x} : Set X)
  exact ⟨fun h => h (subset_closure (Set.mem_singleton y)), fun h =>
    closure_minimal (Set.singleton_subset_iff.mpr h) isClosed_closure⟩

lemma closed_spec_eq {X : Scheme.{u}} {x y : X} (hx : IsClosed ({x} : Set X))
    (hxy : x ⤳ y) : y = x := by
  simpa only [specializes_iff_mem_closure, hx.closure_eq, Set.mem_singleton_iff] using hxy

lemma bad_lower (X : Scheme.{u}) (b : ℕ → X)
    (hb : ∀ i j, b i ⤳ b j ↔ i ≤ j) (k : ℕ) :
    (k : ℕ∞) ≤ pointCodimension X (b k) := by
  let p : LTSeries (IrreducibleCloseds X) :=
    ⟨k, fun i => pointClose X (b (k - i.val)), by
      intro i
      have hi := i.isLt
      have hlt : k - (i.val + 1) < k - i.val := by omega
      change pointClose X (b (k - i.val)) < pointClose X (b (k - (i.val + 1)))
      exact lt_of_le_not_ge (pointClose_le.mpr ((hb _ _).mpr hlt.le))
        (fun h => hlt.not_ge ((hb _ _).mp (pointClose_le.mp h)))⟩
  have h := Order.length_le_coheight_head (p := p)
  change (k : ℕ∞) ≤ Order.coheight (pointClose X (b (k - 0))) at h
  change (k : ℕ∞) ≤ Order.coheight (pointClose X (b k))
  simpa only [Nat.sub_zero] using h

lemma bad_at_cut (X : Scheme.{u}) (b : ℕ → X) (c : X) (n : ℕ)
    (hb : ∀ i j, b i ⤳ b j ↔ i ≤ j) (hc : IsClosed ({c} : Set X))
    (hcover : ∀ x : X, x = c ∨ ∃ i, x = b i) (hmiss : ¬ b (n + 1) ⤳ c) :
    pointCodimension X (b (n + 1)) = ((n + 1 : ℕ) : ℕ∞) := by
  classical
  let k := n + 1
  apply le_antisymm _ (bad_lower X b hb k)
  change Order.coheight (pointClose X (b k)) ≤ (k : ℕ∞)
  apply Order.coheight_le_iff.mpr
  intro p hhead
  have hp : StrictMono (fun i : Fin (p.length + 1) => p i) :=
    Fin.strictMono_iff_lt_succ.mpr p.step
  have hgen : ∀ i : Fin (p.length + 1), ∃ j ≤ k, p i = pointClose X (b j) := by
    intro i
    obtain ⟨x, hx⟩ := QuasiSober.sober (p i).isIrreducible (p i).isClosed
    have hxp : pointClose X x = p i := SetLike.coe_injective hx
    have hspec : x ⤳ b k := pointClose_le.mp
      (hxp ▸ hhead.trans (hp.monotone (Fin.zero_le i)))
    rcases hcover x with rfl | ⟨j, rfl⟩
    · have hbc : b k = x := closed_spec_eq hc hspec
      exfalso
      apply hmiss
      change b k ⤳ x
      rw [hbc]
    · exact ⟨j, (hb _ _).mp hspec, hxp.symm⟩
  choose f hf hfp using hgen
  let e (i : Fin (p.length + 1)) : Fin (k + 1) := ⟨f i, Nat.lt_succ_of_le (hf i)⟩
  have hinj : Function.Injective e := by
    intro i j hij
    apply hp.injective
    have hev : f i = f j := congrArg Fin.val hij
    change p i = p j
    rw [hfp i, hfp j, hev]
  have hcard := Fintype.card_le_of_injective e hinj
  simp only [Fintype.card_fin] at hcard
  exact_mod_cast Nat.le_of_succ_le_succ hcard

lemma model (X : Scheme.{u}) (n : ℕ) (b : ℕ → X) (c : X)
    (hb : ∀ i j, b i ⤳ b j ↔ i ≤ j) (hc : IsClosed ({c} : Set X))
    (hgood : ∀ i ≤ n, b i ⤳ c)
    (hcover : ∀ x : X, x = c ∨ ∃ i, x = b i) (hmiss : ¬ b (n + 1) ⤳ c) :
    IrreducibleSpace X ∧
        (∀ x : X, pointCodimension X x ≤ (n : ℕ∞) →
          ∃ z : X, IsClosed ({z} : Set X) ∧ z ∈ closure ({x} : Set X)) ∧
        (∃ x : X, pointCodimension X x = ((n + 1 : ℕ) : ℕ∞) ∧
          ¬ (∃ z : X, IsClosed ({z} : Set X) ∧ z ∈ closure ({x} : Set X))) := by
  have hclosure : closure ({b 0} : Set X) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [← specializes_iff_mem_closure]
    rcases hcover x with rfl | ⟨i, rfl⟩
    · exact hgood 0 (Nat.zero_le n)
    · exact (hb _ _).mpr (Nat.zero_le i)
  refine ⟨?_, ?_, ⟨b (n + 1), bad_at_cut X b c n hb hc hcover hmiss, ?_⟩⟩
  · apply (irreducibleSpace_def X).mpr
    change IsIrreducible (Set.univ : Set X)
    rw [← hclosure]
    exact isIrreducible_singleton.closure
  · intro x hx
    refine ⟨c, hc, ?_⟩
    rw [← specializes_iff_mem_closure]
    rcases hcover x with rfl | ⟨i, rfl⟩
    · rfl
    · apply hgood
      exact_mod_cast (bad_lower X b hb i).trans hx
  · rintro ⟨z, hz, hzx⟩
    have hspec := specializes_iff_mem_closure.mpr hzx
    rcases hcover z with rfl | ⟨i, rfl⟩
    · exact hmiss hspec
    · have he := closed_spec_eq hz ((hb i (i + 1)).mpr (Nat.le_succ i))
      exact (Nat.not_succ_le_self i) ((hb (i + 1) i).mp (by rw [he]))


noncomputable def ambient : Scheme.{u} := Spec (CommRingCat.of A.{u})

noncomputable def basic (k : ℕ) : ambient.{u}.Opens :=
  PrimeSpectrum.basicOpen (mono k : A.{u})

noncomputable def infiniteOpen : ambient.{u}.Opens := ⨆ k : ℕ, basic k

lemma mem_basic (p : ambient.{u}) (k : ℕ) :
    p ∈ basic k ↔ (mono k : A.{u}) ∉ p.asIdeal :=
  PrimeSpectrum.mem_basicOpen _ _

lemma prime_mem_basic (i k : ℕ) : (prime i : ambient.{u}) ∈ basic k ↔ i ≤ k := by
  exact (mem_basic (prime i) k).trans ((not_congr (mono_mem_prime k i)).trans (by omega))

lemma eq_prime_of_mem_basic (p : ambient.{u}) {k : ℕ} (h : p ∈ basic k) :
    ∃ i ≤ k, p = prime i := by
  obtain ⟨i, hi⟩ := exists_prime_eq_of_omit p ⟨k, (mem_basic _ _).mp h⟩
  exact ⟨i, (prime_mem_basic _ _).mp (hi ▸ h), hi⟩

lemma eq_prime_of_mem_infinite (p : ambient.{u}) (h : p ∈ infiniteOpen) :
    ∃ i, p = prime i := by
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp h
  obtain ⟨i, _, hi⟩ := eq_prime_of_mem_basic p hk
  exact ⟨i, hi⟩

lemma basic_le {i j : ℕ} (h : i ≤ j) : (basic i : ambient.{u}.Opens) ≤ basic j := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := eq_prime_of_mem_basic p hp
  exact (prime_mem_basic _ _).mpr (hk.trans h)

lemma basic_le_infinite (k : ℕ) : (basic k : ambient.{u}.Opens) ≤ infiniteOpen :=
  le_iSup basic k

noncomputable def badChartPt (i : ℕ) : (infiniteOpen : ambient.{u}.Opens) :=
  ⟨prime i, basic_le_infinite i ((prime_mem_basic _ _).mpr le_rfl)⟩

noncomputable def goodChartPt {n : ℕ} (i : ℕ) (h : i ≤ n + 1) :
    (basic (n + 1) : ambient.{u}.Opens) :=
  ⟨prime i, (prime_mem_basic _ _).mpr h⟩

lemma ambient_spec (p q : PrimeSpectrum A.{u}) :
    (p : ambient.{u}) ⤳ (q : ambient.{u}) ↔ p ≤ q :=
  (PrimeSpectrum.le_iff_specializes p q).symm

noncomputable def incl {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) :
    U.toScheme ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι U.ι (by
    simp only [Scheme.Opens.range_ι]
    exact h)

@[simp] lemma incl_fac {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) :
    incl h ≫ V.ι = U.ι := IsOpenImmersion.lift_fac _ _ _


-- The common open contains precisely the points indexed at most n.
noncomputable def chart (n : ℕ) (i : Bool) : ambient.{u}.Opens :=
  if i then basic (n + 1) else infiniteOpen

noncomputable def overlap (n : ℕ) (i j : Bool) : ambient.{u}.Opens :=
  if i = j then chart n i else basic n

lemma common_le_chart (n : ℕ) (i : Bool) : (basic n : ambient.{u}.Opens) ≤ chart n i := by
  cases i
  · exact basic_le_infinite n
  · exact basic_le (Nat.le_succ n)

lemma overlap_le_chart (n : ℕ) (i j : Bool) : (overlap n i j : ambient.{u}.Opens) ≤ chart n i := by
  by_cases h : i = j
  · simp [overlap, h]
  · simpa only [overlap, if_neg h] using common_le_chart n i

lemma overlap_swap (n : ℕ) (i j : Bool) :
    (overlap n i j : ambient.{u}.Opens) ≤ overlap n j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [overlap, h, Ne.symm h]

lemma overlap_triangle (n : ℕ) (i j k : Bool) :
    (overlap n i j : ambient.{u}.Opens) ≤ overlap n j k ∨ overlap n i k ≤ overlap n j k := by
  by_cases h : j = k
  · subst k
    have hle : (overlap n i j : ambient.{u}.Opens) ≤ chart n j :=
      (overlap_swap n i j).trans (overlap_le_chart n j i)
    exact Or.inl (by simpa [overlap] using hle)
  · by_cases hi : i = j
    · subst j
      exact Or.inr le_rfl
    · exact Or.inl (by simp [overlap, h, hi])

noncomputable def glIn (n : ℕ) (i j : Bool) :
    (overlap n i j : ambient.{u}.Opens).toScheme ⟶ (chart n i).toScheme :=
  incl (overlap_le_chart n i j)

noncomputable def glSwap (n : ℕ) (i j : Bool) :
    (overlap n i j : ambient.{u}.Opens).toScheme ⟶ (overlap n j i).toScheme :=
  incl (overlap_swap n i j)

@[simp] lemma glIn_fac (n : ℕ) (i j : Bool) :
    glIn n i j ≫ (chart n i : ambient.{u}.Opens).ι = (overlap n i j).ι := incl_fac _

@[simp] lemma glSwap_fac (n : ℕ) (i j : Bool) :
    glSwap n i j ≫ (overlap n j i : ambient.{u}.Opens).ι = (overlap n i j).ι := incl_fac _

lemma glPull_fac (n : ℕ) (i j k : Bool) :
    pullback.fst (glIn n i j) (glIn n i k) ≫ (overlap n i j : ambient.{u}.Opens).ι =
    pullback.snd (glIn n i j) (glIn n i k) ≫ (overlap n i k).ι := by
  rw [← glIn_fac n i j, ← glIn_fac n i k, ← Category.assoc, ← Category.assoc, pullback.condition]

lemma incl_refl {S : Scheme.{u}} (U : S.Opens) : incl (le_rfl : U ≤ U) = 𝟙 U.toScheme := by
  apply (cancel_mono U.ι).mp
  rw [incl_fac, Category.id_comp]

instance incl_open {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) : IsOpenImmersion (incl h) := by
  have : IsOpenImmersion (incl h ≫ V.ι) := by rw [incl_fac]; infer_instance
  exact IsOpenImmersion.of_comp (incl h) V.ι

instance glIn_open (n : ℕ) (i j : Bool) : IsOpenImmersion (glIn.{u} n i j) :=
  incl_open _

noncomputable def glBase (n : ℕ) (i j k : Bool) :
    pullback (glIn.{u} n i j) (glIn n i k) ⟶ ambient.{u} :=
  pullback.fst _ _ ≫ (overlap n i j).ι

lemma glBase_eq (n : ℕ) (i j k : Bool) :
    glBase.{u} n i j k = pullback.snd (glIn n i j) (glIn n i k) ≫ (overlap n i k).ι :=
  glPull_fac n i j k

instance glBase_mono (n : ℕ) (i j k : Bool) : Mono (glBase.{u} n i j k) := by
  unfold glBase
  infer_instance

noncomputable def glMeet (n : ℕ) (i j k : Bool) :
    pullback (glIn.{u} n i j) (glIn n i k) ⟶ (overlap n j k).toScheme :=
  IsOpenImmersion.lift (overlap n j k).ι (glBase n i j k) (by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨x, rfl⟩
    rcases overlap_triangle n i j k with h | h
    · change (pullback.fst (glIn n i j) (glIn n i k) ≫ (overlap n i j).ι) x ∈ overlap n j k
      rw [Scheme.Hom.comp_apply]
      exact h (pullback.fst (glIn n i j) (glIn n i k) x).property
    · rw [glBase_eq, Scheme.Hom.comp_apply]
      exact h (pullback.snd (glIn n i j) (glIn n i k) x).property)

lemma glMeet_fac (n : ℕ) (i j k : Bool) :
    glMeet.{u} n i j k ≫ (overlap n j k).ι = glBase n i j k :=
  IsOpenImmersion.lift_fac _ _ _

noncomputable def glTrans (n : ℕ) (i j k : Bool) :
    pullback (glIn.{u} n i j) (glIn n i k) ⟶ pullback (glIn n j k) (glIn n j i) :=
  pullback.lift (glMeet n i j k) (pullback.fst _ _ ≫ glSwap n i j) (by
    apply (cancel_mono (chart n j).ι).mp
    rw [Category.assoc, glIn_fac, glMeet_fac, Category.assoc, glIn_fac, Category.assoc, glSwap_fac]
    rfl)

lemma glTrans_snd (n : ℕ) (i j k : Bool) :
    glTrans.{u} n i j k ≫ pullback.snd (glIn n j k) (glIn n j i) =
      pullback.fst (glIn n i j) (glIn n i k) ≫ glSwap n i j :=
  pullback.lift_snd _ _ _

@[simp] lemma glTrans_fac (n : ℕ) (i j k : Bool) :
    glTrans.{u} n i j k ≫ glBase n j k i = glBase n i j k := by
  rw [glBase_eq n j k i, ← Category.assoc, glTrans_snd, Category.assoc, glSwap_fac]
  rfl

noncomputable def gluing (n : ℕ) : Scheme.GlueData.{u} where
  J := ULift.{u} Bool
  U i := (chart.{u} n i.down).toScheme
  V ij := (overlap n ij.1.down ij.2.down).toScheme
  f i j := glIn n i.down j.down
  f_id i := by
    rcases i with ⟨i⟩
    cases i
    · change IsIso (incl (le_rfl : (infiniteOpen : ambient.{u}.Opens) ≤ infiniteOpen))
      rw [incl_refl]
      infer_instance
    · change IsIso (incl (le_rfl : (basic (n + 1) : ambient.{u}.Opens) ≤ basic (n + 1)))
      rw [incl_refl]
      infer_instance
  t i j := glSwap n i.down j.down
  t_id i := incl_refl (overlap n i.down i.down)
  t' i j k := glTrans n i.down j.down k.down
  t_fac i j k := glTrans_snd n i.down j.down k.down
  cocycle i j k := by
    change glTrans n i.down j.down k.down ≫ glTrans n j.down k.down i.down ≫
      glTrans n k.down i.down j.down = 𝟙 _
    apply (cancel_mono (glBase.{u} n i.down j.down k.down)).mp
    simp only [Category.assoc, glTrans_fac, Category.id_comp]
  f_open i j := glIn_open n i.down j.down

lemma glEmb (n : ℕ) (i : (gluing.{u} n).J) :
    Topology.IsOpenEmbedding ⇑((gluing n).ι i) := by
  have hopen : IsOpenImmersion ((gluing n).ι i) := by
    rw [← Scheme.GlueData.openCover_f]
    exact (gluing n).openCover.map_prop i
  exact @Scheme.Hom.isOpenEmbedding _ _ ((gluing n).ι i) hopen

noncomputable def badPt (n i : ℕ) : (gluing.{u} n).glued :=
  (gluing n).ι ⟨false⟩ (badChartPt i)

noncomputable def goodPt (n : ℕ) : (gluing.{u} n).glued :=
  (gluing n).ι ⟨true⟩ (goodChartPt (n := n) (n + 1) le_rfl)

lemma bad_spec (n i j : ℕ) : badPt.{u} n i ⤳ badPt n j ↔ i ≤ j := by
  unfold badPt
  have hgl := (glEmb.{u} n ⟨false⟩).isInducing.specializes_iff
    (x := badChartPt i) (y := badChartPt j)
  have h := (infiniteOpen : ambient.{u}.Opens).ι.isOpenEmbedding.isInducing.specializes_iff
    (x := badChartPt i) (y := badChartPt j)
  exact hgl.trans (h.symm.trans ((ambient_spec (prime i) (prime j)).trans prime_le_iff))

lemma chart_spec {n i j : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1) :
    (goodChartPt.{u} (n := n) i hi : (basic (n + 1) : ambient.{u}.Opens)) ⤳ goodChartPt j hj ↔ i ≤ j := by
  have h := (basic (n + 1) : ambient.{u}.Opens).ι.isOpenEmbedding.isInducing.specializes_iff
    (x := goodChartPt i hi) (y := goodChartPt j hj)
  exact h.symm.trans ((ambient_spec (prime i) (prime j)).trans prime_le_iff)

lemma shared (n i : ℕ) (hi : i ≤ n) :
    badPt.{u} n i = (gluing n).ι ⟨true⟩ (goodChartPt i (hi.trans (Nat.le_succ n))) := by
  let w : (basic n : ambient.{u}.Opens) := ⟨prime i, (prime_mem_basic _ _).mpr hi⟩
  apply ((gluing n).ι_eq_iff ⟨false⟩ ⟨true⟩ _ _).mpr
  refine ⟨w, ?_, ?_⟩
  · change glIn n false true w = badChartPt i
    apply Subtype.ext
    exact congrArg (fun f : (basic n : ambient.{u}.Opens).toScheme ⟶ ambient => f w)
      (glIn_fac n false true)
  · change (glSwap n false true ≫ glIn n true false) w = goodChartPt i (hi.trans (Nat.le_succ n))
    apply Subtype.ext
    have he : (glSwap n false true ≫ glIn n true false) ≫
        (chart n true : ambient.{u}.Opens).ι = (basic n).ι := by
      rw [Category.assoc, glIn_fac, glSwap_fac]
      rfl
    exact congrArg (fun f : (basic n : ambient.{u}.Opens).toScheme ⟶ ambient => f w) he

lemma good_spec (n i : ℕ) (hi : i ≤ n) : badPt.{u} n i ⤳ goodPt n := by
  rw [shared n i hi]
  exact ((chart_spec (hi.trans (Nat.le_succ n)) le_rfl).mpr (hi.trans (Nat.le_succ n))).map
    ((gluing n).ι ⟨true⟩).continuous

lemma glued_cover (n : ℕ) (x : (gluing.{u} n).glued) :
    x = goodPt n ∨ ∃ i, x = badPt n i := by
  obtain ⟨i, y, rfl⟩ := (gluing n).ι_jointly_surjective x
  rcases i with ⟨i⟩
  cases i
  · obtain ⟨j, hj⟩ := eq_prime_of_mem_infinite y.val y.property
    right
    exact ⟨j, congrArg ((gluing n).ι ⟨false⟩) (Subtype.ext hj)⟩
  · obtain ⟨j, hj, he⟩ := eq_prime_of_mem_basic y.val y.property
    by_cases h : j ≤ n
    · right
      refine ⟨j, (congrArg ((gluing n).ι ⟨true⟩) (Subtype.ext he)).trans (shared n j h).symm⟩
    · have heq : j = n + 1 := by omega
      subst j
      exact Or.inl (congrArg ((gluing n).ι ⟨true⟩) (Subtype.ext he))

lemma separated (n i : ℕ) (h : n < i) (y : (basic (n + 1) : ambient.{u}.Opens)) :
    badPt.{u} n i ≠ (gluing n).ι ⟨true⟩ y := by
  intro he
  obtain ⟨z, hz, _⟩ := ((gluing n).ι_eq_iff ⟨false⟩ ⟨true⟩ (badChartPt i) y).mp he
  change ↥(basic n : ambient.{u}.Opens) at z
  change glIn n false true z = badChartPt i at hz
  have hval : (glIn n false true z).val = (badChartPt i).val :=
    congrArg (fun a : ↥(infiniteOpen : ambient.{u}.Opens) => a.val) hz
  have hfac : (glIn n false true z).val = z.val :=
    congrArg (fun f : (basic n : ambient.{u}.Opens).toScheme ⟶ ambient => f z)
      (glIn_fac n false true)
  have hv : z.val = prime i := hfac.symm.trans hval
  have hm : (prime i : ambient.{u}) ∈ basic n := hv ▸ z.property
  exact h.not_ge ((prime_mem_basic _ _).mp hm)

lemma good_closed (n : ℕ) : IsClosed ({goodPt.{u} n} : Set (gluing n).glued) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hspec := specializes_iff_mem_closure.mpr hx
  rcases glued_cover n x with rfl | ⟨i, rfl⟩
  · exact Set.mem_singleton _
  · have hm := hspec.mem_open (glEmb.{u} n ⟨false⟩).isOpen_range ⟨badChartPt i, rfl⟩
    obtain ⟨y, hy⟩ := hm
    obtain ⟨j, hj⟩ := eq_prime_of_mem_infinite y.val y.property
    have he : badPt n j = goodPt n := (congrArg ((gluing n).ι ⟨false⟩) (Subtype.ext hj.symm)).trans hy
    by_cases hle : j ≤ n
    · rw [shared n j hle] at he
      have hh := (glEmb.{u} n ⟨true⟩).isEmbedding.injective he
      have hp : (prime j : PrimeSpectrum A.{u}) = prime (n + 1) := congrArg Subtype.val hh
      exact False.elim ((Nat.not_succ_le_self n) ((prime_le_iff.mp hp.ge).trans hle))
    · exact False.elim (separated n j (Nat.lt_of_not_ge hle) _ he)

lemma bad_misses (n : ℕ) : ¬badPt.{u} n (n + 1) ⤳ goodPt n := by
  intro h
  have hm := h.mem_open (glEmb.{u} n ⟨true⟩).isOpen_range
    ⟨goodChartPt (n + 1) le_rfl, rfl⟩
  obtain ⟨y, hy⟩ := hm
  exact separated n (n + 1) (Nat.lt_succ_self n) y hy.symm

end OMA.Mo328311

open OMA.Mo328311 in
theorem OMA.solution : type_of% @OMA.S_mo_328311.main := by
  intro n
  exact ⟨(gluing n).glued, model _ n (badPt n) (goodPt n)
    (bad_spec n) (good_closed n) (good_spec n) (glued_cover n) (bad_misses n)⟩
