module

public import OriginalClaim

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Polynomial

namespace OMA.Mo512323

def branchPrime (b : Bool) : ℤ := if b then 3 else 2

noncomputable def branchEval (i : Bool × ℕ) : ℤ[X] →+* ℤ :=
  Polynomial.evalRingHom (branchPrime i.1 ^ i.2)

-- The branches eventually evaluate the central polynomial at powers of 2 or 3.
noncomputable def ringBase : Subring (ℤ[X] × ((Bool × ℕ) → ℤ)) where
  carrier := {a | ∃ N : ℕ, ∀ b n, N ≤ n → a.2 (b, n) = branchEval (b, n) a.1}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a c ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun b n hn => ?_⟩
    change a.2 (b, n) + c.2 (b, n) = branchEval (b, n) (a.1 + c.1)
    rw [map_add, hN b n (le_trans (le_max_left _ _) hn),
      hM b n (le_trans (le_max_right _ _) hn)]
  mul_mem' := by
    rintro a c ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun b n hn => ?_⟩
    change a.2 (b, n) * c.2 (b, n) = branchEval (b, n) (a.1 * c.1)
    rw [map_mul, hN b n (le_trans (le_max_left _ _) hn),
      hM b n (le_trans (le_max_right _ _) hn)]
  neg_mem' := by
    rintro a ⟨N, hN⟩
    exact ⟨N, fun b n hn => by
      change -a.2 (b, n) = branchEval (b, n) (-a.1)
      rw [map_neg, hN b n hn]⟩

abbrev R := ↥ringBase

noncomputable def center : R →+* ℤ[X] :=
  (RingHom.fst _ _).comp ringBase.subtype

noncomputable def branch (i : Bool × ℕ) : R →+* ℤ :=
  (Pi.evalRingHom _ i).comp ((RingHom.snd _ _).comp ringBase.subtype)

lemma branch_eventually (a : R) :
    ∃ N : ℕ, ∀ b n, N ≤ n → branch (b, n) a = branchEval (b, n) (center a) :=
  a.property

noncomputable def coord : R :=
  ⟨⟨Polynomial.X, fun i => branchEval i Polynomial.X⟩, ⟨0, fun _ _ _ => rfl⟩⟩

@[simp] lemma center_coord : center coord = Polynomial.X := rfl

@[simp] lemma branch_coord (i : Bool × ℕ) :
    branch i coord = branchPrime i.1 ^ i.2 := by
  change Polynomial.eval (branchPrime i.1 ^ i.2) Polynomial.X = _
  simp

noncomputable def idem (i : Bool × ℕ) : R :=
  ⟨⟨0, fun j => if j = i then 1 else 0⟩, i.2 + 1, by
    intro b n hn
    have h : (b, n) ≠ i := fun e => by
      have := congrArg Prod.snd e
      omega
    change (if (b, n) = i then (1 : ℤ) else 0) = branchEval (b, n) 0
    simp [h]⟩

@[simp] lemma branch_idem_self (i : Bool × ℕ) : branch i (idem i) = 1 := by
  change (if i = i then (1 : ℤ) else 0) = 1
  simp

lemma idem_mul_coord (i : Bool × ℕ) :
    idem i * coord = idem i * (branchPrime i.1 : R) ^ i.2 := by
  apply Subtype.ext
  apply Prod.ext
  · change (0 : ℤ[X]) * Polynomial.X = 0 * _
    simp
  · funext j
    change branch j (idem i) * branch j coord =
      branch j (idem i) * (branch (j) ((branchPrime i.1 : R) ^ i.2))
    by_cases h : j = i
    · subst j
      simp
    · have hzero : branch j (idem i) = 0 := if_neg h
      simp [hzero]

noncomputable abbrev Sch : Scheme := Spec (CommRingCat.of R)

noncomputable abbrev D (a : R) : Sch.Opens := PrimeSpectrum.basicOpen a

noncomputable def wide : Sch.Opens := D coord ⊔ ⨆ i : Bool × ℕ, D (idem i)

lemma D_mul (a b : R) : D (a * b) = D a ⊓ D b :=
  PrimeSpectrum.basicOpen_mul a b

lemma D_six : D (6 : R) = D (2 : R) ⊓ D (3 : R) := by
  rw [← D_mul]
  congr 1
  norm_num

lemma D_six_le_prime (b : Bool) : D (6 : R) ≤ D (branchPrime b : R) := by
  cases b <;> simp only [branchPrime, Bool.false_eq_true, if_false, if_true, Int.cast_ofNat]
  · rw [D_six]
    exact inf_le_left
  · rw [D_six]
    exact inf_le_right

lemma D_pow_le (a : R) (n : ℕ) : D a ≤ D (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change D a ≤ PrimeSpectrum.basicOpen (1 : R)
    rw [PrimeSpectrum.basicOpen_one]
    exact le_top
  | succ n ih =>
    rw [pow_succ, D_mul]
    exact le_inf ih le_rfl

lemma six_wide : D (6 : R) ⊓ wide = D (6 * coord) := by
  rw [D_mul]
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    unfold wide
    rw [inf_sup_left, inf_iSup_eq]
    refine sup_le inf_le_right (iSup_le fun i => ?_)
    calc
      D (6 : R) ⊓ D (idem i) ≤ D ((branchPrime i.1 : R) ^ i.2) ⊓ D (idem i) :=
        inf_le_inf_right _ ((D_six_le_prime i.1).trans (D_pow_le _ _))
      _ = D (idem i * coord) := by
        rw [idem_mul_coord, D_mul, inf_comm]
      _ ≤ D coord := by rw [D_mul]; exact inf_le_right
  · exact inf_le_inf_left _ le_sup_left

lemma two_three_cover : D (2 : R) ⊔ D (3 : R) = ⊤ := by
  apply top_unique
  intro p _
  by_contra h
  have hp : (2 : R) ∈ p.asIdeal ∧ (3 : R) ∈ p.asIdeal := by
    change ¬ ((2 : R) ∉ p.asIdeal ∨ (3 : R) ∉ p.asIdeal) at h
    push Not at h
    exact h
  have h1 := p.asIdeal.sub_mem hp.2 hp.1
  have heq : (3 : R) - 2 = 1 := by ring
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (heq ▸ h1))

noncomputable abbrev Sect (U : Sch.Opens) := Γ(Sch, U)

noncomputable instance sectAlgebra (U : Sch.Opens) : Algebra R (Sect U) :=
  (inferInstance : Algebra R ((structureSheafInType R R).obj.obj (op U)))

instance sectLocalization (d : R) : IsLocalization.Away d (Sect (D d)) :=
  StructureSheaf.IsLocalization.to_basicOpen R d

noncomputable def res {U V : Sch.Opens} (h : V ≤ U) : Sect U →+* Sect V :=
  (Sch.presheaf.map (homOfLE h).op).hom

noncomputable def alg (U : Sch.Opens) : R →+* Sect U :=
  algebraMap R (Sect U)

@[simp] lemma res_alg {U V : Sch.Opens} (h : V ≤ U) (a : R) :
    res h (alg U a) = alg V a := by
  exact congrArg (fun f : CommRingCat.of R ⟶ Sch.presheaf.obj (op V) => f a)
    (StructureSheaf.algebraMap_self_map R (op V) (op U) (homOfLE h).op)

lemma res_res {U V W : Sch.Opens} (h : V ≤ U) (k : W ≤ V) (s : Sect U) :
    res k (res h s) = res (k.trans h) s := by
  exact congrArg (fun f : Sch.presheaf.obj (op U) ⟶ Sch.presheaf.obj (op W) => f s)
    (Sch.presheaf.map_comp (homOfLE h).op (homOfLE k).op).symm

lemma represent (d : R) (s : Sect (D d)) :
    ∃ a : R, ∃ n : ℕ, s * alg (D d) (d ^ n) = alg (D d) a := by
  obtain ⟨⟨a, k⟩, hk⟩ := IsLocalization.surj (Submonoid.powers d) s
  obtain ⟨n, hn⟩ := k.property
  change s * alg (D d) (k : R) = alg (D d) a at hk
  rw [← hn] at hk
  exact ⟨a, n, hk⟩

lemma eq_project {A : Type} [CommRing A] [IsDomain A] (φ : R →+* A)
    {d a b : R} (hd : φ d ≠ 0) (h : alg (D d) a = alg (D d) b) :
    φ a = φ b := by
  obtain ⟨k, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers d) (Sect (D d))).mp h
  obtain ⟨n, hn⟩ := k.property
  rw [← hn] at hk
  have he := congrArg φ hk
  simp only [map_mul, map_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hd) he

lemma cross_products {U : Sch.Opens} {d e f : R}
    (hd : D d ≤ U) (he : D e ≤ U) (hfd : D f ≤ D d) (hfe : D f ≤ D e)
    (s : Sect U) {a b : R} {n m : ℕ}
    (ha : res hd s * alg (D d) (d ^ n) = alg (D d) a)
    (hb : res he s * alg (D e) (e ^ m) = alg (D e) b) :
    alg (D f) (a * e ^ m) = alg (D f) (b * d ^ n) := by
  have ha' := congrArg (res hfd) ha
  have hb' := congrArg (res hfe) hb
  simp only [map_mul, res_res, res_alg] at ha' hb'
  rw [map_mul, map_mul, ← ha', ← hb']
  ring

def other (b : Bool) : ℤ := if b then 2 else 3

lemma branchPrime_gt (b : Bool) : 1 < (branchPrime b).natAbs := by
  cases b <;> decide

lemma branchPrime_ne (b : Bool) : branchPrime b ≠ 0 := by
  cases b <;> decide

lemma other_ne (b : Bool) : other b ≠ 0 := by
  cases b <;> decide

lemma branch_coprime (b : Bool) : IsCoprime (branchPrime b) (other b) := by
  cases b
  · exact ⟨-1, 1, by decide⟩
  · exact ⟨1, -1, by decide⟩

lemma eventual_X_power_dvd (b : Bool) (P : ℤ[X]) (k N : ℕ)
    (h : ∀ n ≥ N, (branchPrime b ^ n) ^ k ∣ Polynomial.eval (branchPrime b ^ n) P) :
    Polynomial.X ^ k ∣ P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have hcoeff : P.coeff 0 = 0 := by
      by_contra hnz
      let n := max N (P.coeff 0).natAbs
      have hd : branchPrime b ^ n ∣ Polynomial.eval (branchPrime b ^ n) P := by
        exact (dvd_pow_self _ (by omega)).trans (h n (le_max_left _ _))
      have hsub : Polynomial.X ∣ P - Polynomial.C (P.coeff 0) := by
        rw [Polynomial.X_dvd_iff]
        simp
      obtain ⟨Q, hQ⟩ := hsub
      have hh := congrArg (Polynomial.eval (branchPrime b ^ n)) hQ
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X] at hh
      have hd' : branchPrime b ^ n ∣ P.coeff 0 := by
        have := dvd_sub hd (show branchPrime b ^ n ∣
          Polynomial.eval (branchPrime b ^ n) P - P.coeff 0 from ⟨_, hh⟩)
        simpa using this
      have hh' := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (Int.natAbs_dvd_natAbs.mpr hd')
      rw [Int.natAbs_pow] at hh'
      exact (not_le_of_gt (Nat.lt_pow_self (n := n) (branchPrime_gt b)))
        (hh'.trans (le_max_right _ _))
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hcoeff
    have h' : ∀ n ≥ N, (branchPrime b ^ n) ^ k ∣ Polynomial.eval (branchPrime b ^ n) Q := by
      intro n hn
      obtain ⟨c, hc⟩ := h n hn
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_X, pow_succ'] at hc
      exact ⟨c, mul_left_cancel₀ (pow_ne_zero _ (branchPrime_ne b))
        (by simpa only [mul_assoc] using hc)⟩
    obtain ⟨B, hB⟩ := ih Q h'
    exact ⟨B, by rw [hQ, hB, pow_succ', mul_assoc]⟩

-- Compatibility on the branch opens forces cancellation of the central denominator.
lemma pole_bound (b : Bool) (s : Sect (D (other b : R) ⊓ wide)) :
    ∃ a : R, ∃ k : ℕ,
      res (show D ((other b : R) * coord) ≤ D (other b : R) ⊓ wide by
        rw [D_mul]; exact inf_le_inf_left _ le_sup_left) s *
        alg (D ((other b : R) * coord)) (((other b : R) * coord) ^ k) =
        alg (D ((other b : R) * coord)) a ∧ Polynomial.X ^ k ∣ center a := by
  let d : R := (other b : R) * coord
  have hd : D d ≤ D (other b : R) ⊓ wide := by
    change D ((other b : R) * coord) ≤ _
    rw [D_mul]
    exact inf_le_inf_left _ le_sup_left
  obtain ⟨a, k, ha⟩ := represent d (res hd s)
  refine ⟨a, k, ha, ?_⟩
  obtain ⟨N, hN⟩ := branch_eventually a
  apply eventual_X_power_dvd b (center a) k N
  intro n hn
  let i : Bool × ℕ := (b, n)
  let e : R := (other b : R) * idem i
  have he : D e ≤ D (other b : R) ⊓ wide := by
    change D ((other b : R) * idem i) ≤ _
    rw [D_mul]
    exact inf_le_inf_left _ ((le_iSup (fun i => D (idem i)) i).trans le_sup_right)
  obtain ⟨z, m, hz⟩ := represent e (res he s)
  have heq := cross_products hd he (show D (d * e) ≤ D d by rw [D_mul]; exact inf_le_left)
    (show D (d * e) ≤ D e by rw [D_mul]; exact inf_le_right) s ha hz
  have hd0 : branch i (d * e) ≠ 0 := by
    simp [d, e, i, other_ne, branchPrime_ne]
  have hproj := eq_project (branch i) hd0 heq
  simp only [d, e, map_mul, map_pow, map_intCast, branch_coord, branch_idem_self, mul_one] at hproj
  change branch (b, n) a * other b ^ m = branch (b, n) z * (other b * branchPrime b ^ n) ^ k at hproj
  rw [hN b n hn, mul_pow] at hproj
  rw [← pow_mul]
  apply ((branch_coprime b).pow (m := n * k) (n := m)).dvd_of_dvd_mul_right
  rw [pow_mul]
  exact ⟨branch (b, n) z * other b ^ k, by
    change branchEval (b, n) (center a) * other b ^ m = _
    rw [hproj]
    ring⟩

noncomputable abbrev K := FractionRing ℤ[X]

noncomputable abbrev inc : ℤ[X] →+* K := algebraMap ℤ[X] K

lemma inc_injective : Function.Injective inc :=
  IsFractionRing.injective ℤ[X] K

noncomputable def centerSection (d : R) (hd : center d ≠ 0) : Sect (D d) →+* K :=
  IsLocalization.Away.lift d (g := inc.comp center)
    (isUnit_iff_ne_zero.mpr (fun h => hd (inc_injective (by simpa using h))))

@[simp] lemma centerSection_alg (d : R) (hd : center d ≠ 0) (a : R) :
    centerSection d hd (alg (D d) a) = inc (center a) := by
  unfold centerSection
  apply IsLocalization.Away.lift_eq

-- These rational functions have denominators that are nonzero integer constants.
noncomputable def regular : AddSubgroup K where
  carrier := {u | ∃ d : ℤ, d ≠ 0 ∧ ∃ P : ℤ[X], u * inc (Polynomial.C d) = inc P}
  zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
  add_mem' := by
    rintro u v ⟨a, ha, P, hP⟩ ⟨b, hb, Q, hQ⟩
    refine ⟨a * b, mul_ne_zero ha hb, P * Polynomial.C b + Q * Polynomial.C a, ?_⟩
    simp only [map_mul, map_add]
    linear_combination inc (Polynomial.C b) * hP + inc (Polynomial.C a) * hQ
  neg_mem' := by
    rintro u ⟨d, hd, P, hP⟩
    exact ⟨d, hd, -P, by rw [map_neg, neg_mul, hP]⟩

lemma center_nonzero : center (6 * coord) ≠ 0 := by
  rw [map_mul, map_ofNat, center_coord]
  exact mul_ne_zero (by norm_num) Polynomial.X_ne_zero

lemma triple_le_pair (b : Bool) :
    D (6 * coord) ≤ D ((other b : R) * coord) := by
  rw [D_mul, D_mul, D_six]
  cases b
  · exact inf_le_inf_right _ inf_le_right
  · exact inf_le_inf_right _ inf_le_left

lemma side_regular (b : Bool) (s : Sect (D (other b : R) ⊓ wide)) :
    centerSection _ center_nonzero
      (res (show D (6 * coord) ≤ D (other b : R) ⊓ wide from
        (triple_le_pair b).trans (by rw [D_mul]; exact inf_le_inf_left _ le_sup_left)) s)
       ∈ regular := by
  obtain ⟨a, k, hk, Q, hQ⟩ := pole_bound b s
  have he := congrArg (fun z => centerSection _ center_nonzero (res (triple_le_pair b) z)) hk
  simp only [map_mul, res_res, res_alg, centerSection_alg, map_pow, map_intCast, center_coord] at he
  rw [hQ, map_mul, map_pow] at he
  have hX : inc Polynomial.X ^ k ≠ 0 :=
    pow_ne_zero _ (fun h => Polynomial.X_ne_zero (inc_injective (by simpa using h)))
  refine ⟨other b ^ k, pow_ne_zero _ (other_ne b), Q, ?_⟩
  simp only [map_pow]
  change _ * (inc (Polynomial.C (other b))) ^ k = inc Q
  have hc : inc (Polynomial.C (other b)) = (other b : K) := by
    exact map_intCast (inc.comp Polynomial.C) _
  rw [hc]
  apply mul_right_cancel₀ hX
  rw [mul_pow, ← mul_assoc] at he
  exact he.trans (mul_comm _ _)

lemma affine_pair_regular (s : Sect (D (6 : R))) :
    centerSection _ center_nonzero
      (res (show D (6 * coord) ≤ D (6 : R) by rw [D_mul]; exact inf_le_left) s) ∈ regular := by
  obtain ⟨a, k, hk⟩ := represent 6 s
  refine ⟨6 ^ k, pow_ne_zero _ (by norm_num), center a, ?_⟩
  have he := congrArg (fun z => centerSection _ center_nonzero
    (res (show D (6 * coord) ≤ D (6 : R) by rw [D_mul]; exact inf_le_left) z)) hk
  simpa only [map_mul, res_alg, centerSection_alg, map_pow, map_ofNat,
    Polynomial.C_eq_intCast, Int.cast_ofNat, map_intCast] using he

lemma obstruction_exists : ∃ s : Sect (D (6 * coord)),
    centerSection _ center_nonzero s ∉ regular := by
  let d : R := 6 * coord
  have hu : IsUnit (alg (D d) d) :=
    IsLocalization.map_units (Sect (D d)) (⟨d, ⟨1, pow_one d⟩⟩ : Submonoid.powers d)
  obtain ⟨s, hs⟩ := hu.exists_right_inv
  refine ⟨alg (D d) 6 * s, ?_⟩
  have hs' : alg (D d) coord * (alg (D d) 6 * s) = 1 := by
    rw [← mul_assoc, ← map_mul, mul_comm coord]
    exact hs
  have he : inc Polynomial.X * centerSection d center_nonzero (alg (D d) 6 * s) = 1 := by
    rw [← center_coord, ← centerSection_alg d center_nonzero, ← map_mul, hs', map_one]
  rintro ⟨a, ha, P, hP⟩
  have eq : inc (Polynomial.C a) = inc (Polynomial.X * P) := by
    rw [map_mul, ← hP]
    rw [← mul_assoc, he, one_mul]
  have final := congrArg (Polynomial.eval (0 : ℤ)) (inc_injective eq)
  simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at final
  exact ha final

noncomputable def cover : Fin 3 → Sch.Opens := ![D 2, D 3, wide]

lemma cover_sup : iSup cover = ⊤ := by
  apply top_unique
  rw [← two_three_cover]
  exact sup_le (le_iSup cover 0) (le_iSup cover 1)

noncomputable abbrev UnitModule : Sch.Modules := SheafOfModules.unit Sch.ringCatSheaf

noncomputable abbrev Psh := (Scheme.Modules.toPresheaf Sch).obj UnitModule

noncomputable abbrev coverFamily : FormalCoproduct Sch.Opens := ⟨Fin 3, cover⟩

noncomputable abbrev coverCech := (FormalCoproduct.cochainComplexFunctor coverFamily.cech).obj Psh

noncomputable abbrev inter {n : ℕ} (a : Fin n → Fin 3) : Sch.Opens :=
  ∏ᶜ (cover ∘ a)

lemma inter_le {n : ℕ} (a : Fin n → Fin 3) (j : Fin n) : inter a ≤ cover (a j) :=
  leOfHom (Pi.π (cover ∘ a) j)

lemma le_inter {n : ℕ} (a : Fin n → Fin 3) {U : Sch.Opens}
    (h : ∀ j, U ≤ cover (a j)) : U ≤ inter a :=
  leOfHom (Pi.lift fun j => homOfLE (h j))

lemma triple_le_cover (i : Fin 3) : D (6 * coord) ≤ cover i := by
  rw [D_mul, D_six]
  fin_cases i
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right.trans le_sup_left

lemma inter_le_triple {n : ℕ} (a : Fin n → Fin 3) (h : Function.Surjective a) :
    inter a ≤ D (6 * coord) := by
  obtain ⟨i, hi⟩ := h 0
  obtain ⟨j, hj⟩ := h 1
  obtain ⟨k, hk⟩ := h 2
  rw [← six_wide, D_six]
  have ii := inter_le a i
  have jj := inter_le a j
  have kk := inter_le a k
  rw [hi] at ii
  rw [hj] at jj
  rw [hk] at kk
  exact le_inf (le_inf ii jj) kk

lemma inter_face {n : ℕ} (a : Fin (n + 2) → Fin 3) (j : Fin (n + 2)) :
    inter a ≤ inter (a ∘ j.succAbove) :=
  le_inter _ fun k => inter_le a (j.succAbove k)

noncomputable def proj {n : ℕ} (a : Fin (n + 1) → Fin 3) :
    coverCech.X n ⟶ Psh.obj (op (inter a)) :=
  Pi.π (fun t => Psh.obj (op (inter t))) a

noncomputable def evalProj {n : ℕ} (a : Fin (n + 1) → Fin 3)
    (v : coverCech.X n) : Sect (inter a) :=
  proj a v

noncomputable def faceMap (n : ℕ) (j : Fin (n + 2)) :
    coverCech.X n ⟶ coverCech.X (n + 1) :=
  (show SimplexCategory ⥤ Ab from
    (FormalCoproduct.cosimplicialObjectFunctor coverFamily.cech).obj Psh).map (SimplexCategory.δ j)

lemma faceMap_eq (n : ℕ) (j : Fin (n + 2)) :
    faceMap n j = Pi.lift (fun a : Fin (n + 2) → Fin 3 =>
      proj (a ∘ j.succAbove) ≫ Psh.map (homOfLE (inter_face a j)).op) := by
  refine (FormalCoproduct.cosimplicialObjectFunctor_obj_map coverFamily.cech Psh
    (SimplexCategory.δ j)).trans ?_
  rfl

lemma cover_d_proj (n : ℕ) (a : Fin (n + 2) → Fin 3) :
    coverCech.d n (n + 1) ≫ proj a =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
        (proj (a ∘ j.succAbove) ≫ Psh.map (homOfLE (inter_face a j)).op) := by
  rw [FormalCoproduct.cochainComplexFunctor_obj_d]
  simp only [CochainComplex.of.d, dif_pos rfl, eqToHom_refl, Category.comp_id]
  change (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • faceMap n j) ≫ proj a = _
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Preadditive.zsmul_comp, faceMap_eq]
  exact congrArg (fun m => (-1 : ℤ) ^ j.val • m) (Pi.lift_comp_π _ a)

lemma cover_d_apply (n : ℕ) (a : Fin (n + 2) → Fin 3) (v : coverCech.X n) :
    evalProj a (coverCech.d n (n + 1) v) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
        res (inter_face a j) (evalProj (a ∘ j.succAbove) v) := by
  let e : (coverCech.X n ⟶ Psh.obj (op (inter a))) →+ Sect (inter a) :=
    ⟨⟨fun f => f v, rfl⟩, fun _ _ => rfl⟩
  have h := congrArg e (cover_d_proj n a)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  exact h

def orient (a : Fin 3 → Fin 3) : ℤ :=
  if a 0 = a 1 ∨ a 0 = a 2 ∨ a 1 = a 2 then 0 else
    (if a 0 < a 1 then 1 else -1) *
    (if a 0 < a 2 then 1 else -1) *
    (if a 1 < a 2 then 1 else -1)

lemma orient_zero (a : Fin 3 → Fin 3) (h : ¬ Function.Surjective a) : orient a = 0 := by
  have hh : ∀ a : Fin 3 → Fin 3, ¬ Function.Surjective a → orient a = 0 := by decide
  exact hh a h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma orient_cancel (a : Fin 4 → Fin 3) :
    ∑ j : Fin 4, (-1 : ℤ) ^ j.val * orient (a ∘ j.succAbove) = 0 := by
  have hh : ∀ a : Fin 4 → Fin 3,
      ∑ j : Fin 4, (-1 : ℤ) ^ j.val * orient (a ∘ j.succAbove) = 0 := by decide
  exact hh a

-- Only tuples containing all three cover indices have a nonzero entry.
noncomputable def cocycleEntry (s : Sect (D (6 * coord))) (a : Fin 3 → Fin 3) :
    Sect (inter a) := by
  classical
  exact if h : Function.Surjective a then orient a • res (inter_le_triple a h) s else 0

noncomputable def cocycleEntryHom (s : Sect (D (6 * coord))) (a : Fin 3 → Fin 3) :
    AddCommGrpCat.of ℤ ⟶ Psh.obj (op (inter a)) :=
  AddCommGrpCat.ofHom
    { toFun := fun n : ℤ => n • cocycleEntry s a
      map_zero' := zero_zsmul _
      map_add' := fun n m => add_zsmul _ _ _ }

noncomputable def cocycleHom (s : Sect (D (6 * coord))) :
    AddCommGrpCat.of ℤ ⟶ coverCech.X 2 :=
  Pi.lift (cocycleEntryHom s)

noncomputable def cocycle (s : Sect (D (6 * coord))) : coverCech.X 2 :=
  cocycleHom s 1

@[simp] lemma proj_cocycle (s : Sect (D (6 * coord))) (a : Fin 3 → Fin 3) :
    evalProj a (cocycle s) = cocycleEntry s a := by
  have he := ConcreteCategory.congr_hom (Pi.lift_comp_π (cocycleEntryHom s) a) (1 : ℤ)
  change evalProj a (cocycle s) = (1 : ℤ) • cocycleEntry s a at he
  rw [one_zsmul] at he
  exact he

lemma proj_jointly {n : ℕ} (v : coverCech.X n) (h : ∀ a, evalProj a v = 0) : v = 0 := by
  let f : AddCommGrpCat.of ℤ ⟶ coverCech.X n :=
    AddCommGrpCat.ofHom ⟨⟨fun z : ℤ => z • v, zero_zsmul _⟩, fun n m => add_zsmul _ _ _⟩
  have hz : f = 0 := Pi.hom_ext _ _ (fun a => by
    change f ≫ proj a = 0 ≫ proj a
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change (proj a).hom (z • v) = (proj a).hom 0
    rw [map_zsmul, show (proj a).hom v = 0 from h a, zsmul_zero, map_zero])
  have he := ConcreteCategory.congr_hom hz (1 : ℤ)
  change (1 : ℤ) • v = 0 at he
  rwa [one_zsmul] at he

lemma cocycle_closed (s : Sect (D (6 * coord))) :
    coverCech.d 2 3 (cocycle s) = 0 := by
  classical
  apply proj_jointly
  intro a
  rw [cover_d_apply]
  simp only [proj_cocycle]
  by_cases ha : Function.Surjective a
  · rw [← zero_zsmul (res (inter_le_triple a ha) s), ← orient_cancel a, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : Function.Surjective (a ∘ j.succAbove)
    · simp [cocycleEntry, hj', res_res, mul_smul]
    · simp [cocycleEntry, hj', orient_zero _ hj']
  · apply Finset.sum_eq_zero
    intro j hj
    have hj' : ¬ Function.Surjective (a ∘ j.succAbove) := fun h =>
      ha (fun i => let ⟨k, hk⟩ := h i; ⟨j.succAbove k, hk⟩)
    simp [cocycleEntry, hj'] <;> rfl

lemma res_refl (U : Sch.Opens) (s : Sect U) : res (le_refl U) s = s := by
  exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id Sch.presheaf (op U)) s

lemma id_face_regular (v : coverCech.X 1) (j : Fin 3) :
    centerSection _ center_nonzero
      (res (le_inter id (fun k => triple_le_cover (id k)))
        (res (inter_face id j) (evalProj (id ∘ j.succAbove) v))) ∈ regular := by
  rw [res_res]
  fin_cases j
  · have hi : D (3 : R) ⊓ wide ≤ inter (id ∘ (0 : Fin 3).succAbove) := by
      apply le_inter
      intro k
      fin_cases k
      · exact inf_le_left
      · exact inf_le_right
    let v' := evalProj (id ∘ (0 : Fin 3).succAbove) v
    have hh := side_regular false (res hi v')
    have hsub : D (6 * coord) ≤ D (3 : R) ⊓ wide := by
      exact (triple_le_pair false).trans (by rw [D_mul]; exact inf_le_inf_left _ le_sup_left)
    have he := res_res hi hsub v'
    exact (congrArg (fun z => centerSection _ center_nonzero z ∈ regular) he).mp hh
  · have hi : D (2 : R) ⊓ wide ≤ inter (id ∘ (1 : Fin 3).succAbove) := by
      apply le_inter
      intro k
      fin_cases k
      · exact inf_le_left
      · exact inf_le_right
    let v' := evalProj (id ∘ (1 : Fin 3).succAbove) v
    have hh := side_regular true (res hi v')
    have hsub : D (6 * coord) ≤ D (2 : R) ⊓ wide := by
      exact (triple_le_pair true).trans (by rw [D_mul]; exact inf_le_inf_left _ le_sup_left)
    have he := res_res hi hsub v'
    exact (congrArg (fun z => centerSection _ center_nonzero z ∈ regular) he).mp hh
  · have hi : D (6 : R) ≤ inter (id ∘ (2 : Fin 3).succAbove) := by
      apply le_inter
      intro k
      rw [D_six]
      fin_cases k
      · exact inf_le_left
      · exact inf_le_right
    have hh := affine_pair_regular (res hi (evalProj (id ∘ (2 : Fin 3).succAbove) v))
    rw [res_res] at hh
    exact hh

lemma obstruction_not_boundary (s : Sect (D (6 * coord)))
    (hs : centerSection _ center_nonzero s ∉ regular)
    (v : coverCech.X 1) : coverCech.d 1 2 v ≠ cocycle s := by
  classical
  intro hv
  let ht : D (6 * coord) ≤ inter (id : Fin 3 → Fin 3) :=
    le_inter id (fun i => triple_le_cover (id i))
  have he := congrArg (fun w : coverCech.X 2 =>
    centerSection _ center_nonzero (res ht (evalProj (id : Fin 3 → Fin 3) w))) hv
  rw [cover_d_apply, proj_cocycle, cocycleEntry, dif_pos Function.surjective_id] at he
  have ho : orient (id : Fin 3 → Fin 3) = 1 := by decide
  rw [ho, one_zsmul, res_res, res_refl] at he
  simp only [map_sum, map_zsmul] at he
  apply hs
  rw [← he]
  exact AddSubgroup.sum_mem _ (fun j _ => regular.zsmul_mem (id_face_regular v j) _)

lemma unit_quasicoherent : UnitModule.IsQuasicoherent := by
  let Free : Sch.Modules := SheafOfModules.free Unit
  let g : UnitModule ⟶ Free := SheafOfModules.ιFree ()
  let f : Free ⟶ UnitModule :=
    UnitModule.freeHomEquiv.symm (fun _ : Unit => UnitModule.unitHomEquiv (𝟙 UnitModule))
  have hg : g ≫ f = 𝟙 UnitModule := by
    refine (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (M := UnitModule) f ()).symm.trans ?_
    have he := UnitModule.freeHomEquiv.apply_symm_apply
      (fun _ : Unit => UnitModule.unitHomEquiv (𝟙 UnitModule))
    exact (congrArg UnitModule.unitHomEquiv.symm (congrFun he ())).trans
      (UnitModule.unitHomEquiv.symm_apply_apply (𝟙 UnitModule))
  have hf : f ≫ g = 𝟙 Free := by
    apply Free.freeHomEquiv.injective
    funext j
    have hj : j = () := Subsingleton.elim _ _
    subst j
    apply Free.unitHomEquiv.symm.injective
    refine (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
      (show SheafOfModules.free Unit ⟶ Free from f ≫ g) ()).trans ?_
    refine Eq.trans ?_ (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
      (show SheafOfModules.free Unit ⟶ Free from 𝟙 Free) ()).symm
    change g ≫ (f ≫ g) = g ≫ 𝟙 Free
    rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]
  exact (SheafOfModules.isQuasicoherent Sch.ringCatSheaf).prop_of_iso
    (show Free ≅ UnitModule from ⟨f, g, hf, hg⟩)
    (show Free.IsQuasicoherent from inferInstance)

end OMA.Mo512323

open OMA.Mo512323 in
theorem OMA.disproof : ¬ (@OMA.S_mo_512323.claim) := by
  classical
  intro h
  letI : UnitModule.IsQuasicoherent := unit_quasicoherent
  have hz : IsZero (coverCech.homology 2) := h Sch UnitModule cover cover_sup 2 (by decide)
  have hp : (ComplexShape.up ℕ).prev 2 = 1 := ComplexShape.prev_eq' _ (by rfl)
  have hn : (ComplexShape.up ℕ).next 2 = 3 := ComplexShape.next_eq' _ (by rfl)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    coverCech.exactAt_iff' 1 2 3 hp hn, ShortComplex.ab_exact_iff] at hz
  obtain ⟨s, hs⟩ := obstruction_exists
  obtain ⟨v, hv⟩ := hz (cocycle s) (cocycle_closed s)
  exact obstruction_not_boundary s hs v hv
