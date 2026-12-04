import OMAStatements.S_mo_327550

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped BigOperators

namespace Mo327550

-- Eventually constant sequences whose coordinates agree modulo two.
def sequences : Subring (ℕ → ℤ) where
  carrier := {f | (∃ N, ∀ n ≥ N, f n = f N) ∧
    ∀ n, (f n : ZMod 2) = (f 0 : ZMod 2)}
  zero_mem' := ⟨⟨0, fun _ _ => rfl⟩, fun _ => rfl⟩
  one_mem' := ⟨⟨0, fun _ _ => rfl⟩, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨⟨N, hN⟩, ha⟩ ⟨⟨M, hM⟩, hb⟩
    refine ⟨⟨max N M, ?_⟩, ?_⟩
    · intro n hn
      change a n + b n = a (max N M) + b (max N M)
      rw [hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn),
        hN _ (le_max_left _ _), hM _ (le_max_right _ _)]
    · intro n
      change ((a n + b n : ℤ) : ZMod 2) = ((a 0 + b 0 : ℤ) : ZMod 2)
      rw [Int.cast_add, Int.cast_add, ha, hb]
  mul_mem' := by
    rintro a b ⟨⟨N, hN⟩, ha⟩ ⟨⟨M, hM⟩, hb⟩
    refine ⟨⟨max N M, ?_⟩, ?_⟩
    · intro n hn
      change a n * b n = a (max N M) * b (max N M)
      rw [hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn),
        hN _ (le_max_left _ _), hM _ (le_max_right _ _)]
    · intro n
      change ((a n * b n : ℤ) : ZMod 2) = ((a 0 * b 0 : ℤ) : ZMod 2)
      rw [Int.cast_mul, Int.cast_mul, ha, hb]
  neg_mem' := by
    rintro a ⟨⟨N, hN⟩, ha⟩
    refine ⟨⟨N, fun n hn => congrArg Neg.neg (hN n hn)⟩, ?_⟩
    intro n
    change ((-a n : ℤ) : ZMod 2) = ((-a 0 : ℤ) : ZMod 2)
    rw [Int.cast_neg, Int.cast_neg, ha]

abbrev R := sequences

def coord (n : ℕ) : R →+* ℤ :=
  (Pi.evalRingHom (fun _ : ℕ => ℤ) n).comp sequences.subtype

def spike (i : ℕ) : R :=
  ⟨fun n => if n = i then 2 else 0, by
    refine ⟨⟨i + 1, ?_⟩, ?_⟩
    · intro n hn
      have hni : n ≠ i := by omega
      simp [hni]
    · intro n
      change (((if n = i then 2 else 0) : ℤ) : ZMod 2) =
        (((if 0 = i then 2 else 0) : ℤ) : ZMod 2)
      split_ifs <;> decide⟩

lemma coord_spike (n i : ℕ) : coord n (spike i) = if n = i then 2 else 0 := rfl

-- Each sequence is congruent to a constant modulo any prime ideal.
lemma matching_scalar (f : R) (I : Ideal R) [I.IsPrime] :
    ∃ c : ℤ, f - (c : R) ∈ I := by
  obtain ⟨N, hN⟩ := f.property.1
  let s := Finset.range (N + 1)
  let a (j : ℕ) := f - (coord j f : R)
  have heq : ∏ j ∈ s, a j = 0 := by
    apply Subtype.ext
    funext n
    change coord n (∏ j ∈ s, a j) = 0
    rw [map_prod]
    have hn : ∃ j ∈ s, coord n f = coord j f := by
      by_cases h : n < N
      · exact ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
      · exact ⟨N, Finset.mem_range.mpr (by omega), hN n (by omega)⟩
    obtain ⟨j, hj, hjn⟩ := hn
    apply Finset.prod_eq_zero hj
    simp [a, hjn]
  have hm : ∏ j ∈ s, a j ∈ I := heq ▸ I.zero_mem
  obtain ⟨j, _, hj⟩ := (Ideal.IsPrime.prod_mem_iff).mp hm
  exact ⟨coord j f, hj⟩

lemma strictMono_contract : StrictMono (PrimeSpectrum.comap (Int.castRingHom R)) := by
  intro P Q h
  refine lt_of_le_of_ne (fun _ hx => h.le hx) ?_
  intro heq
  have hn : ¬ Q.asIdeal ≤ P.asIdeal := fun hr => h.not_ge hr
  obtain ⟨f, hfQ, hfP⟩ := Set.not_subset.mp hn
  obtain ⟨c, hc⟩ := matching_scalar f P.asIdeal
  have hcQ : (c : R) ∈ Q.asIdeal := by
    simpa using Q.asIdeal.sub_mem hfQ (h.le hc)
  have hcP : (c : R) ∈ P.asIdeal :=
    show c ∈ (PrimeSpectrum.comap (Int.castRingHom R) P).asIdeal from
      heq ▸ (show c ∈ (PrimeSpectrum.comap (Int.castRingHom R) Q).asIdeal from hcQ)
  exact hfP (by simpa using P.asIdeal.add_mem hc hcP)

universe v

variable {S : Type v} [CommRing S] (e : S ≃+* R)

def evalAt (n : ℕ) : S →+* ℤ := (coord n).comp e.toRingHom

def cover : ℕ → Opens (PrimeSpectrum S)
  | 0 => PrimeSpectrum.basicOpen 3
  | i + 1 => PrimeSpectrum.basicOpen (e.symm (spike i))

def openSet : Opens (PrimeSpectrum S) :=
  ⟨⋃ i, (cover e i : Set (PrimeSpectrum S)),
    isOpen_iUnion (fun i => (cover e i).isOpen)⟩

def zPrime (p : ℕ) [Fact (Nat.Prime p)] : PrimeSpectrum ℤ :=
  PrimeSpectrum.comap (Int.castRingHom (ZMod p)) ⟨⊥, inferInstance⟩

lemma mem_zPrime (p : ℕ) [Fact (Nat.Prime p)] (z : ℤ) :
    z ∈ (zPrime p).asIdeal ↔ (z : ZMod p) = 0 := by
  rfl

lemma two_ne_zero_mod_three : (2 : ZMod 3) ≠ 0 := by decide

lemma three_eq_zero_mod_three : ((3 : ℤ) : ZMod 3) = 0 := by decide

-- The coordinate spectra meet over two and have dense union.
lemma connected_openSet : _root_.IsConnected (openSet e : Set (PrimeSpectrum S)) := by
  let T (n : ℕ) : Set (PrimeSpectrum S) := Set.range (PrimeSpectrum.comap (evalAt e n))
  have hconn (n : ℕ) : _root_.IsConnected (T n) := by
    rw [show T n = PrimeSpectrum.comap (evalAt e n) '' Set.univ by simp [T]]
    exact (connectedSpace_iff_univ.mp inferInstance).image _ (PrimeSpectrum.continuous_comap _).continuousOn
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let pt := PrimeSpectrum.comap (evalAt e 0) (zPrime 2)
  have hpt (n : ℕ) : pt ∈ T n := by
    refine ⟨zPrime 2, PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
    change evalAt e n x ∈ (zPrime 2).asIdeal ↔ evalAt e 0 x ∈ (zPrime 2).asIdeal
    rw [mem_zPrime, mem_zPrime]
    have h := (e x).property.2 n
    exact h ▸ Iff.rfl
  have hT : _root_.IsConnected (⋃ n, T n) := by
    exact ⟨⟨pt, Set.mem_iUnion.mpr ⟨0, hpt 0⟩⟩,
      isPreconnected_iUnion ⟨pt, Set.mem_iInter.mpr hpt⟩ (fun n => (hconn n).isPreconnected)⟩
  apply hT.subset_closure
  · intro x hx
    obtain ⟨n, ⟨p, rfl⟩⟩ := Set.mem_iUnion.mp hx
    change PrimeSpectrum.comap (evalAt e n) p ∈ ⋃ i, (cover e i : Set (PrimeSpectrum S))
    by_cases h : (3 : ℤ) ∈ p.asIdeal
    · refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      change evalAt e n (e.symm (spike n)) ∉ p.asIdeal
      rw [show evalAt e n (e.symm (spike n)) = 2 by simp [evalAt, coord_spike]]
      intro h2
      have hh := p.asIdeal.sub_mem h h2
      norm_num at hh
      exact Ideal.one_notMem _ hh
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change evalAt e n 3 ∉ p.asIdeal
      rwa [map_ofNat]
  · intro x _
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hW
    have hf : e f ≠ 0 := by
      intro hz
      have he : f = 0 := e.injective (hz.trans (map_zero e).symm)
      exact hxf (he ▸ x.asIdeal.zero_mem)
    have hcoord : ∃ n, coord n (e f) ≠ 0 := by
      by_contra! h
      apply hf
      exact Subtype.ext (funext h)
    obtain ⟨n, hn⟩ := hcoord
    let eta : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩
    exact ⟨PrimeSpectrum.comap (evalAt e n) eta, hfW (by exact hn),
      Set.mem_iUnion.mpr ⟨n, ⟨eta, rfl⟩⟩⟩

lemma not_compact_openSet : ¬ IsCompact (openSet e : Set (PrimeSpectrum S)) := by
  intro hc
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover
    (fun i => (cover e i : Set (PrimeSpectrum S))) (fun i => (cover e i).isOpen) (by rfl)
  let n := F.sup id
  have hn : n + 1 ∉ F := fun hm => (Nat.not_succ_le_self n) (Finset.le_sup (f := id) hm)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let p := zPrime 3
  let x := PrimeSpectrum.comap (evalAt e n) p
  have hx : x ∈ (openSet e : Set (PrimeSpectrum S)) := by
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    change evalAt e n (e.symm (spike n)) ∉ (zPrime 3).asIdeal
    rw [mem_zPrime]
    simpa [evalAt, coord_spike] using two_ne_zero_mod_three
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hF hx)
  obtain ⟨hiF, hxi⟩ := Set.mem_iUnion.mp hi
  cases i with
  | zero =>
    change evalAt e n 3 ∉ (zPrime 3).asIdeal at hxi
    rw [mem_zPrime, map_ofNat] at hxi
    exact hxi three_eq_zero_mod_three
  | succ i =>
    have hni : n ≠ i := fun h => hn (h ▸ hiF)
    change evalAt e n (e.symm (spike i)) ∉ (zPrime 3).asIdeal at hxi
    rw [mem_zPrime] at hxi
    norm_num [evalAt, coord_spike, hni] at hxi

lemma int_dimension : ringKrullDim ℤ = 1 := by
  apply le_antisymm
  · exact (Ring.krullDimLE_iff (n := 1)).mp inferInstance
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let eta : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩
    let p : PrimeSpectrum ℤ := zPrime 3
    have hlt : eta < p := by
      refine lt_of_le_of_ne (show (⊥ : Ideal ℤ) ≤ p.asIdeal from bot_le) ?_
      intro heq
      have h3 : (3 : ℤ) ∈ p.asIdeal := (mem_zPrime 3 3).mpr three_eq_zero_mod_three
      rw [← heq] at h3
      change (3 : ℤ) ∈ (⊥ : Ideal ℤ) at h3
      simp at h3
    have hp : 0 < ringKrullDim ℤ := Order.krullDim_pos_iff.mpr ⟨eta, p, hlt⟩
    generalize hd : ringKrullDim ℤ = d at hp ⊢
    cases d with
    | bot => simp at hp
    | coe d =>
      cases d using ENat.recTopCoe with
      | top => simp
      | coe n =>
        exact_mod_cast (Nat.succ_le_of_lt (show 0 < n by exact_mod_cast hp))

lemma sequences_dimension : ringKrullDim R = 1 := by
  apply le_antisymm
  · rw [← int_dimension]
    exact Order.krullDim_le_of_strictMono _ strictMono_contract
  · rw [← int_dimension]
    exact ringKrullDim_le_of_surjective (coord 0) (fun z => ⟨(z : R), map_intCast _ _⟩)

lemma refute (e : S ≃+* R) :
    ¬ (type_of% @OMA.S_mo_327550.main.{v}) := by
  intro claim
  let Y := Spec (CommRingCat.of S)
  let U : Y.Opens := openSet e
  have hc : ConnectedSpace U :=
    isConnected_iff_connectedSpace.mp (connected_openSet e)
  have he := Scheme.ΓSpecIso (CommRingCat.of S)
  let equivalence := RingEquiv.ofBijective he.hom.hom (ConcreteCategory.bijective_of_isIso he.hom)
  have hd : ringKrullDim Γ(Y, ⊤) = 1 :=
    equivalence.ringKrullDim.trans (e.ringKrullDim.trans sequences_dimension)
  have hc' : ConnectedSpace U.toScheme := hc
  have ha : IsAffine U.toScheme := claim U.ι inferInstance hd inferInstance hc'
  exact not_compact_openSet e
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace U.toScheme))

end Mo327550

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327550.main) := by
  exact Mo327550.refute (S := ULift Mo327550.R) ULift.ringEquiv
