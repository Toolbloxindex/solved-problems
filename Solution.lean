module

public import DavenportIncidence

/-!
# Coding-Theoretic Zero-Sum Incidence Identities and Davenport Constants

Complete proofs of Theorems 1 through 5 (including Lemma 4.1 and Corollary 4.1) from
[Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness, and Exact
Thresholds for Elementary Abelian 2-Groups](https://doi.org/10.5281/zenodo.25393943),
delegating to the `DavenportIncidence` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open DavenportIncidence

/-- The Davenport constant `D(G)` of a finite additive commutative group `G`: the least
positive integer `L` such that every `L`-term sequence over `G` contains a nonempty
zero-sum subsequence. -/
noncomputable def davenportNum (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  open Classical in
  if h : ∃ L : ℕ, 1 ≤ L ∧ HasZeroSumSeq G L then Nat.find h else 0

/-- The incidence threshold `kappa_t(G; K)`: the least integer `N ≥ 1` such that every
indexed sequence of length `N` over `G` admits an `I_t`-identity over `K`. -/
noncomputable def kappaNum (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [CommRing K] (t : ℕ) : ℕ :=
  open Classical in
  if h : ∃ N : ℕ, 1 ≤ N ∧ ∀ U : Fin N → G, HasIncidenceIdentity K U t then Nat.find h else 0

/-- The unique integer `m(r) ≥ 2` satisfying `2^m - m - 1 ≤ r ≤ 2^(m+1) - m - 3` for `r ≥ 1`. -/
noncomputable def mOfNum (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m : ℕ, 2 ≤ m ∧ r ≤ 2 ^ (m + 1) - m - 3 then Nat.find h else 0

/-- Minimum `N ≥ 1` satisfying the degree-1 sphere-packing inequality `2^r (N + 1) < 2^N`. -/
noncomputable def kappa1SphereMinNum (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ N : ℕ, 1 ≤ N ∧ 2 ^ r * (N + 1) < 2 ^ N then Nat.find h else 0

/-- The least integer `c_r ≥ r + 1` satisfying the Theorem 5 threshold condition. -/
noncomputable def cConstNum (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ c : ℕ, crCond r c then
    @Nat.find (crCond r) (fun c => Classical.propDecidable (crCond r c)) h
  else 0

private lemma davenportNum_eq (G : Type*) [AddCommGroup G] [Fintype G] :
    davenportNum G = davenportConst G := by
  classical
  unfold davenportNum davenportConst
  rw [dite_eq_left (exists_davenport_bound G)]

private lemma kappaNum_eq (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [CommRing K] (t : ℕ) :
    kappaNum G K t = kappa G K t := by
  classical
  unfold kappaNum kappa
  rw [dite_eq_left (exists_kappa_bound G K t)]

private lemma mOfNum_eq (r : ℕ) : mOfNum r = mOf r := by
  classical
  unfold mOfNum mOf
  rw [dite_eq_left (exists_mOf_upper r)]

private lemma kappa1SphereMinNum_eq (r : ℕ) :
    kappa1SphereMinNum r = kappa1SphereMin r := by
  classical
  unfold kappa1SphereMinNum kappa1SphereMin
  rw [dite_eq_left (exists_kappa1_sphere r)]

private lemma cConstNum_eq (r : ℕ) : cConstNum r = cConst r := by
  unfold cConstNum cConst
  rw [dite_eq_left (exists_crCond r)]
  apply le_antisymm
  · exact @Nat.find_min' (crCond r) (fun c => Classical.propDecidable (crCond r c))
      (exists_crCond r) _ (Nat.find_spec (exists_crCond r))
  · exact Nat.find_min' (exists_crCond r)
      (@Nat.find_spec (crCond r) (fun c => Classical.propDecidable (crCond r c)) (exists_crCond r))

/-- Theorem 1 (`thm:charp`): Iterated characteristic-`p` transfer
`kappa_s(Q × H; F_p) ≤ kappa_{s + D(H) - 1}(Q; F_p)` for a finite abelian `p`-group `H`
(for the same prime `p` as the characteristic of `F_p`), exact threshold
`kappa_t(H; K) = D(H) + t` for a finite abelian `p`-group `H` over any field `K` of
characteristic `p`, universal lower bound `D(G) + t ≤ kappa_t(G; K)`, and non-homocyclic
lower bound `m_last * t + D^*(Q) ≤ kappa_t(Q; K)` whenever `char(K) = 0` or `char(K) ∤ m_last`. -/
theorem davenport_charp_exactness_and_transfer :
    (∀ (p s : ℕ) [Fact p.Prime] (Q H : Type) [AddCommGroup Q] [Fintype Q]
      [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) →
      kappaNum (Q × H) (ZMod p) s ≤ kappaNum Q (ZMod p) (s + davenportNum H - 1)) ∧
    (∀ (p t : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) → ∀ (K : Type) [Field K] [CharP K p],
      kappaNum H K t = davenportNum H + t) ∧
    (∀ (G K : Type) [AddCommGroup G] [Fintype G] [Field K] (t : ℕ),
      davenportNum G + t ≤ kappaNum G K t) ∧
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] {r : ℕ} (m : Fin (r + 1) → ℕ),
      (∀ i, 1 < m i) → (∀ i j : Fin (r + 1), i ≤ j → m i ∣ m j) →
      (Q ≃+ ∀ i : Fin (r + 1), ZMod (m i)) →
      ∀ (K : Type) [Field K],
      (ringChar K = 0 ∨ ¬ ringChar K ∣ m (Fin.last r)) → ∀ t : ℕ,
      m (Fin.last r) * t + (1 + ∑ i : Fin (r + 1), (m i - 1)) ≤ kappaNum Q K t) := by
  refine ⟨fun p s _ Q H _ _ _ _ hH => ?_,
    fun p t _ H _ _ hH K _ _ => ?_,
    fun G K _ _ _ t => ?_,
    fun Q _ _ r m h1lt hdvd iso K _ hchar t => ?_⟩
  · simp only [kappaNum_eq, davenportNum_eq]
    exact kappa_prod_pgroup_le p s Q H hH
  · simp only [kappaNum_eq, davenportNum_eq]
    exact kappa_pgroup_charP_eq p t H hH K
  · simp only [kappaNum_eq, davenportNum_eq]
    exact davenportConst_add_le_kappa G K t
  · simp only [kappaNum_eq]
    have hDstar : davenportStar Q = 1 + ∑ i : Fin (r + 1), (m i - 1) :=
      davenportStar_eq_of_divChain m (fun i => by have := h1lt i; omega) hdvd iso
    rw [← hDstar]
    have hlast : (⟨r + 1 - 1, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp)
    have hchar' : ringChar K = 0 ∨ ¬ ringChar K ∣ m ⟨r + 1 - 1, by omega⟩ := by
      rwa [hlast]
    have hres := non_homocyclic_lower_bound (Nat.succ_pos r) m h1lt hdvd iso K hchar' t
    rwa [hlast] at hres

/-- Theorem 2 (`thm:fourier`): Sphere-packing volume bound for integral `I_t`-identities
over any finite abelian group of exponent dividing `m ≥ 2`, binary covering-radius
`{+1, -1}`-weighted criterion over `C_2^r`, and hyperplane-Fourier identity
`c_E = (-1)^{|E|+1}` for `N ≥ 2^{r-1} + t + 1` distinct elements of `C_2^r`. -/
theorem davenport_fourier_coding_criteria :
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] {m : ℕ}, 2 ≤ m →
      (∀ q : Q, m • q = 0) → ∀ {N t : ℕ},
      Fintype.card Q * ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) < m ^ N →
      ∀ U : Fin N → Q, HasIncidenceIdentity ℤ U t) ∧
    (∀ {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2)) (w : Fin N → ZMod 2),
      (∀ c ∈ binaryCode U, t + 1 ≤ hammingDist w c) →
      ∃ c : IncidenceIdentity ℤ U t, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1) ∧
    (∀ {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2)),
      Function.Injective U → 2 ^ (r - 1) + t + 1 ≤ N →
      ∃ c : IncidenceIdentity ℤ U t, ∀ E, c.coeff E = (-1 : ℤ) ^ (E.card + 1)) :=
  ⟨fun _Q _ _ _ hm hexp _ _ hvol U => sphere_packing_identity hm hexp hvol U,
   fun U w hdist => ⟨binaryCoveringRadiusIdentity U w hdist,
     fun E _ => binaryCoveringRadiusIdentity_pm_one U w hdist E⟩,
   fun U hinj hN => ⟨hyperplaneFourierIdentity U hinj hN, fun _ => rfl⟩⟩

/-- Lemma 4.1 (`lem:det`) & Theorem 3 (`thm:hamming`): Exact `4t × 4t` simplex interpolation
determinant `|det(M_{m, t})| = 2^{2t^2 + (m-3)t + 1}` for `m ≥ 3` and `t ≥ 1`, universal
Hamming-simplex lower bound `kappa_t(C_2^r; K) ≥ 2t + r + m - 1` for `char(K) ≠ 2`, `m ≥ 3`,
`r ≥ 2^m - 1 - m`, and `t ≥ 1`, and for every `r ≥ 1` both integral `I_1`-identity existence
at length `r + m(r) + 1` with `{+1, -1}` weights and the exact field threshold
`kappa_1(C_2^r; K) = min{N ≥ 1 : 2^r(N+1) < 2^N} = r + m(r) + 1` when `char(K) ≠ 2`. -/
theorem davenport_hamming_simplex_and_kappa1 :
    (∀ {m t : ℕ}, 3 ≤ m → 1 ≤ t →
      |(simplexMatrix m t).det| = (2 : ℤ) ^ (2 * t ^ 2 + (m - 3) * t + 1)) ∧
    (∀ {m r t : ℕ}, 3 ≤ m → 2 ^ m - 1 - m ≤ r → 1 ≤ t →
      ∀ (K : Type) [Field K], ringChar K ≠ 2 →
      2 * t + r + m - 1 ≤ kappaNum (Fin r → ZMod 2) K t) ∧
    (∀ {r : ℕ}, 1 ≤ r →
      (∀ U : Fin (r + mOfNum r + 1) → (Fin r → ZMod 2),
        ∃ c : IncidenceIdentity ℤ U 1, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1) ∧
      (∀ (K : Type) [Field K], ringChar K ≠ 2 →
        kappaNum (Fin r → ZMod 2) K 1 = kappa1SphereMinNum r ∧
        kappaNum (Fin r → ZMod 2) K 1 = r + mOfNum r + 1)) := by
  refine ⟨fun hm ht => abs_det_simplexMatrix hm ht,
    fun hm hr ht K _ hchar => by
      rw [kappaNum_eq]
      exact hamming_simplex_lower_bound hm hr ht K hchar,
    fun {r} hr => ⟨?_, ?_⟩⟩
  · rw [mOfNum_eq]
    exact fun U => exact_kappa_one_elemTwo_pm_one hr U
  · intro K _ hchar
    simp only [kappaNum_eq, kappa1SphereMinNum_eq, mOfNum_eq]
    exact exact_kappa_one_elemTwo hr K hchar

/-- Theorem 4 (`thm:c24`) & Corollary 4.1 (`cor:c24`): Complete integral hierarchy and exact
determination of `kappa_t(C_2^4; K)` for all fields `K` and `t ≥ 0`, transferred bound
`D(C_2^4 × H) ≤ 2 D(H) + 4` for nontrivial finite abelian odd `p`-groups `H`, sharp rank-4
bracket `D^*(G) ≤ D(G) ≤ D^*(G) + 1` for `G = C_2^4 × H` with `H` a nontrivial odd `p`-group
presented as an ordered product of four cyclic `p`-power factors, and concrete brackets for
`C_6^4` and `C_{10}^4`. -/
theorem davenport_rank_four_hierarchy :
    (∀ (t : ℕ) (U : Fin (L4 t) → (Fin 4 → ZMod 2)), HasIncidenceIdentity ℤ U t) ∧
    (∀ (K : Type) [Field K] (t : ℕ),
      kappaNum (Fin 4 → ZMod 2) K 0 = 5 ∧
      (ringChar K ≠ 2 → 1 ≤ t → kappaNum (Fin 4 → ZMod 2) K t = 2 * t + 6) ∧
      (ringChar K = 2 → kappaNum (Fin 4 → ZMod 2) K t = t + 5)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H],
      IsPGroup p (Multiplicative H) →
      davenportNum ((Fin 4 → ZMod 2) × H) ≤ 2 * davenportNum H + 4) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H]
      (e : Fin 4 → ℕ), (∀ i j : Fin 4, i ≤ j → e i ≤ e j) →
      (H ≃+ ∀ i : Fin 4, ZMod (p ^ e i)) →
      1 + ∑ i : Fin 4, (2 * p ^ e i - 1) ≤ davenportNum ((Fin 4 → ZMod 2) × H) ∧
      davenportNum ((Fin 4 → ZMod 2) × H) ≤ 2 + ∑ i : Fin 4, (2 * p ^ e i - 1)) ∧
    ((21 ≤ davenportNum (Fin 4 → ZMod 6) ∧ davenportNum (Fin 4 → ZMod 6) ≤ 22) ∧
     (37 ≤ davenportNum (Fin 4 → ZMod 10) ∧ davenportNum (Fin 4 → ZMod 10) ≤ 38)) := by
  refine ⟨c24_integral_hierarchy,
    fun K _ t => by simp only [kappaNum_eq]; exact kappa_c24_exact K t,
    fun p _ hp H _ _ _ hH => by simp only [davenportNum_eq]; exact cor_c24_davenport_prod hp H hH,
    ?_, by simp only [davenportNum_eq]; exact cor_c24_concrete_examples⟩
  intro p _ hp H _ _ _ e he isoH
  simp only [davenportNum_eq]
  obtain ⟨hlo, hhi⟩ := cor_c24_rank_le_four hp H e he isoH
  obtain ⟨isoCRT⟩ := crt_c24_prod_pgroup hp e
  have hiso : ((Fin 4 → ZMod 2) × H) ≃+ ∀ i : Fin 4, ZMod (2 * p ^ e i) :=
    ((AddEquiv.refl _).prodCongr isoH).trans isoCRT
  have hDstar : davenportStar ((Fin 4 → ZMod 2) × H) = 1 + ∑ i : Fin 4, (2 * p ^ e i - 1) :=
    davenportStar_eq_of_divChain (fun i => 2 * p ^ e i)
      (fun i => Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _))
      (fun i j hij => Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (he i j hij)))
      hiso
  rw [hDstar] at hlo hhi
  exact ⟨hlo, by omega⟩

/-- Theorem 5 (`thm:general-r`): General rank-`r` integral `I_t`-identity hierarchy for `C_2^r`
at length `2t + c_r` (`r ≥ 2, t ≥ 1`), square-root bound `c_r ≤ ceil(sqrt((2 ln 2) r) 2^{r/2})`
(`r ≥ 2`), transferred Davenport bound `D(C_2^r × H) ≤ 2(D(H) - 1) + c_r` for `r ≥ 2` and any
nontrivial finite abelian `p`-group `H` for an odd prime `p`, and exact small-rank constants
`c_2 = 3, c_3 = 4, c_4 = 6, c_5 = 10`. -/
theorem davenport_general_rank_hierarchy :
    (∀ {r : ℕ}, 2 ≤ r → ∀ {t : ℕ}, 1 ≤ t →
      ∀ U : Fin (2 * t + cConstNum r) → (Fin r → ZMod 2), HasIncidenceIdentity ℤ U t) ∧
    (∀ {r : ℕ}, 2 ≤ r →
      cConstNum r ≤ Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2))) ∧
    (∀ {r p : ℕ}, 2 ≤ r → [Fact p.Prime] → p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H],
      IsPGroup p (Multiplicative H) →
      davenportNum ((Fin r → ZMod 2) × H) ≤ 2 * (davenportNum H - 1) + cConstNum r ∧
      2 * (davenportNum H - 1) + cConstNum r ≤
        2 * (davenportNum H - 1) +
          Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2))) ∧
    (cConstNum 2 = 3 ∧ cConstNum 3 = 4 ∧ cConstNum 4 = 6 ∧ cConstNum 5 = 10) := by
  refine ⟨fun {r} hr {t} ht => by
      rw [cConstNum_eq]
      exact general_r_integral_hierarchy hr ht,
    fun hr => by rw [cConstNum_eq]; exact cConst_le_ceil_sqrt hr,
    fun hr _ hp H _ _ _ hH => by
      simp only [davenportNum_eq, cConstNum_eq]
      exact general_r_davenport_bound hr hp H hH,
    by simp only [cConstNum_eq]; exact cConst_small_values⟩

#print axioms davenport_charp_exactness_and_transfer
#print axioms davenport_fourier_coding_criteria
#print axioms davenport_hamming_simplex_and_kappa1
#print axioms davenport_rank_four_hierarchy
#print axioms davenport_general_rank_hierarchy
