module

public import DavenportIncidence.GeneralRank

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Master Theorem Bundle for `davenport-incidence-identities`

This module assembles **every lemma, theorem, and corollary** of
*Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*
(Zenodo v1.0 `10.5281/zenodo.25364066`, Concept DOI `10.5281/zenodo.25364065`)
into the single machine-checked master bundle `DavenportIncidence.davenport_incidence_master`:

1. **Preliminaries (`lem:prelim`, `lem:indicator`, Olson, PRT Theorem A)**:
   polynomial duality, short-zero lifting, disjoint blocks, monotonicity,
   prime-subfield invariance, Olson's theorem `D(H) = D^*(H)` for `p`-groups,
   the `p`-group indicator polynomial, and Pop-Rad-Turcas transfer.
2. **Theorem 1 (`thm:charp`)**:
   iterated characteristic-`p` transfer, exact `kappa_t(H; K) = D(H) + t` over any field
   of characteristic `p`, universal lower bound `D(G) + t ≤ kappa_t(G; K)`,
   exact scaled binomial determinant `m^{t(t+1)/2}`, and non-homocyclic lower bound
   `m_r t + D^*(Q) ≤ kappa_t(Q; K)`.
3. **Theorem 2 (`thm:fourier`)**:
   cyclotomic retraction and cyclotomic-Fourier criterion, sphere-packing bound,
   binary covering-radius `{+1, -1}` criterion, and hyperplane-Fourier `c_E = (-1)^{|E|+1}`
   criterion.
4. **Lemma 4.1 (`lem:det`) & Theorem 3 (`thm:hamming`)**:
   exact `4t × 4t` simplex interpolation determinant `|det(M_{m, t})| = 2^{2t^2 + (m-3)t + 1}`,
   universal Hamming-simplex lower bound `kappa_t(C_2^r; K) ≥ 2t + r + m - 1`,
   and exact `kappa_1(C_2^r; K) = min{N ≥ 1 : 2^r(N+1) < 2^N} = r + m(r) + 1` for every `r ≥ 1`
   with `{+1, -1}` integral weights.
5. **Theorem 4 (`thm:c24`) & Corollary 4.1 (`cor:c24`)**:
   complete determination of `kappa_t(C_2^4; K)` for all `t ≥ 0` and all fields `K`,
   `D(C_2^4 × H) ≤ 2 D(H) + 4`, `D^*(G) ≤ D(G) ≤ D^*(G) + 1` whenever `rank(H) ≤ 4`,
   `8 p^a - 3 ≤ D(C_{2p^a}^4) ≤ 8 p^a - 2`, and `21 ≤ D(C_6^4) ≤ 22`, `37 ≤ D(C_{10}^4) ≤ 38`.
6. **Lemma 6.1 (`lem:binom-mono`) & Theorem 5 (`thm:general-r`)**:
   exact monotonicity of the central binomial tail, general rank-`r` integral hierarchy at
   `2t + c_r`, analytical bound `c_r ≤ ceil(sqrt((2 ln 2) * r) * 2^{r/2})`, transferred
   Davenport bound `D(C_2^r × H) ≤ 2(D(H) - 1) + c_r`, and small-rank values
   `c_2 = 3, c_3 = 4, c_4 = 6, c_5 = 10`.
-/

@[expose] public section

namespace DavenportIncidence

/-- **Master Theorem Bundle** for *Coding-Theoretic Zero-Sum Incidence Identities,
Characteristic-p Exactness, and Exact Thresholds for Elementary Abelian 2-Groups*,
simultaneously asserting every main lemma, theorem, and corollary of the paper. -/
theorem davenport_incidence_master :
    -- (A) Preliminaries: `lem:prelim`, `lem:indicator`, Olson's theorem, PRT transfer.
    (∀ (G K : Type) [AddCommGroup G] [Fintype G] [Field K] {N t : ℕ} (U : Fin N → G),
      HasIncidenceIdentity K U t ↔ ¬ HasSeparator K U t) ∧
    (∀ (G : Type) [AddCommGroup G] {N M t : ℕ} (ht : 1 ≤ t) (U : Fin N → G)
      {B : Finset (Fin N)}, B ∈ zeroSets U →
      ∀ (ι : Fin M ↪ Fin N), (∀ i, ι i ∉ B) →
      HasIncidenceIdentity ℤ (U ∘ ι) (t - 1) → HasIncidenceIdentity ℤ U t) ∧
    (∀ (p : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) → davenportConst H = davenportStar H) ∧
    (∀ (p : ℕ) [Fact p.Prime] (Q H : Type) [AddCommGroup Q] [Fintype Q]
      [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) → ∀ {L : ℕ}, 1 ≤ L →
      (∀ u : Fin L → Q, HasIncidenceIdentity (ZMod p) u (davenportConst H - 1)) →
      davenportConst (Q × H) ≤ L) ∧
    -- (B) Theorem 1 (`thm:charp`): iterated char-p transfer, exact p-group kappa,
    -- universal lower bound, binomial determinant, and non-homocyclic lower bound.
    (∀ (p s : ℕ) [Fact p.Prime] (Q H : Type) [AddCommGroup Q] [Fintype Q]
      [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) →
      kappa (Q × H) (ZMod p) s ≤ kappa Q (ZMod p) (s + davenportConst H - 1)) ∧
    (∀ (p t : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Fintype H],
      IsPGroup p (Multiplicative H) → ∀ (K : Type) [Field K] [CharP K p],
      kappa H K t = davenportConst H + t) ∧
    (∀ (G K : Type) [AddCommGroup G] [Fintype G] [Field K] (t : ℕ),
      davenportConst G + t ≤ kappa G K t) ∧
    (∀ (m t : ℕ),
      (Matrix.of fun k j : Fin (t + 1) => ((m * k.val).choose j.val : ℤ)).det =
        (m : ℤ) ^ (t * (t + 1) / 2)) ∧
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] {r : ℕ} (hr : 1 ≤ r) (m : Fin r → ℕ),
      (∀ i, 1 < m i) → (∀ i j : Fin r, i ≤ j → m i ∣ m j) →
      (Q ≃+ ∀ i : Fin r, ZMod (m i)) →
      ∀ (K : Type) [Field K],
      (ringChar K = 0 ∨ ¬ ringChar K ∣ m ⟨r - 1, by omega⟩) → ∀ t : ℕ,
      m ⟨r - 1, by omega⟩ * t + davenportStar Q ≤ kappa Q K t) ∧
    -- (C) Theorem 2 (`thm:fourier`): cyclotomic retraction + Fourier, sphere-packing,
    -- binary covering-radius `{+1, -1}`, and hyperplane-Fourier `c_E = (-1)^{|E|+1}`.
    (∀ (m : ℕ), 0 < m →
      ∃ π : Algebra.adjoin ℤ ({zetaC m} : Set ℂ) →ₗ[ℤ] ℤ, π 1 = 1) ∧
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] {m : ℕ}, 2 ≤ m →
      (∀ q : Q, m • q = 0) → ∀ {N t : ℕ},
      Fintype.card Q * ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) < m ^ N →
      ∀ U : Fin N → Q, HasIncidenceIdentity ℤ U t) ∧
    (∀ {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2)) (w : Fin N → ZMod 2),
      (∀ c ∈ binaryCode U, t + 1 ≤ hammingDist w c) →
      ∃ c : IncidenceIdentity ℤ U t, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1) ∧
    (∀ {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2)),
      Function.Injective U → 2 ^ (r - 1) + t + 1 ≤ N →
      ∃ c : IncidenceIdentity ℤ U t, ∀ E, c.coeff E = (-1 : ℤ) ^ (E.card + 1)) ∧
    -- (D) Lemma 4.1 (`lem:det`) & Theorem 3 (`thm:hamming`): simplex determinant,
    -- Hamming-simplex lower bound, and exact `kappa_1(C_2^r; K)` for all `r ≥ 1`.
    (∀ {m t : ℕ}, 3 ≤ m → 1 ≤ t →
      |(simplexMatrix m t).det| = (2 : ℤ) ^ (2 * t ^ 2 + (m - 3) * t + 1)) ∧
    (∀ {m r t : ℕ}, 3 ≤ m → 2 ^ m - 1 - m ≤ r → 1 ≤ t →
      ∀ (K : Type) [Field K], ringChar K ≠ 2 →
      2 * t + r + m - 1 ≤ kappa (Fin r → ZMod 2) K t) ∧
    (∀ {r : ℕ}, 1 ≤ r →
      (∀ U : Fin (r + mOf r + 1) → (Fin r → ZMod 2),
        ∃ c : IncidenceIdentity ℤ U 1, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1) ∧
      (∀ (K : Type) [Field K], ringChar K ≠ 2 →
        kappa (Fin r → ZMod 2) K 1 = kappa1SphereMin r ∧
        kappa (Fin r → ZMod 2) K 1 = r + mOf r + 1)) ∧
    -- (E) Theorem 4 (`thm:c24`) & Corollary 4.1 (`cor:c24`): complete `C_2^4` determination
    -- and sharp rank-four Davenport bounds.
    (∀ (t : ℕ) (U : Fin (L4 t) → (Fin 4 → ZMod 2)), HasIncidenceIdentity ℤ U t) ∧
    (∀ (K : Type) [Field K] (t : ℕ),
      kappa (Fin 4 → ZMod 2) K 0 = 5 ∧
      (ringChar K ≠ 2 → 1 ≤ t → kappa (Fin 4 → ZMod 2) K t = 2 * t + 6) ∧
      (ringChar K = 2 → kappa (Fin 4 → ZMod 2) K t = t + 5)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H],
      IsPGroup p (Multiplicative H) →
      davenportConst ((Fin 4 → ZMod 2) × H) ≤ 2 * davenportConst H + 4) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H]
      (e : Fin 4 → ℕ), (∀ i j : Fin 4, i ≤ j → e i ≤ e j) →
      (H ≃+ ∀ i : Fin 4, ZMod (p ^ e i)) →
      davenportStar ((Fin 4 → ZMod 2) × H) ≤ davenportConst ((Fin 4 → ZMod 2) × H) ∧
      davenportConst ((Fin 4 → ZMod 2) × H) ≤ davenportStar ((Fin 4 → ZMod 2) × H) + 1) ∧
    ((21 ≤ davenportConst (Fin 4 → ZMod 6) ∧ davenportConst (Fin 4 → ZMod 6) ≤ 22) ∧
     (37 ≤ davenportConst (Fin 4 → ZMod 10) ∧ davenportConst (Fin 4 → ZMod 10) ≤ 38)) ∧
    -- (F) Lemma 6.1 (`lem:binom-mono`) & Theorem 5 (`thm:general-r`): central binomial tail
    -- monotonicity, general rank-`r` hierarchy, square-root upper bound, and Davenport bound.
    (∀ {c t : ℕ}, 2 ≤ c →
      let N := 2 * t + c
      (1 / (2 : ℝ) ^ (N + 2)) * (∑ k ∈ Finset.range (t + 2), ((N + 2).choose k : ℝ)) -
          (1 / (2 : ℝ) ^ N) * (∑ k ∈ Finset.range (t + 1), (N.choose k : ℝ)) =
        (1 / (2 : ℝ) ^ (N + 2)) * ((N.choose (t + 1) : ℝ) - (N.choose t : ℝ)) ∧
      0 < (1 / (2 : ℝ) ^ (N + 2)) * ((N.choose (t + 1) : ℝ) - (N.choose t : ℝ))) ∧
    (∀ {r : ℕ}, 2 ≤ r → ∀ {t : ℕ}, 1 ≤ t →
      ∀ U : Fin (2 * t + cConst r) → (Fin r → ZMod 2), HasIncidenceIdentity ℤ U t) ∧
    (∀ {r : ℕ}, 2 ≤ r →
      cConst r ≤ Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2))) ∧
    (∀ {r p : ℕ}, 2 ≤ r → [Fact p.Prime] → p ≠ 2 →
      ∀ (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H],
      IsPGroup p (Multiplicative H) →
      davenportConst ((Fin r → ZMod 2) × H) ≤ 2 * (davenportConst H - 1) + cConst r ∧
      2 * (davenportConst H - 1) + cConst r ≤
        2 * (davenportConst H - 1) +
          Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2))) ∧
    (cConst 2 = 3 ∧ cConst 3 = 4 ∧ cConst 4 = 6 ∧ cConst 5 = 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro G K _ _ _ N t U
    exact hasIncidenceIdentity_iff_not_hasSeparator U
  · intro G _ N M t ht U B hB ι hdisj hsub
    exact short_zero_lifting ht hB ι hdisj hsub
  · intro p _ H _ _ hH
    exact davenportConst_eq_davenportStar_of_isPGroup H hH
  · intro p _ Q H _ _ _ _ hH L hL hQ
    exact prt_transfer_davenport_le hH hL hQ
  · intro p s _ Q H _ _ _ _ hH
    exact kappa_prod_pgroup_le p s Q H hH
  · intro p t _ H _ _ hH K _ _
    exact kappa_pgroup_charP_eq p t H hH K
  · intro G K _ _ _ t
    exact davenportConst_add_le_kappa G K t
  · exact det_binomial_scaled
  · intro Q _ _ r hr m h1lt hdvd iso K _ hchar t
    exact non_homocyclic_lower_bound hr m h1lt hdvd iso K hchar t
  · exact exists_cyclotomic_retraction
  · intro Q _ _ m hm hexp N t hvol U
    exact sphere_packing_identity hm hexp hvol U
  · intro r N t U w hdist
    exact ⟨binaryCoveringRadiusIdentity U w hdist,
      fun E _ => binaryCoveringRadiusIdentity_pm_one U w hdist E⟩
  · intro r N t U hinj hN
    exact ⟨hyperplaneFourierIdentity U hinj hN, fun _ => rfl⟩
  · intro m t hm ht
    exact abs_det_simplexMatrix hm ht
  · intro m r t hm hr ht K _ hchar
    exact hamming_simplex_lower_bound hm hr ht K hchar
  · intro r hr
    exact ⟨fun U => exact_kappa_one_elemTwo_pm_one hr U,
           fun K _ hchar => exact_kappa_one_elemTwo hr K hchar⟩
  · exact c24_integral_hierarchy
  · intro K _ t
    exact kappa_c24_exact K t
  · intro p _ hp H _ _ _ hH
    exact cor_c24_davenport_prod hp H hH
  · intro p _ hp H _ _ _ e he isoH
    exact cor_c24_rank_le_four hp H e he isoH
  · exact cor_c24_concrete_examples
  · intro c t hc
    exact central_binom_tail_mono hc
  · intro r hr t ht U
    exact general_r_integral_hierarchy hr ht U
  · intro r hr
    exact cConst_le_ceil_sqrt hr
  · intro r p hr _ hp H _ _ _ hH
    exact general_r_davenport_bound hr hp H hH
  · exact cConst_small_values

end DavenportIncidence
