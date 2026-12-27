module

public import MoretoPicky

/-!
# Infinite Solvable Counterexamples to Moreto's Global Picky Conjectures

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.24988132,
delegating to the `MoretoPicky` library.
-/

@[expose] public section

open MoretoPicky

/-- Disproof of Moreto's Conjecture 2.4 already within the class of finite solvable groups. -/
theorem moreto_not_conjecture24_solvable : ¬ MoretoConjecture24_solvable :=
  not_moretoConjecture24_solvable

/-- Disproof of Moreto's Conjecture 2.4 for general finite groups. -/
theorem moreto_not_conjecture24 : ¬ MoretoConjecture24 :=
  not_moretoConjecture24

/-- Disproof of Moreto's Conjecture 2.5 for general finite groups. -/
theorem moreto_not_conjecture25 : ¬ MoretoConjecture25 :=
  not_moretoConjecture25

private theorem witnessG_witnessCoord_injective (m : ℕ) :
    Function.Injective (fun a : Fin 3 => witnessG m (witnessCoord a)) := by
  intro a b h
  apply witnessCoord_injective
  have h2 := congrArg (fun g : GroupG m => (g.left 2).right) h
  simpa [witnessG] using h2

private theorem image_witnessG_eq_witnessSubG (m : ℕ) (Y : Finset (Fin 3)) :
    (fun a : Fin 3 => witnessG m (witnessCoord a)) '' (Y : Set (Fin 3)) = witnessSubG m Y := by
  ext g
  simp only [Set.mem_image, Finset.mem_coe, witnessSubG, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- Infinite family of pairwise non-isomorphic finite solvable counterexamples `G_k`
(`m = 2k + 1`), each of order `3 * (8 * 3^(2m + 1))^3` with a non-normal Sylow 2-subgroup `P`
of order `512` and three distinct picky 2-elements whose character counts agree (`0, 932, 1040`)
on every proper subset while differing (`1100` vs `1148`) on the full three-element set. -/
theorem moreto_infinite_solvable_counterexamples :
    ∃ (G : ℕ → Type) (_ : ∀ k, Group (G k)) (_ : ∀ k, Fintype (G k))
      (_ : ∀ k, Group.IsSolvable (G k)),
      (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → IsEmpty (G k₁ ≃* G k₂)) ∧
      (∀ k : ℕ,
        let m := 2 * k + 1
        Fintype.card (G k) = 3 * (8 * 3 ^ (2 * m + 1)) ^ 3 ∧
        ∃ (P : Sylow 2 (G k)) (x : Fin 3 → G k),
          ¬ (P : Subgroup (G k)).Normal ∧
          Nat.card (P : Subgroup (G k)) = 512 ∧
          Nat.card (sylowNormalizer P) = 41472 ∧
          Function.Injective x ∧
          (∀ i : Fin 3, @IsPicky 2 Nat.fact_prime_two _ _ P (x i)) ∧
          (∀ Y : Finset (Fin 3),
            let SY : Set (G k) := x '' (Y : Set (Fin 3))
            Nat.card (IrrX (G k) SY) =
              (match Y.card with
               | 0 => 0
               | 1 => 932
               | 2 => 1040
               | _ => 1100) ∧
            Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P SY)) =
              (match Y.card with
               | 0 => 0
               | 1 => 932
               | 2 => 1040
               | _ => 1148))) := by
  refine ⟨fun k => GroupG (2 * k + 1), fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, ?_, ?_⟩
  · intro k₁ k₂ hne
    exact groupG_non_isomorphic (by omega)
  · intro k
    let m := 2 * k + 1
    have hm : Odd m := ⟨k, rfl⟩
    have hm_pos : 0 < m := by omega
    refine ⟨card_groupG m, sylowP m, fun a => witnessG m (witnessCoord a),
      sylowP_not_normal m hm_pos, ?_, ?_, witnessG_witnessCoord_injective m, ?_, ?_⟩
    · rw [coe_sylowP, card_sylowPSub m]; norm_num
    · rw [Nat.card_congr (normalizerPEquiv m).toEquiv, Nat.card_eq_fintype_card, card_groupH]
    · intro i
      exact witnessSubG_isPicky m Finset.univ (witnessG m (witnessCoord i))
        ⟨i, Finset.mem_univ i, rfl⟩
    · intro Y
      dsimp only
      rw [image_witnessG_eq_witnessSubG m Y]
      exact ⟨card_IrrX_groupG m hm Y, card_IrrX_normalizer m Y⟩

/-- Concrete smallest counterexample (`m = 1`): a finite solvable group of order `30,233,088`
whose Sylow 2-subgroup `P` has order `512` and normalizer order `41,472`, with three distinct
picky 2-elements giving `|Irr_X(G)| = 1100` versus `|Irr_X(N_G(P))| = 1148`. -/
theorem moreto_smallest_solvable_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Group.IsSolvable G)
      (P : Sylow 2 G) (x : Fin 3 → G),
      Fintype.card G = 30233088 ∧
      Nat.card (P : Subgroup G) = 512 ∧
      Nat.card (sylowNormalizer P) = 41472 ∧
      ¬ (P : Subgroup G).Normal ∧
      Function.Injective x ∧
      (∀ i : Fin 3, @IsPicky 2 Nat.fact_prime_two _ _ P (x i)) ∧
      Nat.card (IrrX G (Set.range x)) = 1100 ∧
      Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P (Set.range x))) = 1148 := by
  have hodd : Odd 1 := ⟨0, rfl⟩
  have hrange : Set.range (fun a : Fin 3 => witnessG 1 (witnessCoord a)) = witnessSetG 1 := by
    rw [← Set.image_univ, ← Finset.coe_univ, image_witnessG_eq_witnessSubG 1 Finset.univ]
  refine ⟨GroupG 1, inferInstance, inferInstance, inferInstance, sylowP 1,
    fun a => witnessG 1 (witnessCoord a), ?_, ?_, ?_, sylowP_not_normal 1 (by omega),
    witnessG_witnessCoord_injective 1, ?_, ?_, ?_⟩
  · rw [card_groupG 1]; norm_num
  · rw [coe_sylowP, card_sylowPSub 1]; norm_num
  · rw [Nat.card_congr (normalizerPEquiv 1).toEquiv, Nat.card_eq_fintype_card, card_groupH]
  · intro i
    exact witnessSubG_isPicky 1 Finset.univ (witnessG 1 (witnessCoord i))
      ⟨i, Finset.mem_univ i, rfl⟩
  · rw [hrange]; exact card_IrrX_groupG_full 1 hodd
  · rw [hrange]; exact card_IrrX_normalizer_full 1

#print axioms moreto_not_conjecture24_solvable
#print axioms moreto_not_conjecture24
#print axioms moreto_not_conjecture25
#print axioms moreto_infinite_solvable_counterexamples
#print axioms moreto_smallest_solvable_counterexample
