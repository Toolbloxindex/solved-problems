# Statement Check: `moreto-picky-elements-mckay`

## 1. Mathematical Target & Conjecture Reference
This formalization disproves Alexander Moreto's Conjectures 2.4 and 2.5 on picky elements
and McKay-type character counts (even when restricted to finite solvable groups). For a
finite group `G`, prime `p`, Sylow `p`-subgroup `P`, and subset `X` of `p`-picky elements
in `P`, the conjectures assert `|Irr_X(G)| = |Irr_X(N_G(P))|` (Conjecture 2.4, and its
stronger variant Conjecture 2.5). The formalization constructs an infinite family of
pairwise non-isomorphic finite solvable groups at `p = 2` with a 3-element picky set `X`
where `|Irr_X(G)| = 1100 != 1148 = |Irr_X(N_G(P))|`.

## 2. Formalization Scope, Hypotheses & Exported Theorems
- **Core definitions (`MoretoPicky/Defs.lean`)**: `IsPicky`, `IrrX`, `sylowNormalizer`,
  and `liftToNormalizer`. Character-theoretic soundness is tied to complex representations
  via `MoretoPicky.mem_Irr_iff_exists_rep`, `MoretoPicky.mem_Irr_iff_exists_fdRep`,
  `MoretoPicky.card_IrrX_congr`, `MoretoPicky.sum_sq_charDeg_le_card`, and
  `MoretoPicky.card_IrrX_of_complete_orthonormal`. Logical hierarchy is proved in
  `MoretoPicky.moretoConjecture25_imp_24` and `MoretoPicky.moretoConjecture24_imp_solvable`.
- **Counterexample family (`MoretoPicky/Groups.lean`, `MoretoPicky/WreathChars.lean`, `MoretoPicky/FactorChars.lean`)**:
  Odd-indexed solvable groups `GroupG m` with Sylow `2`-subgroup `sylowP m` (underlying
  subgroup `sylowPSub m`), non-normality (`MoretoPicky.sylowP_not_normal`), normalizer
  isomorphism to `GroupH` (`MoretoPicky.range_groupHEmbed_eq_normalizer`), picky 3-subset
  `witnessSetG m` (`MoretoPicky.card_witnessSetG`, `MoretoPicky.witnessSubG_isPicky`), and
  pairwise non-isomorphism (`MoretoPicky.groupG_non_isomorphic`).
- **Main disproofs (`MoretoPicky/MainTheorem.lean`)**:
  - `MoretoPicky.theorem1_moreto_counterexample` (explicit counterexample for every odd `m`)
  - `MoretoPicky.infinite_solvable_counterexamples` (infinitely many non-isomorphic solvable witnesses)
  - `MoretoPicky.not_moretoConjecture24_solvable`, `MoretoPicky.not_moretoConjecture24`,
    and `MoretoPicky.not_moretoConjecture25`
  - Exact counts: `MoretoPicky.card_IrrX_groupG`, `MoretoPicky.card_IrrX_normalizer`,
    `MoretoPicky.card_IrrX_groupG_full`, `MoretoPicky.card_IrrX_normalizer_full`.

## 3. Axioms & Non-Vacuity Verification
- **Axioms**: Every audited theorem across `MoretoPicky` depends exclusively on Lean's
  standard axioms `[propext, Classical.choice, Quot.sound]` (no `sorry`, no extra axioms).
- **Concrete smallest witness (`m = 1`, `Odd 1`)**: Verified in the audit script:
  - `Group.IsSolvable (GroupG 1)`, `Fintype.card (GroupG 1) = 30233088`,
    `Fintype.card GroupH = 41472`, `Nat.card (sylowPSub 1) = 512`, and
    `¬ (sylowP 1 : Subgroup (GroupG 1)).Normal`.
  - `Nat.card (witnessSetG 1) = 3` and `∀ x ∈ witnessSetG 1, IsPicky 2 (sylowP 1) x`.
  - Discrepancy: `Nat.card (IrrX (GroupG 1) (witnessSetG 1)) = 1100` vs
    `Nat.card (IrrX (sylowNormalizer (sylowP 1)) (liftToNormalizer (sylowP 1) (witnessSetG 1))) = 1148`.
- **Proper subsets & distinctness**: For `witnessSubG 1 ∅`, `witnessSubG 1 {0}`, and
  `witnessSubG 1 {0, 1}`, both `GroupG 1` and `sylowNormalizer (sylowP 1)` yield exact
  counts `0`, `932`, `1040`. Distinctness is checked via `IsEmpty (GroupG 1 ≃* GroupG 3)`
  with `Group.IsSolvable (GroupG 3)` also giving `1100` vs `1148`.

## 4. Fast Specialist Audit (< 5 Minutes) & Local Verification
1. Inspect `MoretoPicky/Defs.lean` to confirm `IsPicky`, `IrrX`, `sylowNormalizer`,
   `liftToNormalizer`, and the conjecture statements match standard character theory.
2. Inspect `MoretoPicky/MainTheorem.lean` to confirm the final disproof signatures match
   those definitions without hidden hypotheses.
3. Run the 1-command full build verification locally:
   `lake build MoretoPicky`
