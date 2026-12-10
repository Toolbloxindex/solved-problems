# Statement Fidelity Check: Letellier & Nam Conjecture

**Slug:** `letellier-nam-unipotent-tensor-square`
**Reference:** Letellier & Nam Conjecture on Unipotent Tensor Squares for
unipotent characters of GL_n(F_q): for a partition of n, the tensor square of
the corresponding unipotent character contains every unipotent character if and
only if its first row has length at most ceil(n/2) (with the converse detected
by vanishing against the Steinberg character when the first row exceeds ceil(n/2)).

## 1. Library Modules
- `LetellierNam.lean` (root import)
- `LetellierNam/Partitions.lean` (partitions, first-row threshold, Kostka numbers)
- `LetellierNam/HighestWeight.lean` (highest-weight vectors)
- `LetellierNam/Specht.lean` and `LetellierNam/Positivity.lean` (Specht/positivity root criterion)
- `LetellierNam/SteinbergVanishing.lean` (parabolic/Steinberg character vanishing)
- `LetellierNam/MainTheorem.lean` (end-to-end assembly)

## 2. Verbatim Core Identifiers & Statements (from Audit Excerpt)
- Partition & threshold API: `Part`, `ceilHalf`, `Part.firstRow`, `Part.rowPart`,
  `Part.twoRowPart`, `Part.twoOnePart`, `Part.kostka`, `Part.rowLen_twoRowPart_zero`,
  `Part.rowLen_twoOnePart`, `Part.two_mul_evenPairCount_add_oddColCount`.
- Kostka positivity (`Part.kostka_conj_twoOnePart_pos`): witnessed by
  `0 < Part.kostka part_2_1.conj (Part.twoOnePart 3 1 (by omega))`.
- Highest-weight nonvanishing (`vBeta`, `vBeta_ne_zero`): witnessed by
  `vBeta part_2_1 3 (le_refl 3) ≠ 0`.
- Positivity criterion (`root_criterion_holds`, `TripleWInv`): for `τ : Part 3`, yields
  `Nontrivial (TripleWInv part_2_1 τ τ.evenPairCount τ.oddColCount (Part.two_mul_evenPairCount_add_oddColCount τ))`.
- Steinberg vanishing (`parabolic_tensor_steinberg_zero`, `charInner`, `permCharFlag`, `steinbergChar`):
  `charInner (fun g => permCharFlag (ZMod 2) 3 (Part.rowPart 3) g * permCharFlag (ZMod 2) 3 (Part.rowPart 3) g) (steinbergChar (ZMod 2) 3) = 0`.

## 3. Formalization Scope & Specialist Checkpoints
- Inspect `UnipotentSystem` in `LetellierNam/MainTheorem.lean` to confirm how
  `root_criterion_holds` and `parabolic_tensor_steinberg_zero` connect to unipotent
  characters of GL_n(F_q), and check for any implicit structural hypotheses.
- Inspect `Part.kostka`, `TripleWInv`, `charInner`, `permCharFlag`, and `steinbergChar`
  to verify exact fidelity to standard symmetric-group and GL_n(F_q) definitions.
- Confirm boundary conditions comparing `Part.firstRow` to `ceilHalf` in both
  `root_criterion_holds` and `parabolic_tensor_steinberg_zero`.

## 4. Axioms & Trust Base
- The audit script executes `#print axioms` on every major theorem across all 6
  modules, checking strictly `[propext, Classical.choice, Quot.sound]`.
- Zero `sorryAx`, zero custom `axiom`, and zero `Lean.ofReduceBool` / `native_decide`.

## 5. Non-Vacuity Check (n = 2, 3, 4, 5)
- Exact thresholds by `decide`: `ceilHalf 2 = 1`, `ceilHalf 3 = 2`, `ceilHalf 4 = 2`, `ceilHalf 5 = 3`.
- Concrete partitions (`part_2_1`, `part_2_2`, `part_3_1`, `part_2_1_1`, `part_3_2`,
  `part_4_1`, `part_2_2_1`) instantiate `Part.kostka_conj_twoOnePart_pos`, `vBeta_ne_zero`,
  and `root_criterion_holds` across n = 3, 4, 5.
- `parabolic_tensor_steinberg_zero` is witnessed over `ZMod 2` and `ZMod 3` (n = 3, 4, 5),
  plus an end-to-end `UnipotentSystem` witness over `ZMod 2` and `ZMod 3` at n = 2.

## 6. One-Command Local Verification
```bash
lake build LetellierNam
```
