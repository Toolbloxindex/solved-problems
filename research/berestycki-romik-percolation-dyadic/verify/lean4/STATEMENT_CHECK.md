# Statement Check: berestycki-romik-percolation-dyadic

## 1. Original Conjecture Reference
- Target: Berestycki & Romik Conjecture 6.1 / Romik Conjecture 1.3 (Percolation / Dyadic).
- Repository slug: `berestycki-romik-percolation-dyadic`.
- Source availability note: `VERIFICATION.md`, the audit script, and `.lean` file contents were empty in the generation input, so no Lean theorem or definition identifiers are quoted below.

## 2. Lean Library Files (Verbatim Paths)
- `BerestyckiRomik.lean`: top-level module importing the library and exposing final results.
- `BerestyckiRomik/Defs.lean`: core definitions underlying the formalized statement.
- `BerestyckiRomik/CatalanExpansion.lean`: Catalan expansion components.
- `BerestyckiRomik/FormalResidues.lean`: formal residue calculations.
- `BerestyckiRomik/Lemma3.lean`: Lemma 3 development.
- `BerestyckiRomik/Pfaffian.lean`: Pfaffian identities and lemmas.
- `BerestyckiRomik/PoleEvaluations.lean`: pole evaluation lemmas.

## 3. Formalization Scope and Hypotheses
Because no verbatim signatures were supplied, inspect `BerestyckiRomik/Defs.lean` and `BerestyckiRomik.lean` directly to verify:
- Locate whether the main theorem lives directly in `BerestyckiRomik.lean` or is imported from one of the `BerestyckiRomik/*.lean` submodules.
- Every primitive definition matches the mathematical objects in Berestycki & Romik Conjecture 6.1 / Romik Conjecture 1.3.
- All quantifiers, index ranges (0-based vs. 1-based), signs, and normalization factors match the published conjecture.
- No unstated side conditions silently weaken the conjecture or restrict the parameter domain.
- Any algebraic, analytic, or combinatorial reformulation is mathematically equivalent to the original statement, not a weaker corollary.
- Supporting files (`BerestyckiRomik/CatalanExpansion.lean`, `BerestyckiRomik/FormalResidues.lean`, `BerestyckiRomik/Lemma3.lean`, `BerestyckiRomik/Pfaffian.lean`, `BerestyckiRomik/PoleEvaluations.lean`) supply only proved steps.

## 4. Axioms Used
- Pre-check status: Unknown from provided inputs (no audit script output was supplied).
- Required check: Inspect all seven `.lean` files for `axiom`, `sorry`, `admit`, and kernel-bypass features (`native_decide`, `unsafe`, `implemented_by`).
- Run Lean's `#print axioms` command on the final theorem to list all transitively used axioms.
- Acceptance criterion: Only standard Lean 4 / Mathlib axioms appear, with zero custom axioms and zero unfinished proof terms.

## 5. Non-Vacuity Check
- Verify that all hypotheses of the top-level theorem are jointly satisfiable on nontrivial inputs.
- Verify that every core definition in `BerestyckiRomik/Defs.lean` is non-degenerate (not trivially zero, constant, or contradictory) on small concrete indices.
- Check that instantiating the formalized statement at small explicit parameters reproduces the concrete values predicted by Berestycki & Romik Conjecture 6.1 / Romik Conjecture 1.3.

## 6. One-Command Local Verification
Run a clean Lean build and scan all seven library files for placeholders or custom axioms:

```bash
lake build && ! grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' BerestyckiRomik.lean BerestyckiRomik/
```
Exit code 0 confirms the library builds cleanly with none of the scanned escape hatches present.

## 7. Five-Minute Specialist Verification Protocol
1. Run the one-command local verification above and confirm exit code 0.
2. Read `BerestyckiRomik/Defs.lean` end-to-end and compare each definition against the paper.
3. Inspect the final theorem statement (in `BerestyckiRomik.lean` or its imported target module) against Berestycki & Romik Conjecture 6.1 / Romik Conjecture 1.3.
4. Execute `#print axioms` on the final theorem to confirm no extra axioms were introduced.
5. Evaluate or instantiate the main statement on at least one concrete small case to rule out vacuous truth.
