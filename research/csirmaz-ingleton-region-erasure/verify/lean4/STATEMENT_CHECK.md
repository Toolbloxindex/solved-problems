# Statement Check: csirmaz-ingleton-region-erasure

## 1. Original Conjecture Reference
- **Topic**: Csirmaz Conjecture on the Ingleton Region and Erasure Codes.
- **Mathematical context**: Concerns the four-variable Shannon entropy cone,
  the Ingleton inequality defining the Ingleton region, and structural
  relations to erasure-code and linear-code entropy vectors studied by
  Laszlo Csirmaz (in particular, conjectures characterizing faces, extreme
  rays, or representability within the 4-variable Ingleton region).
- **Repository Lean files**:
  - `CsirmazConj2Z0.lean`
  - `CsirmazConj3.lean`
  - `Hello.lean`

## 2. Exact Formalization Scope and Hypotheses
- **Input completeness warning**: No Lean source excerpts, `VERIFICATION.md`
  content, or audit script content were provided in the generation input.
  Therefore, no Lean theorem names, definition names, or type signatures are
  quoted in this document.
- **Specialist verification steps**:
  1. Inspect `CsirmazConj2Z0.lean` and `CsirmazConj3.lean` directly to read
     the exact statements of all exported theorems and definitions.
  2. Verify how 4-variable polymatroids, Shannon inequalities, the Ingleton
     inequality, and erasure-code constraints are modeled (field/ring choice,
     indexing conventions, and normalization hypotheses).
  3. Determine whether `CsirmazConj2Z0.lean` and `CsirmazConj3.lean` prove
     full conjectures, special cases, or counterexamples, and confirm that
     all side conditions match the intended mathematical statement.
  4. Confirm `Hello.lean` contains no hidden axioms or unused boilerplate
     affecting the main library modules.

## 3. Axioms Used
- **Status**: Unverified from input (`VERIFICATION.md` and the audit script
  were empty).
- **Required check**: Verify that `CsirmazConj2Z0.lean`, `CsirmazConj3.lean`,
  and `Hello.lean` contain zero sorry/admit placeholders and zero custom
  axiom declarations, and check the printed axioms of every main theorem to
  confirm reliance only on standard Lean 4 kernel axioms.

## 4. Non-Vacuity Check
- **Status**: Requires direct inspection of the Lean files.
- **Checklist**:
  - Confirm that the hypotheses of each main theorem admit an explicit
    non-trivial witness (for instance, a concrete entropy vector or
    polymatroid satisfying the Ingleton inequality and erasure-code
    conditions) so the formal statement cannot hold vacuously.
  - Check that no degenerate parameterization (such as zero-rank or
    empty-index edge cases) weakens the conclusion.

## 5. One-Command Local Verification
Run the following single command from the repository root to build all Lean
targets and inspect declarations and placeholders across all listed files:

```bash
lake build && find . \( -name CsirmazConj2Z0.lean -o -name CsirmazConj3.lean -o -name Hello.lean \) -exec grep -nE '^(theorem|lemma|def|axiom)|sorry|admit' {} +
```
