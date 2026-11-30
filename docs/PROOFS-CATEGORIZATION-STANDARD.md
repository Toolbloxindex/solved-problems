# Proofs categorization standard (tomdco.com/proofs)

This standard applies to every result entry in `portfolio.json` (repo `Toolbloxindex/solved-problems`) shown at https://www.tomdco.com/proofs. The automated publisher must follow it for every new or updated entry. When in doubt, choose the **more modest** option.

## 1. Required fields for each entry

| Field | Allowed values |
|---|---|
| `importance_tier` | `A`, `B`, `C`, `D` (see §2) |
| `importance_reason` | One sentence giving the evidence for the tier: source, age of the question, attention, citations. |
| `status_before` | `open_problem`, `conjecture`, `known_result`, `exercise` |
| `source` | `oeis`, `mathoverflow`, `arxiv`, `erdos`, `literature`, `original`, `other`. Also requires `source_url`. |
| `priority` | `first_known`, `independent`, `superseded_on_lefttosolve` |
| `recognition` | A list drawn from `lefttosolve_credited`, `pr_merged`, `author_acknowledged`, `doi`. It may be empty. |
| `result_type` | `proof_of_conjecture`, `disproof_counterexample`, `construction`, `bound`, `exact_values`, `correction`, `new_proof_of_known`, `formalization_of_known` |
| `scope` | `full`, `partial`, `supporting` |
| `assurance` | `lean_full`, `lean_partial`, `exact_computation`, `written_reviewed`, `written_only` (see §5) |
| `subject_area` / `subject` | An MSC parent area and a subfield (see §6). |
| `difficulty` | Keep the existing scale. |
| `title` | Must state **exactly** what was proved. Nothing broader. |

## 2. Importance tiers

Apply the rules from the top down. The first tier whose rule holds is the tier.

- **A, Major.** The result settles a named or well-known open problem or conjecture that has a real literature trail. Examples:
  - an Erdős problem with a number;
  - a named conjecture;
  - a conjecture stated in a published paper and cited by at least 10 later works;
  - a MathOverflow question that stayed unanswered for at least 2 years, with a score of at least 25 or at least 10k views.

  Both conditions are required: `status_before ∈ {open_problem, conjecture}` and `scope = full`.
- **B, Notable.** The result does one of the following:
  - settles an open question or conjecture posed in a paper or by a named author;
  - improves a published bound;
  - answers a MathOverflow question that stayed unanswered for at least 1 year with a score of at least 5;
  - gives the full solution of a nontrivial family that the source left open.
- **C, Focused.** The result is narrow:
  - a catalogue-level claim, such as an OEIS formula, a recurrence, a g.f. or term conjecture, or a small MathOverflow question;
  - a special case of a larger open problem;
  - a correction of a stated claim;
  - exact values for a finite range.
- **D, Verification.** The mathematics was already known. This covers a known result newly formalized, a new proof of a known result, or known values confirmed by computation.

### Adjustment rules

- If you find a prior proof in the literature, force `status_before = known_result` and tier **D**. If our proof route differs, use `result_type = new_proof_of_known`.
- Partial results (`scope = partial`) sit **one tier below** what the full result would earn, and never above B.
- If the formal statement is narrower than the source claim:
  - the title describes the proved statement;
  - the tier is at most **C**;
  - add a `claim_note` explaining the difference.
- When another solver was first, set `priority = independent` or `superseded_on_lefttosolve`. The tier stays the same, but the entry must not suggest priority.
- Never describe a result as "new", a "breakthrough" or a "substantial advance" unless it is tier A or B and the evidence is stated in `importance_reason`.

## 3. Status before

- `open_problem`: explicitly posed as open by its source, with no known solution.
- `conjecture`: stated as a conjecture, for example an OEIS "Conjecture:" line or a paper's conjecture.
- `known_result`: already proved in the literature, or answered on MathOverflow (accepted or high-scoring correct answer).
- `exercise`: textbook or warm-up level.

## 4. Priority

- `first_known`: to the best of our checks, no earlier solution exists.
- `independent`: someone else solved it earlier or concurrently, and we found this afterwards.
- `superseded_on_lefttosolve`: another solver's LeftToSolve PR was filed or merged first.

## 5. Assurance ladder

This one field replaces the old "Lean status" and "Verification method" filters. Levels run from strongest to weakest:

1. `lean_full`: Lean proof of the full stated result, with a pinned replay and an axiom audit.
2. `lean_partial`: Lean covers part of the result; the rest is written.
3. `exact_computation`: an exhaustive, finite or exact computer check of the full claim, independently reproduced.
4. `written_reviewed`: a written proof plus an independent AI or human mathematical review.
5. `written_only`: a written proof with no independent review.

Mapping from the old values:

| Old value | New value |
|---|---|
| Formalized stated result / Lean-verified proof | `lean_full` |
| Partial formalization | `lean_partial` |
| External Lean formalization | `lean_full` if it covers the full claim, otherwise `lean_partial` |
| Exhaustive check / Finite-case check / Independent exact computation / Computer-assisted proof | `exact_computation` |
| Written proof · independent AI review | `written_reviewed` |
| Written proof | `written_only` |

## 6. Subjects (MSC parent → subfield)

- **03 Mathematical logic**: Logic, computability.
- **05 Combinatorics**: Enumerative, Algebraic combinatorics, Graph theory, Combinatorics on words, Combinatorial game theory, Combinatorics (general).
- **11 Number theory**: Elementary, Analytic, Additive combinatorics (11B30/11P70), Diophantine.
- **14 Algebraic geometry**.
- **52 Convex and discrete geometry**: Discrete geometry, lattice-point problems.
- Add another MSC parent only when needed. Never create near-duplicate subjects.

## 7. Result type mapping from the old values

| Old value | New value |
|---|---|
| Proof | `proof_of_conjecture` if `status_before ∈ {open_problem, conjecture}`; otherwise `formalization_of_known` or `new_proof_of_known` |
| Counterexample | `disproof_counterexample` |
| Construction | `construction` |
| Improved bound | `bound` |
| Corrected theorem | `correction` |
| New proof of a known result | `new_proof_of_known` |
| Special case | keep the matching type and set `scope = partial` |

## 8. Page behaviour (tomdco.com/proofs)

**Filters:**
- Importance;
- Status before;
- Source;
- Priority;
- Recognition;
- Result type;
- Scope;
- Assurance;
- Subject, grouped by MSC parent;
- Difficulty;
- the free-text search.

**Sort:** Importance (A→D), then date (newest first). This is the default. Users can also sort by date or by difficulty.

**Pagination:**
- Results per page: 10, 15 or 20 (default 15).
- Numbered pages with Previous/Next at the bottom.
- Changing a filter, the sort or the page size returns to page 1.
- The page number, the page size, the filters and the sort are kept in the URL query.
- Only the current page's results are rendered.

**Card line:** `Tier · Subject · Result type · Scope · Assurance`, then the `importance_reason` as a subtitle.

**Removed:** "Significance (our assessment)", "Lean status", "Verification method" (merged into Assurance), and the generic result type "Proof".

## 9. Publisher checklist (each new entry)

1. Fill every field in §1. Choose the tier with §2 and the adjustment rules, and write `importance_reason` with concrete evidence.
2. Check the literature, MathOverflow answers and LeftToSolve for prior solutions. Set `status_before` and `priority` honestly.
3. Make sure the title and summary claim exactly what was verified. Add `claim_note` if the formal statement is narrower than the source claim.
4. State that the work is AI-assisted. Never overclaim.
5. Validate the JSON against these enums before committing. Pull the latest version first, so concurrent edits are not overwritten.
