# Proofs categorization standard (tomdco.com/proofs)

This standard applies to every result entry in `portfolio.json` (repo `Toolbloxindex/solved-problems`) shown at https://www.tomdco.com/proofs. The automated publisher must follow it for every new or updated entry. When in doubt, choose the **more modest** option.

## 1. Required fields for each entry

| Field | Allowed values |
|---|---|
| `importance_tier` | `A`, `B`, `C`, `D` (see §2) |
| `importance_reason` | One sentence naming the evidence for the tier, such as a named problem, published bound, literature citations or documented attention. |
| `status_before` | `open_problem`, `conjecture`, `known_result`, `exercise` |
| `source` | `oeis`, `mathoverflow`, `arxiv`, `erdos`, `literature`, `original`, `other`. Also requires `source_url`. |
| `precedence` | `first_known`, `independent`, `superseded` (see §4) |
| `result_type` | `proof_of_conjecture`, `disproof_counterexample`, `construction`, `bound`, `exact_values`, `correction`, `new_proof_of_known`, `formalization_of_known` |
| `scope` | `full` (Full), `partial` (Partial), `supporting` (Auxiliary), `special_case` (Special case), `degenerate` (Degenerate case) |
| `assurance` | `lean_full`, `lean_partial`, `exact_computation`, `written_reviewed`, `written_only` (see §5) |
| `subject_area` / `subject` | An MSC parent area and a subfield (see §6). |
| `title` | Must state **exactly** what was proved. Nothing broader. |

## 2. Importance tiers

Apply the caps below first, then choose the first tier whose rule holds. Time without a posted answer can provide context. Tier B requires independent evidence of mathematical importance.

- **A, Major.** The result fully settles, within its stated scope, one of:
  - (a) a problem from a recognized curated problem list (for example numbered Erdős problems, the Kourovka Notebook, the Open Problem Garden, Guy's *Unsolved Problems in Number Theory*, Croft–Falconer–Guy, and similar lists);
  - (b) a named conjecture (bearing a person's or an established name);
  - (c) a conjecture explicitly stated as a numbered Conjecture in a research paper (journal or arXiv) by authors with an established research record (at least one author holds or held a permanent research or faculty position, or has at least 10 prior research publications).

  The age of the problem, the number of citations and the publication venue do **not** matter. Both conditions are required: `status_before ∈ {open_problem, conjecture}` and `scope = full`.
- **B, Notable.** The result does one of the following:
  - settles an open problem or conjecture posed in a paper or by a named author;
  - improves a published bound;
  - gives the full solution of a nontrivial family that the source left open.

  **Materiality for B**
  - **(M1) Source.** A question or bound counts toward B only if it appears in a research publication: a journal or conference paper, an arXiv preprint, a book, or a PhD thesis, by an author with an established research record (the same test as A(c)). Questions or bounds that appear only in a master's thesis, on an unrefereed AI-results site, in a blog, or in a self-published record by an author without such a record count as C.
  - **(M2) Size of a bound improvement.** Compare against the best external prior result. Our own earlier versions never count as the baseline. For problems of A-level standing (curated lists, named conjectures, or numbered conjectures by established authors) and for famous constants (for example Ramsey numbers, kissing numbers, Hadwiger–Nelson, and Erdős constants), any genuine improvement of the best known external bound or verified range is B, however small (as with R(5,5) from 48 to 46). Otherwise, B requires a better exponent or leading constant in an asymptotic bound, at least 5% relative improvement of a numerical bound or constant, at least 10% relative extension of a verified range (n, family size, crossing number, fold, and so on), or a qualitatively new method or certificate type stated as such. Otherwise use C.
  - **(M3) Partial results of A problems.** Partial results of A problems stay B under the partial rule. Any genuine improvement qualifies under the famous-problem exception.
- **C, Contributing.** The result is narrow:
  - a catalogue-level claim, such as an OEIS formula, a recurrence, a g.f. or term conjecture, or a small MathOverflow problem;
  - a special case of a larger open problem;
  - a correction of a stated claim;
  - exact values for a finite range.
- **D, Supporting.** Use for known mathematics, including a known result newly formalized, a new proof of a known result, or known values confirmed by computation. Also use for any degenerate statement, any result with an unresolved writer FLAG, and a single-instance refutation of a general or universal problem.

### Adjustment rules

- **Observed resolution.** If a problem is genuinely listed or posed as OPEN by its source (a curated list, a paper's numbered conjecture or open question), and our result is the FIRST to show that it already follows from published results, with an explicit verification and full attribution to those results, the tier is ONE BELOW the tier an original full solution would receive (A-level -> B; B-level -> C). D is reserved for results already explicitly known or recorded as solved, new proofs or formalizations of known results, and degenerate statements.
- For an earlier explicit resolution, record `status_before = known_result`. If our proof route differs, use `result_type = new_proof_of_known`.
- Publish `degenerate` and `special_case` editions in the monthly Zenodo collection. Keep existing individual DOI records as historical records.
- Partial results (`scope = partial`) sit **one tier below** what the full result would earn, and never above B.
- If the formal statement is narrower than the source claim:
  - the title describes the proved statement;
  - the tier is at most **C**;
  - add a `claim_note` explaining the difference.
- When an earlier answer or comment already gives the checked result, record the dated source link and set `precedence = independent` or `superseded` under §4.
- Never describe a result as "new", a "breakthrough" or a "substantial advance" unless it is tier A or B and the evidence is stated in `importance_reason`.

Keep post points and vote counts out of published entries. Refer to the source as a
problem. When reporting how long a problem had no posted answer by the audit,
use the source creation date and audit date to count calendar years, months, and
days. Keep the existing day count where a date is unavailable.

## 3. Status before

- `open_problem`: explicitly posed as open by its source, with no known solution.
- `conjecture`: stated as a conjecture, for example an OEIS "Conjecture:" line or a paper's conjecture.
- `known_result`: already proved in the literature, or answered on MathOverflow (accepted or high-scoring correct answer).
- `exercise`: textbook or warm-up level.

## 4. Precedence

Displayed as "Precedence", with the labels "First known", "Independent" and "Superseded".

- `first_known`: to the best of our checks, no earlier solution exists.
- `independent`: someone else solved it earlier or concurrently, and we found this afterwards.
- `superseded`: another solver's solution was submitted or accepted before ours. Never name the platform in the label.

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
| Special case | Keep the matching type and set `scope = special_case`. |

## 8. Page behaviour (tomdco.com/proofs)

**Filters:**
- Importance;
- Status before;
- Source;
- Precedence;
- Result type;
- Scope;
- Assurance;
- Subject, grouped by MSC parent;
- the free-text search.

**Sort:** Importance (A→D), then date (newest first). This is the default. Users can also sort by date.

**Not shown anywhere on the page:** difficulty and recognition.

**Pagination:**
- Results per page: 10, 15 or 20 (default 15).
- Numbered pages with Previous/Next at the bottom.
- Changing a filter, the sort or the page size returns to page 1.
- The page number, the page size, the filters and the sort are kept in the URL query.
- Only the current page's results are rendered.

**Card line:** `Tier · Subject · Result type · Scope · Assurance`, then the `importance_reason` as a subtitle.

**Removed:** "Significance (our assessment)", "Lean status", "Verification method" (merged into Assurance), and the generic result type "Proof".

## 9. Formalizations

A formalization is a faithful Lean statement of a problem. The feed covers statements we authored, including those in published releases with full proofs, disproofs or partial results. The Results feed records what the proof establishes.

**When to publish:**
- publish after acceptance into the LeftToSolve catalogue, after a competing formalization was accepted first (`superseded`), or after we publish an independently reviewed Lean result outside the catalogue (`published`);
- wait for any pending statement submission to resolve. Exclude statements marked `statement_suspect` or quarantined.

**Feed:** each formalization is one entry in `formalizations.json` in `Toolbloxindex/solved-problems`, with a link to the public Lean statement. New statement-only releases use `formalizations/<id>/statement.lean`. Backfills link to the existing Lean source in `results/` or `proofs/` and the corresponding result page.

**Required fields:**

| Field | Allowed values |
|---|---|
| `id`, `title`, `date` | `title` names the problem, not a result, for example "Formal statement: …". |
| `source`, `source_url` | Same values as §1. |
| `problem_status` | `open_problem`, `conjecture`, `known_result`. This is the status of the underlying problem. |
| `importance_tier` | `A`–`D`, applied to the **underlying problem** with the §2 rules. Most catalogue problems are `C`. |
| `importance_reason` | One sentence of evidence. |
| `subject_area` / `subject` | As in §6. |
| `fidelity` | Always `independently_reviewed`. Only statements that passed the checker **and** the independent fidelity review are published. |
| `acceptance` | `accepted` for catalogue entries, `superseded` when a competing formalization was accepted first, or `published` for a release outside the catalogue. |
| `authored_by_us` | Always `true`. |
| `proof_status` | `none`, `proved`, `disproved` or `partial`. Use `partial` when the result verifies only part of the underlying problem. |
| `result_url` | Required for `proved`, `disproved` and `partial`. Links to the corresponding result entry. |
| `lean_file` | Link to the Lean file. |
| `conventions` | One line listing the modelling choices documented in the Lean source or release notes. |

**Page:** tomdco.com/proofs gains a top-level **Kind** switch, "Results | Formalizations", with Results as the default.
- Formalizations use the same pagination (10/15/20) and the filters Importance, Problem status, Source, Subject and Proof status.
- Card line: `Tier · Subject · Problem status · Proof status`.
- Never claim a formalization solves anything. The text says "formal statement".

## 10. Publisher checklist (each new entry)

1. Fill every field in §1. Choose the tier with §2 and the adjustment rules, and write `importance_reason` with concrete evidence.
2. Check the literature, MathOverflow answers and LeftToSolve for prior solutions. Set `status_before` and `precedence` honestly.
3. Make sure the title and summary claim exactly what was verified. Add `claim_note` if the formal statement is narrower than the source claim.
4. State that the work is AI-assisted. Never overclaim.
5. Validate the JSON against these enums before committing. Pull the latest version first, so concurrent edits are not overwritten.

## 11. Owner rules added 2 Dec 2026

- **No Lean code on the website.** Lean files live on GitHub. Website pages link to them and never embed Lean code blocks.
- **No internal jargon.** Never show sentences like "Publication status is superseded. The LeftToSolve catalogue label is unformalized", or any catalogue label or pipeline status, on the website, in PROOF.md files or in descriptions. Show precedence only as the clean label from §4, with at most one plain-English sentence.
- **Pending entries** (a full proof withheld until upstream acceptance, per §-publication rule) still use the full page layout: what this settles, the source question, scope and assurance, a link to the statement on GitHub, a status note and the precedence record. They must never look empty.
- **Math formatting.** Published markdown uses GitHub-compatible math (`$...$`, `$$...$$`), never `\(...\)` or `\[...\]`.
- **Unanswered-duration wording (owner, 2 Dec 19:50).** Call the source item a "problem", never a "question". Never show its score or vote count. Give how long it went unanswered as a calendar difference in years, months and days, e.g. "The MathOverflow problem had no posted answer for 13 years, 0 months and 9 days by the audit". Fall back to a day count only when the dates are unknown.

- **Superseded proof releases.** Superseded-by-others entries may release the full proof immediately (owner, 3 Dec 2026).
- **LeftToSolve is not the source of truth for precedence (owner, 3 Dec 2026).** Someone else filing or merging a LeftToSolve PR first does NOT mean they solved it first. Decide precedence from verifiable timestamps: our earliest public or verifiable record (Zenodo commitment publication date, official audit time, signed or pushed git commit) against the other party's earliest public record (their PR creation time, paper or post date). If ours is earlier, the label is "First known". If theirs is earlier and ours was found without seeing theirs, it is "Independent". Use "Superseded" only when a strictly earlier and stronger public result covers ours. Record the evidence (both timestamps and links) in the entry's precedence_record.
- **Full release on the official channels (owner, 3 Dec 2026).** The "withhold the full proof until upstream acceptance" rule is LIFTED. Full proofs are published on the website, GitHub (solved-problems) and Zenodo, and registered on Palomar where it accepts them. LeftToSolve filing continues in parallel.
- **No "Precedence" section on the website (owner, 3 Dec 2026).** Website pages show neither a Precedence section nor a Prior work section. Precedence evidence stays in the data and may appear honestly in Zenodo descriptions.
- **No "Prior work" section on the website (owner, 3 Dec 2026).** Website pages never show a "Prior work" heading or its explanatory sentence (e.g. "An earlier or concurrent solution was found after this work was done."). Precedence appears only as the clean label from §4 in the page metadata or badge. This covers every entry, past and future.

- owner, 5 Dec 2026: A no longer depends on the problem's age or citations.
- owner, 5 Dec 2026: B requires a qualifying research source and material bound progress. A-level problems and famous constants qualify for B for any genuine improvement of the best external bound or verified range.
- owner, 5 Dec 2026: Apply the observed-resolution rule to verified first deductions of problems explicitly posed as open.

## 12. Search and answer engine discovery

- Use `https://www.tomdco.com` for canonical links, social metadata, structured data and feeds. All filter and pagination URLs for `/proofs` canonicalize to `/proofs`. Use the latest URL for equivalent editions and commitment aliases. Keep a distinct edition self-canonical when its claim, scope, proof or verification changed, and describe that change in the public data.
- Build the site, sitemap, robots, `llms.txt` and social metadata from the same pinned `solved-problems` revision. Each sitemap URL must be canonical. Use the entry date or the actual date of a substantive update for `lastModified`. Keep proof routes, discovery files and social images static. The factory advances the pinned revision when the public data changes, triggering a Vercel build.
- Start each result with the exact claim and the verification that applies to it. Use a descriptive title, a plain-language snippet, and structured data consistent with the visible text. Include the DOI and matching GitHub edition when public. Say “pending review” when the full proof is withheld. Use only its reviewed public claim, stated assurance and public references in metadata and discovery files. Link to Lean files on GitHub and keep §11’s rules for public prose and precedence.
- After deploy, confirm that each new or changed factory entry serves the expected build revision, has a canonical link and parseable JSON-LD, and that its canonical URL appears in the live sitemap. The factory batches verified URLs for IndexNow, paces requests and logs the outcome. An IndexNow error leaves publication verification intact.
- Submit `https://www.tomdco.com/sitemap.xml` in Google Search Console for the HTTPS `www` URL-prefix property. Check the indexing report or use URL Inspection for individual URLs. Google discovers proof URLs from the sitemap and site links.

## 13. Readable proofs and PDFs (owner, 3 Dec 2026)

Every released result has a readable edition (PROOF.md, erdos881 style): title stating the result plainly; Source and exact scope; Theorem or Counterexample; a complete human-readable Proof derived faithfully from the checked Lean proof ('Proof outline' only when the argument is genuinely too long, saying so); Lean statements (names and links, no code). The PDF is professional LaTeX built from the same content, with title block, abstract, theorem environments, a Verification section (checker, pin, SHA-256, GitHub), the AI-assistance note and CC BY 4.0. No raw Lean or markdown dumps. The website shows the readable proof as the Full proof section, with a Download PDF link (static) and a Zenodo link.

### 13.1. Zenodo records for proof editions

- Reserve individual Zenodo records for Full or Partial results in tiers A, B,
  or C. Publish a new Zenodo version for each new edition of an individual
  record. Use the reviewed scope and resolve the importance tier under §2
  before choosing the publication route.
- Auxiliary results (Supporting scope) and tier D results enter the monthly
  “Supporting results and formal lemmas (Lean 4), LeftToSolve factory, <month>”
  collection. Publish one cumulative version per daily batch, using UTC dates.
  The ZIP contains the reviewed editions, PDFs, exact Lean files, and their
  licenses. Its CSV and JSON indices give the problem ID, title, scope, tier,
  formal statement credit, website URL, and SHA-256 of the Lean proof.
- Each result keeps its GitHub edition, LeftToSolve filing, and website page
  with Full proof and Download PDF. Link individual records as “Cite” and
  collection members as “Included in” using the first collection version
  verified to contain that edition. Individual records already published
  before this policy retain their DOI and publication history.

## 14. Publication standard for Lean formal statements

Publish factory-authored statements whose exact bytes passed the official
LeftToSolve checker and independent fidelity review. A filed PR, an audited
pair waiting to file, and an audited statement awaiting a proof are all
eligible. The checker and review receipts must identify the same bytes.
Exclude fidelity holds, withdrawn statements, and exact duplicates identified
as already solved elsewhere. Use one entry per problem. These release rules
supersede the timing and title rules in §9.

- **Website.** Generate a static page titled “<problem title>: formal statement”
  using the established formalization design. Link the original problem and
  give its year and a one- or two-sentence description. Explain the formal
  claim in plain language from the statement's documentation, including
  its conventions and scope limits. Link to the Lean file on GitHub.
- **Status and verification.** Report open, proved by us, proved elsewhere,
  filed with LeftToSolve, or merged upstream. Link the relevant proof page,
  upstream proof, or LeftToSolve PR. Link the same statement back from any
  matching proof page. Include the official checker pin and statement SHA-256.
- **Classification and credit.** Assign the tier and subject of the underlying
  problem using §§2 and 6. Follow the public wording in §11 and call the
  source a problem. Say “Formalized with AI assistance.” License the public
  explanatory text under CC BY 4.0 with source attribution as applicable.
  The Lean source retains its original license and notices.
- **GitHub.** Keep the exact statement bytes and a short README in
  `formalizations/<id>/`. Validate the entry against
  `docs/formalizations.schema.json` and update `formalizations.json` in the
  same batch as the files.
- **Collection.** Publish a new version of the single Zenodo collection
  “Formal statements of open problems (Lean 4), LeftToSolve factory” for
  each release batch. Include the cumulative statement files, a CSV index,
  and a JSON index. Each index gives the problem ID, title, source URL,
  release status, SHA-256, and website URL. Formal statements are outside
  the scope of the Palomar proof registry.
