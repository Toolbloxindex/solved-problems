# Frankl’s union-closed sets conjecture for families of at most 66 sets (computer-assisted)

Tomás Correia · Independent researcher · 5 December 2026 UTC · internal draft for review, not released

**Abstract.** Every union-closed family of at most 66 distinct finite sets with nonempty union has an element in at least half its members, with no ground-size restriction. Our earlier through-64 theorem leaves only size 65 to check, since size 66 transfers to 65 by deletion. The size-65 structure theorem forces any family of members avoiding a maximum-degree element to have 33 members, maximum frequency 17, and a locally restrictive overlap among those elements attaining 17. Sixteen small unsatisfiability certificates exclude that overlap at ranks six and seven. This is a computer-assisted written proof with locally replayed certificates, not a Lean proof or a human-verified theorem.

## 1. Statement and context

**Theorem 1.** Let $\mathcal F$ be a union-closed family of at most **66** distinct finite sets, and assume $\bigcup\mathcal F\ne\varnothing$. Some element of $\bigcup\mathcal F$ occurs in at least $|\mathcal F|/2$ members of $\mathcal F$.

Peter Frankl’s conjecture, conventionally dated 1979 (see [BS] for the attribution and history), asks for the same conclusion with no size restriction. Roberts and Simpson [RS], building on work of Giovanni Lo Faro, gave the lower bound $4q-1$ on the size of a smallest counterexample, where $q$ is the least ground size of any counterexample. Vučković and Živković [VZ] exclude ground sizes through twelve, giving the journal-literature member bound of 50. The preprint of Bhattacharjee and Bhattacharya [BB] claimed 54; Peng [P, Theorem 1.1 and §9] gave the publicly deposited, certified unrestricted bound of 62 and left size 63 unfinished. Our own through-64 paper [C] was issued on 5 December 2026 and proved the 63-member case using small avoiding families and a crossing argument. Theorem 1 adds 65 and 66 members. Neither the full conjecture nor a ground-size threshold of thirteen is claimed.

## 2. From the size-65 structure to one avoiding family

Use normal form: include $\varnothing$, remove unused points, and identify equal occurrence columns (a column is the set of member indices containing a point). The number of distinct nonzero columns is the rank. A point is maximal when its occurrence column is inclusion-maximal. The co-degree of two points is the number of members containing both. We write $\mathcal F_{-t}$ for the subfamily of members not containing $t$. By [C], if there is a 65-member counterexample it has minimum counterexample size. Normalization is valid: replacing an inclusion-minimal member by $\varnothing$ if necessary preserves size and union closure and does not raise degrees; identifying equal nonzero columns preserves distinct members, unions and the maximum frequency. As in [P, Lemma 2.5], the normalized counterexample has maximum degree 32. Alternatively, deletion of a minimal member and [C] give degree at least 32, with the reverse inequality from being a counterexample.

We use the size-65 structure theorem [R65], whose written proof and finite replays are part of this review package. It says that a normalized 65-member counterexample has rank 13; that every degree-32 point $t$ has $\Delta(\mathcal F_{-t})=17$; and that any full maximal point $x$ attaining 17 on $\mathcal F_{-t}$ has full degree 32 and co-degree 15 with $t$. For every such pair $t,x$, no point of full degree 32 occurs in eight or more of the 16 members avoiding both $t$ and $x$. This last condition is specific to full degree 32, not a cap on all columns in the 16-member family.

Fix any degree-32 point $t$ and normalize $H=\mathcal F_{-t}$. This is a 33-member union-closed family containing $\varnothing$, still with maximum frequency 17. Its rank is at least six by the cube count and at most seven by [P, Proposition 6.2(a)].

**Transfer.** For any locally degree-17 column of $H$, choose a representative in $\mathcal F$ and enlarge its full occurrence column to a maximal one. The restriction to $H$ cannot grow strictly: it is a superset of a 17-element column, and every column of $H$ has degree at most 17. Therefore the promoted point is still a representative of the same local column and has full degree 32 by [R65]. In particular it is not $t$. For any two *distinct* degree-17 columns of $H$, promote independently to $x,y$. They remain distinct because their restrictions differ. Applying [R65] to the critical pair $t,x$ and the full degree-32 point $y$ gives $\deg_{H_{-x}}(y)\le7$. Thus the co-degree of $x,y$ in $H$ is at least $17-7=10$. This coupling uses the simultaneous degree conditions across the full family, although the final computation has only one avoiding family as its variable.

## 3. The finite lemma

**Lemma 2.** Any union-closed family of 33 distinct sets containing $\varnothing$, of normalized rank six or seven and maximum degree 17, has two distinct degree-17 occurrence columns with **co-degree at most nine**.

**Reduction to 16 cases.** Assume otherwise; normalize the family and choose a degree-17 point $x$. Then $H_{-x}$ has 16 members with nonempty union and thus has maximum frequency $b\ge8$ by [C]. Promote a point attaining $b$ to a locally maximal point $y$ of $H$. Its degree on $H_{-x}$ remains $b$ by maximality of the frequency there. The degree of $y$ in $H$ is at most 16: if it were 17 then $x,y$ would have co-degree at most $17-b\le9$, contrary to assumption. The staircase bound [P, Lemma 2.3(a)] for the two maximal points gives their local co-degree $j\ge d-1$ at rank $d$. Therefore $d-1\le j\le16-b$, and the layer sizes (neither, $x$ only, $y$ only, both) are $(16-b,17-j,b,j)$.

| Rank $d$ | $b$ | Values of $j$ |
|---|---:|---|
| 6 | 8 | 5, 6, 7, 8 |
| 6 | 9 | 5, 6, 7 |
| 6 | 10 | 5, 6 |
| 6 | 11 | 5 |
| 7 | 8 | 6, 7, 8 |
| 7 | 9 | 6, 7 |
| 7 | 10 | 6 |

**Encoding.** For each mask on the $d$ labels, take a Boolean membership variable. Use bits 0 and 1 for $x,y$. Require the empty set and the full mask; each incomparable pair gives the usual implication that its union is selected if both inputs are selected. Require the four stated cardinalities, cap all degrees at 17, and bound the degrees on the $x$-avoiding side by $b$. For each pair of labels require a selected row distinguishing the columns. For each pair additionally require co-degree at least ten **only if** both full local degrees equal 17. The formula uses truncated unary totalizers: output $s_i$ means at least $i$ inputs are true. Internal merges enforce both implications by threshold addition on the children, using fixed true at threshold zero and fixed false beyond a child’s length. Cell counts are set by requiring the named threshold and forbidding the next one. None of these constraints assumes the global conjecture at 65.

Two symmetry/staircase constraints speed up the search. Order the ordinary labels by nondecreasing degree. The avoiding top for any label $i$ includes each maximal tag other than $i$. For ordinary $i$, it also includes every later ordinary label: no such column is contained in $i$'s column, since strict containment would strictly lower the degree, and equality was removed by normalization. Require a selected candidate top of that shape and, for each selected mask missing $i$, require some selected candidate covering it. The actual unique avoiding top meets all these requirements, so the conditions retain a relabeling of any hypothetical family. The tag tops are not assumed to be coatoms of the Boolean cube: a maximal point can dominate smaller columns. No converse to these staircase conditions is required for the exclusions.

**Certification.** The generator [stage8_rank.py](code/stage8_rank.py), run with `--coupled --exact-b` at both ranks, emitted these 16 CNFs. All 16 were regenerated byte for byte. Kissat produced DRAT proofs; `drat-trim` accepted them and produced textual LRATs, and a separate C checker accepted those against the original CNFs. No unchecked timeout or solver exit status is used. See [verification and exact replay](data/stage8/VERIFICATION.md). This proves Lemma 2. The proof from legitimate families to CNFs is the mathematical argument above, not a consequence of the certificate checker.

## 4. Conclusion and scope

The transferred overlap property of $H$ in §2 contradicts Lemma 2. Thus no 65-member counterexample exists. A hypothetical 66-member counterexample has all degrees at most 32. Deleting an inclusion-minimal member preserves union closure, leaves 65 distinct members with nonempty union, and cannot increase any degree. This contradicts the 65-member result. Together with [C], this proves Theorem 1.

This proposed revision of [C] carries forward its unrestricted through-64 theorem and includes the size-65 structure as an internal dependency; it does not consolidate the separate exact maximum-frequency result at 26 members. The 64-member written reductions had independent AI review, including replay of the local and Peng certificates. The new 65-member structure and this bridge have internal written and computer checks and are submitted for independent review, not represented as Lean-verified or human-checked. The original question about 51 sets on 13 labels is already covered externally by [P, Theorem 1.1 and Proposition 4.2].

## References, availability and credits

- **[BS]** Henning Bruhn and Oliver Schaudt, *The journey of the union-closed sets conjecture*, Graphs and Combinatorics 32 (2016), 2043–2074, [arXiv:1309.3297](https://arxiv.org/abs/1309.3297), §5.1 and Corollary 19.
- **[RS]** Ian Roberts and Jamie Simpson, *A note on the union-closed sets conjecture*, Australasian Journal of Combinatorics 47 (2010), 265–267, [Theorem 4](https://ajc.maths.uq.edu.au/pdf/47/ajc_v47_p265.pdf).
- **[VZ]** Bojan Vučković and Miodrag Živković, *The 12-element case of Frankl’s conjecture*, IPSI Transactions on Internet Research 13(1) (2017), 65–71, [Theorem 2 and Corollary 3](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf).
- **[BB]** Deep Bhattacharjee and Ushashi Bhattacharya, *Attaining the entropy limit for union-closed families*, preprint, 25 October 2026, [doi:10.5281/zenodo.23645724](https://doi.org/10.5281/zenodo.23645724); see also [P, introduction].
- **[P]** Yancheng Jason Peng, *Frankl’s union-closed sets conjecture for families of at most 62 sets*, preprint, 20 November 2026, [doi:10.5281/zenodo.24386036](https://doi.org/10.5281/zenodo.24386036).
- **[C]** Tomás Correia, *Frankl’s union-closed sets conjecture for families of at most 64 sets (computer-assisted)*, version 1.0, 5 December 2026, [doi:10.5281/zenodo.24869125](https://doi.org/10.5281/zenodo.24869125).
- **[R65]** Tomás Correia, *A single critical triple for a 65-member counterexample to Frankl’s conjecture*, internal campaign draft, 5 December 2026, [proof](RESULT-65-REDUCTION.md) and [verification](data/stage7/VERIFICATION.md). This project contribution uses Jean-Claude Renaud’s small-size frequency table and Peng’s staircase and rank bound.

AI assisted the derivation, code, verification, literature checking and exposition (OpenAI Responses API, gpt-6.2-sol high, task-specified provenance). No spend telemetry was available. The new draft, generators, checksums and proof transcripts are in the campaign; no new DOI or public release. The planned text/PDF licence is CC BY 4.0 and original verification code Apache-2.0, with third-party checker notices retained. Cite this internally by title and date; the existing DOI is for the through-64 edition, not this extension.
