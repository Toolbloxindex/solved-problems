# Every union-closed family of at most 66 distinct finite sets with nonempty union has an element in at least half its members (computer-assisted)

## Result

Every union-closed family of at most 66 distinct finite sets with nonempty union has an element occurring in at least half its members.

## Source and scope

Frankl’s union-closed sets conjecture, posed by Péter Frankl in 1979. The proof extends the unrestricted family-size bound from the external bound of 62 and project version 1.0 at 64 to 66. The first unresolved size is 67. The general conjecture remains open.

## Proof

### From the size-65 structure to one avoiding family

Use normal form: include $\varnothing$, remove unused points, and identify equal occurrence columns (a column is the set of member indices containing a point). The number of distinct nonzero columns is the rank. A point is maximal when its occurrence column is inclusion-maximal. The co-degree of two points is the number of members containing both. We write $\mathcal F_{-t}$ for the subfamily of members not containing $t$. By [the through-64 proof](https://doi.org/10.5281/zenodo.24869125), if there is a 65-member counterexample it has minimum counterexample size. Normalization is valid: replacing an inclusion-minimal member by $\varnothing$ if necessary preserves size and union closure and does not raise degrees; identifying equal nonzero columns preserves distinct members, unions and the maximum frequency. As in [Lemma 2.5](https://doi.org/10.5281/zenodo.24386036), the normalized counterexample has maximum degree 32. Alternatively, deletion of a minimal member and [the through-64 proof](https://doi.org/10.5281/zenodo.24869125) give degree at least 32, with the reverse inequality from being a counterexample.

We use the size-65 structure theorem [size-65 structure theorem](https://github.com/Toolbloxindex/solved-problems/blob/main/research/frankl-union-closed-families-at-most-66/RESULT-65-REDUCTION.md), whose written proof and finite replays are part of this review package. It says that a normalized 65-member counterexample has rank 13; that every degree-32 point $t$ has $\Delta(\mathcal F_{-t})=17$; and that any full maximal point $x$ attaining 17 on $\mathcal F_{-t}$ has full degree 32 and co-degree 15 with $t$. For every such pair $t,x$, no point of full degree 32 occurs in eight or more of the 16 members avoiding both $t$ and $x$. This last condition is specific to full degree 32, not a cap on all columns in the 16-member family.

Fix any degree-32 point $t$ and normalize $H=\mathcal F_{-t}$. This is a 33-member union-closed family containing $\varnothing$, still with maximum frequency 17. Its rank is at least six by the cube count and at most seven by [Proposition 6.2(a)](https://doi.org/10.5281/zenodo.24386036).

**Transfer.** For any locally degree-17 column of $H$, choose a representative in $\mathcal F$ and enlarge its full occurrence column to a maximal one. The restriction to $H$ cannot grow strictly: it is a superset of a 17-element column, and every column of $H$ has degree at most 17. Therefore the promoted point is still a representative of the same local column and has full degree 32 by [size-65 structure theorem](https://github.com/Toolbloxindex/solved-problems/blob/main/research/frankl-union-closed-families-at-most-66/RESULT-65-REDUCTION.md). In particular it is not $t$. For any two *distinct* degree-17 columns of $H$, promote independently to $x,y$. They remain distinct because their restrictions differ. Applying [size-65 structure theorem](https://github.com/Toolbloxindex/solved-problems/blob/main/research/frankl-union-closed-families-at-most-66/RESULT-65-REDUCTION.md) to the critical pair $t,x$ and the full degree-32 point $y$ gives $\deg_{H_{-x}}(y)\le7$. Thus the co-degree of $x,y$ in $H$ is at least $17-7=10$. This coupling uses the simultaneous degree conditions across the full family, although the final computation has only one avoiding family as its variable.

### The finite lemma

**Lemma 2.** Any union-closed family of 33 distinct sets containing $\varnothing$, of normalized rank six or seven and maximum degree 17, has two distinct degree-17 occurrence columns with **co-degree at most nine**.

**Reduction to 16 cases.** Assume otherwise; normalize the family and choose a degree-17 point $x$. Then $H_{-x}$ has 16 members with nonempty union and thus has maximum frequency $b\ge8$ by [the through-64 proof](https://doi.org/10.5281/zenodo.24869125). Promote a point attaining $b$ to a locally maximal point $y$ of $H$. Its degree on $H_{-x}$ remains $b$ by maximality of the frequency there. The degree of $y$ in $H$ is at most 16: if it were 17 then $x,y$ would have co-degree at most $17-b\le9$, contrary to assumption. The staircase bound [Lemma 2.3(a)](https://doi.org/10.5281/zenodo.24386036) for the two maximal points gives their local co-degree $j\ge d-1$ at rank $d$. Therefore $d-1\le j\le16-b$, and the layer sizes (neither, $x$ only, $y$ only, both) are $(16-b,17-j,b,j)$.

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

**Certification.** The generator stage8_rank.py in the certificate and source archives, run with `--coupled --exact-b` at both ranks, emitted these 16 CNFs. All 16 were regenerated byte for byte. Kissat produced DRAT proofs; `drat-trim` accepted them and produced textual LRATs, and a separate C checker accepted those against the original CNFs. No unchecked timeout or solver exit status is used. See verification and exact replay in the certificate and source archives. This proves Lemma 2. The proof from legitimate families to CNFs is the mathematical argument above, not a consequence of the certificate checker.

### Conclusion and scope

The transferred overlap property of $H$ contradicts Lemma 2. Thus no 65-member counterexample exists. A hypothetical 66-member counterexample has all degrees at most 32. Deleting an inclusion-minimal member preserves union closure, leaves 65 distinct members with nonempty union, and cannot increase any degree. This contradicts the 65-member result. Together with [the through-64 proof](https://doi.org/10.5281/zenodo.24869125), this proves the stated theorem.

The PDF includes the written size-65 reduction and the full through-64 proof. Independent AI review covered both. The certificate archive replays all 24 local LRATs.

## Verification

Machine-reviewed only. Independent AI review and exact certificate replay support the computer-assisted written proof. Human expert review and end-to-end Lean verification remain outstanding. The proof uses written reductions and imported results. The general conjecture remains open. See [the replay instructions](REPLAY.md).

## References

- [Yancheng Jason Peng, Frankl’s union-closed sets conjecture for families of at most 62 sets (2026)](https://doi.org/10.5281/zenodo.24386036)
- [Jean-Claude Renaud, Is the union-closed sets conjecture the best possible? (1991)](https://doi.org/10.1017/S1446788700034236)
- [Bojan Vučković and Miodrag Živković, The 12-element case of Frankl’s conjecture (2017)](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf)
- [Henning Bruhn and Oliver Schaudt, The journey of the union-closed sets conjecture (2013 preprint)](https://arxiv.org/abs/1309.3297v2)
- [Ian Roberts and Jamie Simpson, A note on the union-closed sets conjecture (2010)](https://ajc.maths.uq.edu.au/pdf/47/ajc_v47_p265.pdf)
- [Deep Bhattacharjee and Ushashi Bhattacharya, Attaining the entropy limit for union-closed families (2026)](https://doi.org/10.5281/zenodo.23645724)
- [Tomás Correia, through-64 project edition (2026)](https://doi.org/10.5281/zenodo.24869125)

## Credits and license

OpenAI Responses API (GPT-6.2 Sol, high reasoning) assisted the mathematical reductions, code, checks, exposition and independent review. OpenAI Codex prepared the release. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
