# Frankl’s union-closed sets conjecture for families of at most 64 sets (computer-assisted)

## Result

Every union-closed family of at most 64 distinct finite sets with nonempty union has an element occurring in at least half its members.

## Source and scope

Frankl’s union-closed sets conjecture, posed by Péter Frankl in 1979. The proof extends the unrestricted family-size bound from 62 to 64. The first unproved size is 65. The general conjecture remains open.

## Proof

### Exact inherited reduction

We use the following already documented internal statement, whose proof is the combination of [the two-triple reduction](https://github.com/Toolbloxindex/solved-problems/blob/main/research/frankl-union-closed-families-at-most-64/RESULT-63-REDUCTION.md), [the third-avoider reduction](https://github.com/Toolbloxindex/solved-problems/blob/main/research/frankl-union-closed-families-at-most-64/RESULT-63-SHADOW.md), and [the cap-17 exclusion](https://github.com/Toolbloxindex/solved-problems/blob/main/research/frankl-union-closed-families-at-most-64/RESULT-63-CAP17.md), all dated December 5, 2026. Since Peng excludes all smaller counterexamples, normalize a putative 63-member counterexample by replacing a minimal member by $\varnothing$ if needed, discarding unused points, and identifying identical occurrence columns. The resulting family has rank 13 and maximum degree 31. For any point $t$ of degree 31 write $\mathcal F_{-t}$ for its avoiding family. Choose $t$ maximizing $\Delta(\mathcal F_{-t})$ and a full maximal point $p$ attaining that maximum in the avoiding family (maximal here and below means maximal by inclusion of occurrence columns). The reduction proves

$$\Delta(\mathcal F_{-t})=18,\qquad \deg_{\mathcal F}(p)=31,\qquad |\mathcal F[t]\cap\mathcal F[p]|=13.$$

In particular every degree-31 point has avoiding maximum at most 18. All full maximal points have avoiding maximum at most $31-13+1=19$ by [Lemma 2.3(b)](https://doi.org/10.5281/zenodo.24386036). The four $t,p$ layers (neither, only $t$, only $p$, both) have sizes $(14,18,18,13)$. The staircase consists of the full union $U$ and the 13 distinct avoiding tops $A_x=\bigcup\mathcal F_{-x}$; each full maximal point occurs in all staircase members except its own avoiding top [Lemma 2.3(a)](https://doi.org/10.5281/zenodo.24386036). Thus the full 11 layer consists of 12 staircase members and one other member $E$.

### 3. An obstruction with one exceptional coordinate

**Lemma 2 (two fibres under cap four).** A union-closed family $L$ of at least twelve distinct finite sets cannot have all but at most one of its occurring coordinates of degree at most four.

**Proof.** By [§4 table, column 11](https://doi.org/10.1017/S1446788700034236), a family of twelve members allowing $\varnothing$ has a point in at least seven; the same lower bound holds for any larger family by deleting inclusion-minimal members until twelve remain. For the twelve-member statement one can first discard the empty set if present and then delete minimal members to obtain eleven nonempty sets, as counted in Renaud’s table. The point of degree at least seven must be the exceptional coordinate, say $u$.

Split $L$ on $u$ and erase $u$ from the present fibre. Denote the projected present and absent fibres by $L_1$ and $L_0$. Each is union-closed, and the union of a member of $L_0$ and a member of $L_1$ lies in $L_1$. Since $|L_1|\ge7$, adjoining $\varnothing$ to $L_1$ if absent leaves a family $K$ of at least seven members with cap four. It has size seven or eight by [Theorem 1.1](https://doi.org/10.5281/zenodo.24386036) (if necessary first delete minimal members down to nine) and maximum degree four by the same theorem. Normalize $K$ by taking one representative for each distinct nonempty column. Its rank is at most three by [Lemma 2.3(c)](https://doi.org/10.5281/zenodo.24386036): for a degree-four point its avoiding family has three or four members and maximum degree at least two, so $d-1+2\le4$. Its rank is at least three since it has at least seven members.

Consequently the normalized $L_1$ consists of seven or eight masks in a three-cube; it is still union-closed, contains the full mask, and all its columns have cap four. If it omits one mask, that mask is empty or a singleton: a mask with at least two points is the union of two distinct proper submasks, both of which would be present if it were the only omission. So at most one distinct nonempty column on $L_1$ has degree below four.

A column of degree four on $L_1$ is absent on $L_0$ by the cap in $L$. A column empty on $L_1$ is also empty on $L_0$, by the mixed union property. If two columns agree on $L_1$, then there is an $L_1$ member missing both (there are at least seven rows, and the columns have at most four hits). A row of $L_0$ distinguishing the pair would, by union with that member, give a distinguishing row in $L_1$. Thus such columns agree on $L_0$ too. All $L_0$ rows can therefore vary only on a single equivalence class of columns, so $|L_0|\le2$. This gives $|L|\le8+2$, a contradiction. ∎

### 4. The final 63-member exclusion

Take the union-closed full 00 layer of size 14. By [§4 table, column 13](https://doi.org/10.1017/S1446788700034236) it has a point of degree at least eight. Promoting that point under inclusion of full columns does not lower this degree. Call the resulting full maximal point $v$; it is not $t$ or $p$. Set $H=\mathcal F_{-v}$ and let $g,r,s,e$ be its layer sizes, interchanging $t,p$ to arrange $r\le s$. Then $g\le6$ and $|H|\ge32$. The top $A_v$ contains both tags; among the full staircase, it is the only member in $H$. Hence $e=1$ if $v\in E$, and $e=2$ otherwise.

**First, $e\ne1$.** If $e=1$, then $r+s\ge25$ and $s\le18$ by the cap 19, since the tag of the large private layer is also in $A_v$. Thus $s\ge13$ and $r\ge7$. Every cross-union of a member of the smaller private layer $R$ with a member of the larger layer $S$ is $A_v$. A coordinate varying on $R$ must be present on all of $S$ (join any row of $R$ missing it with an arbitrary $S$ row), as well as in $A_v$. Projecting $R$ onto its varying coordinates preserves its distinct rows and union-closure. By [Theorem 1.1](https://doi.org/10.5281/zenodo.24386036), there is such a coordinate with degree at least $\lceil r/2\rceil$ on $R$. It has degree at least $s+1+\lceil r/2\rceil\ge20$ in $H$, using $r+s\ge25$ and $s\ge13$. This contradicts cap 19.

**The coatom has just one hole.** Assume now $e=2$. Define $C=18$ if $\deg_{\mathcal F}(v)=31$ and $C=19$ otherwise. The exact inherited reduction gives cap $C$ for $H$ in either case. We have $r+s\ge C+6$: in the first case $|H|=32$, and in the second $|H|\ge33$, while $g\le6$ and $e=2$. Also $s\le C-2$ because the tag of its layer belongs to both 11 members. These bounds give $r\ge8$ and show both private layers are nonempty. Project $H$ onto distinct nonempty columns, keeping the two tags (distinct by the private counts); closure, cardinalities and column degrees are preserved. We use $E$ and $A_v$ also for their images. Each column missing from $E$ has a distinct proper avoiding top of the projected family above or equal to $E$, by the staircase lemma. Such a member has both tags, and the only proper 11 member is $E$ itself. Thus there is exactly one missing column, say $u$; at least one is missing since $E\ne A_v$.

**Both private layers must be large and balanced.** Every nonhole coordinate $i$ varying on $R$ occurs in both 11 members, so all of $S$ must contain it: a row of $R$ missing $i$ would otherwise give a cross-union missing $i$. In particular its degree on $R$ is at most $C-s-2$. Set $a=s-(C-6)$; $0\le a\le4$ since $s\ge\lceil(C+6)/2\rceil=C-6$ for $C\in\{18,19\}$. We have $r\ge12-a$. Projecting $R$ onto its nonhole varying coordinates (forgetting its constants and the one hole) collapses each fibre by a factor of at most two. The projected family has at least $\lceil(12-a)/2\rceil$ members, is union-closed, and still has cap at most $4-a$. For $a=1,2,3,4$ the minimum sizes are respectively $6,5,5,4$; the corresponding lower bounds on a frequency are $4,3,3,2$. Here we use $g(6)=4$ from [Theorem 1.2](https://doi.org/10.5281/zenodo.24386036) and majority from [Theorem 1.1](https://doi.org/10.5281/zenodo.24386036), passing down to the stated sizes by minimal-member deletion if necessary. Each lower bound exceeds $4-a$.

It follows that $a=0$, so $r\ge12$ and every nonhole varying coordinate on $R$ has degree at most four on $R$. Project $R$ onto all its varying coordinates, retaining the hole if it varies. This is still a union-closed family of $r$ distinct sets. Its only possible exception to cap four is the hole, contrary to Lemma 2. This rules out a 63-member counterexample.

For 64 members, a counterexample would have cap 31. Delete one inclusion-minimal member; the family remains union-closed, retains 63 distinct members, and has cap at most 31, which has just been ruled out. Peng handles at most 62. This proves Theorem 1. ∎

The PDF contains the full rank reduction and the cap-17 proof. Seven local CNFs were regenerated and checked against textual LRAT certificates. The independent review also replayed Peng’s 77 binary LRATs. See the certificate archive and replay instructions above.

## Verification

Machine-reviewed only. Independent AI review and exact certificate replay support the computer-assisted written proof. The written reductions have not been checked by a human expert or verified in Lean. The general conjecture remains open. See [the replay instructions](REPLAY.md).

## References

- [Yancheng Jason Peng, Frankl’s union-closed sets conjecture for families of at most 62 sets (2026)](https://doi.org/10.5281/zenodo.24386036)
- [Jean-Claude Renaud, Is the union-closed sets conjecture the best possible? (1991)](https://doi.org/10.1017/S1446788700034236)
- [Bojan Vučković and Miodrag Živković, The 12-element case of Frankl’s conjecture (2017)](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf)
- [Henning Bruhn and Oliver Schaudt, The journey of the union-closed sets conjecture (2013)](https://arxiv.org/abs/1309.3297v2)

## Credits and license

OpenAI Responses API (GPT-6.2 Sol, high reasoning) assisted the mathematical reductions, code, checks, exposition and independent review. OpenAI Codex prepared the release. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
