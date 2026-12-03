# A counterexample to building every trivial cofibration by horn attachments

## Source and exact scope

The 2014 MathOverflow problem asks whether every trivial cofibration in the Quillen model structure on simplicial sets is a transfinite composition of pushouts of the usual horn inclusions $\Lambda_i^m\hookrightarrow\Delta^m$, with $m\ge1$. At each successor stage one horn is attached, and limit stages and the final object are colimits. A trivial cofibration is a map having the left lifting property against Kan fibrations. [MathOverflow 188003](https://mathoverflow.net/questions/188003)

**Counterexample.** The inclusion $v:\Delta^0\to D$ of the vertex of the simplicial dunce cap $D$ is a trivial cofibration and is not a transfinite composition of such pushouts. Here $D$ is the quotient of $\Delta^2$ identifying its three oriented edges by the order-preserving edge parametrizations.

## Proof

### Lifting the triangle

Use $d_j$ for face maps and $s_0$ for the first degeneracy. A map out of $D$ is determined by the image of its triangle, whose three faces must agree, by the quotient definition. Given a lifting square for $v$ against a Kan fibration $p:E\to B$, write $a$ for the vertex in $E$, $t$ for the triangle in $B$ and $e$ for its common edge. The commutative square gives $p(a)=d_0e$.

1. Fill the $1$-dimensional horn over $e$ with $d_0b=a$ to obtain $b$ with $p(b)=e$.
2. Fill the horn over $t$ with $d_1U=d_2U=b$. The common overlap of the two prescribed faces is $d_1b$ on both sides. Put $x=d_0U$. Then $p(x)=e$ and $d_0x=d_0d_1U=d_0b=a$.
3. Fill the horn over $s_0e$ with $d_0V=x$ and $d_1V=b$. Both prescribed faces map to $e$, and their overlap agrees since $d_0x=d_0b$.
4. Fill the horn over $s_0t$ with $d_1T=U$, $d_2T=V$, $d_3T=V$. These faces map to $t,s_0e,s_0e$, respectively, by the identities for faces of $s_0t$. The overlaps for face pairs $(1,2)$ and $(1,3)$ give the identities $d_1U=d_1V=b$ and $d_2U=d_1V=b$. For $(2,3)$ the overlap is $d_2V$ on both sides.

Now $w=d_0T$ maps to $d_0s_0t=t$. For each $j=0,1,2$, the identity $d_jd_0T=d_0d_{j+1}T$ shows that $d_jw=x$. Thus $w$ descends to a map $D\to E$ agreeing with $a$ because $d_0x=a$. Its composite with $p$ agrees with the prescribed map on the triangle, so the two maps from $D$ are equal. This proves the lifting property. Lean checked the finite face-index cases for the prescribed horns and the overlap pairs used above.

### The first attachment cannot embed into $D$

A simplex of $D$ in degree $m$ is represented by an order-preserving map $[m]\to[2]$. For any two positions, equality of their values is independent of the representative. Indeed, a generating identification replaces one order-preserving edge inclusion by another on a common map to $[1]$, and both edge inclusions are injective. The constant maps all represent the same simplex from the vertex, whereas the inclusion of an edge has unequal values and hence does not represent that simplex. In particular $v$ is not an isomorphism.

Suppose all faces of a simplex except face $i$ are constant in $D$. Take two distinct positions $r,s$ of its representative outside $i$. The included face omitting $s$ shows that the values at $r$ and $i$ are equal. The included face omitting $r$ shows that the values at $i$ and $s$ are equal. Thus all positions outside $i$ have the same value, and face $i$ is constant as well. If it has only one position, this is automatic.

A pushout of a horn inclusion is injective on its old simplices in every degree, since pushouts of simplicial sets are formed degreewise and the horn inclusion is injective. At a limit the colimit of the resulting chain of injections still contains each stage injectively. Therefore, if the proposed composition for $v$ existed, the first successor stage would inject into $D$. There has to be such a stage because a chain consisting only of its initial stage gives an isomorphism.

At the first stage, all the included faces of the new $m$-simplex come from $\Delta^0$. In $D$ they are therefore constant, and the argument above forces its omitted face to be constant too. But the omitted face in the pushout is distinct from the old simplex in degree $m-1$: its representing face inclusion is outside the horn, and only elements of the horn are identified with old simplices by the set pushout. This contradicts injectivity into $D$.

## Lean statements

`OMA.S_mo_188003.main` states the proposed description of trivial cofibrations. In `OMA.Mo188003`, `dunce` and `vertex` give the example, `vertex_anodyne` proves the lifting property, and `missing_face_base`, `no_first_horn` and `vertex_not_cell` give the obstruction. `OMA.disproof` refutes `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-188003/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-188003/proof.lean)
