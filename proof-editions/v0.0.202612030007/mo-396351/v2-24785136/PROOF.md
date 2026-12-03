# A three-valued counterexample to the equivalence of finite rule and identity bases

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/396351) (2021).

**Counterexample.** There is an algebra on three truth values whose designated-value consequence relation is finitely based, although its identities have no finite basis. The designated value is $1$. Rules are applied by substitution, and an identity basis must entail the identities in all nonempty algebras with the same operations.

## Proof

### The algebra and its two rules

Take two ternary operations, one for each parity bit $b\in\{0,1\}$. The operation $T_b$ returns $2$ if all inputs are nonzero and the number equal to $1$ has parity $b$. It returns $0$ otherwise. A compound formula never has value $1$, so each of the two rules $T_b(x,y,z)\vdash w$ is valid and any set of premises with a compound formula implies everything. For premises consisting of variables, only those variables follow: other variables can be assigned a nondesignated value while all premises are assigned $1$, and compound conclusions always have nondesignated value. The two rules are sound under substitution and give exactly these consequences, so they form a basis.

### Finite-variable tests for identities

For an integer $m\ge3$, form a circular ladder with two rows of $m$ vertices, one edge joining the rows in each column, and horizontal edges around each row. Place a required parity at each vertex, odd at one vertex and even at the others. The parity equations on edge bits cannot all hold, since their sum counts each edge twice and the one odd vertex once.

Construct a test algebra with elements $0,2$ and one formal label for each edge. Under any assignment of bits to edges, a label is interpreted as $2$ for bit zero and $1$ for bit one, with $0,2$ interpreted literally. On a triple, the test operation for parity $b$ returns $2$ if none of its inputs is zero and every bit assignment satisfying the vertex equations whose three incident edge labels all occur among the inputs makes $T_b$ return $2$. Otherwise it returns $0$. Thus the operation uses the information on at most three edge labels.

The local extension fact used here is that a set of vertex equations missing an entire column can be solved with at most three prescribed edge bits, if equations supported entirely on those prescribed edges already hold. For a remaining nonempty set of vertices, either it is a singleton or its cut contains at least four edges. To see the cut bound, if both rows meet the set, each row has at least two horizontal boundary edges because of the missing column. If only one row meets it, the two horizontal boundary edges and at least two vertical edges suffice unless it is a singleton. Thus one can remove a vertex with a free boundary edge, solve the remaining equations by induction and then choose that edge to solve the removed equation. The edge has only one endpoint among the remaining vertices before removal, so choosing its bit affects none of the equations already solved. For a singleton the same argument applies unless all its edges are already fixed.

Now consider two terms using fewer than $m$ variables, and a valuation into the test algebra. Collect all its edge labels on those variables. At least one vertical edge is absent from the collected labels, since there are $m$ vertical edges. The two vertices in its column each have a missing incident label, so the vertex equations with all labels present miss that whole column. Under every bit assignment solving those equations, any nonzero test value of either term agrees with its interpretation in the three-element algebra, by induction on the term. A zero test value can be realized by some such assignment. In the induction, a zero child makes its parent zero. If all children are nonzero but the test fails, take a witnessing bit assignment on the at most three input labels and extend it using the local extension fact. Distinct nonzero values are separated by prescribing one or two bits, again using that extension fact. Hence any identity in fewer than $m$ variables valid in the three-element algebra is valid in this test algebra.

### A longer identity fails the test

Give each edge its own variable. At each vertex form the ternary term asserting the required parity on its star. Combine all these terms using $T_0(p,p,q)$, which acts as conjunction on $0$ and $2$. The resulting term $U$ is always zero in the three-element algebra, since meeting every vertex equation is impossible. Thus $U=T_1(U,U,U)$ is an identity there. In the test algebra under the edge-label valuation, each vertex term is $2$ because the three inputs supply all of its incident labels. Hence $U=2$ while $T_1(U,U,U)=0$. Any finite identity basis would use a bounded number of variables. Choosing $m$ larger than that bound gives a test algebra satisfying the proposed basis but failing the displayed identity. This proves that no finite identity basis exists.

## Lean statements

- `OMA.S_mo_396351.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-396351/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-396351/proof.lean).
