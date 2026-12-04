# The bracket identity forces the lower bracket to vanish if the codegeneracy preserves brackets

## Source and exact scope

In MathOverflow problem 335201, FKranhold considers a cosimplicial $R$-module with a Lie bracket on each $A_n$ and asks whether the following relation is familiar.

$$
[s_i x,y]_n
= s_i([x,d_i y]_{n+1}) + s_i([x,d_{i+1}y]_{n+1})
$$

Here $x\in A_{n+1}$, $y\in A_n$, $s_i$ is a codegeneracy and $d_i,d_{i+1}$ are the two adjacent cofaces. [MathOverflow problem 335201](https://mathoverflow.net/questions/335201)

The statement submitted by @Genbox is recorded in upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. The Lean proof credits @Toolbloxindex.

This supporting result concerns bracket preservation at a single pair of adjacent degrees. It applies to arbitrary binary operations when the lower type is an additive group. If each coface is a section of the codegeneracy, the codegeneracy preserves the operations and the displayed identity holds for all inputs, then the lower operation always returns zero. Thus in the source setting, a nonzero bracket at the lower degree obstructs bracket preservation by that codegeneracy.

**Theorem.** Let $A$ be a possibly noncommutative additive group and $B$ any type. Let $s\colon B\to A$ and $d_0,d_1\colon A\to B$ be arbitrary maps, and let $b_A\colon A\times A\to A$ and $b_B\colon B\times B\to B$ be arbitrary binary operations. Assume the following.

- $s(d_0(y))=y$ and $s(d_1(y))=y$ for every $y\in A$.
- $s(b_B(x,z))=b_A(s(x),s(z))$ for every $x,z\in B$.
- For every $x\in B$ and $y\in A$,

  $$
  b_A(s(x),y)=s(b_B(x,d_0(y)))+s(b_B(x,d_1(y))).
  $$

Then $b_A(a,b)=0$ for every $a,b\in A$.

## Proof

Fix $a,b\in A$. Apply the assumed identity with $x=d_0(a)$ and $y=b$. Because $s(d_0(a))=a$, its left side is $b_A(a,b)$. By operation preservation the two terms on the right, indexed by $j=0,1$, take the form

$$
s(b_B(d_0(a),d_j(b)))
= b_A(s(d_0(a)),s(d_j(b)))
= b_A(a,b).
$$

The last equality uses the section identity for $d_0$ at $a$ and the section identity for $d_j$ at $b$. Thus, writing $u=b_A(a,b)$, we have $u=u+u$.

Reversing the equality and using $u+0=u$ gives $u+u=u+0$. Addition in a group is left cancellative, so cancellation of the common left summand $u$ gives $u=0$. Since $a$ and $b$ were arbitrary, this proves the conclusion.

## Lean statements

- `OMA.S_mo_335201.main` states the vanishing theorem with the two section identities, operation preservation, and the bracket identity as hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves that statement by substituting the section lift of the first input, rewriting by the hypotheses, and applying left cancellation. [Lean proof](proof.lean)
