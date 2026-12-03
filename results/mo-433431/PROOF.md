# Integer doubling is injective with image the kernel of reduction modulo 2, and doubling modulo 2 is noninjective

## Source and exact scope

Mohammad Farajzadeh-Tehrani asks whether the Künneth decomposition for $X\times Y$, with $X$ arbitrary, can be proved by induction on a finite open cover of $Y$ whose nonempty finite intersections are contractible. The proposed argument tensors a Mayer–Vietoris long exact sequence with the cohomology of $X$ and then applies the five lemma. The problem asks how to repair the possible loss of exactness under tensoring. [MathOverflow problem 433431](https://mathoverflow.net/questions/433431)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

Doubling distinguishes any two distinct integers. The integers that reduce to zero modulo $2$ are exactly the even integers. For residue classes modulo $2$, the distinct classes of $0$ and $1$ have the same double. The checked theorem is confined to these arithmetic facts.

This supporting result illustrates the loss of injectivity raised in the source problem. Under the identification $\mathbb Z\otimes_{\mathbb Z}(\mathbb Z/2\mathbb Z)\cong\mathbb Z/2\mathbb Z$, tensoring integer doubling with $\mathbb Z/2\mathbb Z$ gives doubling modulo $2$.

**Theorem.** The map $\mathbb Z\to\mathbb Z$ given by $x\mapsto 2x$ is injective. Write $R=\mathbb Z/2\mathbb Z$ and $\bar x$ for the residue class of $x\in\mathbb Z$. For every $x\in\mathbb Z$, $\bar x=0$ in $R$ if and only if $x=2y$ for some $y\in\mathbb Z$. The map $R\to R$ given by $u\mapsto 2u$ is noninjective.

## Proof

Take $a,b\in\mathbb Z$ and suppose $2a=2b$. Subtraction gives $2(a-b)=0$. If $a-b>0$, then $2(a-b)>0$, and if $a-b<0$, then $2(a-b)<0$. Thus $a-b=0$ and $a=b$. This is the linear integer arithmetic used for injectivity.

Fix $x\in\mathbb Z$. The imported Mathlib result `ZMod.intCast_zmod_eq_zero_iff_dvd` says that the canonical image of an integer in the ring of residue classes modulo $n$ is zero exactly when $n$ divides that integer. Applying it with modulus $n=2$ and integer $x$ gives $\bar x=0$ if and only if $2\mid x$. By the definition of integer divisibility, $2\mid x$ means that $x=2y$ for some $y\in\mathbb Z$. Thus the integers in the image of doubling are exactly the kernel of reduction modulo $2$.

In the two-element ring $R$, the residues $\bar 0$ and $\bar 1$ are distinct because $1$ is odd. Lean uses `decide` to verify the single equality $\bar 2\cdot\bar 0=\bar 2\cdot\bar 1$ in $R$. Both products are $\bar 0$, since $\bar 2=\bar 0$. Injectivity would force $\bar 0=\bar 1$ from the equality of the products, so doubling in $R$ is noninjective.

## Lean statements

- `OMA.S_mo_433431.main` states the conjunction of injectivity of integer doubling, the characterization of the kernel of reduction modulo $2$, and noninjectivity of doubling in the residue ring. [Lean statement](statement.lean)
- `OMA.solution` proves that same conjunction. It uses linear integer arithmetic, Mathlib’s divisibility criterion for reduction, and the collision of the two residue classes under doubling. [Lean proof](proof.lean)
