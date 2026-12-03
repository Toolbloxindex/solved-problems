# A closed subset of Cantor space that is pre-pointable but not pointable

## Source and exact scope

The [2019 MathOverflow problem](https://mathoverflow.net/questions/336034) asks whether pre-pointability and pointability differ for closed subsets of Cantor space. A binary tree is a set of finite binary strings closed under taking prefixes, and its branches are the infinite binary sequences all of whose prefixes lie in the tree. A set of branches is pointable if it has a representing tree whose membership every branch computes using that branch as an oracle. It is pre-pointable if each branch computes membership in some representing tree, which may depend on the branch. Both definitions permit dead ends in the trees.

**Theorem.** There exists a closed subset of $\{0,1\}^{\mathbb N}$ that is pre-pointable and is not pointable.

## Proof outline

The complete argument is in the checked Lean proof. It develops the oracle computation and compactness steps separately from the topological construction of the example.

### Binary names and trees

For each coordinate of a sequence $\alpha\in[0,1]^{\mathbb N}$, enumerate probes with endpoints $a/d,(a+1)/d$ for nonnegative integers $a$ and positive integers $d$. A bit zero at the probe is legal if the coordinate is at most the upper endpoint, and a bit one is legal if the coordinate is at least the lower endpoint. This leaves an overlap, so every probe has a legal answer and the set of names is nonempty. The name space is closed as an intersection of single-coordinate clopen constraints.

If a bit is illegal, a probe of the same coordinate with both rational endpoints strictly between the coordinate and the violated bound supplies a refutation. All names give the same forced answer to that stronger probe. From a given name, using finite position tests and these refutations, enumerate forbidden finite prefixes. The checked decidable tree rejects a string when a forbidden prefix has appeared within the bounded search for that string's length. This preserves prefix closure and excludes each illegal infinite sequence at some sufficiently long prefix. Conversely no legal name has a forbidden prefix. Hence each name computes a membership oracle for a tree with exactly the same branch space.

In the other direction, a membership oracle for any tree with those branches computes some name. For each probe, one searches on whole finite levels for bounded observations certifying the same legal answer on every surviving string. A stronger probe has a forced answer on all actual branches; finiteness of binary branching lets one pass to a sufficiently deep level also excluding the dead ends with conflicting observations. The search therefore terminates, and any answer it returns is legal because the branch set is nonempty. If the tree were pointed, the name computed from it would be computable from every name. It remains to construct coordinates with no such least name.

### Simultaneously defeating all programs

Use the compact cube $[0,1]^{\mathbb N}$. A robust name satisfies the strict versions of the legality inequalities. For fixed coordinates its space is nonempty and compact, by the overlap and the independent bit constraints. A specified terminating oracle computation reads only finitely many bits. The condition that some robust name with a given finite prefix yields a given output on one input is therefore open in the cube: the finite set of strict coordinate inequalities stays true in a neighborhood.

Suppose a name were computable from every name of a fixed point of the cube. On the compact space of robust names the closures of the sets of oracles computing it by the respective programs cover that space. By Baire's theorem, one program agrees on a dense subset of some nonempty prefix cylinder. For each input it must have an observation giving the name's bit in that cylinder, and cannot have an observation giving the opposite bit there. A terminating opposite observation would persist on an open subcylinder, contrary to density.

Index all pairs of program and prefix by $e$. For pair $e$, use its observation on the probe for coordinate $e$ with endpoints $1/3,2/3$. Let $w_{e,0},w_{e,1}$ be continuous nonnegative functions positive exactly on the respective open observation sets, obtained by distance to their complements, or by the constant one if an observation set is the whole cube. For the $e$th coordinate $x_e$ define the continuous function
$$
g_e(x)=(3/4-x_e)_+w_{e,0}(x)-(x_e-1/4)_+w_{e,1}(x)
       +(1/4-x_e)_+-(x_e-3/4)_+,
\qquad z_+=\max(z,0).
$$
It is positive on the face $x_e=0$ and negative on the face $x_e=1$. The formal proof obtains a common zero of all $g_e$: for finitely many coordinates, set the other coordinates to zero and apply Brouwer's theorem to $x_e\mapsto\max(0,\min(1,x_e+g_e(x)))$. The strict face signs force the fixed point to be interior in the selected coordinates and to satisfy the equations there. Compactness then applies to their closed zero sets.

At a common zero, the program and prefix supplied by the Baire argument are impossible. If the uniquely observed legal bit is zero, $x_e\le2/3$, so the positive term with $w_{e,0}$ is strictly positive, the $w_{e,1}$ term vanishes, and the negative boundary term vanishes. For a uniquely observed legal one, $x_e\ge1/3$ and the signs reverse. Lean checks the rational endpoint and sign inequalities in both cases. This contradicts $g_e(x)=0$, so no name is computable from every name. Applying the tree arguments gives the required closed set.

## Lean statements

OMA.S_mo_336034.main states the existence of a closed pre-pointable set with no pointed representing tree. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-336034/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-336034/proof.lean)
