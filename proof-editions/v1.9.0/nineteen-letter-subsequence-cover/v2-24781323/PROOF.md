# Only the full 19-letter word covers all of its positions by subsequences

## Source and exact scope

In their 2025 paper on subsequence covers, Charalampopoulos, Pissis, Radoszewski, Rytter, Waleń and Zuba establish computationally that $S=\mathrm{abacadbabdcabcbadac}$ is primitive for this covering operation and ask for a short paper proof. The checked result is for this particular word. The argument below uses the same positional reductions as the checked proof and resolves the remaining cases by hand. An occurrence of a candidate word $W$ is a strictly increasing map of its positions into those of $S$ that preserves the letters. Each source position may use a different occurrence of the same $W$. [Source, Definition 1.1 and Fact 3.4](https://arxiv.org/html/2509.05827v1) · [Published paper](https://doi.org/10.1016/j.tcs.2025.115216)

**Theorem.** If for every position $i$ of $S$ there is an occurrence of $W$ whose image contains $i$, then $W=S$.

## Proof

Use positions $1$ through $19$. Write $S=A\,d\,B\,d\,C\,d\,D$, where $A=\mathrm{abaca}$, $B=\mathrm{bab}$, $C=\mathrm{cabcba}$ and $D=\mathrm{ac}$. The three letters $d$ are at positions $6,10,17$. To cover a marked position, splitting $W$ at the letter mapped there makes its preceding part a subsequence of the source strictly before the mark, and its following part a subsequence of the source strictly after the mark.

The word $W$ contains at least one $d$ and at most three. Write $P$ for the part of $W$ preceding its first $d$. An occurrence hitting position $6$ shows $P$ is a subsequence of $A$. Position $1$ forces $W$ to start with $a$. The letters at positions $2$ and $4$ are before any source $d$, so their occurrences force $b$ and $c$ in $P$. The part of $W$ after its last $d$ is a subsequence of $D$, using an occurrence hitting position $17$. Position $19$ forces the last letter to be $c$, and an occurrence hitting position $18$ must therefore use its $a$ as the second-last letter. So the part after the last $d$ is exactly $D$.

Consider an occurrence hitting the $d$ at position $10$. If $W$ uses an earlier $d$ in this occurrence, it must be position $6$, with the intervening part a subsequence of $B$. If it uses a later one, it must be position $17$, with intervening part a subsequence of $C$. Thus every possible cover is one of
$$
P\,d\,D,\qquad P\,d\,Q\,d\,D,\qquad P\,d\,Q\,d\,T\,d\,D,
$$
where in the middle form $Q$ is a subsequence of $B$ or $C$, and in the last form $Q$ and $T$ are subsequences of $B$ and $C$ respectively.

### Excluding words with fewer than three copies of $d$

Every $b$ in $P$ is followed by $c$, since $P$ is a subsequence of $A$ containing both letters and $A$ has just one of each. The $b$ at position $15$ cannot be supplied by $P$: the next $d$ is at $17$, and there is no intervening $c$. It cannot be supplied by $D=\mathrm{ac}$ either. This rules out the one-$d$ form.

For the two-$d$ form, an occurrence hitting position $7$ must use the first letter of $Q$ there. Using the $b$ of $P$ would place its following $c$ at position $11$ or later, leaving only one source $d$ for the two required. Using $Q$ instead forces the first $d$ to be at $6$, with no room for any letter of $Q$ before position $7$. Thus $Q$ starts with $b$.

Position $11$ likewise cannot be supplied by $P$, since only one $d$ follows it. Using the $c$ of $D$ at $11$ would require an $a$ between the second $d$ and $11$, and the second $d$ would have to be at $10$. Therefore $Q$ contains $c$. Because $Q$ is a subsequence of $B$ or $C$ and starts with $b$, it must be a subsequence of $\mathrm{bcba}$, the suffix of $C$ starting at its first $b$.

Position $12$ cannot be supplied by $P$ for the same count of remaining $d$’s. Using the $a$ of $D$ there would require the first and second $d$’s at $6$ and $10$, forcing $Q$ inside $B$, which contains no $c$. Thus $Q$ contains $a$ and must be $\mathrm{bca}$ or $\mathrm{bcba}$. The latter cannot hit the $a$ at $12$, since its $c$ could occur no earlier than $11$ after the first $d$, leaving no room for the second $b$ before $12$. With $Q=\mathrm{bca}$, position $15$ still cannot be covered. As before it cannot be supplied by $P$ or $D$, and using the first letter of $Q$ at $15$ leaves no $c$ before the last $d$ at $17$.

### The three-$d$ case

Every occurrence uses all three source $d$’s in order. Each block of the candidate must therefore cover its source block, with the same marked-position condition restricted to that block. In $A=\mathrm{abaca}$ the unique $b$ and $c$ fix their positions in every occurrence. To hit all three $a$ positions, the candidate needs an $a$ before the $b$, between the $b$ and $c$, and after the $c$. Thus $P=A$. In $B=\mathrm{bab}$ the unique $a$ similarly forces a $b$ on each side, so $Q=B$.

In $C=\mathrm{cabcba}$ use positions local to the block. The first and last positions force initial $c$ and final $a$. Hitting position $2$ forces $a$ as the second letter, and hitting position $3$ then forces $b$ as the third. Position $4$ cannot be hit by the first $c$, since the remaining source suffix $\mathrm{ba}$ cannot supply the subsequent $a$ followed by $b$. It must be hit by a second $c$, which is forced to be the fourth letter because its prefix $\mathrm{cab}$ already fills the first three positions. Position $5$ cannot be hit by the first $b$, since a second $c$ must follow that $b$. Thus a second $b$ is required, and the final $a$ gives $T=C$. The fourth block is already $D$, so $W=S$.

### Finite checks in Lean

The checked proof enumerates the subsequences $P$ of $A$ starting with $a$ and containing $b$ and $c$, and for the two-$d$ case the subsequences $Q$ of $B$ or $C$. At each source position it tests whether some split of the candidate at the marked letter has its two pieces subsequences of the source strictly before and after the mark. Lean checks that no one- or two-$d$ candidate passes at every mark, and that among the subsequences of $A$, $B$ and $C$ only each full block passes on its own block.

## Lean statements

`WordSPrimitivityReplay.CoversByIndices` defines covering by position maps and `WordSPrimitivityReplay.exact_claim` states that every cover equals the source word. `WordSPrimitivity.s_primitive` is the underlying theorem. Its proof uses `coverDecomposition` for the reduction and `primitive_of_checked` for the individual block checks. [Checked statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.9.0/results/nineteen-letter-subsequence-cover/Replay.lean) · [Proof and finite checks](https://github.com/Toolbloxindex/solved-problems/blob/v1.9.0/results/nineteen-letter-subsequence-cover/WordSPrimitivity.lean)
