# One-entry extensions in Bacher's subtractive Euclid game

A position is a finite nonempty multiset of positive integers. A move picks two distinct occurrences of values $`a\ge b>0`$, replaces $a$ by $a-b$ if $`a>b`$, and removes one occurrence if $a=b$. The player with no move loses. Call a position losing if its next player loses under optimal play.

**Theorem.** For every finite nonempty set $S$ of positive integers, the set of positive integers $x\notin S$ for which every nonempty subset of $`S\cup\{x\}`$ is losing is eventually periodic. For $`S=\{1,6,8\}`$, every nonempty subset of $S$ is losing, and its extension set is empty.

## Periodicity

Let $\mathcal D$ be the closure of the nonempty subsets of $S$ under legal moves, taking each subset as a multiset. If $M=\max S$, every member of $\mathcal D$ has at most $`|S|`$ entries in $`[1,M]`$, so $\mathcal D$ is finite. For $T\in\mathcal D$ let $`F_T(x)`$ be the losing bit of the multiset obtained by adjoining one occurrence of $x$ to $T$.

The move rule strictly decreases the sum, so a position is losing exactly when every option is winning. For $`x>M`$, a move either acts within $T$, giving a child $U$ of $T$ with $x$ unchanged, or replaces $x$ by $x-b$ for an entry $b$ of $T$. These cases exhaust the options since $x$ is strictly largest and cannot be the subtrahend. Hence

$$
F_T(x)=1
\quad\Longleftrightarrow\quad
\bigl(\forall U\text{ an option of }T,\ F_U(x)=0\bigr)
\ \land\
\bigl(\forall b\in T,\ F_T(x-b)=0\bigr).
$$

The same-column entries $`F_U(x)`$ depend on strictly smaller sums of the fixed multiset. Thus the entire column is a deterministic function of the previous $M$ columns. There are at most $`2^{M|\mathcal D|}`$ windows of $M$ columns, so a window repeats and all subsequent columns repeat with the same lag. If some nonempty subset of $S$ is winning, the extension set is empty. Otherwise its tail consists exactly of the columns whose bits are all one at the indices of the nonempty subsets of $S$. This proves eventual periodicity, and checking the prefix and one cycle decides extensibility for a specified seed.

## A maximal three-element seed

Set $`S=\{1,6,8\}`$. The included `verify.py` computes the 49 multisets in $\mathcal D$, checks that the seven nonempty subsets are losing, and calculates $`F_T(x)`$ directly from the literal move rule. It checks equality of the windows ending at 31 and 79 (columns 24 through 31 and 72 through 79). The deterministic recurrence therefore propagates with a lag of 48 to all subsequent columns.

The checker then rules out every $x\notin S$ from 1 through 79 by exhibiting a winning subset containing $x$ through exact game evaluation. As a check on the tail, the four indices $`\{1\},\{6\},\{8\},\{6,8\}`$ leave just $x=32,48$ in the complete repeating block from 32 through 79. At both values the index $`\{1,6,8\}`$ rejects the extension. Periodicity now rules out every positive $x\notin S$, and any larger set containing $S$ would contain such a one-entry extension.

Run `python3 -I verify.py` from this folder. The verifier enumerates unordered pairs of distinct occurrences by multiplicities, then solves their finite option trees by cached recursion. Every recursive call decreases the total of the entries. The windows are calculated directly and their propagation is proved above.

## Source and prior work

Roland Bacher asked in August 2021 whether there exists an infinite set of positive integers all of whose nonempty finite subsets are losing under this exact rule. He computed a six-element example and a first-player win for another subset of powers of two. The maximal seed proved here concerns all possible added integers. The infinite-set question remains open in this work. [Original question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm)

Golomb's 1966 eventual-periodicity argument for finite subtraction sets is the methodological predecessor. In Bacher's game a move among the fixed entries changes the subtraction set, so the recurrence runs jointly over their descendant multisets. Collins and Lengyel's 3-Euclid allows subtracting multiples and keeps all three entries positive. Ho's 2012 periodicity theorems concern restrictions of that different game. [Golomb](https://doi.org/10.1016/S0021-9800(66)80016-9) · [Collins and Lengyel](https://www.sciencedirect.com/science/article/pii/S0012365X07001732) · [Ho](https://doi.org/10.1155/2012/406250)
