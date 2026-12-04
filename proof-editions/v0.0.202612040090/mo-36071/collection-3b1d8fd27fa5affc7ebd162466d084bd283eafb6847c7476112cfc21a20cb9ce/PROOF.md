# Exact budget tests for ordered tuples of distinct cards and slots under independent uniform shuffles of at most $n$ cards and free fixed moves. Eventual maximum rank through deck size and minimum budgets for attainable ranks. Falling-factorial prime bounds at attainable ranks $r\le M$ and maximum rank zero if a prime divisor of $M$ exceeds $n$. Full balance by shuffling all but a slot with equal histogram counts from every input, a prime-divisor criterion for one-card uniformity on nonempty decks, an $a+b$ bound for one-card uniformity on $ab$ cards with $0<a\le n$ and $0<b\le n$, and a four-shuffle minimum for full uniformity on four cards with limit three

## Source and exact scope

Benoît Kloeckner's MathOverflow problem asks for the largest achievable rank of uniformity and the fewest partial shuffles needed for a given rank. The problem allows deterministic cutting and gathering and uniform shuffles on at most $n$ cards. It gives a four-shuffle construction for one-card uniformity when $M=2n$ and $n$ is even. [MathOverflow problem](https://mathoverflow.net/questions/36071)

The Lean statement is from the upstream repository at commit `fc9fd2df183697232d4d500ad14fe950ecf2c001`, with the attribution “statement credited to @davidNbreslauer”.

Label the cards and slots by $X=\{i\in\mathbb N:i<M\}$. A deck permutation sends each card's initial position to its current position. Fixed moves are free. Cutting into singletons and gathering in a prescribed order realizes any fixed permutation. These operations also let a chosen subset be gathered for a shuffle and restored to its slots. A charged move on a possibly empty subset $S\subseteq X$ independently chooses a uniform permutation of $S$ and fixes the other slots. A schedule is finite and legal if each charged subset has size at most $n$. The lists used below are written in reverse chronological order.

The problem refers to all tuples. The theorem uses ordered tuples of distinct cards and ordered tuples of distinct destination slots. For each fixed input tuple, all distinct destination tuples have the same probability. Permutations preserve repetitions in tuples with repeated entries. Rank zero is automatic, and balance above rank $M$ is vacuous because a tuple of more than $M$ distinct slots does not exist. The maximum is taken only over ranks $0\le r\le M$.

The finite test decides, for each given budget, whether that many charged shuffles suffice with free fixed moves. As the budget increases, its largest successful rank through the deck size eventually becomes the unrestricted maximum. The proof gives an existential threshold for this stabilization. For an attainable rank, the first successful budget is the minimum cost. For every attainable rank up to the deck size, all prime divisors of the falling factorial must be within the shuffle limit. In particular, if a prime divisor of the deck size exceeds the shuffle limit, only rank zero is attainable in that range.

On a nonempty deck, one-card uniformity is attainable exactly when all prime divisors of the deck size are within the limit. A deck whose size is the product of two positive factors within the limit can be made one-card uniform in at most the sum of those factors. The theorem also makes a histogram of nonnegative integer counts constant by shuffling every slot except one, provided the total count over permutations sending an input card to that slot is the same for every input card. That shuffle fits the size limit when the remaining slots number at most $n$.

On four cards with limit three, the maximum rank is four and the minimum cost at that rank is four shuffles. This schedule contradicts the problem's introductory claim that smaller shuffles cannot produce full uniformity. The theorem is a supporting result for the general problem.

**Theorem.** All numerical parameters are natural numbers. For a histogram $q$, let $|q|=\sum_g q(g)$ and let $F_q(\mathbf x,\mathbf y)$ be the sum of $q(g)$ over permutations sending $\mathbf x$ to $\mathbf y$ coordinate by coordinate. For a schedule, $q(g)$ counts the histories yielding $g$. Write $(M)_r$ for the falling factorial, with $(M)_0=1$ and $(M)_r=0$ for $r>M$. Rank-$r$ balance means $(M)_r F_q(\mathbf x,\mathbf y)=|q|$ for every pair of ordered $r$-tuples of distinct slots. Let $G$ be the group of permutations of $X$ and let $G_S$ be its subgroup fixing $X\setminus S$ pointwise. Set $q_0(g)=\mathbf{1}_{g=1}$ and define $A_S q(g)=\sum_{h\in G_S}q(h^{-1}g)$. The histogram of a shuffle-only list is obtained by applying these operators from the end of the list to its beginning, starting at $q_0$. A fixed move $u$ acts by $L_u q(g)=q(u^{-1}g)$. Say a rank is attainable if some legal shuffle-only list has that balance. For fixed $M,n$ set
$$
R_0=\{q_0\},\qquad R_{k+1}=\{A_S q:q\in R_k,\ S\subseteq X,\ |S|\le n\}.
$$
Let $T(M,n,r,k)$ mean that $R_k$ contains a rank-$r$ balanced histogram. Let $B(M,n,k)$ be the maximum of the successful ranks $0\le r\le M$ at budget $k$, with default value zero. Let $C(M,n,r,k)$ be the least $j\le k$ with $T(M,n,r,j)$, with no value if there is no such $j$. The theorem asserts all nine statements below.

1. For all $M,n,r,k$, $T(M,n,r,k)$ holds exactly when some finite schedule with free fixed moves and at most $k$ charged shuffles, each on at most $n$ slots, gives rank-$r$ balance.
2. For all $M,n$ there exists $K$ such that for every $k\ge K$, $B(M,n,k)$ is the greatest attainable rank among $0\le r\le M$.
3. For all $M,n,r$, if rank $r$ is attainable, there is a least length $t$ of a legal shuffle-only list attaining it, and $C(M,n,r,k)$ has value $t$ for every $k\ge t$.
4. For all $M,n,r,p$, if $r\le M$ is attainable and $p$ is a prime dividing $(M)_r$, then $p\le n$.
5. For all $M,n,p$, if $p$ is a prime with $n<p$ and $p\mid M$, the greatest attainable rank among $0\le r\le M$ is zero.
6. For every $M$, $a\in X$, histogram $q:G\to\mathbb N$, and $v\in\mathbb N$, if $\sum_{f:\,f(x)=a}q(f)=v$ for every $x\in X$, then $A_{X\setminus\{a\}}q$ is rank-$M$ balanced.
7. For all $M,n$ with $M>0$, rank one is attainable if and only if every prime divisor $p$ of $M$ satisfies $p\le n$.
8. For all $a,b,n$ with $0<a\le n$ and $0<b\le n$, $T(ab,n,1,a+b)$ holds.
9. $C(4,3,4,4)$ has value $4$.

## Proof

### Fixed moves and the budget recurrence

For $u\in G$, conjugation $h\mapsto u^{-1}hu$ bijects $G_S$ with $G_{u^{-1}S}$, since it carries the pointwise condition off $S$ to the one off $u^{-1}S$. Substituting in the sum yields $A_S L_u=L_u A_{u^{-1}S}$. Also $L_uL_v=L_{uv}$. Left multiplication by $u^{-1}$ bijects $G$ with itself, so $|L_uq|=|q|$ and $F_{L_uq}(\mathbf x,\mathbf y)=F_q(\mathbf x,u^{-1}\mathbf y)$. The latter output tuple ranges over all distinct tuples as $\mathbf y$ does. Thus $L_u$ preserves and reflects balance.

Induct on the list of moves, treating its tail first. The empty list has histogram $L_1q_0$. If the tail histogram is $L_u$ applied to the histogram of a shuffle-only list, an additional fixed move $v$ changes that final translation to $L_{vu}$. An additional shuffle on $S$ instead appends, in chronological order, a shuffle on $u^{-1}S$ before the final translation. Relabeling preserves the subset size. Hence the shuffle-only list has the same number of charged moves, retains legality, and has the same balance as the original list. Conversely, every shuffle-only list is itself a list of allowed moves.

By induction on $k$, $R_k$ consists exactly of the histograms of legal shuffle-only lists of length $k$. The empty list gives the base case. For the step, removing the last chronological shuffle leaves a histogram in $R_k$, and each member of $R_{k+1}$ results from adding just such a shuffle to a list for a histogram in $R_k$. The empty subset has only the identity permutation, so it pads any shorter list to length $k$ without affecting its histogram. This proves part 1.

Rank zero is attained by the empty list because the empty tuple condition holds for every permutation. The attainable ranks in $\{0,\ldots,M\}$ therefore form a nonempty finite set. Take its maximum and let $K$ be the length of one list witnessing that maximum. At every $k\ge K$, padding puts that rank among the successes at budget $k$, and every successful rank is attainable. This proves part 2. For any attainable rank, the successful exact lengths form a nonempty set of natural numbers. Its least element $t$ is also the minimum in every search restricted to lengths $0,\ldots,k$ with $k\ge t$. This proves part 3. Part 1 identifies this minimum with the charged cost when fixed moves are allowed.

### Prime divisors of the history count

For each $h\in G_S$, $g\mapsto h^{-1}g$ permutes the terms in the mass sum. Every permutation of $S$ extends uniquely by the identity off $S$, so $|G_S|=|S|!$. It follows that
$$
|A_Sq|=|S|!\,|q|,\qquad |q_0|=1.
$$
The mass of a list is the product of its subset factorials. Independent uniform choices give each complete history the same probability, the reciprocal of this positive mass.

Suppose $r\le M$ is attainable, and take a witnessing list and its histogram $q$. There is an injective $r$-tuple in $X$, for instance the first $r$ slots. Use it as both input and output in the balance equation. Then $(M)_r$ divides $|q|$. A prime $p$ dividing $(M)_r$ therefore divides the factorial of one of the chosen subset sizes by Euclid's lemma applied to the product. A prime dividing $s!$ is at most $s$, since it divides one of $1,\ldots,s$. Every chosen size is at most $n$, giving part 4. For $1\le r\le M$, the first factor of $(M)_r$ is $M$. A prime divisor of $M$ greater than $n$ thus rules out every positive rank in the range, and rank zero is attainable. This proves part 5.

### Full balance from a fixed slot

At rank $M$, each tuple lists all the slots exactly once. For any input and output tuples there is exactly one permutation sending the first to the second, and every permutation is obtained this way. Thus rank-$M$ balance is equivalent to $M!q(g)=|q|$ for every $g$. Constant histograms satisfy this equation because there are $M!$ permutations, and the equation forces the counts to be constant by cancellation of $M!>0$.

Under the hypothesis of part 6, put $S=X\setminus\{a\}$. Fix a target $g$. The map $h\mapsto f=h^{-1}g$ bijects $G_S$ with the permutations satisfying $f(g^{-1}a)=a$. In one direction $h^{-1}$ fixes $a$. In the other, $f(g^{-1}a)=a$ implies $f^{-1}(a)=g^{-1}(a)$, so $h=gf^{-1}$ fixes $a$. The history count $A_Sq(g)$ is therefore the given count $v$ for input $g^{-1}a$. It is constant in $g$, proving full balance.

### One-card balance on product decks

Write $m_q(x,y)=\sum_{g:\,g(x)=y}q(g)$. Rank-one balance is exactly $M m_q(x,y)=|q|$ for all $x,y$. A constant histogram has rank-one balance. Indeed, left multiplication by the transposition of two possible outputs bijects the corresponding sets of permutations and preserves their weights. The resulting equal marginal counts for an input sum to $|q|$ over all outputs. In particular, a shuffle of the entire deck has rank-one balance, since each permutation occurs once, and this single shuffle is legal if the deck size is at most $n$.

Reindexing the sum for $A_S$ gives
$$
m_{A_Sq}(x,y)=\sum_{h\in G_S}m_q(x,h^{-1}y).
$$
For an arbitrary vector $w$ of position counts, a shuffle on $S$ thus replaces $w(y)$ by $\sum_{h\in G_S}w(h^{-1}y)$. Iterating for a list with histogram $q$ gives $\sum_x m_q(x,y)w(x)$. This follows by induction from the reindexing formula and interchanging the finite sums, starting with the identity histogram. If the list balances one card on a block of $d$ slots, multiplying its resulting vector at any slot of the block by $d$ gives $|q|$ times the sum of input counts on the block.

To apply a block list inside a larger deck, transport each shuffle by the injection of block slots and extend its permutations by the identity elsewhere. This bijects the local permutation choices with the choices on the corresponding subset of the larger deck and preserves shuffle sizes. In the block the vector changes by the local formula. Outside it, each history fixes the slot, so the count is multiplied by the number of block histories. Consequently, if the same $d$-slot rank-one list is applied on each of a collection of disjoint blocks, the resulting vector $W$ satisfies
$$
dW(y)=P\sum_{z\in B}w(z)
$$
at each $y$ in its block $B$, where $P$ is the product of the masses of the block lists. For this identity, the list on $B$ contributes its mass and sums the input counts on $B$. Each other block list multiplies all those counts, before or after that operation, by its own mass. The whole sequence has mass $P$ by the factorial product.

Identify the $ab$ slots with pairs $(i,j)$, where $0\le i<a$ and $0\le j<b$. Given a rank-one list on $a$ slots and one on $b$ slots, first run the $a$-slot list in each column, then the $b$-slot list in each row. This costs $b$ times the first length plus $a$ times the second length. A common limit $n$ for both lists is preserved by the block embeddings. If either factor is zero, the rank-one condition is vacuous and the same length and legality statements hold for the lists defined on these blocks.

For positive factors, start with the vector $w$ equal to one at a chosen input and zero elsewhere. Let $U$ be the vector after the column lists, $V$ the vector after the row lists, and $P,Q$ their respective total masses. The block identity gives
$$
aU(i,j)=P\sum_{i'}w(i',j),\qquad
bV(i,j)=Q\sum_{j'}U(i,j').
$$
Multiplying the second identity by $a$ and substituting the first gives $abV(i,j)=QP\sum_{i',j'} w(i',j')=QP$. Since $QP$ is the full mass, the product list balances one card. Under the hypotheses of part 8, take one whole-deck shuffle for each factor. Both are legal, and their product list has length $a+b$, proving that the test succeeds.

For part 7, necessity is part 4 with $(M)_1=M$. For sufficiency, use strong induction on positive $M$. For $M=1$, the empty list already has a constant histogram on the sole permutation. For $M>1$, take a prime divisor $p$ and write $M=pb$. Then $b>0$ since $M>0$, and $b<M$ since $p>1$. Every prime divisor of $b$ divides $M$, so the bound on prime divisors allows the induction hypothesis on $b$. Also $p\le n$, so a whole-deck shuffle on $p$ slots is legal. The product construction combines these two rank-one lists to give the required list on $M$ slots.

### The sharp cost on four cards

On slots $\{0,1,2,3\}$, shuffle the sets $\{0,1\}$, $\{2,3\}$, $\{0,2\}$, $\{0,1,3\}$ in that chronological order. Lean machine-checked the size test $|S|\le3$ on each of the four sets. It also machine-checked, for each of the $24$ permutations $g$, that applying the histogram recurrence to this list gives count $2$ at $g$. The recurrence counts $2!\,2!\,2!\,3!=48$ histories in total. Thus every permutation has probability $2/48=1/24$, giving rank-four balance.

To rule out three shuffles, suppose a legal list of length three produces rank-four balance. Write its subsets as $W,V,U$ in chronological order. Since $|W|,|U|\le3$ on four slots, choose an input $x\notin W$ and an output $y\notin U$. The first shuffle always leaves $x$ at $x$, so after the first two shuffles the count from $x$ to $y$ is $|W|!$ times the count from $x$ to $y$ for a single shuffle on $V$. Every permutation of the last shuffle fixes $y$, so the last shuffle multiplies this count by $|U|!$. If $q_V=A_Vq_0$, rank-one balance would therefore give
$$
4\, |U|!\,|W|!\,m_{q_V}(x,y)=|U|!\,|W|!\,|V|!.
$$
Rank-four balance implies rank-one balance by the constant-histogram argument, so the equation must hold. Cancel the two positive factorials. Lean machine-checked the implication $|S|\le3\ \Rightarrow\ 4m_{A_Sq_0}(x,y)\ne |S|!$ over all $16$ subsets of the four slots and all $16$ ordered pairs of slots $(x,y)$, including equal slots. The implication holds in all $240$ cases meeting the size bound. The full four-slot subset is the only subset excluded by the size bound. Applying this check to $V,x,y$ gives a contradiction.

Padding excludes any list of fewer than three shuffles as well, and the elimination of fixed moves extends the lower bound to lists with those moves. The four-shuffle construction and the lower bound give the minimum of four, so the search function at budget four returns four as in part 9.

## Lean statements

- `OMA.S_mo_36071.main` states the nine claims above. Its definitions `law` and `run` give the histograms for shuffle-only lists and for lists with fixed moves. The definitions `balanced` and `attainable` express tuple balance and its attainment by a legal shuffle-only list. The budget functions are `reachable`, `test`, `bestRank`, and `costAtMost`. [Lean statement](statement.lean)
- `Shuffle36071.test_ops`, `Shuffle36071.stabilization`, and `Shuffle36071.min_cost` give the budget equivalence, eventual maximum rank, and minimum attainable cost. The budget equivalence uses `run_normal`, `reachable_iff`, `test_exact`, and `test_le` in the same namespace.
- `Shuffle36071.prime_rank` and `Shuffle36071.prime_zero` give the prime obstructions. `Shuffle36071.anchor` gives full balance from the equal counts at a fixed slot.
- `Shuffle36071.grid` constructs the product list. `Shuffle36071.smooth_rank_one` gives the prime-divisor criterion on positive decks, and `Shuffle36071.grid_test` gives the budget bound for two positive factors within the shuffle limit.
- `Shuffle36071.four_schedule_legal`, `Shuffle36071.four_schedule_counts`, and `Shuffle36071.four_middle` state the finite checks. `Shuffle36071.four_not_three` excludes success at budget three, and `Shuffle36071.four_cost` states the exact cost-search value at budget four. `OMA.solution` proves the type of `OMA.S_mo_36071.main` using these nine results. [Lean proof](proof.lean)
