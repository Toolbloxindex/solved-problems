# A counterexample to finite axiomatizability over induction for decidable expansions of addition

## Source and exact scope

The [2023 MathOverflow problem](https://mathoverflow.net/questions/452326) asks whether every decidable expansion of $(\mathbb N,+)$ by one relation has a complete theory axiomatizable by finitely many sentences together with full induction. The language has binary addition and one relation symbol, with zero and one defined by formulas. Full induction includes the universally closed instances for formulas with arbitrary finite parameter lists. Decidability means that the set of codes of true sentences in the specified first-order syntax is computable.

**Counterexample.** There is a unary predicate $P$ on $\mathbb N$ for which the set of sentence codes true in $(\mathbb N,+,P)$ is computable, but no finite set of sentences together with the full induction scheme in this language has exactly that complete theory as its semantic consequences. This addresses the source's first problem.

## Proof outline

The complete argument and the primitive recursive implementation of the decision procedure are in the checked Lean proof.

### The predicate and finite information in a block

Use the infinite word of consecutive blocks $1\,0^{n!}$, for $n=0,1,\dots$. If the bit at position $j$ is a marker one, put $2^j$ in $P$. Other natural numbers are outside $P$. Every expansion used in the proof has domain the standard natural numbers, so it satisfies induction for any formula and parameter values.

In a finite block with $k$ variable tracks, each letter contains the marker bit and $k$ binary digits, least significant digit first across the concatenation. Three-state automata recognize equality, addition with carry and the condition that a track has a single one at a marked position. The checked argument computes transitions by their states and input bits. A profile of depth zero records, for every three-state transition rule, the state transformation induced by reading the block. The next profile records the preceding profile, the preceding profile after adding a zero track, and the set of preceding profiles possible after adding an arbitrary track. These are finite sets of possible data. Equality of profiles is preserved under concatenation, since transition maps compose and choices of new tracks split over consecutive blocks.

The translation of a formula uses the automata for its atomic tests, introducing tracks to represent term values and treating quantification as extension by a variable track. For actual natural numbers each track has finite support. Equality of profiles at the required depth lets a finite-support decoration be copied block by block using matching extension profiles, with the remaining zero decorations copied by the recorded zero-extension profiles. Induction on the translated formula then gives agreement of truth for streams with matching block profiles at that depth.

### Changing a gap defeats a finite axiomatization

For a fixed depth $r$, repetition of one letter acts on the finite profile set. Once $n$ is at least its cardinality, words of lengths $n!$ and $m!$ for $m\ge n$ have equal profile: the orbit has entered a cycle of length at most the cardinality, and the two factorials are past the initial segment and divisible by the cycle length. Appending this equivalence after the marker shows that one may replace block $n$ by $1\,0^{(n+1)!}$ without changing any sentence of translation depth at most $r$.

For any proposed finite axiom set true in the factorial structure, take $r$ at least the depths of its translated sentences and choose $n$ at least one and at least the profile cardinality. The altered structure satisfies those axioms and induction. At the position $j$ of the first marker following the original block $n$, the altered stream has a zero because $(n+1)!>n!$. The sentence saying that the numeral $2^j$ satisfies $P$ distinguishes the two structures. Numerals are defined from the definable zero and one using addition. The true marker sentence is therefore not a consequence of the proposed axioms with induction.

### Deciding the complete theory

For a sentence code $c$ the proof bounds the syntactic size and its translated depth in terms of $c$. It obtains a primitive recursive bound $B$ on all the profile cardinalities needed for the sentence. Replacing the tail by repetitions of block $1\,0^{B!}$ gives agreement on the sentence by the same factorial-profile argument. The marker positions in this eventually periodic stream are computable by checking the finite prefix and a residue in the periodic tail.

In the eventually periodic structure the evaluator needs only bounded witnesses at each quantifier. Regroup the finitely many blocks that contain an existing assignment into a prefix. A new track may need more blocks in the constant tail, but when the running profile of two prefixes agrees, deletion of the intervening blocks leaves the truth at the needed depth unchanged. Thus finitely many profiles bound how many tail blocks are needed. The checked bound on bit lengths is given by $h_0=B$ and $h_{k+1}=(h_k+B)(B!+1)$ for $k$ currently assigned variables. Each universal quantifier can therefore test only $0\le y<2^{h_{k+1}}$. The proof constructs finite tables of terms and formulas of size bounded by $c$, evaluates these bounded tests, and accepts precisely when there is a closed true formula in the table with code $c$. The tables, coding operations and bounds are verified to be primitive recursive. This gives decidability for the original factorial stream.

## Lean statements

OMA.S_mo_452326.main asserts finite axiomatizability over full induction for every decidable expansion by one relation of natural-number addition. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-452326/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-452326/proof.lean)
