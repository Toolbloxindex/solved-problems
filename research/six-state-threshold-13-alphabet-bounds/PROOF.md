# Alphabet bounds for basic six-state DFAs at reset threshold 13: maximum pair reset distance at most three, maximum pair reset distance and minimum rank both four, or no strong connectivity

**Theorem.** An alphabet is basic if its letters induce distinct maps and none is the identity. Consider complete synchronizing DFAs. For a nonempty subset $S$ of the state set $Q$, let $d(S)$ be the shortest length of a word taking $S$ to a singleton. Write $t=d(Q)$ for the reset threshold, $p=\max_{|P|=2}d(P)$ for the maximum pair reset distance, and rank for the size of a letter's image.

1. For $n\ge 3$ states, if $t=3n-5$ and $p\le 3$, the basic alphabet is contained in a relabeling of de Bondt's construction. In particular, for six states and $t=13$, the maximum is 359 and is attained uniquely up to relabeling in this class.
2. For six states and $t=13$, if $p=4$ and the minimum letter rank is four, the exact maximum is 125 (computer-assisted).
3. For six states and $t=13$, any basic alphabet of a DFA that is not strongly connected has at most 133 letters; sharpness of 133 is not claimed. If a state is fixed by every letter, the exact maximum is 37 (computer-assisted). The sharp maxima on the three possible sorted state-to-sink distance profiles $(0,1,2,3,3,4)$, $(0,1,2,3,4,4)$, and $(0,1,2,3,4,5)$ are 29, 37, and 34, respectively.

## Source and scope

Michiel de Bondt proposed the 359-letter maximum and gave the attaining construction on 14 February 2019 ([§3, p. 12](https://arxiv.org/abs/1902.05331v1)). His Figs. 3–4 also already give the unrestricted maxima 5, 17 and 71 for three, four and five states at thresholds 4, 7 and 10. The contribution here is the pair-distance containment and the additional restricted six-state bounds, not the construction or those tabulated maxima.

A six-state threshold-13 counterexample with at least 360 letters must be strongly connected. It must have either maximum pair reset distance four and minimum letter rank five, or maximum pair reset distance at least five. The unrestricted 359-letter upper bound and its general-state analogue are not proved. At 360 or more letters, de Bondt's Fig. 4 excludes thresholds 14–25, and the six-state bound of de Bondt, Don and Zantema excludes higher thresholds. Thus a counterexample to the corresponding fixed-alphabet bound at 360 letters would have threshold 13.

## Proof

### Maximum pair reset distance at most three
For any subset of size $r\ge2$, successive merges give $d(S)\le p(r-1)$; if we merge a particular pair $P\subseteq S$ first, $d(S)\le d(P)+p(r-2)$. A synchronizing alphabet contains a nonpermutation. Start with one and apply the first inequality: $t\le1+p(n-2)$. For $t=3n-5$ and $p\le3$ this is equality and $p=3$. Every nonpermutation $f$ must have rank $n-1$ and $d(f(Q))=3(n-2)$. The second inequality implies every pair in $f(Q)$ has distance 3.

Let $O$ be the set of states omitted by the nonpermutations. Every pair of distance 1 or 2 contains all of $O$. There are distinct pairs of distances 1 and 2, because a length-three shortest reset of a pair visits pairs at both of those distances. Hence $O=\{q\}$ is a singleton. Put $R=Q\setminus\{q\}$. All nonpermutations have image $R$ and their kernel pairs contain $q$.

For any permutation letter $g$, $d(g(R))\ge d(R)-1=3(n-2)-1$. If $g(R)$ contained a pair of distance 1, the bound with that pair would be $1+3(n-3)$, smaller. Thus $g(q)$ belongs to every distance-one pair. If there were two such pairs, their intersection would be $\{q\}$, so all permutation letters would fix $q$. Then every letter would preserve $R$ and act bijectively on it, contradicting synchronization. Thus there is just one kernel pair $\{q,q'\}$. The permutation letters send $q$ to $q$ or $q'$, and all other letters have kernel pair $\{q,q'\}$ and image $R$. These are exactly de Bondt's permitted maps, including identity only if basicness is dropped. Their known saturated construction attains the threshold; its pair distances are at most three, since for any pair one can bring in $q$, then $q'$, then merge. At the stated maximum cardinality containment becomes equality.

### Maximum pair reset distance four and a rank-four letter

If $p=4$, a letter of rank at most three gives $t\le1+4(3-1)=9$. If there is a rank-four letter, its image has $d=12$ since $13\le1+d$ and $d\le4(4-1)$. All six pairs in that image must have distance 4 by the fixed-first-pair bound. Relabel the image to $R=\{0,1,2,3\}$; require a letter with that image, $d(Q)=13$, $d(R)=12$ and $d(P)=4$ for all pairs $P\subset R$.

The interval tree `rank4-k126.tree` rules out an alphabet with at least 126 letters under these requirements. A node is a set of intervals for subset distances and an overestimate of the possible letter set. The following deductions suffice:

- For any retained inequality $d(S)\le d(T)+c$ (inclusion monotonicity, or the fixed-first-pair bound), tighten the upper endpoint of $S$ and lower endpoint of $T$.
- Delete all maps taking $S$ to $T$ whenever the lower endpoint of $S$ exceeds one plus the upper endpoint of $T$.
- Breadth-first search in the graph of **all** remaining maps gives lower bounds on distances in every subalphabet. Prune if an interval is empty, the alphabet-size target is no longer attainable, no candidate map has the required rank-four image, or an optimistic distance exceeds its upper endpoint (including infinite distance).
- An unpruned node splits into the two complementary distance intervals at the recorded integer cutoff.

A C++ search generated the tree. A separate Python checker enumerates maps, recomputes bounds and BFS, and checks the covering splits and every leaf. It verified 49,049 nodes (12,959 initial candidate maps). The 125-letter witness was checked by forward BFS on tuples, including $p=4$ and minimum rank four. No unproved continuation of the tree is used.

### Proper terminal components

There is a unique terminal strongly connected component $C$: a common reset point is reachable from every terminal component and cannot leave any. Every state reaches $C$. Let $m=|C|$, $k=6-m$. Collapse $C$ to a sink and let the single-state distances of the outside states to it be $\delta_1\ge\cdots\ge\delta_k$. From an image containing $r$ outside states, one such state can be sent into $C$ in at most $\delta_r$ steps (at least one of the $r$ states is among the states with distance at most $\delta_r$). No state can leave $C$. Iterating gives a word entering $C$ in at most $\sum_i\delta_i\le k(k+1)/2$ steps. Indeed if the largest state distance is $D$, a shortest path visits all positive distance levels up to $D$, so the sum is at most $D(D+1)/2+(k-D)D\le k(k+1)/2$.

For $m=2,3,4$ the core threshold is at most $1,4,9$ respectively (de Bondt–Don–Zantema, Theorem 1); adding the prefix bounds gives $11,10,12$. For $m=5$ the core threshold must be 12 or 13. Delete duplicate restrictions and identity on the core; call its basic alphabet size $r$. Each core map has six extensions, and there are five nonidentity extensions of the core identity. At core threshold 13, de Bondt's Figure 4 has $r\le15$, giving at most 95 letters. At threshold 12, $r\le23$ by the same figure. Let $g$ be the number of letters appearing in any shortest reset word of the core (take the union of the supports). Every extension of each such letter must fix the outside state: otherwise follow the corresponding shortest word and the outside state either already entered $C$ or enters on applying that extension. The expanded word would then reset all six states in 12 steps. Thus the size is at most $6r+5-5g\le133$, since a single map on five states either never synchronizes or synchronizes in at most four steps, giving $g\ge2$.

For $m=1$, label the sink 0. If $t=13$, the sum bound and the absence of gaps between single-state distance levels leave exactly the following possible vectors after relabeling. Here $d(S)$ for a set containing 0 means distance to $\{0\}$, and sets omitting 0 are not needed in the computation.

| State distances to sink (including 0) | Sharp maximum | Upper cutoff | Independent search nodes |
|---|---:|---:|---:|
| 0,1,2,3,3,4 | 29 | 30 | 9,555 |
| 0,1,2,3,4,4 | 37 | 38 | 7,587 |
| 0,1,2,3,4,5 | 34 | 35 | 9,289 |

For each vector use the interval lower bound $\max_{i\in S\setminus\{0\}}\delta(i)$ and upper bound $\min_{i\in S\setminus\{0\}}\delta(i)$ plus the sum of the $|S|-2$ largest outside distances, capped at 13. The upper bound kills a closest member first, then uses the order-statistic argument above. In particular the pair distances $d(\{0,i\})$ are fixed. One solution method is interval branching as in the rank-four case. A second encodes exact distances: select a basic alphabet of the required cardinality and require $d(S)\le1+d(f(S))$ for every selected $f$ and a selected decrement-by-one edge at every nonsingleton. Following decreasing edges proves the upper bound on every distance, while telescoping along any resetting word proves the lower bound. The order encoding, one-way edge guards, and exact Boolean adder in `code/stage2_cnf.py` implement these conditions. For the three one-above queries the SAT solver produced UNSAT traces; both DRAT and LRAT checks agreed, as did the separate interval enumeration. All three witnesses were replayed by forward BFS.

## Credits and license

OpenAI Responses API, gpt-6.2-sol high, assisted with mathematical development, literature checks, code, replay, independent red-team review, and exposition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
