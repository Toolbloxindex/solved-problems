# Irrevocable placement of five sequential bases into five labelled basis columns in known rank-five ternary matroids with at most nine nonloop parallel classes

**Theorem.** Let $M$ be a known rank-five matroid representable over $\mathbf F_3$ with at most nine nonloop parallel classes. For five incoming bases of $M$, there is a deterministic strategy that places each row irrevocably into five labelled columns on arrival and finishes with a basis in every column. Each arrival may depend on all previous placements. The strategy knows the simplification in advance and can identify the class of each revealed element. Repeated occurrences are distinguished.

**Corollary.** For five pairwise disjoint bases of a rank-five matroid, if the restriction to their union is ternary and has at most nine nonloop parallel classes, the union partitions into five bases each meeting every input basis once.

## Source and scope

The online claim uses the known simplification, class identification on arrival and adaptive arrivals. The full ternary game on PG(4,3), the nine-point game for arbitrary fields and the general offline conjecture remain open to further investigation. [Guus P. Bollen, On an Online Version of Rota’s Basis Conjecture (2014), Chapter 4 §4, p. 28](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=35)

## Proof

Project each input basis to distinct points of the simplification. Independence lifts to the original occurrences. Embed the simplification in $\mathrm{PG}(4,3)$, which has 121 points, and pad it to nine points before play. The enlarged host retains every input basis, so its policy works on the restriction.

Normalize a basis to the five coordinate points. The other four form an unordered set, giving $\binom{116}{4}=7{,}160{,}245$ presentations. To enumerate an orbit, send each unordered host basis, in label order, to the coordinate vectors, then apply the $5!\,2^4$ monomial maps modulo scalar. Every projectivity between normalized presentations pulls the coordinate points back to one of the tested bases. After that basis is normalized, the remaining map permutes and rescales coordinate vectors. The census checker recomputes all bases and verifies disjoint coverage by 277 hosts, agreeing with Fripertinger’s table of projective ternary codes of length nine and dimension five.

A column with closure $F$ can accept $e$ exactly when $e\notin F$, and then its closure becomes $\operatorname{cl}(F\cup\{e\})$. Sort the five closures by their masks, breaking ties by permanent column label. Apply the stored move in that temporary order and leave all earlier elements in place. Equal closures have the same transitions.

At depth four, for each fifth basis $B$, the legal assignments are the perfect matchings between columns and points of $B$ outside their closures. For a nonempty column set $J$, the union of its neighborhoods misses $B\cap\bigcap_{j\in J}F_j$. A basis of the intersection of host flats extends to a host basis, so Hall’s theorem permits every fifth basis exactly when
$$
r\!\left(\bigcap_{j\in J}F_j\right)\le 5-|J|
\qquad(\varnothing\ne J\subseteq\{1,2,3,4,5\}).
$$
At depths zero through three the certificate supplies a legal move into another verified state for each possible next basis. Backward induction gives a deterministic policy from each root, including for arrivals chosen adaptively. Transfer it along the projective relabelling and lift the placements to the labelled occurrences. Disjoint input rows give a partition into transversal bases.

The replay checked 277 winning roots, 10,638,015 records and 902,289,662 replies. On 27,032,275 distinct terminal states summed over hosts, the supplied checker made 2,363,491,125 direct fifth-basis matching checks. The independent replay rebuilt ternary ranks from the vectors and used Hall’s inequalities at the terminal states. The manuscript gives the binary record format. The supplied checker rejected nine corruptions.

## Credits and license

OpenAI Codex (GPT-6) developed and checked the proof and code, independently reviewed and replayed the result in a separate session, and prepared and checked the release archive. Tomás Correia takes responsibility for the content as published.

Tomás Correia’s four separate 5 December 2026 project editions supplied the methods. [Dated provenance and DOIs](https://github.com/Toolbloxindex/solved-problems/blob/main/research/online-rota-known-rank-five-ternary-nine-parallel-classes/PRIORITY.md).

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
