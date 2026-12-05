# Five sequential bases admit irrevocable placement into five basis columns in known rank-five matroids with at most eight nonloop parallel classes

**Theorem.** Let $M$ be a rank-five matroid with at most eight nonloop parallel classes, known in advance. Five bases of $M$ arrive in sequence. Each time a basis arrives, its five occurrences can be placed bijectively and irrevocably into five labelled columns so that, after the fifth row, all five columns are bases. One deterministic strategy works for every sequence, including sequences chosen adaptively in response to earlier placements. Elements recurring in different rows have distinct occurrence labels. The strategy needs the simplification of $M$ and the parallel class of each revealed element.

## Source and scope

The simplification is known before play, and each arriving element identifies its parallel class. The result permits repeated occurrences, adaptive arrivals and nonrepresentable matroids. It leaves open the smallest size of a known rank-five simplification that admits a losing game, and the eight-class result in the model where only successive restrictions are revealed. [Guus P. Bollen, On an Online Version of Rota’s Basis Conjecture (2014), Chapter 4 §4, p. 28](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=35)

Bollen and Draisma’s Theorems 2.2–2.3 address the ambient vector-space game.

## Proof

Project each incoming basis to distinct points of the simplification. Independent point sets lift to independent sets of the original matroid, with each element retaining its row label.

An independent column with closure $F$ can accept a point $e$ exactly when $e\notin F$, and its new closure is $\operatorname{cl}(F\cup\{e\})$. Therefore the future game depends on the multiset of five closures. Sort the closure masks, breaking ties by permanent column label, to read the next move and map it back to the labelled grid.

At depth four and for any fifth basis $B$, the legal assignments are the perfect matchings between the columns and the points of $B$ outside their closures. For a nonempty column set $J$, the union of its neighborhoods excludes exactly the points in $B\cap\bigcap_{j\in J}F_j$. A basis of that intersection extends to a basis of the host. Hall’s theorem therefore says that the grid accepts every fifth basis exactly when
$$
r\!\left(\bigcap_{j\in J}F_j\right)\le 5-|J|
\qquad(\varnothing\ne J\subseteq\{1,2,3,4,5\}).
$$

At smaller depths, each certified winning position supplies a legal move to a winning successor for every basis of the host. Backward induction gives a deterministic policy from each winning root. The universal test at each position applies to arrivals chosen in response to the labelled history.

The host census covers the $1,4,22,217$ simple rank-five matroids on five through eight points up to isomorphism. The dual census uses ranks at most three. The separate extension audit uses modular cuts containing the top flat and excluding the rank-zero and rank-one flats. Every larger simple host has a noncoloop whose deletion preserves rank. Explicit point bijections match the enumerated extensions to the host table, and the counts agree with Mayhew and Royle. Transfer each policy along the host isomorphism and lift the placements from parallel classes to occurrences.

The replays checked 244 winning roots, 3,710,116 records and 171,474,492 replies. At depth four, the matching checker tested 1,812,202,997 terminal basis pairs over 36,518,617 positions. The independent layer-by-layer checker tested those positions with the Hall inequalities. Seven altered certificates were rejected. The certificate and pinned full proof ship with the replay instructions on the DOI record.

## Credits and license

Tomás Correia’s separate project editions of 5 December 2026 supplied the graphic strategy method at 12:35:52 UTC (10.5281/zenodo.24862039), covered the binary subfamily in a stronger information model at 15:08:02 UTC (10.5281/zenodo.24865975), and supplied the host census and joint four-row placement theorem at 15:52:52 UTC (10.5281/zenodo.24866984). OpenAI Codex (GPT-6, as recorded by the campaign) developed the proof and code and ran the original checks, and a separate OpenAI Codex (GPT-6) session independently reviewed and replayed the result. An OpenAI Codex (GPT-6) session prepared this edition and replayed the certificate. Tomás Correia takes responsibility for the content as published.

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
