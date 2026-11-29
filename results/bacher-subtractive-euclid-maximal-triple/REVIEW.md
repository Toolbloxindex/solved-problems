# Independent review of one-entry extensions in Bacher’s game

## Exact claim

A move chooses distinct occurrences in a finite nonempty multiset of positive integers. With unequal values it subtracts the smaller value once from the larger. With equal values it deletes one occurrence. The player facing a singleton loses. For any finite nonempty seed set, the positive integers outside the seed that preserve losing play on every nonempty subset form an eventually periodic set. For the particular seed {1,6,8}, all seven subsets are losing and every possible new integer spoils that property. Bacher's question about the existence of an infinite set with this property remains open. [Original question, 14 August 2021](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm)

## Closest prior work

Bacher gave a six-element example and a losing-subset obstruction to taking all powers of two. Golomb's finite subtraction games give a predecessor for the finite-memory argument. Here subtraction of two fixed entries changes the fixed position, which explains the need for a whole column of related outcomes. The three-entry Euclid game of Collins and Lengyel permits multiples, and Ho analyzes restrictions of that game. The dated search, including independent preprints and the contributor branch carrying the source statement, found no earlier proof of this maximal triple. The catalogue's merged statement concerns the infinite set. [Golomb, 1966](https://doi.org/10.1016/S0021-9800(66)80016-9) · [Collins and Lengyel](https://www.sciencedirect.com/science/article/pii/S0012365X07001732) · [Ho](https://doi.org/10.1155/2012/406250) · [Merged statement](https://github.com/lefttosolve2/open-math-agents/pull/71970/files)

## Weakest step

Write M for the largest seed entry. For x>M, a move touching the new occurrence must replace it by x−b for some fixed entry b. At x=M an equal pair can instead remove an entry, so the first M columns must be evaluated under the literal rules. Moves inside the fixed multiset preserve x and decrease its fixed-entry sum. Ordering the finite closure by this sum makes the previous M whole columns sufficient to compute their successor. Equality of complete windows propagates by induction. The newly introduced singleton is always losing, and the remaining new subsets are exactly the old nonempty subsets with x adjoined.

## Independent check

A separate AI reviewer rebuilt the game using labelled slots, with zero marking an absent occurrence. Bottom-up Sprague–Grundy evaluation in increasing total sum gave 86 labelled fixed states projecting to 49 multisets. Across 11,095 labelled positions through x=127, the first repeated eight-column outcome window ended at 31 and 79. All additions through 79 failed. The four preliminary tests leave 32 and 48 in the final period. From the respective full positions, subtracting 8 from 32 or 1 from 48 gives a zero-Grundy child. The repeated windows cover every larger candidate. As a scaling check, multiplying every entry by the same positive integer gives a bijection of the game trees by compatibility with subtraction and deletion.

The coordinating AI reviewer separately inspected the frozen recurrence and verifier, ran the bundled checker in isolated Python and reran the labelled calculation. Moving the claimed right endpoint from 79 to 78 was rejected at the singleton fixed state (1), offset zero. Replacing the seed by {1,6,7} was rejected at the closure-size check. These controls concern the finite data. The finite-state induction proves the infinite tail.

## Verdict

Passed as a computer-assisted partial result. The periodicity claim holds for every finite nonempty seed, and the maximality certificate covers every positive addition to the stated triple. The article accurately leaves infinite existence open.
