# Binary order-eight connectivity by I-moves

For the full binary de Bruijn digraph of order eight, the F-component quotient of all minimum vertex decycling sets has exactly 194,133 vertices and is connected by I-moves. From each quotient vertex there is a path of at most 15 I-moves to the F-component of the specified Mykkeltveit set. The exact seed appears in the paper.

Marçais, DeBlasio and Kingsford established the exhaustive result through order seven and reported the order-eight count conditional on their conjectures. The coverage certificate settles the binary order-eight case of Conjecture 1. Binary orders nine and above, larger alphabets and Conjecture 2 are outside this result. [Conjecture 1 and Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11304339/#sec4-3)

### One representative per F-component

A length-eight word is an edge of the order-seven digraph, directed from its prefix to its suffix. A cycle after deleting such edges gives a cycle among the remaining length-eight words. In the other direction, a cycle among the words gives a closed walk of lower edges, which contains a directed cycle. This lets us test vertex decycling by edge deletion. The rotation orbits, or necklaces, partition the words into disjoint cycles. A decycling set therefore meets every necklace. The paper's explicit Mykkeltveit seed contains one word from each of the 36 necklaces and passes the acyclicity test, so every minimum set also contains one word per necklace.

Write $x_e$ for the deletion indicator on a lower edge $e$. An F-move at $f$ is valid when both incoming words are selected. It swaps them for their rotation successors, the outgoing words, and retains any loop. This is the change $x_e\mapsto x_e+p(t(e))-p(h(e))$ with $p=1_f$. It preserves all cycle weights. Conversely, if two minimum sets differ by such an integer gradient, subtract the minimum of $p$ and consider its positive support. No undeleted edge enters that support from outside, since its indicator would become negative. The residual acyclic subgraph on the support has a source. Fire there and subtract one from the outstanding potential at that vertex. Iteration realizes the difference by F-moves. Applying the same argument to the opposite potential gives a directed return sequence.

Take shortest-path distances from the lower vertex $0^7$ with edge lengths $x_e$. The distance potential makes every edge length nonnegative. It preserves the sum of one on each necklace, so the new lengths are Boolean. All cycles retain positive weight. A shortest path to each vertex becomes a zero path, giving a residual DAG with unique source $0^7$. Adding any gradient changes shortest-path distances by the difference of the endpoint potentials, which cancels out in the normalized lengths. Conversely, a DAG with unique source $0^7$ already has zero paths from that source to every vertex. There is therefore exactly one such normalized indicator per F-component.

### Checking the I-moves

The label $(f,a)$ at a nonconstant context requires selected words $af$ and $f(1-a)$. It transfers selection from $af$ to $fa$. Subtract one temporarily from the lengths of both required words. The new lengths have a negative cycle exactly when a previously unit-weight simple cycle contains both words. In the absence of that obstruction, shortest paths reweight the decreased vector to be nonnegative. The same potential applied to the original vector forces both required words selected. The necklace sums and positive cycle weights give an enabling minimum set in the original component.

A cycle that loses $af$ without gaining $fa$ uses the selected outgoing word $f(1-a)$ and had weight at least two. The move preserves acyclicity and the necklace sums. A cycle through the complementary transition gains one, so the complementary label is available in the target component. The two label changes sum to one F-firing and return to the original component. Thus every checked parent edge can be followed toward the root.

### Counting all components

A separate tree checker verifies 194,133 distinct normalized minimum sets, the normalization of the explicit Mykkeltveit seed, and all 194,132 parent moves. The checked maximum depth is 15. A second implementation executes legal F-moves and checks the concrete I-move in each direction for every tree edge.

The coverage formula requires one selected word per necklace, the unique source, and at least one selected word on each of 10,283 checked simple lower cycles. An additional clause excludes each exact tree mask. Since one word is chosen in each necklace, a mask's blocker excludes exactly that mask. Any missing F-component would supply a canonical minimum set satisfying every clause. DRAT-trim verifies that this 256-variable, 205,439-clause formula is unsatisfiable, and an independent checker validates a positive-hint LRAT export through the empty clause. Hence the tree covers the full quotient. The paper gives the exact certificate inputs, root seed and replay commands.

Computer-certified finite proof with independent machine review. Human expert review and Lean kernel verification are pending.
