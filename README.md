# Uniform bunkbed counterexamples on 54 vertices and on a planar graph with 57 vertices

In two connected simple graphs with three fixed posts, independent horizontal bond percolation at probability 1/2 makes the opposite copy of a target more likely to be reached than its copy in the starting layer. The proofs give the exact rational probability differences and certify a straight-line planar embedding for the 57-vertex base graph.

The package formalizes H54 (54 vertices, 130 edges, three fixed posts) and straight-line planar P57 (57 vertices, 131 edges, three fixed posts). The random-post example U397 and the sparser variants are outside this Lean package.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25114707](https://doi.org/10.5281/zenodo.25114707) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/315c64f46e844847ecb3a992ec7c24d125cc4108/research/bunkbed-exact-counterexamples-54v/verify/lean4)

## The two inequalities

Take two copies of a finite simple graph. Join the copies of each vertex in the fixed set $T$ by a vertical edge. Keep each horizontal edge in each layer independently with probability $1/2$. For a base graph with $m$ edges this gives $2^{2m}$ equally likely outcomes.

Starting from the upper copy of $u$, let $P_{\rm same}$ and $P_{\rm cross}$ be the probabilities of reaching the upper and lower copies of $v$, respectively. Kasteleyn's fixed-post bunkbed inequality predicts $P_{\rm same} \ge P_{\rm cross}$. Each theorem gives a strict reversal and an exact value for the difference on the same witnesses.

| Theorem in [Solution.lean](Solution.lean) | Base graph | Edges | Posts | Exact difference, same minus cross |
| --- | --- | ---: | ---: | --- |
| `bunkbed_counterexample_54v` | H54 on `Fin 54` | 130 | 3 | `-44048346544912417043202761606423595644343 / 2^260` |
| `bunkbed_planar_counterexample_57v` | Planar P57 on `Fin 57` | 131 | 3 | `-188535583004119652535772314039030761360823 / 2^262` |

## Construction and proof

Both [base graphs](Bunkbed54v/Graphs.lean) consist of a path and three hubs A, B and C. The hubs are the posts. The source and target are the two path endpoints. In the following table, `10AC` means that each of the next ten path vertices is adjacent to both A and C.

| Graph | Path indices | Hub neighbors in path order |
| --- | --- | --- |
| H54 | 0 to 50 | `10AC 6C 4BC 6B 10AB 5B 5BC 5C` |
| P57 | 0 to 53 | `9AC 9C 1BC 8B 9AB 7B 5BC 6C` |

[Challenge.lean](Challenge.lean) defines the model directly on a Mathlib `SimpleGraph`. Each bit is indexed by a layer and an unordered edge. [Solution.lean](Solution.lean) proves that relabeling the vertices and indexing edges by the [stored edge list](Bunkbed54v/Basic.lean) give a bijection of outcomes that preserves reachability.

The [transfer proof](Bunkbed54v/Transfer.lean) counts outcomes by tracking connectivity among the three hubs, the source and the current path vertex in each layer. These six positions have 203 possible partitions. The [transition table](Bunkbed54v/Table.lean) and [packed counts](Bunkbed54v/Buffer.lean) are checked in Lean. Kernel reduction verifies the checkpoints for [H54](Bunkbed54v/EvalH.lean) and [P57](Bunkbed54v/EvalP.lean). The resulting [exact counts](Bunkbed54v/Counts.lean) yield the [probability differences](Bunkbed54v/Statements.lean).

For P57 the [drawing proof](Bunkbed54v/Drawing.lean) uses integer coordinates interpreted in the real plane. Vertex positions are distinct, no vertex lies inside a nonincident edge, and distinct open edge segments are disjoint, including those sharing an endpoint. A separate [rotation certificate](Bunkbed54v/Faces.lean) counts 76 face orbits on 262 directed edges.

## Build and verification

The toolchain is Lean `v4.37.0-rc1` with Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

The default build checks both modules with warnings treated as errors. Only the two Challenge statements have intentional proof placeholders. The [Comparator configuration](comparator-bunkbed-54v.json) selects both theorems. `#print axioms` in Solution reports `propext`, `Classical.choice` and `Quot.sound` for each one.

Released under the [MIT license](LICENSE).
