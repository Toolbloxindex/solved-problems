# No order-30 geodetic block of diameter three and minimum degree at least three

**Computer-verified result, 5 December 2026 UTC.** Both searches, the full coverage audit and archive readback passed.

## Theorem

There is no finite simple 2-connected graph on 30 vertices with a unique shortest path between each vertex pair, diameter exactly three, and minimum degree at least three.

## Proof

Root the graph at a vertex of minimum degree. Parthasarathy and Srinivasan's self-centeredness theorem makes the root's eccentricity three. The unique shortest paths to the root form a spanning tree of height three. Each nonroot vertex has just one neighbor in the preceding layer, so every nontree edge has both endpoints in the same layer. The root degree is at most 14 because its open neighborhood and the open neighborhood of any vertex at distance three are disjoint and exclude both endpoints. [Self-centeredness theorem](https://doi.org/10.1007/BF02579221)

The two search implementations independently enumerate the rooted tree domain and exhaust the allowable same-layer edge sets. The primary method uses recursive multisets of rooted child shapes and a breadth-first test for unique shortest paths. The independent method enumerates star partitions and uses Floyd–Warshall distances with a unique predecessor test. The complete search and pruning arguments are the same as in the order-29 census. [Methods and controls](../RESULT.md) · [Primary source](../code/search.cpp) · [Independent source](../stage2/partition.cpp)

| Search | Shards | Rooted tree shapes | Search nodes | Matching graphs | CPU seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Primary | 32 | 6,790,384 | 1,061,723,850 | 0 | 6,878.22 |
| Independent | 32 | 6,790,384 | 1,498,491,352 | 0 | 11,366.92 |

## Scope and verification

The count extends the campaign's finite census from order 29 to order 30. Stober and Weiß had already excluded regular graphs in this class through order 32. Together with the published earlier censuses, the count gives a lower bound of 31 vertices for an example in Etgar and Linial's Problem 1. Existence at larger orders remains open in the literature checked for Stage 4. [Etgar–Linial](https://doi.org/10.1016/j.ejc.2023.103886) · [Stober–Weiß](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i3p64) · [Order-29 census](https://doi.org/10.5281/zenodo.24845422)

Both shard-0 transcript replays and the independently repeated partition shard 30 matched after dropping elapsed time. The checker counts the height-three rooted trees separately by generating-function coefficients and audits the signatures and counters in each completed shard. OpenAI Codex (GPT-6 family) assisted the implementation, execution, literature work and write-up. Assurance is computer-based with no Lean certificate or human expert verification. [Replay](a51b27f318-replay.log) · [Build evidence](a51b27f318-baseline.txt) · [Audit log](a51b27f318-certification.log) · [Archive check](a51b27f318-archive-cleanup.txt)

Run the archived-data check from the campaign directory. The receipt gives the deterministic SHA-256 digest of every shard and the archive manifest pins both bundles.

```sh
nice -n 10 python3 -B -I stage2/certify.py check 30 --directory stage4 --work .scratch/p5s4
```

[Coverage receipt](census30.json) · [Archive hashes](census30.sha256) · [Primary archive](primary30.tar.gz) · [Independent archive](independent30.tar.gz)
