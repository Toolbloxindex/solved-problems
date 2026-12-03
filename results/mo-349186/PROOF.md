# A fixed computable well-order allows unsimplifiable computable well-orders of arbitrarily large order type below the Church–Kleene ordinal

A single computable well-order makes computable well-orders of arbitrarily large order type below the Church–Kleene ordinal unsimplifiable in the stated game.

## Proof

Fix the computable clock used in the comparison game. Given an order-type bound below the Church–Kleene ordinal, take a computable well-order above it and inflate its blocks using the computable labels of the construction. The result remains below the Church–Kleene ordinal and still exceeds the given bound. The clock allows the comparison game to isolate an individual labeled block and to synchronize the corresponding positions. Any purported simplification admitting a winning comparison has to match the first distinguished positions and all order relations between them. The matching lemma then embeds the inflated order in the purportedly smaller one, contradicting strict reduction of order type.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030003/results/mo-349186) at revision `5218b5290e6307a6eb6123c447b27d639775d9ac`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/349186).
