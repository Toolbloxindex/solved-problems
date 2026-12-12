# Verification

**LEAN4_FULL_FORMALIZATION_COMPLETE**

## Rebuild

Use the supplied `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.
This workspace has Lean 4.33.1 and the existing shared Mathlib checkout at
revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the project root run

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 nice -n 10 lake build
```

Run one invocation at a time. The root module imports
[AxiomsCheck.lean](Bunkbed54v/AxiomsCheck.lean), so this command builds the
proofs and prints the dependency checks. Warnings are errors in the project
configuration. No package update or download is required here.

## Proof checks

The audit contains 45 `#print axioms` commands. The dependencies of the
main count, gap, probability, face and straight-line theorems are
`[propext, Classical.choice, Quot.sound]`. Some auxiliary results use a
proper subset. Every numerical certificate is checked in Lean.

- [Table.lean](Bunkbed54v/Table.lean) encodes the partitions by six labels.
  The slots in order are A, B, C, the source, the upper tip and the lower tip.
  Each label occupies three bits. Each transition index occupies eight bits.
  State 196 has labels `0 1 2 3 3 4`. Opening a spoke merges two classes.
  Closing a path edge splits its tip off as a singleton.
- [Machine.lean](Bunkbed54v/Machine.lean) proves that each transition
  implements the relation update. This checks the initial state and every
  successor without any assumption about the enumeration procedure.
- [Buffer.lean](Bunkbed54v/Buffer.lean) stores a vector of 203 natural
  numbers in base $2^{528}$. The field for a state is
  $N_{\mathrm{same}}+2^{264}N_{\mathrm{cross}}$. The initial fields are below
  $2^{265}$. Each step at most doubles the bound and at most 262 steps occur.
  The proof of `scan_sound` establishes the vector recurrence and its
  bound together. The same-layer count is at most the sample size, so
  `unpack` recovers the two counts separately.
- [EvalH.lean](Bunkbed54v/EvalH.lean) and [EvalP.lean](Bunkbed54v/EvalP.lean)
  each contain five batches per layer. For each batch `decide +kernel`
  verifies equality of the entire new vector to its checkpoint. The batch
  concatenation equals the graph program. Backward evaluation processes the
  lower layer before the upper layer. The result is read at the initial state.
- [Rotation.lean](Bunkbed54v/Rotation.lean) compares sorted directed edge
  encodings and proves that the encoding is injective.
  [Darts.lean](Bunkbed54v/Darts.lean) relates the finite successor calculation
  to the dart permutation. [Faces.lean](Bunkbed54v/Faces.lean) proves the
  orbit count by a quotient equivalence.
- [Coordinates.lean](Bunkbed54v/Coordinates.lean) stores 21 bits per vertex
  on each axis. [Segments.lean](Bunkbed54v/Segments.lean) proves that the
  integer sign tests imply half-plane separation of open segments in the
  real plane. [Drawing.lean](Bunkbed54v/Drawing.lean) applies them to all
  P57 edges.

## Optional arithmetic cross-check

The standard-library Python script reconstructs the transition tables,
all 20 continuation vectors and the packed face labels. It checks the
coordinates and prints them in path order followed by the hubs.

```sh
python3 -I -B scripts/check_witnesses.py
```

This script is independent of the build. Its output agrees with the
two count pairs with the supplied reference
verifier's fixed-post calculation.

## Build record

The default target builds with zero warnings and zero errors. The largest
Lean file is `Bunkbed54v/EvalP.lean` at 267,690 bytes. The local project
artifacts were set aside for a fresh build with the shared packages retained.

One exploratory check of an earlier symbolic packing proof reached
3,422,772 KiB RSS and was stopped. The final proof places the constant
scale on the left of the product so that reduction on a symbolic second
argument stays small. Subsequent checks used a process guard with a
2,850,000 KiB cutoff. Only one Lake build was launched at a time.

The clean build compiled all 23 local Lean modules and completed all
1,280 Lake jobs. It took 5 minutes 33 seconds in this environment.
GNU time reported a peak resident set of 2,445,832 KiB (2.33 GiB).
The log contains 45 dependency reports and no warning or error messages.
