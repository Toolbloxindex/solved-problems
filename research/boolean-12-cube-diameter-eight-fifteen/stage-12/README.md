# Replay of the fifteen-part diameter-eight bound

Run from the campaign root. Python 3.14.4 and GCC 15.2.0 were used on an Intel Core i5-10400. The mathematical proof is in [the internal draft](../DIAMETER-8-FIFTEEN.md).

```sh
nice -n 10 sha256sum -c stage-12/SHA256SUMS
nice -n 10 python3 -I -B stage-12/verify.py
nice -n 10 python3 -I -B stage-12/matching_cnf.py stage-12/certificates
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o stage-12/drat-trim
for cnf in stage-12/certificates/*.cnf; do
  nice -n 10 stage-12/drat-trim "$cnf" "${cnf%.cnf}.rup" -U || exit
done
```

The standard-library replay verifies the 2,048-word complement using support sets, checks 11,025 ordered pairs of forbidden matchings for the three-live-row case, and validates every color and every placement in [the examples](examples.json). The examples hit each proof branch and include a mixed-parity case and two campaign inputs of 151 and 310 points. The local CNF generator uses a variable for each of the 28 pairs of eight vertices, true when the pair is a forbidden edge. Its inputs enforce the appropriate degree bound and require either that every perfect matching meets a forbidden edge or that all three links of a specified star or triangle are blocked. The symmetry and completeness reductions from those local obstructions appear in the proof. CaDiCaL 1.9.5 via PySAT 1.9.dev25 generated the proof traces, and DRAT-trim at commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` checked them in RUP-only mode. Solver dependencies are needed only to regenerate proofs with `--generate`.

To color a different input, store its words as a JSON list of integers in `0..4095` and run `nice -n 10 python3 -I -B stage-12/construct.py INPUT.json`. The output gives the input in increasing order, its corresponding zero-based colors, and one parity-specific cap placement per nonempty half. Each placement records the chosen maximizer, the coordinate permutation from the fixed near-cover and its 15 translated centers. To regenerate the supplied examples, run `nice -n 10 python3 -I -B stage-12/make_examples.py` and compare its standard output with `examples.json`.

[Verification log](verification.log) · [Regeneration and negative control](regeneration.log) · [CNF reconstruction](matching-replay.log) · [RUP replay](rup-replay.log)

The capped [translation experiment](clique-translation.log) predates the adaptive proof. Its solver statuses establish no four-clique closure and are outside the replay dependencies. The inventory reflects the random seed and call caps of `translation_sat.py`.
