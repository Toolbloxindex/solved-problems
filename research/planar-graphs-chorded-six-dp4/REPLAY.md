# Verify the local coloring checks

Use Elan and CPython 3.14.4. Extract the companion archive and run `sha256sum -c SHA256SUMS`, then `bash replay.sh` from its root. The script compares fresh plain-text output with each supplied replay. The recorded machine was an x86-64 Intel Core i5-10400.

Lean 4.33.1 checks `ChordedSix.Fan.two_tip_sets` and `ChordedSix.Fan.near_tip_miss` in the seven-edge fan model, using the Lean standard library. The recorded axiom audit gives `propext`, `Classical.choice` and `Quot.sound` for each lemma. The Python checks exhaust small face assignments and local covers, or sample larger branch instances as stated in the paper. These checks support the written planar graph and discharging arguments.
