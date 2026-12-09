# Replay the finite checks

From the extracted replay archive, run `sha256sum -c SHA256SUMS`. Run `sh replay.sh` to check the recorded basis and flag-patch results using Python 3.14.4. With Singular 4.4.1 on PATH, run `sh replay.sh --recompute` to regenerate the two factor-curve computations and the two rank-six flag patches. The rank-eight translated flag patches are supplied as recorded results.

The expected audit compares 24 rational local standard-basis calculations with homogeneous parameter cuts and integer root-subset multiplicities, 19 rational saturation calculations with the standard bases, and four rational flag-patch calculations with the factor curves. The text files hold Hilbert data and the JSON lines hold patch data. The written proofs establish the uniform results.
