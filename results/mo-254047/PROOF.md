# Proof and reproduction

The cone is cut out by finitely many lattice normals. Sharpness makes those normals span the real dual, and adding a sufficiently large multiple of their sum makes any difference of two target lattice points a difference of two source lattice points. This gives a common translate. Flatness of the algebra makes the corresponding monomial relation come from the kernel over the source algebra. A nonzero coefficient exhibits a common predecessor for the two target elements. Parallel arrows are handled by cancellation and injectivity. `Claim.lean` expresses flatness through the two conditions on the nonempty category of elements.

## Replay the Lean proof

Use Git and Elan with Lean `leanprover/lean4:v4.37.0-rc1`. Run the following in Bash from the directory containing the release files.

```bash
set -e
git clone https://github.com/leanprover-community/mathlib4.git mathlib-replay
git -C mathlib-replay checkout 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
(cd mathlib-replay && lake exe cache get Mathlib)
export LEAN_PATH="$PWD:$PWD/mathlib-replay/.lake/build/lib/lean"
for path in "$PWD"/mathlib-replay/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$path"
done
lean +leanprover/lean4:v4.37.0-rc1 -j1 -DwarningAsError=true -o Claim.olean Claim.lean
lean +leanprover/lean4:v4.37.0-rc1 -j1 -DwarningAsError=true -o Proof.olean Proof.lean
cat > ReleaseAudit.lean <<'LEAN'
import Proof
#check OMA.solution
#print axioms OMA.solution
LEAN
lean +leanprover/lean4:v4.37.0-rc1 -j1 ReleaseAudit.lean
```

The audit prints the declaration type and lists its dependencies among `propext`, `Classical.choice` and `Quot.sound`.
