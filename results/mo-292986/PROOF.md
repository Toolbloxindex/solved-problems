# Proof and reproduction

For the standard round connection, the tangential derivative of the rotated field is the rotation of the tangential derivative. Either equation thus yields the geodesic condition. The Lean argument uses the behavior of great circles and uniqueness of the field along its integral curves to rule out nonzero values on the sphere. The theorem negates the existence of an analytic tangent field meeting the condition and carrying a limit cycle.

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
#check OMA.disproof
#print axioms OMA.disproof
LEAN
lean +leanprover/lean4:v4.37.0-rc1 -j1 ReleaseAudit.lean
```

The audit prints the declaration type and lists its dependencies among `propext`, `Classical.choice` and `Quot.sound`.
