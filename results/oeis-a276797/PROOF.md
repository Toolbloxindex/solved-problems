# Proof and reproduction

The proof tracks the letters of the fixed point of the substitution $`0\mapsto01,\ 1\mapsto02,\ 2\mapsto0`$. It constructs explicit increasing sequences that tile the relevant positive integers, then compares them to the two least-element conditions of `IsGreedyPair` by induction. The formula for their difference is a shifted prefix count of the letter $1$. Equation (2) of [Queens in Exile](https://arxiv.org/abs/1907.09120) gives the source pair by choosing the least unused $X$ and the least positive unused difference $M$, then setting $Y=X+M$. The paper’s complementarity of $X$ and $Y$ ensures that this $Y$ is unused. Any smaller admissible $Y$ in the Lean recurrence would give a smaller admissible $M$, so the result applies to the source pair.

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
