#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
toolchain=leanprover/lean4:v4.33.1
pin=0df444a360eaa60ab8c11dca51a86af692955474
test -n "${MATHLIB_DIR:-}" || { echo "Set MATHLIB_DIR to the pinned, prebuilt Mathlib checkout." >&2; exit 1; }
mathlib=$(cd "$MATHLIB_DIR" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = "$pin"
test -d "$mathlib/.lake/build/lib/lean"

stage=$(mktemp -d "${TMPDIR:-/tmp}/dal-hook-clean.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
export ELAN_TOOLCHAIN="$toolchain"
export LEAN_PATH="$stage:$mathlib/.lake/build/lib/lean"
# Dependencies may be nested below Mathlib or share its parent in a Lake workspace.
shopt -s nullglob
for lib in "$mathlib"/.lake/packages/*/.lake/build/lib/lean "$mathlib"/../*/.lake/build/lib/lean; do
  LEAN_PATH+=":$lib"
done
cd "$stage"
version=$(lean --version)
echo "$version"
[[ "$version" = "Lean (version 4.33.1,"* ]]
echo "Mathlib $pin"
axioms='[propext, Classical.choice, Quot.sound]'
for module in LastLetter FirstDiscovery IdealFlags TopPole FlagDegree DominantPole StripYoung StripHeight StripDeletion DeletionResidue TopDeletionCount FactorialDeterminant StripNodes HookEvaluation StripHook DiscoveryExponential DiagramEnumeration PrintedHook TopExponential; do
  cp "$here/$module.lean" .
  sha256sum "$module.lean"
  audit=$(lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean")
  echo "$audit"
  case "$module" in
    LastLetter) declarations='count_succ' ;;
    FirstDiscovery) declarations='ordinarySeries_first_discovery repeatSeries_inverse' ;;
    IdealFlags) declarations='realize_ideal_flag' ;;
    TopPole) declarations='clear_top_pole top_pole_positive' ;;
    FlagDegree) declarations='flag_degree_iff' ;;
    DominantPole) declarations='flagHeight_characterization unique_ideal_of_antichain dominant_pole_of_width' ;;
    DeletionResidue) declarations='regularValue_unique deletion_residue_step antichain_residue' ;;
    StripYoung) declarations='Strip.printedCellIso Strip.rectangularIdealIso' ;;
    StripHeight) declarations='Strip.strip_flag_height' ;;
    StripDeletion) declarations='Strip.wide_deletion_iff Strip.strip_dominant_pole' ;;
    TopDeletionCount) declarations='topHistories_residue Strip.failed_deletion_zero' ;;
    FactorialDeterminant) declarations='Strip.sum_lower_det' ;;
    StripNodes) declarations='Strip.invalid_node_zero' ;;
    HookEvaluation) declarations='Strip.rectangle_det' ;;
    StripHook) declarations='Strip.profile_hook_residue Strip.rectangular_hook_residue' ;;
    DiscoveryExponential) declarations='exponentialSeries_first_discovery' ;;
    DiagramEnumeration) declarations='dalZovo_fixed_diagram' ;;
    TopExponential) declarations='Strip.rectangular_top_terms' ;;
    PrintedHook) declarations='Strip.literal_rectangular_hook' ;;
  esac
  expected=$(for decl in $declarations; do echo "'RepeatedTableaux.$decl' depends on axioms: $axioms"; done)
  test "$audit" = "$expected"
done
cat > Guard.lean <<'LEAN'
import PrintedHook
open RepeatedTableaux RepeatedTableaux.Strip Finset PowerSeries
example (r N : ℕ) (hr : 0 < r) :
    RegularValue (r : ℚ)⁻¹
      ((mk fun n => (diagramCount (printedDiagram r N) n : ℚ)) *
        (linearFactor r : PowerSeries ℚ)^(r*N+1))
      (((r*N).factorial : ℚ) * ((∏ i : Fin r, (i.val.factorial : ℚ)) /
        ∏ i : Fin r, ((N+i.val).factorial : ℚ)) / r^(r*N)) :=
  _root_.RepeatedTableaux.Strip.literal_rectangular_hook r N hr
#print axioms RepeatedTableaux.Strip.literal_rectangular_hook
LEAN
sha256sum Guard.lean
output=$(lean -j1 -DwarningAsError=true Guard.lean)
test "$output" = "'RepeatedTableaux.Strip.literal_rectangular_hook' depends on axioms: $axioms"
echo "$output"
echo PASS
