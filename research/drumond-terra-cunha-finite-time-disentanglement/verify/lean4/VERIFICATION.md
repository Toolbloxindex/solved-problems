# Verification Guide: DrumondTerraCunha (Lean 4.33.1)

Complete reproducible build, integrity check, and axiom audit guide for the
standalone Lean 4.33.1 formalization of Drumond, Duarte, Terra Cunha & Nemes
(*Phys. Rev. A* 93, 022313, 2016, Conjecture 2: universality of finite-time
disentanglement for continuous CPTP dynamics across all finite bipartite
dimensions `dA, dB >= 2`).

## 1. Environment & Toolchain

- **Lean toolchain:** `leanprover/lean4:v4.33.1` (pinned in `lean-toolchain`)
- **Compiler flags:** `moreLeanArgs = ["-DwarningAsError=true"]` in `lakefile.toml`
- **Mathlib cache:** local prebuilt packages via `packagesDir = "/srv/lts-research/lean/.lake/packages"` (zero network downloads required)
- **Axiom policy:** zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe` / `implemented_by` / `extern` / `partial` / `set_option`; only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 2. Reproducible Clean Build & Axiom Audit

Run from the project root:

```bash
export PATH="$HOME/.elan/bin:$PATH"
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build DrumondTerraCunha --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

### Observed Clean Build Results

- **Clean rebuild (`rm -rf .lake/build`):** exit code `0`, wall time **97.99 s** (2698 jobs, zero errors, zero warnings).
- **Axiom and signature audit (`scripts/audit_axioms.lean`):** exit code `0`, wall time **2.89 s** (zero errors, zero warnings).

## 3. Module Breakdown & LOC

| File | Role | LOC |
| --- | --- | ---: |
| `DrumondTerraCunha.lean` | Root library import aggregator | 5 |
| `DrumondTerraCunha/Basic.lean` | Bipartite operators, `Sep`, `int(Sep)`, compactness, Schmidt decomposition, interior blending | 1,974 |
| `DrumondTerraCunha/Lemma2.lean` | `Z_3^r` phase averaging, measure-free 6-Pauli 2-design (`sixPauli_two_design`), supporting-ray uniqueness, Lemma 2 | 2,612 |
| `DrumondTerraCunha/Channel.lean` | Complete positivity, trace preservation, CPTP, Choi-Kraus decomposition, local unitary channels, superoperator topology | 1,153 |
| `DrumondTerraCunha/Lemma3.lean` | Shift-and-clock Weyl averaging, `M_2` preservation, quaternion-Pauli `2 x 2` coordinate rectangles, `> 3/4` SWAP exclusion, Lemma 3 | 2,155 |
| `DrumondTerraCunha/MainTheorem.lean` | Theorem 1 (4-way equivalence via clopen propagation), dim-1 contrast, Lie-Trotter GKSL CPTP, Corollary 4, Proposition 5, `2 x 2` non-vacuity checks | 2,320 |
| **Library Subtotal** | **6 library files** | **10,219** |
| `scripts/audit_axioms.lean` | Headline signature `example` checks + `#print axioms` for all 34 exported theorems | 137 |
| **Total Lean Code** | **7 Lean files** | **10,356** |

## 4. Complete Exported Theorem & `#print axioms` Table

Every one of the 34 exported theorems prints strictly `[propext, Classical.choice, Quot.sound]`:

| # | Module | Exported Theorem | Axioms |
| ---: | --- | --- | --- |
| 1 | `Basic` | `DrumondTerraCunha.one_mem_interior_sepConeSet` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `Basic` | `DrumondTerraCunha.mem_interior_sepStates_iff_mem_interior_sepCone` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `Basic` | `DrumondTerraCunha.maxMixed_isInteriorSeparable` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `Basic` | `DrumondTerraCunha.blend_interior_sepCone` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `Basic` | `DrumondTerraCunha.blend_interior_sepStates` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `Basic` | `DrumondTerraCunha.sepStatesSet_isCompact` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `Basic` | `DrumondTerraCunha.sepStatesSet_isClosed` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `Basic` | `DrumondTerraCunha.schmidt_decomposition` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `Lemma2` | `DrumondTerraCunha.z3PhaseAvg_eq` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `Lemma2` | `DrumondTerraCunha.one_add_two_projVec_sep_and_interior` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `Lemma2` | `DrumondTerraCunha.whiteNoiseMix_isSeparable` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `Lemma2` | `DrumondTerraCunha.sixPauli_two_design` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `Lemma2` | `DrumondTerraCunha.supporting_ray_uniqueness_bell0` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `Lemma2` | `DrumondTerraCunha.hermOp_riesz_repr` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `Lemma2` | `DrumondTerraCunha.exists_supporting_witness` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `Lemma2` | `DrumondTerraCunha.lemma_2_white_noise_boundary` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `Channel` | `DrumondTerraCunha.IsCompletelyPositive.exists_kraus` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `Channel` | `DrumondTerraCunha.IsCPTP.exists_kraus` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `Channel` | `DrumondTerraCunha.exists_nhds_id_invertible` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `Channel` | `DrumondTerraCunha.isCompletelyPositive_isClosed` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `Channel` | `DrumondTerraCunha.localUnitarySuperOpSet_isClosed` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `Lemma3` | `DrumondTerraCunha.bip_shift_clock_average` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `Lemma3` | `DrumondTerraCunha.preserves_M2_of_invertible` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `Lemma3` | `DrumondTerraCunha.unitary_of_preserves_M2` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `Lemma3` | `DrumondTerraCunha.localUnitary_of_unitary_near_id` | `[propext, Classical.choice, Quot.sound]` |
| 26 | `Lemma3` | `DrumondTerraCunha.lemma_3_rigidity_near_id` | `[propext, Classical.choice, Quot.sound]` |
| 27 | `MainTheorem` | `DrumondTerraCunha.theorem_1_universality_of_ftd` | `[propext, Classical.choice, Quot.sound]` |
| 28 | `MainTheorem` | `DrumondTerraCunha.theorem_1_no_ftd_iff_local_unitary` | `[propext, Classical.choice, Quot.sound]` |
| 29 | `MainTheorem` | `DrumondTerraCunha.theorem_1b_dim_one_separable` | `[propext, Classical.choice, Quot.sound]` |
| 30 | `MainTheorem` | `DrumondTerraCunha.gkslSemigroup_isCPTP` | `[propext, Classical.choice, Quot.sound]` |
| 31 | `MainTheorem` | `DrumondTerraCunha.corollary_4_gksl_characterization` | `[propext, Classical.choice, Quot.sound]` |
| 32 | `MainTheorem` | `DrumondTerraCunha.proposition_5_gksl_witness_identity` | `[propext, Classical.choice, Quot.sound]` |
| 33 | `MainTheorem` | `DrumondTerraCunha.nonvacuity_local_unitary_2x2` | `[propext, Classical.choice, Quot.sound]` |
| 34 | `MainTheorem` | `DrumondTerraCunha.nonvacuity_depolarizing_ftd_2x2` | `[propext, Classical.choice, Quot.sound]` |

## 5. Static Integrity Checks

Verify zero forbidden tokens (`sorry`, `admit`, `axiom` outside `#print axioms`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` declarations, `set_option`) and zero em dashes (`U+2014`):

```bash
python3 -c '
import glob, re
for p in sorted(glob.glob("**/*.lean", recursive=True) + glob.glob("*.md")):
    if ".lake/" in p: continue
    txt = open(p).read()
    assert "\u2014" not in txt, f"em dash in {p}"
    if p.endswith(".lean"):
        for i, line in enumerate(txt.splitlines(), 1):
            code = line.split("--")[0]
            for kw in ["sorry", "admit", "native_decide", "unsafe", "implemented_by", "extern", "set_option"]:
                assert not re.search(rf"\b{kw}\b", code), f"{kw} in {p}:{i}"
            if "audit_axioms.lean" not in p:
                assert not re.search(r"\baxiom\b", code), f"axiom in {p}:{i}"
            assert not re.match(r"^\s*partial\s+", code), f"partial decl in {p}:{i}"
print("ALL STATIC CHECKS PASSED")
'
```
