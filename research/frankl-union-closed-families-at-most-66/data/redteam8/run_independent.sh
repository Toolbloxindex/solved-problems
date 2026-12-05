#!/bin/bash
# Campaign-root invocation; one solver at a time. No solver-only exit is a certificate.
set -u
D=$1; L=$2; shift 2
for case in "$@"; do
  timeout -k 2s "$L" nice -n 10 data/tools/kissat-4.0.4-linux-amd64 "$D/$case.cnf" "$D/$case.drat" > "$D/$case.solver.log" 2>&1
  rc=$?
  echo "$case solver=$rc" | tee -a "$D/run.log"
  if [[ $rc == 20 ]]; then
    if timeout -k 2s 40s nice -n 10 data/tools/drat-trim "$D/$case.cnf" "$D/$case.drat" > "$D/$case.check.log" 2>&1 && grep -F 's VERIFIED' "$D/$case.check.log"; then
      echo "$case VERIFIED" | tee -a "$D/run.log"
    fi
  else
    rm -f "$D/$case.drat"
  fi
done
