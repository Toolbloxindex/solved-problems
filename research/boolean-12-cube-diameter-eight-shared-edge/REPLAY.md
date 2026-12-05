# Replay the shared-edge compatibility bound

Download and extract the complete sources-and-certificates archive from the DOI record. Run the following from the extracted directory with Python 3.14 and GCC/G++.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cert=stage-6/cert25
nice -n 10 python3 -B stage-6/verify_exact.py "$cert" "$build"
nice -n 10 cmp "$build/orbit-coverage.rup" "$cert/orbit-coverage.rup"
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra stage-6/verify_orbits.cpp -o "$build/verify-orbits"
nice -n 10 "$build/verify-orbits" < "$build/orbit-check.in"
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o "$build/drat-trim"
nice -n 10 "$build/drat-trim" "$cert/orbit-coverage.cnf" "$build/orbit-coverage.rup" -U
nice -n 10 gzip -dc "$cert/orbit-coverage.drat.gz" > "$build/solver.drat"
nice -n 10 "$build/drat-trim" "$cert/orbit-coverage.cnf" "$build/solver.drat" -U
nice -n 10 python3 -I -B redteam-6/independent.py
bash redteam-6/independent-orbits.sh
```

The semantic checker reconstructs the DIMACS and the direct RUP trace. The orbit checker verifies the representatives, their stabilizer-derived orbit sizes and a Burnside count. The separately implemented pointwise checker verifies the explicit palette placements and reconstructs input for the independent C++ orbit census, which marks all labelled patterns. DRAT-trim, pinned at commit [2e3b2dc](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985), checks both traces in RUP-only mode. Its MIT notice is in the source. The written reduction from the theorem to these finite assertions received independent AI review. Verification status is machine-reviewed only.
