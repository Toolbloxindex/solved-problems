#!/usr/bin/env bash
# Run from the campaign directory. By default fetch only the degree-five inputs.
set -euo pipefail
mkdir -p .scratch
while IFS=$'\t' read -r scope file digest url; do
    if [[ $scope == benchmark && ${1:-} != --benchmark ]]; then
        continue
    fi
    if [[ ! -f .scratch/$file ]]; then
        curl -fLsS --max-time 180 "$url" -o ".scratch/$file.part"
        mv ".scratch/$file.part" ".scratch/$file"
    fi
    printf '%s  %s\n' "$digest" ".scratch/$file" | nice -n 10 sha256sum -c
done < data/input-sources.tsv
