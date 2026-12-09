#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

case "${1:-}" in
  direct-sum|two-word) ;;
  *) printf 'Usage: bash replay-3.sh {direct-sum|two-word}\n' >&2; exit 2 ;;
esac

sha256sum -c data/version-2.SHA256SUMS
work=.scratch/stage-3/replay/$1
mkdir -p "$work"
flags=(-std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror)
sanitize=(-fsanitize=undefined,bounds -fno-sanitize-recover=all)

case "$1" in
  direct-sum)
    nice -n 10 g++ "${flags[@]}" code/census.cpp -o "$work/census"
    nice -n 10 "$work/census" 16 3 > "$work/counts.csv" 2> "$work/search.csv"
    cmp data/counts-16.csv "$work/counts.csv"
    cmp data/search-16.csv "$work/search.csv"
    nice -n 10 python3 -I -B code/verify.py "$work/counts.csv" 16 > "$work/verification.txt"
    cmp data/verification.txt "$work/verification.txt"

    nice -n 10 g++ "${flags[@]}" "${sanitize[@]}" redteam-1/growth_check.cpp -o "$work/growth_check"
    nice -n 10 "$work/growth_check" > "$work/growth-check.csv"
    cmp redteam-1/growth-check.csv "$work/growth-check.csv"
    ;;
  two-word)
    nice -n 10 python3 -I -B code/verify_pile_bijection.py > "$work/pile-bijection.txt"
    cmp data/verify-pile-bijection.txt "$work/pile-bijection.txt"

    nice -n 10 g++ "${flags[@]}" "${sanitize[@]}" redteam-2/inverse_tableaux.cpp -o "$work/inverse_tableaux"
    nice -n 10 "$work/inverse_tableaux" > "$work/inverse-tableaux.txt"
    cmp redteam-2/inverse-tableaux.txt "$work/inverse-tableaux.txt"
    ;;
esac

printf '%s replay matched all reference outputs.\n' "$1"
