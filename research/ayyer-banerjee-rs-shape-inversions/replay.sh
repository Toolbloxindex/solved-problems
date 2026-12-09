#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
mkdir -p .replay
flags=(-std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror)
nice -n 10 g++ "${flags[@]}" code/census.cpp -o .replay/census
nice -n 10 .replay/census 16 3 > .replay/counts.csv 2> .replay/search.csv
cmp data/counts-16.csv .replay/counts.csv
cmp data/search-16.csv .replay/search.csv
nice -n 10 python3 -I -B code/verify.py .replay/counts.csv 16 > .replay/verification.txt
cmp data/verification.txt .replay/verification.txt
nice -n 10 g++ "${flags[@]}" -fsanitize=undefined,bounds -fno-sanitize-recover=all \
  independent/growth_check.cpp -o .replay/growth_check
nice -n 10 .replay/growth_check > .replay/growth-check.csv
cmp independent/growth-check.csv .replay/growth-check.csv
printf '%s\n' 'Census, Python checker and independent growth-rule outputs match.'
